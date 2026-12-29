import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1
import Mathlib

/-!
# Compact pericondensed benzenoids of five cells

Credit: @nlhoahiep (problem), @yhay81 (four-cell analytic, lattice, and sparse
determinant method, adapted from the merged proof fd23e019309a3c76add4d9cdb9d6c917a3dc7569),
@damred (this five-cell proof).

Two adjacent cells extend a normalized triply incident lattice vertex to every
connected five-cell set. Exactly thirty normalized compact placements map to
four graph types. Spanning-tree gauge leaves five independent chord phases.
The Gram determinant expansions are certified by a sparse, kernel-checked
Laplace DAG with exact integer Laurent polynomials. Each Laurent degree is
maximized at zero by explicit nonnegative residuals and certificates using
1 - cos(a+b) ≤ 2(1-cos(a)) + 2(1-cos(b)).
The Coulson integral then compares the actual trace absolute energies.
-/


/-! Sparse determinant engine adapted to five phase coordinates from @yhay81,
actual public blob fd23e019309a3c76add4d9cdb9d6c917a3dc7569. -/
namespace Astra2.BenzenoidFive
open scoped BigOperators Matrix ComplexConjugate

-- ===== Part 3: Sparse determinant & cosine-polynomial engine =====

abbrev Exp5 := ℤ × ℤ × ℤ × ℤ × ℤ
abbrev LPoly := List (ℤ × Exp5)
abbrev UPoly := List (ℕ × LPoly)

inductive Entry
  | zero
  | diag (d : ℤ)
  | off (e : Exp5)
  deriving DecidableEq

def dotVec (v : Exp5) (φ : Fin 5 → ℝ) : ℝ :=
  (v.1 : ℝ) * φ 0 + (v.2.1 : ℝ) * φ 1 + (v.2.2.1 : ℝ) * φ 2 + (v.2.2.2.1 : ℝ) * φ 3 + (v.2.2.2.2 : ℝ) * φ 4

def addVec (a b : Exp5) : Exp5 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)

def negVec (a : Exp5) : Exp5 :=
  (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2.1, -a.2.2.2.2)

def ltVec (a b : Exp5) : Bool :=
  if a.1 != b.1 then a.1 < b.1
  else if a.2.1 != b.2.1 then a.2.1 < b.2.1
  else if a.2.2.1 != b.2.2.1 then a.2.2.1 < b.2.2.1
  else if a.2.2.2.1 != b.2.2.2.1 then a.2.2.2.1 < b.2.2.2.1
  else a.2.2.2.2 < b.2.2.2.2

def insertLP (c : ℤ) (v : Exp5) : LPoly → LPoly
  | [] => if c == 0 then [] else [(c, v)]
  | (c', v') :: rest =>
    if v == v' then
      let s := c + c'
      if s == 0 then rest else (s, v') :: rest
    else if ltVec v v' then
      if c == 0 then (c', v') :: rest else (c, v) :: (c', v') :: rest
    else
      (c', v') :: insertLP c v rest

def addLP (p q : LPoly) : LPoly :=
  p.foldl (fun acc x => insertLP x.1 x.2 acc) q

def insertUP (k : ℕ) (lp : LPoly) : UPoly → UPoly
  | [] => if lp.isEmpty then [] else [(k, lp)]
  | (k', lp') :: rest =>
    if k == k' then
      let s := addLP lp lp'
      if s.isEmpty then rest else (k', s) :: rest
    else if k < k' then
      if lp.isEmpty then (k', lp') :: rest else (k, lp) :: (k', lp') :: rest
    else
      (k', lp') :: insertUP k lp rest

def addUP (p q : UPoly) : UPoly :=
  p.foldl (fun acc x => insertUP x.1 x.2 acc) q

def negUP (p : UPoly) : UPoly :=
  p.map fun (k, lp) => (k, lp.map fun (c, v) => (-c, v))

def shiftScaleUP (sh : ℕ) (sc : ℤ) (e : Exp5) (p : UPoly) : UPoly :=
  if sc == 0 then [] else
  p.map fun (k, lp) => (k + sh, lp.map fun (c, v) => (c * sc, addVec v e))

noncomputable def evalLP (φ : Fin 5 → ℝ) : LPoly → ℂ
  | [] => 0
  | (c, v) :: rest => (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℝ)) + evalLP φ rest

noncomputable def evalUP (φ : Fin 5 → ℝ) (u : ℂ) : UPoly → ℂ
  | [] => 0
  | (k, lp) :: rest => u ^ k * evalLP φ lp + evalUP φ u rest

noncomputable def evalEntryOff (φ : Fin 5 → ℝ) : Entry → ℂ
  | Entry.zero => 0
  | Entry.diag d => (d : ℂ)
  | Entry.off e => Complex.exp (Complex.I * (dotVec e φ : ℝ))

noncomputable def evalEntry (φ : Fin 5 → ℝ) (u : ℂ) (e : Entry) : ℂ :=
  match e with
  | Entry.zero => 0
  | Entry.diag d => 1 + u * (d : ℂ)
  | Entry.off v => u * Complex.exp (Complex.I * (dotVec v φ : ℝ))

lemma dotVec_add (a b : Exp5) (φ : Fin 5 → ℝ) :
    dotVec (addVec a b) φ = dotVec a φ + dotVec b φ := by
  simp only [dotVec, addVec]; push_cast; ring

lemma dotVec_neg (a : Exp5) (φ : Fin 5 → ℝ) :
    dotVec (negVec a) φ = -dotVec a φ := by
  simp only [dotVec, negVec]; push_cast; ring

lemma dotVec_zero (φ : Fin 5 → ℝ) : dotVec (0, 0, 0, 0, 0) φ = 0 := by
  simp [dotVec]

lemma evalLP_insertLP (φ : Fin 5 → ℝ) (c : ℤ) (v : Exp5) (p : LPoly) :
    evalLP φ (insertLP c v p) = (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℝ)) + evalLP φ p := by
  induction p with
  | nil =>
    unfold insertLP
    by_cases hc : c = 0
    · simp [hc, evalLP]
    · simp [hc, evalLP]
  | cons hd tl ih =>
    rcases hd with ⟨c', v'⟩
    unfold insertLP
    by_cases hv : v = v'
    · subst hv
      by_cases hs : c + c' = 0
      · simp [hs, evalLP]
        have : (c : ℂ) + (c' : ℂ) = 0 := by exact_mod_cast hs
        linear_combination -this * Complex.exp (Complex.I * (dotVec v φ : ℝ))
      · simp [hs, evalLP]; push_cast; ring
    · by_cases hlt : ltVec v v' = true
      · by_cases hc : c = 0
        · simp [hv, hlt, hc, evalLP]
        · simp [hv, hlt, hc, evalLP]
      · simp [hv, hlt, evalLP, ih]; ring

lemma evalLP_addLP (φ : Fin 5 → ℝ) (p q : LPoly) :
    evalLP φ (addLP p q) = evalLP φ p + evalLP φ q := by
  unfold addLP
  induction p generalizing q with
  | nil => simp [evalLP]
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, evalLP_insertLP, evalLP]
    ring

lemma evalUP_insertUP (φ : Fin 5 → ℝ) (u : ℂ) (k : ℕ) (lp : LPoly) (p : UPoly) :
    evalUP φ u (insertUP k lp p) = u ^ k * evalLP φ lp + evalUP φ u p := by
  induction p with
  | nil =>
    unfold insertUP
    cases lp with
    | nil => simp [evalUP, evalLP]
    | cons hd tl => simp [evalUP]
  | cons hd tl ih =>
    rcases hd with ⟨k', lp'⟩
    unfold insertUP
    by_cases hk : k = k'
    · subst hk
      cases hs : addLP lp lp' with
      | nil =>
        have h0 : evalLP φ lp + evalLP φ lp' = 0 := by
          rw [← evalLP_addLP, hs]; rfl
        simp [hs, evalUP]
        linear_combination -u ^ k * h0
      | cons hd' tl' =>
        have h0 : evalLP φ (hd' :: tl') = evalLP φ lp + evalLP φ lp' := by
          rw [← hs, evalLP_addLP]
        simp [hs, evalUP, h0]; ring
    · by_cases hlt : k < k'
      · cases lp with
        | nil => simp [hk, hlt, evalUP, evalLP]
        | cons hd' tl' => simp [hk, hlt, evalUP]
      · simp [hk, hlt, evalUP, ih]; ring

lemma evalUP_addUP (φ : Fin 5 → ℝ) (u : ℂ) (p q : UPoly) :
    evalUP φ u (addUP p q) = evalUP φ u p + evalUP φ u q := by
  unfold addUP
  induction p generalizing q with
  | nil => simp [evalUP]
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, evalUP_insertUP, evalUP]
    ring

lemma evalLP_neg (φ : Fin 5 → ℝ) (p : LPoly) :
    evalLP φ (p.map fun (c, v) => (-c, v)) = -evalLP φ p := by
  induction p with
  | nil => simp [evalLP]
  | cons hd tl ih => rcases hd with ⟨c, v⟩; simp [evalLP, ih]; ring

lemma evalUP_negUP (φ : Fin 5 → ℝ) (u : ℂ) (p : UPoly) :
    evalUP φ u (negUP p) = -evalUP φ u p := by
  unfold negUP
  induction p with
  | nil => simp [evalUP]
  | cons hd tl ih => rcases hd with ⟨k, lp⟩; simp [evalUP, evalLP_neg, ih]; ring

lemma evalLP_shiftScale (φ : Fin 5 → ℝ) (sc : ℤ) (e : Exp5) (p : LPoly) :
    evalLP φ (p.map fun (c, v) => (c * sc, addVec v e)) =
    (sc : ℂ) * Complex.exp (Complex.I * (dotVec e φ : ℝ)) * evalLP φ p := by
  induction p with
  | nil => simp [evalLP]
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    simp only [List.map_cons, evalLP, ih, dotVec_add, Complex.ofReal_add, mul_add, Complex.exp_add]
    push_cast; ring

lemma evalUP_shiftScaleUP (φ : Fin 5 → ℝ) (u : ℂ) (sh : ℕ) (sc : ℤ) (e : Exp5) (p : UPoly) :
    evalUP φ u (shiftScaleUP sh sc e p) =
    u ^ sh * ((sc : ℂ) * Complex.exp (Complex.I * (dotVec e φ : ℝ))) * evalUP φ u p := by
  unfold shiftScaleUP
  by_cases hsc : sc = 0
  · simp [hsc, evalUP]
  · simp only [beq_iff_eq, hsc, ↓reduceIte]
    induction p with
    | nil => simp [evalUP]
    | cons hd tl ih =>
      rcases hd with ⟨k, lp⟩
      simp only [List.map_cons, evalUP, evalLP_shiftScale, ih, pow_add]
      ring

def mulEntry (e : Entry) (p : UPoly) : UPoly :=
  match e with
  | Entry.zero => []
  | Entry.diag d => addUP p (shiftScaleUP 1 d (0, 0, 0, 0, 0) p)
  | Entry.off v => shiftScaleUP 1 1 v p

lemma evalUP_mulEntry (φ : Fin 5 → ℝ) (u : ℂ) (e : Entry) (p : UPoly) :
    evalUP φ u (mulEntry e p) = evalEntry φ u e * evalUP φ u p := by
  cases e with
  | zero => simp [mulEntry, evalUP, evalEntry]
  | diag d =>
    simp [mulEntry, evalUP_addUP, evalUP_shiftScaleUP, evalEntry, dotVec_zero]
    ring
  | off v =>
    simp [mulEntry, evalUP_shiftScaleUP, evalEntry]


def detAuxGo {m : ℕ} (detRec : List (Fin m) → ℕ → UPoly) (M : Fin m → Fin m → Entry)
    (j : ℕ) (pre : List (Fin m)) : List (Fin m) → UPoly
  | [] => []
  | r :: rest =>
    let tail := detAuxGo detRec M j (pre ++ [r]) rest
    let ent := if hj : j < m then M r ⟨j, hj⟩ else Entry.zero
    match ent with
    | Entry.zero => tail
    | _ =>
      let term := mulEntry ent (detRec (pre ++ rest) (j + 1))
      let signed := if pre.length % 2 == 0 then term else negUP term
      addUP signed tail

def detFuel {m : ℕ} : ℕ → (Fin m → Fin m → Entry) → List (Fin m) → ℕ → UPoly
  | 0, _, _, _ => [(0, [(1, (0, 0, 0, 0, 0))])]
  | k + 1, M, rows, j => detAuxGo (detFuel k M) M j [] rows

lemma detAuxGo_eval {m : ℕ} (detRec : List (Fin m) → ℕ → UPoly) (M : Fin m → Fin m → Entry)
    (φ : Fin 5 → ℝ) (u : ℂ) (j : ℕ) (pre cur : List (Fin m)) :
    evalUP φ u (detAuxGo detRec M j pre cur) =
    ∑ a : Fin cur.length,
      (-1 : ℂ) ^ (pre.length + a.val) *
      (if hj : j < m then evalEntry φ u (M (cur.get a) ⟨j, hj⟩) else 0) *
      evalUP φ u (detRec (pre ++ cur.eraseIdx a.val) (j + 1)) := by
  induction cur generalizing pre with
  | nil => simp [detAuxGo, evalUP]
  | cons r rs ih =>
    simp only [detAuxGo]
    have hsum := Fin.sum_univ_succ (n := rs.length) (fun a : Fin (rs.length + 1) =>
      (-1 : ℂ) ^ (pre.length + a.val) *
      (if hj : j < m then evalEntry φ u (M ((r :: rs).get a) ⟨j, hj⟩) else 0) *
      evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx a.val) (j + 1)))
    change _ = ∑ a : Fin (rs.length + 1), _
    rw [hsum]
    have hih := ih (pre ++ [r])
    have htail :
        (∑ a : Fin rs.length,
          (-1 : ℂ) ^ ((pre ++ [r]).length + a.val) *
          (if hj : j < m then evalEntry φ u (M (rs.get a) ⟨j, hj⟩) else 0) *
          evalUP φ u (detRec ((pre ++ [r]) ++ rs.eraseIdx a.val) (j + 1))) =
        (∑ a : Fin rs.length,
          (-1 : ℂ) ^ (pre.length + a.succ.val) *
          (if hj : j < m then evalEntry φ u (M ((r :: rs).get a.succ) ⟨j, hj⟩) else 0) *
          evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx a.succ.val) (j + 1))) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [List.length_append, List.eraseIdx_cons_succ, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [htail] at hih
    have hhead :
        (-1 : ℂ) ^ (pre.length + (0 : Fin (rs.length + 1)).val) *
        (if hj : j < m then evalEntry φ u (M ((r :: rs).get 0) ⟨j, hj⟩) else 0) *
        evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx (0 : Fin (rs.length + 1)).val) (j + 1)) =
        (if pre.length % 2 == 0 then 1 else -1) *
        (if hj : j < m then evalEntry φ u (M r ⟨j, hj⟩) else 0) *
        evalUP φ u (detRec (pre ++ rs) (j + 1)) := by
      simp only [Fin.val_zero, add_zero, List.get_eq_getElem, List.getElem_cons_zero, List.eraseIdx_zero, List.tail_cons]
      rcases Nat.mod_two_eq_zero_or_one pre.length with h | h
      · simp [h, (Nat.even_iff.mpr h).neg_one_pow]
      · simp [h, (Nat.odd_iff.mpr h).neg_one_pow]
    rw [hhead]
    set ent := if hj : j < m then M r ⟨j, hj⟩ else Entry.zero
    have hent : (if hj : j < m then evalEntry φ u (M r ⟨j, hj⟩) else 0) = evalEntry φ u ent := by
      dsimp only [ent]; split_ifs <;> simp [evalEntry]
    rw [hent]
    cases ent with
    | zero => simp [evalEntry, hih]
    | diag d =>
      simp only [evalUP_addUP, hih]
      by_cases hp : pre.length % 2 == 0
      · simp [hp, evalUP_mulEntry]
      · simp [hp, evalUP_negUP, evalUP_mulEntry]
    | off v =>
      simp only [evalUP_addUP, hih]
      by_cases hp : pre.length % 2 == 0
      · simp [hp, evalUP_mulEntry]
      · simp [hp, evalUP_negUP, evalUP_mulEntry]

lemma detFuel_eval {m : ℕ} (k : ℕ) (M : Fin m → Fin m → Entry) (φ : Fin 5 → ℝ) (u : ℂ) :
    ∀ (rows : List (Fin m)) (j : ℕ) (hlen : rows.length = k) (hj : j + k = m),
      evalUP φ u (detFuel k M rows j) =
      (Matrix.of fun (a b : Fin k) =>
        evalEntry φ u (M (rows.get (a.cast hlen.symm)) ⟨j + b.val, by omega⟩)).det := by
  induction k with
  | zero =>
    intro rows j hlen hj
    have hr : rows = [] := List.eq_nil_of_length_eq_zero hlen
    subst hr
    simp [detFuel, evalUP, evalLP, dotVec_zero, Matrix.det_isEmpty]
  | succ k ih =>
    intro rows j hlen hj
    rw [detFuel, detAuxGo_eval]
    simp only [List.nil_append, List.length_nil, zero_add]
    have hdet := Matrix.det_succ_column_zero (Matrix.of fun (a b : Fin (k + 1)) =>
      evalEntry φ u (M (rows.get (a.cast hlen.symm)) ⟨j + b.val, by omega⟩))
    rw [hdet]
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun a => ?_
    have hlen' : rows.length = k + 1 := hlen
    have ha_lt : a.val < rows.length := a.isLt
    have hsub_len : (rows.eraseIdx a.val).length = k := by
      rw [List.length_eraseIdx_of_lt ha_lt]; omega
    have hih := ih (rows.eraseIdx a.val) (j + 1) hsub_len (by omega)
    rw [hih]
    have hjlt : j < m := by omega
    simp only [hjlt, ↓reduceDIte, finCongr_apply, Fin.val_cast, Matrix.of_apply]
    have hrow : rows.get a = rows.get ((finCongr hlen' a).cast hlen'.symm) := by
      congr 1
    rw [hrow]
    congr 1
    congr 1
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ, add_assoc, Nat.add_comm 1 c.val]
    have hget : (rows.eraseIdx a.val).get (r.cast hsub_len.symm) =
        rows.get (((finCongr hlen' a).succAbove r).cast hlen'.symm) := by
      simp only [List.get_eq_getElem, Fin.val_cast, finCongr_apply]
      rw [List.getElem_eraseIdx]
      simp only [Fin.succAbove]
      by_cases hlt : r.val < a.val
      · have hlt' : r.castSucc < a.cast hlen' := by simp [Fin.lt_def, hlt]
        simp [hlt, hlt']
      · have hlt' : ¬ r.castSucc < a.cast hlen' := by simp [Fin.lt_def, hlt]
        simp [hlt, hlt']
    rw [hget]; rfl

lemma detFuel_eq_det {m : ℕ} (M : Fin m → Fin m → Entry) (φ : Fin 5 → ℝ) (u : ℂ)
    (A : Matrix (Fin m) (Fin m) ℂ)
    (hdiag : ∀ i : Fin m, ∃ d, M i i = Entry.diag d)
    (hno_diag : ∀ i k : Fin m, ∀ d, M i k = Entry.diag d → i = k)
    (hA : ∀ i k : Fin m, A i k = evalEntryOff φ (M i k)) :
    evalUP φ u (detFuel m M (List.finRange m) 0) =
    ((1 : Matrix (Fin m) (Fin m) ℂ) + u • A).det := by
  have hlen : (List.finRange m).length = m := List.length_finRange
  rw [detFuel_eval m M φ u (List.finRange m) 0 hlen (by omega)]
  congr 1
  ext i k
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    zero_add, List.get_eq_getElem, List.getElem_finRange, Fin.val_cast, Fin.cast_mk, hA i k]
  by_cases hik : i = k
  · subst hik
    have hdi : ∃ d, M i i = Entry.diag d := hdiag i
    obtain ⟨d, hd⟩ := hdi
    simp [hd, evalEntry, evalEntryOff]
  · cases hM : M i k with
    | zero => simp [evalEntry, evalEntryOff, hik]
    | diag d => exact (hik (hno_diag i k d hM)).elim
    | off v => simp [evalEntry, evalEntryOff, hik]

noncomputable def evalLPR (φ : Fin 5 → ℝ) : LPoly → ℝ
  | [] => 0
  | (c, v) :: rest => (c : ℝ) * Real.cos (dotVec v φ) + evalLPR φ rest

noncomputable def evalUPR (φ : Fin 5 → ℝ) (p : UPoly) (x : ℝ) : ℝ :=
  match p with
  | [] => 0
  | (k, lp) :: rest => x ^ k * evalLPR φ lp + evalUPR φ rest x

lemma evalLP_re (φ : Fin 5 → ℝ) (lp : LPoly) :
    (evalLP φ lp).re = evalLPR φ lp := by
  induction lp with
  | nil => simp [evalLP, evalLPR]
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    simp only [evalLP, evalLPR, Complex.add_re, ih]
    have h1 : Complex.exp (Complex.I * (dotVec v φ : ℂ)) =
        Complex.cos (dotVec v φ : ℂ) + Complex.sin (dotVec v φ : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
    rw [show (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℂ)) =
        ((c : ℝ) : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℂ)) by push_cast; rfl]
    rw [Complex.re_ofReal_mul, h1, Complex.add_re, Complex.mul_I_re]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma evalUP_re (φ : Fin 5 → ℝ) (p : UPoly) (x : ℝ) :
    (evalUP φ (x : ℂ) p).re = evalUPR φ p x := by
  induction p with
  | nil => simp [evalUP, evalUPR]
  | cons hd tl ih =>
    rcases hd with ⟨k, lp⟩
    simp only [evalUP, evalUPR, Complex.add_re, ih]
    rw [show (x : ℂ) ^ k = ((x ^ k : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, evalLP_re]

lemma evalUPR_le_of_rows (φ : Fin 5 → ℝ) (p : UPoly) (x : ℝ) (hx : 0 ≤ x)
    (h : ∀ q ∈ p, evalLPR φ q.2 ≤ evalLPR (fun _ => 0) q.2) :
    evalUPR φ p x ≤ evalUPR (fun _ => 0) p x := by
  induction p with
  | nil => simp [evalUPR]
  | cons hd tl ih =>
    simp only [evalUPR]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (h hd (List.mem_cons_self ..)) (pow_nonneg hx _)
    · exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)


end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

lemma one_sub_cos_add_le_narrow (a b : ℝ) :
    1 - Real.cos (a + b) ≤ 2 * (1 - Real.cos a) + 2 * (1 - Real.cos b) := by
  have h1 : 1 - Real.cos (a + b) = 2 * Real.sin ((a + b) / 2) ^ 2 := by
    have := Real.cos_two_mul ((a + b) / 2)
    have hsq := Real.sin_sq_add_cos_sq ((a + b) / 2)
    rw [show 2 * ((a + b) / 2) = a + b by ring] at this
    linarith
  have h2 : 1 - Real.cos a = 2 * Real.sin (a / 2) ^ 2 := by
    have := Real.cos_two_mul (a / 2)
    have hsq := Real.sin_sq_add_cos_sq (a / 2)
    rw [show 2 * (a / 2) = a by ring] at this
    linarith
  have h3 : 1 - Real.cos b = 2 * Real.sin (b / 2) ^ 2 := by
    have := Real.cos_two_mul (b / 2)
    have hsq := Real.sin_sq_add_cos_sq (b / 2)
    rw [show 2 * (b / 2) = b by ring] at this
    linarith
  rw [h1, h2, h3, show (a + b) / 2 = a / 2 + b / 2 by ring, Real.sin_add]
  nlinarith [sq_nonneg (Real.sin (a / 2) * Real.cos (b / 2) - Real.cos (a / 2) * Real.sin (b / 2)),
    sq_nonneg (Real.sin (a / 2)), sq_nonneg (Real.sin (b / 2)),
    Real.cos_sq_le_one (a / 2), Real.cos_sq_le_one (b / 2)]



def zeroVec : Exp5 := (0,0,0,0,0)

noncomputable def gap (φ : Fin 5 → ℝ) (v : Exp5) : ℝ :=
  1 - Real.cos (dotVec v φ)

lemma gap_nonneg (φ : Fin 5 → ℝ) (v : Exp5) : 0 ≤ gap φ v :=
  sub_nonneg.mpr (Real.cos_le_one _)

lemma gap_zero (φ : Fin 5 → ℝ) : gap φ zeroVec = 0 := by
  simp [gap,zeroVec,dotVec_zero]

lemma gap_neg (φ : Fin 5 → ℝ) (v : Exp5) : gap φ (negVec v) = gap φ v := by
  simp [gap,dotVec_neg,Real.cos_neg]

lemma gap_add (φ : Fin 5 → ℝ) (a b : Exp5) :
    gap φ (addVec a b) ≤ 2*gap φ a + 2*gap φ b := by
  simpa [gap,dotVec_add] using one_sub_cos_add_le_narrow (dotVec a φ) (dotVec b φ)

noncomputable def evalGap (φ : Fin 5 → ℝ) : LPoly → ℝ
  | [] => 0
  | (c,v)::tl => (c:ℝ)*gap φ v + evalGap φ tl

lemma evalGap_insertLP (φ : Fin 5 → ℝ) (c : ℤ) (v : Exp5) (p : LPoly) :
    evalGap φ (insertLP c v p) = (c:ℝ)*gap φ v + evalGap φ p := by
  induction p with
  | nil =>
    unfold insertLP
    by_cases hc : c=0
    · simp [hc,evalGap]
    · simp [hc,evalGap]
  | cons hd tl ih =>
    rcases hd with ⟨c',v'⟩
    unfold insertLP
    by_cases hv : v=v'
    · subst hv
      by_cases hs : c+c'=0
      · simp [hs,evalGap]
        have H : (c:ℝ)+(c':ℝ)=0 := by exact_mod_cast hs
        linear_combination -H * gap φ v
      · simp [hs,evalGap];push_cast;ring
    · by_cases hlt : ltVec v v'=true
      · by_cases hc : c=0
        · simp [hv,hlt,hc,evalGap]
        · simp [hv,hlt,hc,evalGap]
      · simp [hv,hlt,evalGap,ih];ring

def gapCanon (v : Exp5) : Exp5 :=
  if ltVec v zeroVec then negVec v else v

lemma gapCanon_eq (φ : Fin 5 → ℝ) (v : Exp5) :
    gap φ (gapCanon v)=gap φ v := by
  unfold gapCanon
  split_ifs
  · exact gap_neg _ _
  · rfl

def normGapLP : LPoly → LPoly
  | [] => []
  | (c,v)::tl =>
    if v=zeroVec then normGapLP tl else insertLP c (gapCanon v) (normGapLP tl)

lemma evalGap_norm (φ : Fin 5 → ℝ) (p : LPoly) :
    evalGap φ (normGapLP p)=evalGap φ p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    by_cases hv : v=zeroVec
    · simp [normGapLP,hv,evalGap,gap_zero,ih]
    · simp [normGapLP,hv,evalGap_insertLP,gapCanon_eq,evalGap,ih]

lemma evalGap_eq (φ : Fin 5 → ℝ) (p : LPoly) :
    evalGap φ p=evalLPR (fun _ => 0) p-evalLPR φ p := by
  induction p with
  | nil => simp [evalGap,evalLPR]
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    simp [evalGap,evalLPR,gap,dotVec,ih]
    ring

abbrev CompList := List (ℕ × Exp5 × Exp5)
abbrev Residual := List (ℕ × Exp5)
abbrev CertRow := CompList × Residual

def compLP : CompList → Residual → LPoly
  | [], R => R.map fun (c,v) => ((c:ℤ),v)
  | (c,a,b)::cs, R =>
    (2*(c:ℤ),a)::(2*(c:ℤ),b)::(-(c:ℤ),addVec a b)::compLP cs R

lemma evalGap_residual (φ : Fin 5 → ℝ) (R : Residual) :
    0 ≤ evalGap φ (R.map fun (c,v) => ((c:ℤ),v)) := by
  induction R with
  | nil => simp [evalGap]
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    simp only [List.map_cons,evalGap,Int.cast_natCast]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (gap_nonneg _ _)) ih

lemma compLP_nonneg (φ : Fin 5 → ℝ) (C : CompList) (R : Residual) :
    0 ≤ evalGap φ (compLP C R) := by
  induction C with
  | nil => exact evalGap_residual φ R
  | cons hd tl ih =>
    rcases hd with ⟨c,a,b⟩
    simp only [compLP,evalGap,Int.cast_mul,Int.cast_ofNat,Int.cast_neg,Int.cast_natCast]
    have H := mul_le_mul_of_nonneg_left (gap_add φ a b) (Nat.cast_nonneg c : (0:ℝ)≤c)
    nlinarith [ih]

lemma evalLPR_le_cert (φ : Fin 5 → ℝ) (p : LPoly) (C : CertRow)
    (h : normGapLP p=normGapLP (compLP C.1 C.2)) :
    evalLPR φ p ≤ evalLPR (fun _=>0) p := by
  have H := congrArg (evalGap φ) h
  rw [evalGap_norm,evalGap_norm] at H
  have G := compLP_nonneg φ C.1 C.2
  rw [← H,evalGap_eq] at G
  linarith

def normUP (p : UPoly) : List LPoly := p.map fun r => normGapLP r.2

def normCert (C : List CertRow) : List LPoly :=
  C.map fun r => normGapLP (compLP r.1 r.2)

lemma evalUPR_le_cert (φ : Fin 5 → ℝ) (p : UPoly) (C : List CertRow) (x : ℝ) (hx : 0≤x)
    (h : normUP p=normCert C) :
    evalUPR φ p x ≤ evalUPR (fun _=>0) p x := by
  induction p generalizing C with
  | nil => simp [evalUPR]
  | cons hd tl ih =>
    cases C with
    | nil => simp [normUP,normCert] at h
    | cons cd ct =>
      have H : normGapLP hd.2::normUP tl = normGapLP (compLP cd.1 cd.2)::normCert ct := h
      obtain ⟨hp, ht⟩ := List.cons.inj H
      simp only [evalUPR]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (evalLPR_le_cert φ hd.2 cd hp) (pow_nonneg hx _))
        (ih ct ht)

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

open Finset
open scoped BigOperators Matrix ComplexConjugate

noncomputable def phaseEntry (φ : Fin 5 → ℝ) (v : Exp5) : ℂ :=
  Complex.exp (Complex.I * (dotVec v φ : ℝ))

lemma phaseEntry_mul_star (φ : Fin 5 → ℝ) (v w : Exp5) :
    phaseEntry φ v * star (phaseEntry φ w) = phaseEntry φ (addVec v (negVec w)) := by
  simp only [phaseEntry,Complex.star_def,← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp [dotVec_add,dotVec_neg]
  ring

def common {m n : ℕ} (adj : Fin m → Fin n → Bool) (i k : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun j => adj i j = true ∧ adj k j = true

noncomputable def codedB {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp5) (φ : Fin 5 → ℝ) : Matrix (Fin m) (Fin n) ℂ :=
  fun i j => if adj i j=true then phaseEntry φ (vec i j) else 0

lemma BBH_sum {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp5) (φ : Fin 5 → ℝ) (i k : Fin m) :
    (codedB adj vec φ * (codedB adj vec φ)ᴴ) i k =
      ∑ j ∈ common adj i k, phaseEntry φ (addVec (vec i j) (negVec (vec k j))) := by
  classical
  rw [Matrix.mul_apply,common,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [codedB,Matrix.conjTranspose_apply]
  by_cases hi : adj i j=true <;> by_cases hk : adj k j=true <;> simp [hi,hk]
  exact phaseEntry_mul_star φ (vec i j) (vec k j)

lemma BBH_eq {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp5) (M : Fin m → Fin m → Entry)
    (hd : ∀ i, M i i=Entry.diag ((common adj i i).card : ℤ))
    (hoff : ∀ i k, i≠k →
      (common adj i k=∅ ∧ M i k=Entry.zero) ∨
      ∃ j : Fin n, common adj i k={j} ∧ M i k=Entry.off (addVec (vec i j) (negVec (vec k j))))
    (φ : Fin 5 → ℝ) (i k : Fin m) :
    (codedB adj vec φ * (codedB adj vec φ)ᴴ) i k = evalEntryOff φ (M i k) := by
  rw [BBH_sum]
  by_cases h : i=k
  · subst k
    rw [hd]
    simp only [evalEntryOff]
    have E (j : Fin n) : phaseEntry φ (addVec (vec i j) (negVec (vec i j)))=1 := by
      simp only [phaseEntry,dotVec_add,dotVec_neg,add_neg_cancel,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
    simp only [E,Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
  · rcases hoff i k h with ⟨he,hM⟩|⟨j,hj,hM⟩
    · simp [he,hM,evalEntryOff]
    · simp [hj,hM,evalEntryOff,phaseEntry]

end Astra2.BenzenoidFive


/-! Coulson integral theorem adapted from @yhay81's public four-cell proof
fd23e019309a3c76add4d9cdb9d6c917a3dc7569. -/
namespace Astra2.BenzenoidFive

open scoped BigOperators
open MeasureTheory Filter Topology

lemma coulson_integrable_and_eq (r : ℝ) :
    IntegrableOn (fun t : ℝ => Real.log (1 + t ^ 2 * r ^ 2) / t ^ 2) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), Real.log (1 + t ^ 2 * r ^ 2) / t ^ 2 = Real.pi * |r| := by
  by_cases hr : r = 0
  · subst hr; simp
  set a : ℝ := |r|
  have ha : 0 < a := abs_pos.mpr hr
  have hsq_eq : r ^ 2 = a ^ 2 := (sq_abs r).symm
  simp_rw [hsq_eq]
  let g : ℝ → ℝ := fun t => if t = 0 then 0 else -Real.log (1 + t ^ 2 * a ^ 2) / t + 2 * a * Real.arctan (a * t)
  let g' : ℝ → ℝ := fun t => Real.log (1 + t ^ 2 * a ^ 2) / t ^ 2
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hpos : 0 < 1 + t ^ 2 * a ^ 2 := by positivity
    have hd_inner : HasDerivAt (fun x : ℝ => 1 + x ^ 2 * a ^ 2) (2 * t * a ^ 2) t := by
      have h := ((hasDerivAt_pow 2 t).mul_const (a ^ 2)).const_add 1
      simpa [mul_assoc] using h
    have hd_log : HasDerivAt (fun x : ℝ => -Real.log (1 + x ^ 2 * a ^ 2)) (-(2 * t * a ^ 2 / (1 + t ^ 2 * a ^ 2))) t :=
      (hd_inner.log hpos.ne').neg
    have hd_q : HasDerivAt (fun x : ℝ => -Real.log (1 + x ^ 2 * a ^ 2) / x)
        ((-(2 * t * a ^ 2 / (1 + t ^ 2 * a ^ 2)) * t - (-Real.log (1 + t ^ 2 * a ^ 2)) * 1) / t ^ 2) t :=
      hd_log.div (hasDerivAt_id t) ht0
    have hd_at : HasDerivAt (fun x : ℝ => 2 * a * Real.arctan (a * x))
        (2 * a * (1 / (1 + (a * t) ^ 2) * a)) t := by
      have h := ((Real.hasDerivAt_arctan (a * t)).comp t ((hasDerivAt_id t).const_mul a)).const_mul (2 * a)
      simpa [mul_assoc] using h
    have hsum := hd_q.add hd_at
    have hval : (-(2 * t * a ^ 2 / (1 + t ^ 2 * a ^ 2)) * t - (-Real.log (1 + t ^ 2 * a ^ 2)) * 1) / t ^ 2 +
        2 * a * (1 / (1 + (a * t) ^ 2) * a) = g' t := by
      dsimp only [g']
      have hden : 1 + t ^ 2 * a ^ 2 ≠ 0 := hpos.ne'
      have hden' : 1 + (a * t) ^ 2 ≠ 0 := by nlinarith
      field_simp; ring
    rw [hval] at hsum
    exact hsum.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
      simp [g, ne_of_gt (show 0 < x from hx)])
  have hg'_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g' t := by
    intro t ht
    dsimp only [g']
    apply div_nonneg
    · exact Real.log_nonneg (by nlinarith)
    · positivity
  have hcont : ContinuousWithinAt g (Set.Ici 0) 0 := by
    rw [ContinuousWithinAt, show g 0 = 0 by simp [g]]
    have h1 : Tendsto (fun t : ℝ => -Real.log (1 + t ^ 2 * a ^ 2) / t) (𝓝[>] 0) (𝓝 0) := by
      have hb : Tendsto (fun x : ℝ => a ^ 2 * x) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_id.const_mul (a ^ 2)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := 0))
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      have hl1 : 0 ≤ Real.log (1 + t ^ 2 * a ^ 2) := Real.log_nonneg (by nlinarith)
      have hl2 : Real.log (1 + t ^ 2 * a ^ 2) ≤ t ^ 2 * a ^ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + t ^ 2 * a ^ 2)]
      rw [Real.norm_eq_abs, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ht_pos.le)]
      rw [neg_div, neg_neg, div_le_iff₀ ht_pos]
      nlinarith
    have h2 : Tendsto (fun t : ℝ => 2 * a * Real.arctan (a * t)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => 2 * a * Real.arctan (a * t)) :=
        continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul continuous_id))
      simpa using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := 0))
    have hsum : Tendsto g (𝓝[>] 0) (𝓝 0) := by
      have h0 := h1.add h2
      rw [zero_add] at h0
      exact h0.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp [g, ne_of_gt (show 0 < t from ht)])
    rw [show Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 by ext x; simp [le_iff_lt_or_eq, eq_comm],
      nhdsWithin_union, tendsto_sup]
    refine ⟨?_, hsum⟩; rw [nhdsWithin_singleton]; simpa [g] using tendsto_pure_nhds g 0
  have htop : Tendsto g atTop (𝓝 (Real.pi * a)) := by
    have h1 : Tendsto (fun t : ℝ => -Real.log (1 + t ^ 2 * a ^ 2) / t) atTop (𝓝 0) := by
      have hlo : Tendsto (fun u : ℝ => Real.log u / u ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      refine squeeze_zero_norm' ?_ (by
        have hcomp : Tendsto (fun t : ℝ => Real.log (1 + t ^ 2 * a ^ 2) / (1 + t ^ 2 * a ^ 2) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
          hlo.comp (by
            have : Tendsto (fun t : ℝ => t ^ 2 * a ^ 2) atTop atTop :=
              (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_mul_const (by positivity)
            exact Filter.tendsto_atTop_add_const_left _ 1 this)
        simpa using hcomp.const_mul (a + 1))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := by linarith
      have h1pos : 0 < 1 + t ^ 2 * a ^ 2 := by positivity
      have hl : 0 ≤ Real.log (1 + t ^ 2 * a ^ 2) := Real.log_nonneg (by nlinarith)
      rw [Real.norm_eq_abs, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ht_pos.le),
        neg_div, neg_neg]
      have hsq : (1 + t ^ 2 * a ^ 2) ^ (2⁻¹ : ℝ) = Real.sqrt (1 + t ^ 2 * a ^ 2) := by
        rw [← one_div, ← Real.sqrt_eq_rpow]
      rw [hsq, mul_div_assoc', div_le_div_iff₀ ht_pos (Real.sqrt_pos.mpr h1pos)]
      have hrt : Real.sqrt (1 + t ^ 2 * a ^ 2) ≤ (a + 1) * t := by
        rw [Real.sqrt_le_iff]
        exact ⟨by positivity, by nlinarith⟩
      exact (mul_le_mul_of_nonneg_left hrt hl).trans_eq (by ring)
    have h2 : Tendsto (fun t : ℝ => 2 * a * Real.arctan (a * t)) atTop (𝓝 (Real.pi * a)) := by
      have ht : Tendsto (fun t : ℝ => Real.arctan (a * t)) atTop (𝓝 (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.const_mul_atTop ha)
      have := ht.const_mul (2 * a)
      convert this using 1; ring
    have hsum := h1.add h2
    rw [zero_add] at hsum
    exact hsum.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp [g, ne_of_gt ht])
  constructor
  · exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv hg'_nonneg htop
  · have := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hg'_nonneg htop
    simpa [g] using this

end Astra2.BenzenoidFive


/-! Generic Gram determinant energy comparison adapted from @yhay81's actual
public four-cell proof fd23e019309a3c76add4d9cdb9d6c917a3dc7569. -/
namespace Astra2.BenzenoidFive

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory Filter Topology

noncomputable def spectralAbs {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  (A.charpoly.roots.map fun z => ‖z‖).sum

lemma spectralAbs_reindex_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (h : Matrix.reindex e.symm e.symm B = A) : spectralAbs B = spectralAbs A := by
  unfold spectralAbs
  rw [← h, Matrix.charpoly_reindex]

lemma spectralAbs_eq_sum_abs_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    spectralAbs A = ∑ i : ι, |hA.eigenvalues i| := by
  unfold spectralAbs
  rw [hA.roots_charpoly_eq_eigenvalues]
  simp [Multiset.map_map, Complex.norm_real, Real.norm_eq_abs]

lemma det_one_add_sq_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    (1 + ((t ^ 2 : ℝ) : ℂ) • (A * A)).det = ∏ i : ι, ((1 + t ^ 2 * (hA.eigenvalues i) ^ 2 : ℝ) : ℂ) := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let V : Matrix ι ι ℂ := star U
  let ev : ι → ℝ := hA.eigenvalues
  have hUV : U * V = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hVU : V * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal (fun i => (ev i : ℂ)) * V := hA.spectral_theorem
  have hsq : A * A = U * Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ)) * V := by
    calc A * A
        = (U * Matrix.diagonal (fun i => (ev i : ℂ)) * V) * (U * Matrix.diagonal (fun i => (ev i : ℂ)) * V) := by
            nth_rw 1 [hspec]; nth_rw 1 [hspec]
      _ = U * Matrix.diagonal (fun i => (ev i : ℂ)) * (V * U) * Matrix.diagonal (fun i => (ev i : ℂ)) * V := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (ev i : ℂ)) * Matrix.diagonal (fun i => (ev i : ℂ))) * V := by
            rw [hVU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ)) * V := by
            rw [Matrix.diagonal_mul_diagonal]; congr 2; ext i; ring
  have hM : (1 : Matrix ι ι ℂ) + ((t ^ 2 : ℝ) : ℂ) • (A * A) =
      U * Matrix.diagonal (fun i => ((1 + t ^ 2 * (ev i) ^ 2 : ℝ) : ℂ)) * V := by
    have h1 : (1 : Matrix ι ι ℂ) = U * (1 : Matrix ι ι ℂ) * V := by rw [Matrix.mul_one, hUV]
    rw [hsq]
    calc (1 : Matrix ι ι ℂ) + ((t ^ 2 : ℝ) : ℂ) • (U * Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ)) * V)
        = U * (1 : Matrix ι ι ℂ) * V + U * (((t ^ 2 : ℝ) : ℂ) • Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ))) * V := by
            rw [← h1, Matrix.mul_smul, Matrix.smul_mul]
      _ = U * ((1 : Matrix ι ι ℂ) + ((t ^ 2 : ℝ) : ℂ) • Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ))) * V := by
            rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = U * Matrix.diagonal (fun i => ((1 + t ^ 2 * (ev i) ^ 2 : ℝ) : ℂ)) * V := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp [Matrix.diagonal_apply]
            · simp [Matrix.diagonal_apply, hij]
  rw [hM, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUV, Matrix.det_one, one_mul,
    Matrix.det_diagonal]

lemma det_one_add_mul_conj_re_ge_one {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) (t : ℝ) :
    1 ≤ ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.re ∧
    ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.im = 0 := by
  have hH : (B * Bᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self B
  let U : Matrix (Fin m) (Fin m) ℂ := hH.eigenvectorUnitary
  let V : Matrix (Fin m) (Fin m) ℂ := star U
  let ev : Fin m → ℝ := hH.eigenvalues
  have hUV : U * V = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : B * Bᴴ = U * Matrix.diagonal (fun i => (ev i : ℂ)) * V := hH.spectral_theorem
  have hM : (1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ) =
      U * Matrix.diagonal (fun i => ((1 + t ^ 2 * ev i : ℝ) : ℂ)) * V := by
    have h1 : (1 : Matrix (Fin m) (Fin m) ℂ) = U * (1 : Matrix (Fin m) (Fin m) ℂ) * V := by rw [Matrix.mul_one, hUV]
    calc (1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)
        = U * (1 : Matrix (Fin m) (Fin m) ℂ) * V + U * (((t ^ 2 : ℝ) : ℂ) • Matrix.diagonal (fun i => (ev i : ℂ))) * V := by
            rw [← h1, hspec, Matrix.mul_smul, Matrix.smul_mul]
      _ = U * ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • Matrix.diagonal (fun i => (ev i : ℂ))) * V := by
            rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = U * Matrix.diagonal (fun i => ((1 + t ^ 2 * ev i : ℝ) : ℂ)) * V := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp [Matrix.diagonal_apply]
            · simp [Matrix.diagonal_apply, hij]
  have hdet : ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det =
      ((∏ i : Fin m, (1 + t ^ 2 * ev i) : ℝ) : ℂ) := by
    rw [hM, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUV, Matrix.det_one, one_mul,
      Matrix.det_diagonal]
    push_cast; rfl
  rw [hdet, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  exact Finset.one_le_prod fun i _ => by
    have := Matrix.eigenvalues_self_mul_conjTranspose_nonneg B i
    nlinarith [sq_nonneg t]

lemma spectralAbs_bipartite_le_of_det_le {m n : ℕ}
    (B₁ B₂ : Matrix (Fin m) (Fin n) ℂ)
    (hdet : ∀ t : ℝ, 0 < t →
      ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B₁ * B₁ᴴ)).det.re ≤
      ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B₂ * B₂ᴴ)).det.re) :
    spectralAbs (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₁ B₁ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)) ≤
    spectralAbs (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₂ B₂ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)) := by
  let H₁ := Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₁ B₁ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)
  let H₂ := Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₂ B₂ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)
  have hh₁ : H₁.IsHermitian := by
    ext x y; rcases x with i | j <;> rcases y with k | l <;>
      simp [H₁, Matrix.conjTranspose_apply, Matrix.fromBlocks]
  have hh₂ : H₂.IsHermitian := by
    ext x y; rcases x with i | j <;> rcases y with k | l <;>
      simp [H₂, Matrix.conjTranspose_apply, Matrix.fromBlocks]
  have hlog_eq : ∀ (B : Matrix (Fin m) (Fin n) ℂ) (hh : (Matrix.fromBlocks 0 B Bᴴ 0).IsHermitian) (t : ℝ),
      2 * Real.log ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.re =
      ∑ i : Fin m ⊕ Fin n, Real.log (1 + t ^ 2 * (hh.eigenvalues i) ^ 2) := by
    intro B hh t
    set H := Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B Bᴴ (0 : Matrix (Fin n) (Fin n) ℂ)
    have hsq : H * H = Matrix.fromBlocks (B * Bᴴ) 0 0 (Bᴴ * B) := by
      simp [H, Matrix.fromBlocks_multiply]
    have h1 := det_one_add_sq_hermitian hh t
    have h2 : (1 + ((t ^ 2 : ℝ) : ℂ) • (H * H)).det =
        ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det ^ 2 := by
      rw [hsq]
      have hblk : (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) +
          ((t ^ 2 : ℝ) : ℂ) • Matrix.fromBlocks (B * Bᴴ) 0 0 (Bᴴ * B) =
          Matrix.fromBlocks (1 + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)) 0 0 (1 + ((t ^ 2 : ℝ) : ℂ) • (Bᴴ * B)) := by
        ext x y; rcases x with i | j <;> rcases y with k | l <;> simp [Matrix.fromBlocks, Matrix.one_apply]
      rw [hblk, Matrix.det_fromBlocks_zero₁₂]
      have hcomm := Matrix.det_one_add_mul_comm (((t ^ 2 : ℝ) : ℂ) • Bᴴ) B
      rw [Matrix.smul_mul, Matrix.mul_smul] at hcomm
      rw [hcomm]; exact (sq _).symm
    have hre := det_one_add_mul_conj_re_ge_one B t
    have hd_eq : ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.re ^ 2 =
        ∏ i : Fin m ⊕ Fin n, (1 + t ^ 2 * (hh.eigenvalues i) ^ 2) := by
      have hc : (((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det ^ 2).re =
          (∏ i : Fin m ⊕ Fin n, ((1 + t ^ 2 * (hh.eigenvalues i) ^ 2 : ℝ) : ℂ)).re := by
        rw [← h2, h1]
      have hcast : ∏ i : Fin m ⊕ Fin n, ((1 + t ^ 2 * (hh.eigenvalues i) ^ 2 : ℝ) : ℂ) =
          ((∏ i : Fin m ⊕ Fin n, (1 + t ^ 2 * (hh.eigenvalues i) ^ 2) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re] at hc
      rw [sq, Complex.mul_re, hre.2, mul_zero, sub_zero] at hc
      rwa [sq]
    rw [show (2 : ℝ) * Real.log ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.re = Real.log (((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.re ^ 2) by rw [Real.log_pow]; norm_num, hd_eq, Real.log_prod]
    intro i _; positivity
  have hint_eq' : ∀ (B : Matrix (Fin m) (Fin n) ℂ) (hh : (Matrix.fromBlocks 0 B Bᴴ 0).IsHermitian),
      IntegrableOn (fun t : ℝ => (∑ i : Fin m ⊕ Fin n, Real.log (1 + t ^ 2 * (hh.eigenvalues i) ^ 2)) / t ^ 2) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (∑ i : Fin m ⊕ Fin n, Real.log (1 + t ^ 2 * (hh.eigenvalues i) ^ 2)) / t ^ 2 =
      Real.pi * spectralAbs (Matrix.fromBlocks 0 B Bᴴ 0) := by
    intro B hh
    have heq : (fun t : ℝ => (∑ i : Fin m ⊕ Fin n, Real.log (1 + t ^ 2 * (hh.eigenvalues i) ^ 2)) / t ^ 2) =
        fun t : ℝ => ∑ i : Fin m ⊕ Fin n, Real.log (1 + t ^ 2 * (hh.eigenvalues i) ^ 2) / t ^ 2 := by
      funext t; exact Finset.sum_div _ _ _
    rw [heq]
    refine ⟨integrable_finsetSum _ fun i _ => (coulson_integrable_and_eq (hh.eigenvalues i)).1, ?_⟩
    rw [spectralAbs_eq_sum_abs_eigenvalues hh, Finset.mul_sum, integral_finset_sum]
    · refine Finset.sum_congr rfl fun i _ => (coulson_integrable_and_eq (hh.eigenvalues i)).2
    · intro i _; exact (coulson_integrable_and_eq (hh.eigenvalues i)).1
  have h1 := hint_eq' B₁ hh₁
  have h2 := hint_eq' B₂ hh₂
  have hle : Real.pi * spectralAbs H₁ ≤ Real.pi * spectralAbs H₂ := by
    rw [← h1.2, ← h2.2]
    refine setIntegral_mono_on h1.1 h2.1 measurableSet_Ioi fun t ht => ?_
    rw [← hlog_eq B₁ hh₁ t, ← hlog_eq B₂ hh₂ t]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.log_le_log (by linarith [(det_one_add_mul_conj_re_ge_one B₁ t).1]) (hdet t ht)
  exact le_of_mul_le_mul_left hle Real.pi_pos

end Astra2.BenzenoidFive


/-! Adapted analytic and symmetry proof from @yhay81's actual public four-cell
proof fd23e019309a3c76add4d9cdb9d6c917a3dc7569, with original credit. -/
namespace Astra2.BenzenoidFive

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory Filter Topology

local instance instDecIsEdge (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Decidable (IsEdge H u v) := by
  unfold IsEdge; infer_instance


lemma traceAbs_reindex_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (h : Matrix.reindex e.symm e.symm B = A) : traceAbs B = traceAbs A :=
  spectralAbs_reindex_eq e h

lemma traceAbs_bipartite_le_of_det_le {m n : ℕ}
    (B₁ B₂ : Matrix (Fin m) (Fin n) ℂ)
    (hdet : ∀ t : ℝ, 0 < t →
      ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B₁ * B₁ᴴ)).det.re ≤
      ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B₂ * B₂ᴴ)).det.re) :
    traceAbs (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₁ B₁ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)) ≤
    traceAbs (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₂ B₂ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)) :=
  spectralAbs_bipartite_le_of_det_le B₁ B₂ hdet

def transCell (dx dy : ℤ) : Equiv.Perm (ℤ × ℤ) where
  toFun c := (c.1 + dx, c.2 + dy)
  invFun c := (c.1 - dx, c.2 - dy)
  left_inv c := by ext <;> simp
  right_inv c := by ext <;> simp

def transVert (dx dy : ℤ) : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (v.1 + dx, v.2.1 + dy, v.2.2)
  invFun v := (v.1 - dx, v.2.1 - dy, v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; simp
  right_inv v := by rcases v with ⟨a, b, s⟩; simp

def swapCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (c.2, c.1)
  invFun c := (c.2, c.1)
  left_inv c := by rcases c with ⟨a, b⟩; rfl
  right_inv c := by rcases c with ⟨a, b⟩; rfl

def swapVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (v.2.1, v.1, v.2.2)
  invFun v := (v.2.1, v.1, v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; rfl
  right_inv v := by rcases v with ⟨a, b, s⟩; rfl

def shearCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (1 - c.1 - c.2, c.2)
  invFun c := (1 - c.1 - c.2, c.2)
  left_inv c := by rcases c with ⟨a, b⟩; simp; ring
  right_inv c := by rcases c with ⟨a, b⟩; simp; ring

def shearVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := if v.2.2 then (-v.1 - v.2.1, v.2.1, true) else (-1 - v.1 - v.2.1, v.2.1, false)
  invFun v := if v.2.2 then (-v.1 - v.2.1, v.2.1, true) else (-1 - v.1 - v.2.1, v.2.1, false)
  left_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp <;> ring
  right_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp <;> ring

def flipCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (1 - c.1, 1 - c.2)
  invFun c := (1 - c.1, 1 - c.2)
  left_inv c := by rcases c with ⟨a, b⟩; simp
  right_inv c := by rcases c with ⟨a, b⟩; simp

def flipVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (-v.1, -v.2.1, !v.2.2)
  invFun v := (-v.1, -v.2.1, !v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp
  right_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp

lemma cellsOf_trans (dx dy : ℤ) (u : ℤ × ℤ × Bool) :
    cellsOf (transVert dx dy u) = (cellsOf u).image (transCell dx dy) := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, transVert, transCell] <;> omega

lemma cellsOf_swap (u : ℤ × ℤ × Bool) :
    cellsOf (swapVert u) = (cellsOf u).image swapCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, swapVert, swapCell] <;> tauto

lemma cellsOf_shear (u : ℤ × ℤ × Bool) :
    cellsOf (shearVert u) = (cellsOf u).image shearCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, shearVert, shearCell] <;> omega

lemma cellsOf_flip (u : ℤ × ℤ × Bool) :
    cellsOf (flipVert u) = (cellsOf u).image flipCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, flipVert, flipCell] <;> omega

lemma mem_corners_iff (c : ℤ × ℤ) (u : ℤ × ℤ × Bool) :
    u ∈ corners c ↔ c ∈ cellsOf u := by
  rcases c with ⟨a, b⟩; rcases u with ⟨x, y, s⟩
  cases s <;> simp [corners, cellsOf] <;> omega

lemma traceAbs_perm_eq (fC : Equiv.Perm (ℤ × ℤ)) (fV : Equiv.Perm (ℤ × ℤ × Bool))
    (hcells : ∀ u, cellsOf (fV u) = (cellsOf u).image fC)
    (H : Finset (ℤ × ℤ)) (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) :
    traceAbs (hamiltonian (H.image fC) (fun x y => θ (fV.symm x) (fV.symm y))) =
    traceAbs (hamiltonian H θ) := by
  have hmem : ∀ u, u ∈ verts H ↔ fV u ∈ verts (H.image fC) := by
    intro u
    simp only [verts, Finset.mem_biUnion, Finset.mem_image, mem_corners_iff]
    constructor
    · rintro ⟨c, hc, hcu⟩
      exact ⟨fC c, ⟨c, hc, rfl⟩, by rw [hcells u]; exact Finset.mem_image_of_mem fC hcu⟩
    · rintro ⟨_, ⟨c, hc, rfl⟩, hcu⟩
      rw [hcells u] at hcu
      rcases Finset.mem_image.mp hcu with ⟨c', hc', heq⟩
      exact ⟨c, hc, by rwa [fC.injective heq] at hc'⟩
  let e : verts H ≃ verts (H.image fC) := {
    toFun u := ⟨fV u.1, (hmem u.1).mp u.2⟩
    invFun v := ⟨fV.symm v.1, (hmem (fV.symm v.1)).mpr (by simp [v.2])⟩
    left_inv u := Subtype.ext (by simp)
    right_inv v := Subtype.ext (by simp)
  }
  have hedge : ∀ u v, IsEdge (H.image fC) (fV u) (fV v) ↔ IsEdge H u v := by
    intro u v
    have hinter : (cellsOf u).image fC ∩ (cellsOf v).image fC = (cellsOf u ∩ cellsOf v).image fC := by
      ext d; simp only [Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩; exact ⟨a, ⟨ha, by rwa [fC.injective hab] at hb⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hb⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
    simp only [IsEdge, fV.injective.ne_iff, hcells u, hcells v, hinter,
      Finset.card_image_of_injective _ fC.injective]
    constructor
    · rintro ⟨hne, hcard, d, hd, hH⟩
      rcases Finset.mem_image.mp hd with ⟨c, hc, rfl⟩
      rcases Finset.mem_image.mp hH with ⟨c', hc', heq⟩
      exact ⟨hne, hcard, c, hc, by rwa [fC.injective heq] at hc'⟩
    · rintro ⟨hne, hcard, c, hc, hH⟩
      exact ⟨hne, hcard, fC c, Finset.mem_image_of_mem fC hc, Finset.mem_image_of_mem fC hH⟩
  apply traceAbs_reindex_eq e
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk, hamiltonian]
  have h1 : IsEdge (H.image fC) (fV u.1) (fV v.1) ↔ IsEdge H u.1 v.1 := hedge u.1 v.1
  by_cases he : IsEdge H u.1 v.1
  · simp [h1.mpr he, he]
  · simp [mt h1.mp he, he]

lemma cellAdj_of_perm (fC : Equiv.Perm (ℤ × ℤ))
    (hadj : ∀ c d, cellAdj (fC c) (fC d) ↔ cellAdj c d)
    (H : Finset (ℤ × ℤ)) (hconn : (cellGraph.induce (H : Set (ℤ × ℤ))).Connected) :
    (cellGraph.induce ((H.image fC : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))).Connected := by
  have heq : ∀ x y : ℤ × ℤ, cellGraph.Adj (fC x) (fC y) ↔ cellGraph.Adj x y := by
    intro x y
    simp only [cellGraph, SimpleGraph.fromRel_adj, fC.injective.ne_iff, hadj]
  let e : ((H : Set (ℤ × ℤ))) ≃ ((H.image fC : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := {
    toFun x := ⟨fC x.1, by simp [x.2]⟩
    invFun y := ⟨fC.symm y.1, by
      have hy := y.2
      simp only [Finset.mem_coe, Finset.mem_image] at hy
      rcases hy with ⟨c, hc, heq'⟩
      have : fC.symm y.1 = c := by rw [← heq', Equiv.symm_apply_apply]
      simpa [this] using hc⟩
    left_inv x := Subtype.ext (by simp)
    right_inv y := Subtype.ext (by simp)
  }
  let gIso : cellGraph.induce (H : Set (ℤ × ℤ)) ≃g cellGraph.induce ((H.image fC : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := {
    toEquiv := e
    map_rel_iff' := by intro x y; exact heq x.1 y.1
  }
  exact hconn.map gIso.toHom gIso.surjective

lemma bound_of_perm (fC : Equiv.Perm (ℤ × ℤ)) (fV : Equiv.Perm (ℤ × ℤ × Bool))
    (hcells : ∀ u, cellsOf (fV u) = (cellsOf u).image fC)
    (H : Finset (ℤ × ℤ))
    (hbound : ∀ θ' : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ, (∀ u v, θ' v u = -θ' u v) →
      traceAbs (hamiltonian (H.image fC) θ') ≤ traceAbs (hamiltonian (H.image fC) fun _ _ => 0))
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0) := by
  rw [← traceAbs_perm_eq fC fV hcells H θ, ← traceAbs_perm_eq fC fV hcells H (fun _ _ => 0)]
  exact hbound (fun x y => θ (fV.symm x) (fV.symm y)) (fun x y => hskew _ _)

lemma cellAdj_trans (dx dy : ℤ) (c d : ℤ × ℤ) : cellAdj (transCell dx dy c) (transCell dx dy d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  have hsub : (x + dx - (a + dx), y + dy - (b + dy)) = (x - a, y - b) := by ext <;> ring
  simp only [cellAdj, transCell, Equiv.coe_fn_mk, Prod.mk_sub_mk, hsub]

lemma cellAdj_swap (c d : ℤ × ℤ) : cellAdj (swapCell c) (swapCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, swapCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

lemma cellAdj_shear (c d : ℤ × ℤ) : cellAdj (shearCell c) (shearCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, shearCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

lemma cellAdj_flip (c d : ℤ × ℤ) : cellAdj (flipCell c) (flipCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, flipCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega



end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

def GapCase0Row0 : LPoly := [(1, (0, 0, 0, 0, 0))]
def GapCase0CertRow0 : CertRow := ([], [])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase0CompRow0 :
    normGapLP GapCase0Row0 = normGapLP (compLP GapCase0CertRow0.1 GapCase0CertRow0.2) := by decide +kernel

def GapCase0Row1 : LPoly := [(24, (0, 0, 0, 0, 0))]
def GapCase0CertRow1 : CertRow := ([], [])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase0CompRow1 :
    normGapLP GapCase0Row1 = normGapLP (compLP GapCase0CertRow1.1 GapCase0CertRow1.2) := by decide +kernel

def GapCase0Row2 : LPoly := [(240, (0, 0, 0, 0, 0))]
def GapCase0CertRow2 : CertRow := ([], [])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase0CompRow2 :
    normGapLP GapCase0Row2 = normGapLP (compLP GapCase0CertRow2.1 GapCase0CertRow2.2) := by decide +kernel

def GapCase0Row3 : LPoly := [(1, (-1, 0, 0, 0, 0)), (1, (-1, 0, 0, 0, 1)), (1, (0, -1, 0, 0, 0)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (1303, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0)), (1, (0, 1, 0, 0, 0)), (1, (1, 0, 0, 0, -1)), (1, (1, 0, 0, 0, 0))]
def GapCase0CertRow3 : CertRow := ([], [(2, (1, 0, 0, 0, -1)), (2, (0, 0, 0, -1, 0)), (2, (0, 0, -1, 0, 0)), (2, (0, -1, 0, 0, 0)), (2, (-1, 0, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase0CompRow3 :
    normGapLP GapCase0Row3 = normGapLP (compLP GapCase0CertRow3.1 GapCase0CertRow3.2) := by decide +kernel

def GapCase0Row4 : LPoly := [(14, (-1, 0, 0, 0, 0)), (14, (-1, 0, 0, 0, 1)), (13, (0, -1, 0, 0, 0)), (16, (0, 0, -1, 0, 0)), (15, (0, 0, 0, -1, 0)), (4193, (0, 0, 0, 0, 0)), (15, (0, 0, 0, 1, 0)), (16, (0, 0, 1, 0, 0)), (13, (0, 1, 0, 0, 0)), (14, (1, 0, 0, 0, -1)), (14, (1, 0, 0, 0, 0))]
def GapCase0CertRow4 : CertRow := ([], [(28, (1, 0, 0, 0, -1)), (30, (0, 0, 0, -1, 0)), (32, (0, 0, -1, 0, 0)), (26, (0, -1, 0, 0, 0)), (28, (-1, 0, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase0CompRow4 :
    normGapLP GapCase0Row4 = normGapLP (compLP GapCase0CertRow4.1 GapCase0CertRow4.2) := by decide +kernel

def GapCase0Row5 : LPoly := [(1, (-1, -1, 0, 0, 0)), (1, (-1, 0, 0, -1, 0)), (75, (-1, 0, 0, 0, 0)), (76, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 1)), (1, (-1, 1, 0, 0, 1)), (1, (0, -1, -1, 0, 0)), (64, (0, -1, 0, 0, 0)), (97, (0, 0, -1, 0, 0)), (85, (0, 0, 0, -1, 0)), (1, (0, 0, 0, 0, -1)), (8192, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 1)), (85, (0, 0, 0, 1, 0)), (97, (0, 0, 1, 0, 0)), (64, (0, 1, 0, 0, 0)), (1, (0, 1, 1, 0, 0)), (1, (1, -1, 0, 0, -1)), (1, (1, 0, 0, -1, -1)), (76, (1, 0, 0, 0, -1)), (75, (1, 0, 0, 0, 0)), (1, (1, 0, 0, 1, 0)), (1, (1, 1, 0, 0, 0))]
def GapCase0CertRow5 : CertRow := ([], [(152, (1, 0, 0, 0, -1)), (170, (0, 0, 0, -1, 0)), (2, (1, 0, 0, -1, -1)), (194, (0, 0, -1, 0, 0)), (128, (0, -1, 0, 0, 0)), (2, (1, -1, 0, 0, -1)), (2, (0, -1, -1, 0, 0)), (150, (-1, 0, 0, 0, 0)), (2, (0, 0, 0, 0, -1)), (2, (-1, 0, 0, -1, 0)), (2, (-1, -1, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase0CompRow5 :
    normGapLP GapCase0Row5 = normGapLP (compLP GapCase0CertRow5.1 GapCase0CertRow5.2) := by decide +kernel

def GapCase0Row6 : LPoly := [(8, (-1, -1, 0, 0, 0)), (1, (-1, 0, -1, 0, 0)), (1, (-1, 0, -1, 0, 1)), (10, (-1, 0, 0, -1, 0)), (194, (-1, 0, 0, 0, 0)), (202, (-1, 0, 0, 0, 1)), (10, (-1, 0, 0, 1, 1)), (1, (-1, 0, 1, 0, 0)), (1, (-1, 0, 1, 0, 1)), (8, (-1, 1, 0, 0, 1)), (10, (0, -1, -1, 0, 0)), (1, (0, -1, 0, -1, 0)), (-1, (0, -1, 0, 0, -1)), (151, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, 0)), (1, (0, 0, -1, -1, 0)), (281, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, 0)), (-1, (0, 0, 0, -1, -1)), (230, (0, 0, 0, -1, 0)), (9, (0, 0, 0, 0, -1)), (9564, (0, 0, 0, 0, 0)), (9, (0, 0, 0, 0, 1)), (230, (0, 0, 0, 1, 0)), (-1, (0, 0, 0, 1, 1)), (1, (0, 0, 1, -1, 0)), (281, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0)), (1, (0, 1, 0, -1, 0)), (151, (0, 1, 0, 0, 0)), (-1, (0, 1, 0, 0, 1)), (1, (0, 1, 0, 1, 0)), (10, (0, 1, 1, 0, 0)), (8, (1, -1, 0, 0, -1)), (1, (1, 0, -1, 0, -1)), (1, (1, 0, -1, 0, 0)), (10, (1, 0, 0, -1, -1)), (202, (1, 0, 0, 0, -1)), (194, (1, 0, 0, 0, 0)), (10, (1, 0, 0, 1, 0)), (1, (1, 0, 1, 0, -1)), (1, (1, 0, 1, 0, 0)), (8, (1, 1, 0, 0, 0))]
def GapCase0CertRow6 : CertRow := ([(2, (1, 0, 0, 0, -1), (-1, 0, 0, -1, 0)), (2, (1, 0, 0, 0, -1), (-1, -1, 0, 0, 0))], [(396, (1, 0, 0, 0, -1)), (460, (0, 0, 0, -1, 0)), (20, (1, 0, 0, -1, -1)), (2, (0, 0, -1, 1, 0)), (2, (-1, 0, -1, 0, 1)), (562, (0, 0, -1, 0, 0)), (2, (1, 0, -1, 0, -1)), (2, (0, 0, -1, -1, 0)), (2, (0, -1, 0, 1, 0)), (302, (0, -1, 0, 0, 0)), (16, (1, -1, 0, 0, -1)), (2, (0, -1, 0, -1, 0)), (20, (0, -1, -1, 0, 0)), (2, (-1, 0, 1, 0, 0)), (388, (-1, 0, 0, 0, 0)), (18, (0, 0, 0, 0, -1)), (16, (-1, 0, 0, -1, 0)), (2, (-1, 0, -1, 0, 0)), (12, (-1, -1, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase0CompRow6 :
    normGapLP GapCase0Row6 = normGapLP (compLP GapCase0CertRow6.1 GapCase0CertRow6.2) := by decide +kernel

def GapCase0Row7 : LPoly := [(1, (-1, -1, -1, 0, 0)), (1, (-1, -1, 0, -1, 0)), (22, (-1, -1, 0, 0, 0)), (6, (-1, 0, -1, 0, 0)), (7, (-1, 0, -1, 0, 1)), (33, (-1, 0, 0, -1, 0)), (250, (-1, 0, 0, 0, 0)), (272, (-1, 0, 0, 0, 1)), (34, (-1, 0, 0, 1, 1)), (6, (-1, 0, 1, 0, 0)), (7, (-1, 0, 1, 0, 1)), (22, (-1, 1, 0, 0, 1)), (1, (-1, 1, 0, 1, 1)), (1, (-1, 1, 1, 0, 1)), (33, (0, -1, -1, 0, 0)), (1, (0, -1, 0, -1, -1)), (5, (0, -1, 0, -1, 0)), (-5, (0, -1, 0, 0, -1)), (178, (0, -1, 0, 0, 0)), (5, (0, -1, 0, 1, 0)), (7, (0, 0, -1, -1, 0)), (401, (0, 0, -1, 0, 0)), (7, (0, 0, -1, 1, 0)), (-7, (0, 0, 0, -1, -1)), (309, (0, 0, 0, -1, 0)), (27, (0, 0, 0, 0, -1)), (6316, (0, 0, 0, 0, 0)), (27, (0, 0, 0, 0, 1)), (309, (0, 0, 0, 1, 0)), (-7, (0, 0, 0, 1, 1)), (7, (0, 0, 1, -1, 0)), (401, (0, 0, 1, 0, 0)), (7, (0, 0, 1, 1, 0)), (5, (0, 1, 0, -1, 0)), (178, (0, 1, 0, 0, 0)), (-5, (0, 1, 0, 0, 1)), (5, (0, 1, 0, 1, 0)), (1, (0, 1, 0, 1, 1)), (33, (0, 1, 1, 0, 0)), (1, (1, -1, -1, 0, -1)), (1, (1, -1, 0, -1, -1)), (22, (1, -1, 0, 0, -1)), (7, (1, 0, -1, 0, -1)), (6, (1, 0, -1, 0, 0)), (34, (1, 0, 0, -1, -1)), (272, (1, 0, 0, 0, -1)), (250, (1, 0, 0, 0, 0)), (33, (1, 0, 0, 1, 0)), (7, (1, 0, 1, 0, -1)), (6, (1, 0, 1, 0, 0)), (22, (1, 1, 0, 0, 0)), (1, (1, 1, 0, 1, 0)), (1, (1, 1, 1, 0, 0))]
def GapCase0CertRow7 : CertRow := ([(14, (1, 0, 0, 0, -1), (-1, 0, 0, -1, 0)), (10, (1, 0, 0, 0, -1), (-1, -1, 0, 0, 0))], [(496, (1, 0, 0, 0, -1)), (618, (0, 0, 0, -1, 0)), (68, (1, 0, 0, -1, -1)), (14, (0, 0, -1, 1, 0)), (14, (-1, 0, -1, 0, 1)), (802, (0, 0, -1, 0, 0)), (14, (1, 0, -1, 0, -1)), (14, (0, 0, -1, -1, 0)), (10, (0, -1, 0, 1, 0)), (356, (0, -1, 0, 0, 0)), (44, (1, -1, 0, 0, -1)), (10, (0, -1, 0, -1, 0)), (2, (1, -1, 0, -1, -1)), (66, (0, -1, -1, 0, 0)), (2, (1, -1, -1, 0, -1)), (12, (-1, 0, 1, 0, 0)), (500, (-1, 0, 0, 0, 0)), (54, (0, 0, 0, 0, -1)), (38, (-1, 0, 0, -1, 0)), (12, (-1, 0, -1, 0, 0)), (24, (-1, -1, 0, 0, 0)), (2, (-1, -1, 0, -1, 0)), (2, (0, -1, 0, -1, -1)), (2, (-1, -1, -1, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase0CompRow7 :
    normGapLP GapCase0Row7 = normGapLP (compLP GapCase0CertRow7.1 GapCase0CertRow7.2) := by decide +kernel

def GapCase0Row8 : LPoly := [(5, (-1, -1, -1, 0, 0)), (4, (-1, -1, 0, -1, 0)), (24, (-1, -1, 0, 0, 0)), (1, (-1, 0, -1, -1, 0)), (10, (-1, 0, -1, 0, 0)), (15, (-1, 0, -1, 0, 1)), (1, (-1, 0, -1, 1, 1)), (42, (-1, 0, 0, -1, 0)), (148, (-1, 0, 0, 0, 0)), (172, (-1, 0, 0, 0, 1)), (46, (-1, 0, 0, 1, 1)), (1, (-1, 0, 1, -1, 0)), (10, (-1, 0, 1, 0, 0)), (15, (-1, 0, 1, 0, 1)), (1, (-1, 0, 1, 1, 1)), (24, (-1, 1, 0, 0, 1)), (4, (-1, 1, 0, 1, 1)), (5, (-1, 1, 1, 0, 1)), (1, (0, -1, -1, -1, 0)), (-1, (0, -1, -1, 0, -1)), (42, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 1, 0)), (4, (0, -1, 0, -1, -1)), (8, (0, -1, 0, -1, 0)), (-7, (0, -1, 0, 0, -1)), (101, (0, -1, 0, 0, 0)), (8, (0, -1, 0, 1, 0)), (14, (0, 0, -1, -1, 0)), (1, (0, 0, -1, 0, -1)), (260, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 0, 1)), (14, (0, 0, -1, 1, 0)), (-13, (0, 0, 0, -1, -1)), (195, (0, 0, 0, -1, 0)), (31, (0, 0, 0, 0, -1)), (2115, (0, 0, 0, 0, 0)), (31, (0, 0, 0, 0, 1)), (195, (0, 0, 0, 1, 0)), (-13, (0, 0, 0, 1, 1)), (14, (0, 0, 1, -1, 0)), (1, (0, 0, 1, 0, -1)), (260, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 0, 1)), (14, (0, 0, 1, 1, 0)), (8, (0, 1, 0, -1, 0)), (101, (0, 1, 0, 0, 0)), (-7, (0, 1, 0, 0, 1)), (8, (0, 1, 0, 1, 0)), (4, (0, 1, 0, 1, 1)), (1, (0, 1, 1, -1, 0)), (42, (0, 1, 1, 0, 0)), (-1, (0, 1, 1, 0, 1)), (1, (0, 1, 1, 1, 0)), (5, (1, -1, -1, 0, -1)), (4, (1, -1, 0, -1, -1)), (24, (1, -1, 0, 0, -1)), (1, (1, 0, -1, -1, -1)), (15, (1, 0, -1, 0, -1)), (10, (1, 0, -1, 0, 0)), (1, (1, 0, -1, 1, 0)), (46, (1, 0, 0, -1, -1)), (172, (1, 0, 0, 0, -1)), (148, (1, 0, 0, 0, 0)), (42, (1, 0, 0, 1, 0)), (1, (1, 0, 1, -1, -1)), (15, (1, 0, 1, 0, -1)), (10, (1, 0, 1, 0, 0)), (1, (1, 0, 1, 1, 0)), (24, (1, 1, 0, 0, 0)), (4, (1, 1, 0, 1, 0)), (5, (1, 1, 1, 0, 0))]
def GapCase0CertRow8 : CertRow := ([(4, (0, 1, 0, 0, 0), (0, -1, 0, -1, -1)), (22, (0, 0, 0, -1, 0), (0, 0, 0, 0, -1)), (6, (1, 0, 0, 0, -1), (-1, -1, 0, 0, 0)), (8, (0, -1, 0, 0, 0), (0, 0, 0, 0, -1)), (2, (1, -1, -1, 0, -1), (-1, 0, 0, 0, 0))], [(332, (1, 0, 0, 0, -1)), (346, (0, 0, 0, -1, 0)), (92, (1, 0, 0, -1, -1)), (2, (-1, 0, -1, 1, 1)), (28, (0, 0, -1, 1, 0)), (30, (-1, 0, -1, 0, 1)), (520, (0, 0, -1, 0, 0)), (30, (1, 0, -1, 0, -1)), (28, (0, 0, -1, -1, 0)), (2, (1, 0, -1, -1, -1)), (16, (0, -1, 0, 1, 0)), (178, (0, -1, 0, 0, 0)), (48, (1, -1, 0, 0, -1)), (16, (0, -1, 0, -1, 0)), (8, (1, -1, 0, -1, -1)), (2, (0, -1, -1, 1, 0)), (84, (0, -1, -1, 0, 0)), (6, (1, -1, -1, 0, -1)), (2, (0, -1, -1, -1, 0)), (20, (-1, 0, 1, 0, 0)), (2, (0, 0, 1, 0, -1)), (2, (-1, 0, 1, -1, 0)), (292, (-1, 0, 0, 0, 0)), (2, (0, 0, 0, 0, -1)), (84, (-1, 0, 0, -1, 0)), (20, (-1, 0, -1, 0, 0)), (2, (0, 0, -1, 0, -1)), (2, (-1, 0, -1, -1, 0)), (36, (-1, -1, 0, 0, 0)), (8, (-1, -1, 0, -1, 0)), (10, (-1, -1, -1, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase0CompRow8 :
    normGapLP GapCase0Row8 = normGapLP (compLP GapCase0CertRow8.1 GapCase0CertRow8.2) := by decide +kernel

def GapCase0Row9 : LPoly := [(1, (-1, -1, -1, -1, 0)), (6, (-1, -1, -1, 0, 0)), (4, (-1, -1, 0, -1, 0)), (9, (-1, -1, 0, 0, 0)), (2, (-1, 0, -1, -1, 0)), (4, (-1, 0, -1, 0, 0)), (10, (-1, 0, -1, 0, 1)), (3, (-1, 0, -1, 1, 1)), (17, (-1, 0, 0, -1, 0)), (32, (-1, 0, 0, 0, 0)), (41, (-1, 0, 0, 0, 1)), (21, (-1, 0, 0, 1, 1)), (2, (-1, 0, 1, -1, 0)), (4, (-1, 0, 1, 0, 0)), (10, (-1, 0, 1, 0, 1)), (3, (-1, 0, 1, 1, 1)), (9, (-1, 1, 0, 0, 1)), (4, (-1, 1, 0, 1, 1)), (6, (-1, 1, 1, 0, 1)), (1, (-1, 1, 1, 1, 1)), (1, (0, -1, -1, -1, -1)), (2, (0, -1, -1, -1, 0)), (-2, (0, -1, -1, 0, -1)), (19, (0, -1, -1, 0, 0)), (2, (0, -1, -1, 1, 0)), (4, (0, -1, 0, -1, -1)), (5, (0, -1, 0, -1, 0)), (-2, (0, -1, 0, 0, -1)), (25, (0, -1, 0, 0, 0)), (5, (0, -1, 0, 1, 0)), (-1, (0, 0, -1, -1, -1)), (8, (0, 0, -1, -1, 0)), (2, (0, 0, -1, 0, -1)), (61, (0, 0, -1, 0, 0)), (2, (0, 0, -1, 0, 1)), (8, (0, 0, -1, 1, 0)), (-1, (0, 0, -1, 1, 1)), (-5, (0, 0, 0, -1, -1)), (50, (0, 0, 0, -1, 0)), (10, (0, 0, 0, 0, -1)), (289, (0, 0, 0, 0, 0)), (10, (0, 0, 0, 0, 1)), (50, (0, 0, 0, 1, 0)), (-5, (0, 0, 0, 1, 1)), (-1, (0, 0, 1, -1, -1)), (8, (0, 0, 1, -1, 0)), (2, (0, 0, 1, 0, -1)), (61, (0, 0, 1, 0, 0)), (2, (0, 0, 1, 0, 1)), (8, (0, 0, 1, 1, 0)), (-1, (0, 0, 1, 1, 1)), (5, (0, 1, 0, -1, 0)), (25, (0, 1, 0, 0, 0)), (-2, (0, 1, 0, 0, 1)), (5, (0, 1, 0, 1, 0)), (4, (0, 1, 0, 1, 1)), (2, (0, 1, 1, -1, 0)), (19, (0, 1, 1, 0, 0)), (-2, (0, 1, 1, 0, 1)), (2, (0, 1, 1, 1, 0)), (1, (0, 1, 1, 1, 1)), (1, (1, -1, -1, -1, -1)), (6, (1, -1, -1, 0, -1)), (4, (1, -1, 0, -1, -1)), (9, (1, -1, 0, 0, -1)), (3, (1, 0, -1, -1, -1)), (10, (1, 0, -1, 0, -1)), (4, (1, 0, -1, 0, 0)), (2, (1, 0, -1, 1, 0)), (21, (1, 0, 0, -1, -1)), (41, (1, 0, 0, 0, -1)), (32, (1, 0, 0, 0, 0)), (17, (1, 0, 0, 1, 0)), (3, (1, 0, 1, -1, -1)), (10, (1, 0, 1, 0, -1)), (4, (1, 0, 1, 0, 0)), (2, (1, 0, 1, 1, 0)), (9, (1, 1, 0, 0, 0)), (4, (1, 1, 0, 1, 0)), (6, (1, 1, 1, 0, 0)), (1, (1, 1, 1, 1, 0))]
def GapCase0CertRow9 : CertRow := ([(2, (1, 0, 0, -1, -1), (-1, 0, 1, 0, 0)), (4, (0, 1, 0, 0, 0), (0, -1, 0, -1, -1)), (6, (1, 0, 0, 0, -1), (-1, 0, 0, -1, 0)), (2, (0, 0, 0, -1, 0), (0, 0, -1, 0, -1)), (2, (0, -1, -1, 0, 0), (0, 0, 1, 0, -1)), (2, (1, -1, -1, 0, -1), (-1, 0, 1, 0, 0)), (4, (1, -1, 0, 0, -1), (-1, 0, -1, 0, 0))], [(70, (1, 0, 0, 0, -1)), (96, (0, 0, 0, -1, 0)), (38, (1, 0, 0, -1, -1)), (6, (-1, 0, -1, 1, 1)), (16, (0, 0, -1, 1, 0)), (20, (-1, 0, -1, 0, 1)), (122, (0, 0, -1, 0, 0)), (20, (1, 0, -1, 0, -1)), (16, (0, 0, -1, -1, 0)), (6, (1, 0, -1, -1, -1)), (10, (0, -1, 0, 1, 0)), (42, (0, -1, 0, 0, 0)), (10, (1, -1, 0, 0, -1)), (10, (0, -1, 0, -1, 0)), (8, (1, -1, 0, -1, -1)), (4, (0, -1, -1, 1, 0)), (34, (0, -1, -1, 0, 0)), (8, (1, -1, -1, 0, -1)), (4, (0, -1, -1, -1, 0)), (2, (1, -1, -1, -1, -1)), (4, (-1, 0, 1, -1, 0)), (64, (-1, 0, 0, 0, 0)), (20, (0, 0, 0, 0, -1)), (22, (-1, 0, 0, -1, 0)), (4, (-1, 0, -1, -1, 0)), (18, (-1, -1, 0, 0, 0)), (8, (-1, -1, 0, -1, 0)), (12, (-1, -1, -1, 0, 0)), (2, (-1, -1, -1, -1, 0)), (2, (0, -1, -1, -1, -1))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase0CompRow9 :
    normGapLP GapCase0Row9 = normGapLP (compLP GapCase0CertRow9.1 GapCase0CertRow9.2) := by decide +kernel

def GapCase0Row10 : LPoly := [(1, (-1, -1, -1, -1, 0)), (1, (-1, -1, -1, 0, 0)), (1, (-1, -1, 0, -1, 0)), (1, (-1, -1, 0, 0, 0)), (1, (-1, 0, -1, 0, 1)), (1, (-1, 0, -1, 1, 1)), (1, (-1, 0, 0, -1, 0)), (1, (-1, 0, 0, 0, 0)), (2, (-1, 0, 0, 0, 1)), (2, (-1, 0, 0, 1, 1)), (1, (-1, 0, 1, 0, 1)), (1, (-1, 0, 1, 1, 1)), (1, (-1, 1, 0, 0, 1)), (1, (-1, 1, 0, 1, 1)), (1, (-1, 1, 1, 0, 1)), (1, (-1, 1, 1, 1, 1)), (1, (0, -1, -1, -1, -1)), (1, (0, -1, -1, -1, 0)), (2, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 1, 0)), (1, (0, -1, 0, -1, -1)), (1, (0, -1, 0, -1, 0)), (2, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, 0)), (1, (0, 0, -1, -1, 0)), (3, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, 0)), (3, (0, 0, 0, -1, 0)), (9, (0, 0, 0, 0, 0)), (3, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, 0)), (3, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0)), (1, (0, 1, 0, -1, 0)), (2, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, 0)), (1, (0, 1, 0, 1, 1)), (1, (0, 1, 1, -1, 0)), (2, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 1, 0)), (1, (0, 1, 1, 1, 1)), (1, (1, -1, -1, -1, -1)), (1, (1, -1, -1, 0, -1)), (1, (1, -1, 0, -1, -1)), (1, (1, -1, 0, 0, -1)), (1, (1, 0, -1, -1, -1)), (1, (1, 0, -1, 0, -1)), (2, (1, 0, 0, -1, -1)), (2, (1, 0, 0, 0, -1)), (1, (1, 0, 0, 0, 0)), (1, (1, 0, 0, 1, 0)), (1, (1, 0, 1, -1, -1)), (1, (1, 0, 1, 0, -1)), (1, (1, 1, 0, 0, 0)), (1, (1, 1, 0, 1, 0)), (1, (1, 1, 1, 0, 0)), (1, (1, 1, 1, 1, 0))]
def GapCase0CertRow10 : CertRow := ([], [(4, (1, 0, 0, 0, -1)), (6, (0, 0, 0, -1, 0)), (4, (1, 0, 0, -1, -1)), (2, (-1, 0, -1, 1, 1)), (2, (0, 0, -1, 1, 0)), (2, (-1, 0, -1, 0, 1)), (6, (0, 0, -1, 0, 0)), (2, (1, 0, -1, 0, -1)), (2, (0, 0, -1, -1, 0)), (2, (1, 0, -1, -1, -1)), (2, (0, -1, 0, 1, 0)), (4, (0, -1, 0, 0, 0)), (2, (1, -1, 0, 0, -1)), (2, (0, -1, 0, -1, 0)), (2, (1, -1, 0, -1, -1)), (2, (0, -1, -1, 1, 0)), (4, (0, -1, -1, 0, 0)), (2, (1, -1, -1, 0, -1)), (2, (0, -1, -1, -1, 0)), (2, (1, -1, -1, -1, -1)), (2, (-1, 0, 0, 0, 0)), (2, (-1, 0, 0, -1, 0)), (2, (-1, -1, 0, 0, 0)), (2, (-1, -1, 0, -1, 0)), (2, (0, -1, 0, -1, -1)), (2, (-1, -1, -1, 0, 0)), (2, (-1, -1, -1, -1, 0)), (2, (0, -1, -1, -1, -1))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase0CompRow10 :
    normGapLP GapCase0Row10 = normGapLP (compLP GapCase0CertRow10.1 GapCase0CertRow10.2) := by decide +kernel

def GapCase0UP : UPoly := [(0, GapCase0Row0), (1, GapCase0Row1), (2, GapCase0Row2), (3, GapCase0Row3), (4, GapCase0Row4), (5, GapCase0Row5), (6, GapCase0Row6), (7, GapCase0Row7), (8, GapCase0Row8), (9, GapCase0Row9), (10, GapCase0Row10)]
def GapCase0Cert : List CertRow := [GapCase0CertRow0, GapCase0CertRow1, GapCase0CertRow2, GapCase0CertRow3, GapCase0CertRow4, GapCase0CertRow5, GapCase0CertRow6, GapCase0CertRow7, GapCase0CertRow8, GapCase0CertRow9, GapCase0CertRow10]

lemma GapCase0CompEq : normUP GapCase0UP = normCert GapCase0Cert := by
  change [normGapLP GapCase0Row0, normGapLP GapCase0Row1, normGapLP GapCase0Row2, normGapLP GapCase0Row3, normGapLP GapCase0Row4, normGapLP GapCase0Row5, normGapLP GapCase0Row6, normGapLP GapCase0Row7, normGapLP GapCase0Row8, normGapLP GapCase0Row9, normGapLP GapCase0Row10] =
    [normGapLP (compLP GapCase0CertRow0.1 GapCase0CertRow0.2), normGapLP (compLP GapCase0CertRow1.1 GapCase0CertRow1.2), normGapLP (compLP GapCase0CertRow2.1 GapCase0CertRow2.2), normGapLP (compLP GapCase0CertRow3.1 GapCase0CertRow3.2), normGapLP (compLP GapCase0CertRow4.1 GapCase0CertRow4.2), normGapLP (compLP GapCase0CertRow5.1 GapCase0CertRow5.2), normGapLP (compLP GapCase0CertRow6.1 GapCase0CertRow6.2), normGapLP (compLP GapCase0CertRow7.1 GapCase0CertRow7.2), normGapLP (compLP GapCase0CertRow8.1 GapCase0CertRow8.2), normGapLP (compLP GapCase0CertRow9.1 GapCase0CertRow9.2), normGapLP (compLP GapCase0CertRow10.1 GapCase0CertRow10.2)]
  rw [GapCase0CompRow0, GapCase0CompRow1, GapCase0CompRow2, GapCase0CompRow3, GapCase0CompRow4, GapCase0CompRow5, GapCase0CompRow6, GapCase0CompRow7, GapCase0CompRow8, GapCase0CompRow9, GapCase0CompRow10]

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

def GapCase1Row0 : LPoly := [(1, (0, 0, 0, 0, 0))]
def GapCase1CertRow0 : CertRow := ([], [])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase1CompRow0 :
    normGapLP GapCase1Row0 = normGapLP (compLP GapCase1CertRow0.1 GapCase1CertRow0.2) := by decide +kernel

def GapCase1Row1 : LPoly := [(23, (0, 0, 0, 0, 0))]
def GapCase1CertRow1 : CertRow := ([], [])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase1CompRow1 :
    normGapLP GapCase1Row1 = normGapLP (compLP GapCase1CertRow1.1 GapCase1CertRow1.2) := by decide +kernel

def GapCase1Row2 : LPoly := [(218, (0, 0, 0, 0, 0))]
def GapCase1CertRow2 : CertRow := ([], [])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase1CompRow2 :
    normGapLP GapCase1Row2 = normGapLP (compLP GapCase1CertRow2.1 GapCase1CertRow2.2) := by decide +kernel

def GapCase1Row3 : LPoly := [(1, (-1, 0, 0, 0, 0)), (1, (-1, 0, 0, 1, 0)), (1, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 0, 1)), (1, (0, 0, -1, 0, 0)), (1106, (0, 0, 0, 0, 0)), (1, (0, 0, 1, 0, 0)), (1, (0, 1, 0, 0, -1)), (1, (0, 1, 0, 0, 0)), (1, (1, 0, 0, -1, 0)), (1, (1, 0, 0, 0, 0))]
def GapCase1CertRow3 : CertRow := ([], [(2, (0, 1, 0, 0, -1)), (2, (1, 0, 0, -1, 0)), (2, (0, 0, -1, 0, 0)), (2, (0, -1, 0, 0, 0)), (2, (-1, 0, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase1CompRow3 :
    normGapLP GapCase1Row3 = normGapLP (compLP GapCase1CertRow3.1 GapCase1CertRow3.2) := by decide +kernel

def GapCase1Row4 : LPoly := [(14, (-1, 0, 0, 0, 0)), (13, (-1, 0, 0, 1, 0)), (12, (0, -1, 0, 0, 0)), (13, (0, -1, 0, 0, 1)), (14, (0, 0, -1, 0, 0)), (3263, (0, 0, 0, 0, 0)), (14, (0, 0, 1, 0, 0)), (13, (0, 1, 0, 0, -1)), (12, (0, 1, 0, 0, 0)), (13, (1, 0, 0, -1, 0)), (14, (1, 0, 0, 0, 0))]
def GapCase1CertRow4 : CertRow := ([], [(26, (0, 1, 0, 0, -1)), (26, (1, 0, 0, -1, 0)), (28, (0, 0, -1, 0, 0)), (24, (0, -1, 0, 0, 0)), (28, (-1, 0, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase1CompRow4 :
    normGapLP GapCase1Row4 = normGapLP (compLP GapCase1CertRow4.1 GapCase1CertRow4.2) := by decide +kernel

def GapCase1Row5 : LPoly := [(1, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 1, 1)), (72, (-1, 0, 0, 0, 0)), (63, (-1, 0, 0, 1, 0)), (1, (-1, 1, 0, 1, 0)), (1, (0, -1, -1, 0, 0)), (55, (0, -1, 0, 0, 0)), (63, (0, -1, 0, 0, 1)), (1, (0, -1, 1, 0, 1)), (72, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (1, (0, 0, 0, 0, -1)), (5691, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 1)), (1, (0, 0, 0, 1, 0)), (72, (0, 0, 1, 0, 0)), (1, (0, 1, -1, 0, -1)), (63, (0, 1, 0, 0, -1)), (55, (0, 1, 0, 0, 0)), (1, (0, 1, 1, 0, 0)), (1, (1, -1, 0, -1, 0)), (63, (1, 0, 0, -1, 0)), (72, (1, 0, 0, 0, 0)), (1, (1, 1, 0, -1, -1)), (1, (1, 1, 0, 0, 0))]
def GapCase1CertRow5 : CertRow := ([], [(126, (0, 1, 0, 0, -1)), (126, (1, 0, 0, -1, 0)), (2, (1, 1, 0, -1, -1)), (144, (0, 0, -1, 0, 0)), (2, (0, 1, -1, 0, -1)), (110, (0, -1, 0, 0, 0)), (2, (0, 0, 0, 0, -1)), (2, (1, -1, 0, -1, 0)), (2, (0, -1, -1, 0, 0)), (144, (-1, 0, 0, 0, 0)), (2, (0, 0, 0, -1, 0)), (2, (-1, -1, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase1CompRow5 :
    normGapLP GapCase1Row5 = normGapLP (compLP GapCase1CertRow5.1 GapCase1CertRow5.2) := by decide +kernel

def GapCase1Row6 : LPoly := [(8, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 0, 1)), (8, (-1, -1, 0, 1, 1)), (1, (-1, 0, -1, 0, 0)), (1, (-1, 0, -1, 1, 0)), (169, (-1, 0, 0, 0, 0)), (142, (-1, 0, 0, 1, 0)), (-1, (-1, 0, 0, 1, 1)), (1, (-1, 0, 1, 0, 0)), (1, (-1, 0, 1, 1, 0)), (1, (-1, 1, 0, 0, -1)), (7, (-1, 1, 0, 1, 0)), (8, (0, -1, -1, 0, 0)), (-1, (0, -1, 0, -1, 0)), (120, (0, -1, 0, 0, 0)), (142, (0, -1, 0, 0, 1)), (9, (0, -1, 1, 0, 1)), (-1, (0, 0, -1, 0, -1)), (169, (0, 0, -1, 0, 0)), (9, (0, 0, 0, -1, 0)), (7, (0, 0, 0, 0, -1)), (5704, (0, 0, 0, 0, 0)), (7, (0, 0, 0, 0, 1)), (9, (0, 0, 0, 1, 0)), (169, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 0, 1)), (9, (0, 1, -1, 0, -1)), (142, (0, 1, 0, 0, -1)), (120, (0, 1, 0, 0, 0)), (-1, (0, 1, 0, 1, 0)), (8, (0, 1, 1, 0, 0)), (7, (1, -1, 0, -1, 0)), (1, (1, -1, 0, 0, 1)), (1, (1, 0, -1, -1, 0)), (1, (1, 0, -1, 0, 0)), (-1, (1, 0, 0, -1, -1)), (142, (1, 0, 0, -1, 0)), (169, (1, 0, 0, 0, 0)), (1, (1, 0, 1, -1, 0)), (1, (1, 0, 1, 0, 0)), (8, (1, 1, 0, -1, -1)), (1, (1, 1, 0, 0, -1)), (8, (1, 1, 0, 0, 0))]
def GapCase1CertRow6 : CertRow := ([(2, (0, 1, 0, 0, -1), (1, -1, 0, -1, 0)), (2, (0, 1, 0, 0, -1), (0, -1, -1, 0, 0)), (2, (1, 0, 0, -1, 0), (-1, -1, 0, 0, 0))], [(276, (0, 1, 0, 0, -1)), (280, (1, 0, 0, -1, 0)), (16, (1, 1, 0, -1, -1)), (2, (-1, 0, -1, 1, 0)), (338, (0, 0, -1, 0, 0)), (18, (0, 1, -1, 0, -1)), (2, (1, 0, -1, -1, 0)), (240, (0, -1, 0, 0, 0)), (14, (0, 0, 0, 0, -1)), (10, (1, -1, 0, -1, 0)), (12, (0, -1, -1, 0, 0)), (2, (-1, 0, 1, 0, 0)), (2, (-1, -1, 0, 0, 1)), (338, (-1, 0, 0, 0, 0)), (2, (-1, 1, 0, 0, -1)), (18, (0, 0, 0, -1, 0)), (2, (-1, 0, -1, 0, 0)), (12, (-1, -1, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase1CompRow6 :
    normGapLP GapCase1Row6 = normGapLP (compLP GapCase1CertRow6.1 GapCase1CertRow6.2) := by decide +kernel

def GapCase1Row7 : LPoly := [(1, (-1, -1, -1, 0, 0)), (21, (-1, -1, 0, 0, 0)), (5, (-1, -1, 0, 0, 1)), (21, (-1, -1, 0, 1, 1)), (1, (-1, -1, 1, 1, 1)), (5, (-1, 0, -1, 0, 0)), (5, (-1, 0, -1, 1, 0)), (1, (-1, 0, 0, 0, -1)), (183, (-1, 0, 0, 0, 0)), (151, (-1, 0, 0, 1, 0)), (-4, (-1, 0, 0, 1, 1)), (5, (-1, 0, 1, 0, 0)), (5, (-1, 0, 1, 1, 0)), (1, (-1, 0, 1, 1, 1)), (5, (-1, 1, 0, 0, -1)), (16, (-1, 1, 0, 1, 0)), (1, (-1, 1, 1, 1, 0)), (21, (0, -1, -1, 0, 0)), (-5, (0, -1, 0, -1, 0)), (126, (0, -1, 0, 0, 0)), (151, (0, -1, 0, 0, 1)), (1, (0, -1, 0, 1, 1)), (25, (0, -1, 1, 0, 1)), (-5, (0, 0, -1, 0, -1)), (183, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, -1)), (25, (0, 0, 0, -1, 0)), (16, (0, 0, 0, 0, -1)), (3038, (0, 0, 0, 0, 0)), (16, (0, 0, 0, 0, 1)), (25, (0, 0, 0, 1, 0)), (1, (0, 0, 0, 1, 1)), (183, (0, 0, 1, 0, 0)), (-5, (0, 0, 1, 0, 1)), (25, (0, 1, -1, 0, -1)), (1, (0, 1, 0, -1, -1)), (151, (0, 1, 0, 0, -1)), (126, (0, 1, 0, 0, 0)), (-5, (0, 1, 0, 1, 0)), (21, (0, 1, 1, 0, 0)), (1, (1, -1, -1, -1, 0)), (16, (1, -1, 0, -1, 0)), (5, (1, -1, 0, 0, 1)), (1, (1, 0, -1, -1, -1)), (5, (1, 0, -1, -1, 0)), (5, (1, 0, -1, 0, 0)), (-4, (1, 0, 0, -1, -1)), (151, (1, 0, 0, -1, 0)), (183, (1, 0, 0, 0, 0)), (1, (1, 0, 0, 0, 1)), (5, (1, 0, 1, -1, 0)), (5, (1, 0, 1, 0, 0)), (1, (1, 1, -1, -1, -1)), (21, (1, 1, 0, -1, -1)), (5, (1, 1, 0, 0, -1)), (21, (1, 1, 0, 0, 0)), (1, (1, 1, 1, 0, 0))]
def GapCase1CertRow7 : CertRow := ([(8, (1, 0, 0, -1, 0), (0, 0, 0, 0, -1)), (10, (0, 1, 0, 0, -1), (0, -1, -1, 0, 0)), (10, (1, 0, 0, -1, 0), (-1, -1, 0, 0, 0))], [(282, (0, 1, 0, 0, -1)), (266, (1, 0, 0, -1, 0)), (42, (1, 1, 0, -1, -1)), (10, (-1, 0, -1, 1, 0)), (366, (0, 0, -1, 0, 0)), (50, (0, 1, -1, 0, -1)), (10, (1, 0, -1, -1, 0)), (2, (1, 1, -1, -1, -1)), (252, (0, -1, 0, 0, 0)), (16, (0, 0, 0, 0, -1)), (32, (1, -1, 0, -1, 0)), (22, (0, -1, -1, 0, 0)), (2, (1, -1, -1, -1, 0)), (2, (1, 0, -1, -1, -1)), (10, (-1, 0, 1, 0, 0)), (10, (-1, -1, 0, 0, 1)), (366, (-1, 0, 0, 0, 0)), (10, (-1, 1, 0, 0, -1)), (50, (0, 0, 0, -1, 0)), (2, (0, 1, 0, -1, -1)), (10, (-1, 0, -1, 0, 0)), (22, (-1, -1, 0, 0, 0)), (2, (-1, 0, 0, 0, -1)), (2, (0, 0, 0, -1, -1)), (2, (-1, -1, -1, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase1CompRow7 :
    normGapLP GapCase1Row7 = normGapLP (compLP GapCase1CertRow7.1 GapCase1CertRow7.2) := by decide +kernel

def GapCase1Row8 : LPoly := [(4, (-1, -1, -1, 0, 0)), (20, (-1, -1, 0, 0, 0)), (7, (-1, -1, 0, 0, 1)), (20, (-1, -1, 0, 1, 1)), (1, (-1, -1, 1, 0, 1)), (4, (-1, -1, 1, 1, 1)), (-1, (-1, 0, -1, 0, -1)), (5, (-1, 0, -1, 0, 0)), (7, (-1, 0, -1, 1, 0)), (3, (-1, 0, 0, 0, -1)), (83, (-1, 0, 0, 0, 0)), (68, (-1, 0, 0, 1, 0)), (-4, (-1, 0, 0, 1, 1)), (5, (-1, 0, 1, 0, 0)), (7, (-1, 0, 1, 1, 0)), (3, (-1, 0, 1, 1, 1)), (1, (-1, 1, -1, 0, -1)), (7, (-1, 1, 0, 0, -1)), (13, (-1, 1, 0, 1, 0)), (3, (-1, 1, 1, 1, 0)), (-1, (0, -1, -1, -1, 0)), (20, (0, -1, -1, 0, 0)), (-6, (0, -1, 0, -1, 0)), (56, (0, -1, 0, 0, 0)), (68, (0, -1, 0, 0, 1)), (4, (0, -1, 0, 1, 1)), (23, (0, -1, 1, 0, 1)), (-1, (0, 0, -1, -1, -1)), (1, (0, 0, -1, -1, 0)), (-6, (0, 0, -1, 0, -1)), (83, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, 0)), (3, (0, 0, 0, -1, -1)), (23, (0, 0, 0, -1, 0)), (13, (0, 0, 0, 0, -1)), (726, (0, 0, 0, 0, 0)), (13, (0, 0, 0, 0, 1)), (23, (0, 0, 0, 1, 0)), (3, (0, 0, 0, 1, 1)), (1, (0, 0, 1, -1, 0)), (83, (0, 0, 1, 0, 0)), (-6, (0, 0, 1, 0, 1)), (1, (0, 0, 1, 1, 0)), (-1, (0, 0, 1, 1, 1)), (23, (0, 1, -1, 0, -1)), (4, (0, 1, 0, -1, -1)), (68, (0, 1, 0, 0, -1)), (56, (0, 1, 0, 0, 0)), (-6, (0, 1, 0, 1, 0)), (20, (0, 1, 1, 0, 0)), (-1, (0, 1, 1, 1, 0)), (3, (1, -1, -1, -1, 0)), (13, (1, -1, 0, -1, 0)), (7, (1, -1, 0, 0, 1)), (1, (1, -1, 1, 0, 1)), (3, (1, 0, -1, -1, -1)), (7, (1, 0, -1, -1, 0)), (5, (1, 0, -1, 0, 0)), (-4, (1, 0, 0, -1, -1)), (68, (1, 0, 0, -1, 0)), (83, (1, 0, 0, 0, 0)), (3, (1, 0, 0, 0, 1)), (7, (1, 0, 1, -1, 0)), (5, (1, 0, 1, 0, 0)), (-1, (1, 0, 1, 0, 1)), (4, (1, 1, -1, -1, -1)), (1, (1, 1, -1, 0, -1)), (20, (1, 1, 0, -1, -1)), (7, (1, 1, 0, 0, -1)), (20, (1, 1, 0, 0, 0)), (4, (1, 1, 1, 0, 0))]
def GapCase1CertRow8 : CertRow := ([(8, (1, 1, 0, -1, -1), (0, -1, 0, 0, 0)), (12, (0, 1, 0, 0, -1), (0, -1, -1, 0, 0)), (10, (1, 0, 0, -1, 0), (-1, -1, 0, 0, 0)), (2, (1, -1, -1, -1, 0), (-1, 0, 1, 0, 0)), (2, (0, 1, -1, 0, -1), (-1, -1, 0, 0, 0)), (2, (1, 0, -1, -1, -1), (-1, -1, 0, 0, 1)), (2, (1, 0, -1, -1, 0), (-1, 0, 0, 0, -1))], [(112, (0, 1, 0, 0, -1)), (116, (1, 0, 0, -1, 0)), (24, (1, 1, 0, -1, -1)), (14, (-1, 0, -1, 1, 0)), (166, (0, 0, -1, 0, 0)), (42, (0, 1, -1, 0, -1)), (10, (1, 0, -1, -1, 0)), (8, (1, 1, -1, -1, -1)), (96, (0, -1, 0, 0, 0)), (26, (0, 0, 0, 0, -1)), (26, (1, -1, 0, -1, 0)), (16, (0, -1, -1, 0, 0)), (2, (1, -1, -1, -1, 0)), (2, (1, 0, -1, -1, -1)), (2, (-1, -1, 1, 0, 1)), (6, (-1, 0, 1, 0, 0)), (2, (0, 0, 1, -1, 0)), (10, (-1, -1, 0, 0, 1)), (166, (-1, 0, 0, 0, 0)), (14, (-1, 1, 0, 0, -1)), (46, (0, 0, 0, -1, 0)), (8, (0, 1, 0, -1, -1)), (10, (-1, 0, -1, 0, 0)), (2, (-1, 1, -1, 0, -1)), (2, (0, 0, -1, -1, 0)), (16, (-1, -1, 0, 0, 0)), (2, (-1, 0, 0, 0, -1)), (6, (0, 0, 0, -1, -1)), (8, (-1, -1, -1, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase1CompRow8 :
    normGapLP GapCase1Row8 = normGapLP (compLP GapCase1CertRow8.1 GapCase1CertRow8.2) := by decide +kernel

def GapCase1Row9 : LPoly := [(3, (-1, -1, -1, 0, 0)), (5, (-1, -1, 0, 0, 0)), (3, (-1, -1, 0, 0, 1)), (5, (-1, -1, 0, 1, 1)), (1, (-1, -1, 1, 0, 1)), (3, (-1, -1, 1, 1, 1)), (-1, (-1, 0, -1, 0, -1)), (1, (-1, 0, -1, 0, 0)), (3, (-1, 0, -1, 1, 0)), (2, (-1, 0, 0, 0, -1)), (11, (-1, 0, 0, 0, 0)), (9, (-1, 0, 0, 1, 0)), (1, (-1, 0, 1, 0, 0)), (3, (-1, 0, 1, 1, 0)), (2, (-1, 0, 1, 1, 1)), (1, (-1, 1, -1, 0, -1)), (3, (-1, 1, 0, 0, -1)), (2, (-1, 1, 0, 1, 0)), (2, (-1, 1, 1, 1, 0)), (-1, (0, -1, -1, -1, 0)), (5, (0, -1, -1, 0, 0)), (-1, (0, -1, 0, -1, 0)), (7, (0, -1, 0, 0, 0)), (9, (0, -1, 0, 0, 1)), (3, (0, -1, 0, 1, 1)), (5, (0, -1, 1, 0, 1)), (1, (0, -1, 1, 1, 1)), (-2, (0, 0, -1, -1, -1)), (1, (0, 0, -1, -1, 0)), (-1, (0, 0, -1, 0, -1)), (11, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, 0)), (2, (0, 0, 0, -1, -1)), (5, (0, 0, 0, -1, 0)), (2, (0, 0, 0, 0, -1)), (52, (0, 0, 0, 0, 0)), (2, (0, 0, 0, 0, 1)), (5, (0, 0, 0, 1, 0)), (2, (0, 0, 0, 1, 1)), (1, (0, 0, 1, -1, 0)), (11, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 0, 1)), (1, (0, 0, 1, 1, 0)), (-2, (0, 0, 1, 1, 1)), (1, (0, 1, -1, -1, -1)), (5, (0, 1, -1, 0, -1)), (3, (0, 1, 0, -1, -1)), (9, (0, 1, 0, 0, -1)), (7, (0, 1, 0, 0, 0)), (-1, (0, 1, 0, 1, 0)), (5, (0, 1, 1, 0, 0)), (-1, (0, 1, 1, 1, 0)), (2, (1, -1, -1, -1, 0)), (2, (1, -1, 0, -1, 0)), (3, (1, -1, 0, 0, 1)), (1, (1, -1, 1, 0, 1)), (2, (1, 0, -1, -1, -1)), (3, (1, 0, -1, -1, 0)), (1, (1, 0, -1, 0, 0)), (9, (1, 0, 0, -1, 0)), (11, (1, 0, 0, 0, 0)), (2, (1, 0, 0, 0, 1)), (3, (1, 0, 1, -1, 0)), (1, (1, 0, 1, 0, 0)), (-1, (1, 0, 1, 0, 1)), (3, (1, 1, -1, -1, -1)), (1, (1, 1, -1, 0, -1)), (5, (1, 1, 0, -1, -1)), (3, (1, 1, 0, 0, -1)), (5, (1, 1, 0, 0, 0)), (3, (1, 1, 1, 0, 0))]
def GapCase1CertRow9 : CertRow := ([(2, (0, 0, -1, 0, 0), (0, 0, 0, 0, -1)), (2, (0, -1, 0, 0, 0), (0, 0, 0, -1, 0)), (2, (-1, 0, -1, 1, 0), (0, 0, 0, -1, -1)), (2, (0, -1, -1, 0, 0), (0, 0, 0, -1, 0)), (2, (1, 0, -1, -1, 0), (-1, 0, 0, 0, -1)), (2, (0, -1, -1, 0, 0), (0, 1, 0, -1, -1))], [(18, (0, 1, 0, 0, -1)), (18, (1, 0, 0, -1, 0)), (10, (1, 1, 0, -1, -1)), (2, (-1, 0, -1, 1, 0)), (18, (0, 0, -1, 0, 0)), (10, (0, 1, -1, 0, -1)), (2, (1, 0, -1, -1, 0)), (6, (1, 1, -1, -1, -1)), (10, (0, -1, 0, 0, 0)), (4, (1, -1, 0, -1, 0)), (2, (0, -1, -1, 0, 0)), (4, (1, -1, -1, -1, 0)), (4, (1, 0, -1, -1, -1)), (2, (-1, -1, 1, 0, 1)), (2, (-1, 0, 1, 0, 0)), (2, (0, 0, 1, -1, 0)), (6, (-1, -1, 0, 0, 1)), (22, (-1, 0, 0, 0, 0)), (6, (-1, 1, 0, 0, -1)), (2, (0, 0, 0, -1, 0)), (2, (0, 1, 0, -1, -1)), (2, (-1, 0, -1, 0, 0)), (2, (-1, 1, -1, 0, -1)), (2, (0, 0, -1, -1, 0)), (2, (0, 1, -1, -1, -1)), (10, (-1, -1, 0, 0, 0)), (6, (-1, -1, -1, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase1CompRow9 :
    normGapLP GapCase1Row9 = normGapLP (compLP GapCase1CertRow9.1 GapCase1CertRow9.2) := by decide +kernel

def GapCase1UP : UPoly := [(0, GapCase1Row0), (1, GapCase1Row1), (2, GapCase1Row2), (3, GapCase1Row3), (4, GapCase1Row4), (5, GapCase1Row5), (6, GapCase1Row6), (7, GapCase1Row7), (8, GapCase1Row8), (9, GapCase1Row9)]
def GapCase1Cert : List CertRow := [GapCase1CertRow0, GapCase1CertRow1, GapCase1CertRow2, GapCase1CertRow3, GapCase1CertRow4, GapCase1CertRow5, GapCase1CertRow6, GapCase1CertRow7, GapCase1CertRow8, GapCase1CertRow9]

lemma GapCase1CompEq : normUP GapCase1UP = normCert GapCase1Cert := by
  change [normGapLP GapCase1Row0, normGapLP GapCase1Row1, normGapLP GapCase1Row2, normGapLP GapCase1Row3, normGapLP GapCase1Row4, normGapLP GapCase1Row5, normGapLP GapCase1Row6, normGapLP GapCase1Row7, normGapLP GapCase1Row8, normGapLP GapCase1Row9] =
    [normGapLP (compLP GapCase1CertRow0.1 GapCase1CertRow0.2), normGapLP (compLP GapCase1CertRow1.1 GapCase1CertRow1.2), normGapLP (compLP GapCase1CertRow2.1 GapCase1CertRow2.2), normGapLP (compLP GapCase1CertRow3.1 GapCase1CertRow3.2), normGapLP (compLP GapCase1CertRow4.1 GapCase1CertRow4.2), normGapLP (compLP GapCase1CertRow5.1 GapCase1CertRow5.2), normGapLP (compLP GapCase1CertRow6.1 GapCase1CertRow6.2), normGapLP (compLP GapCase1CertRow7.1 GapCase1CertRow7.2), normGapLP (compLP GapCase1CertRow8.1 GapCase1CertRow8.2), normGapLP (compLP GapCase1CertRow9.1 GapCase1CertRow9.2)]
  rw [GapCase1CompRow0, GapCase1CompRow1, GapCase1CompRow2, GapCase1CompRow3, GapCase1CompRow4, GapCase1CompRow5, GapCase1CompRow6, GapCase1CompRow7, GapCase1CompRow8, GapCase1CompRow9]

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

def GapCase2Row0 : LPoly := [(1, (0, 0, 0, 0, 0))]
def GapCase2CertRow0 : CertRow := ([], [])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase2CompRow0 :
    normGapLP GapCase2Row0 = normGapLP (compLP GapCase2CertRow0.1 GapCase2CertRow0.2) := by decide +kernel

def GapCase2Row1 : LPoly := [(24, (0, 0, 0, 0, 0))]
def GapCase2CertRow1 : CertRow := ([], [])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase2CompRow1 :
    normGapLP GapCase2Row1 = normGapLP (compLP GapCase2CertRow1.1 GapCase2CertRow1.2) := by decide +kernel

def GapCase2Row2 : LPoly := [(240, (0, 0, 0, 0, 0))]
def GapCase2CertRow2 : CertRow := ([], [])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase2CompRow2 :
    normGapLP GapCase2Row2 = normGapLP (compLP GapCase2CertRow2.1 GapCase2CertRow2.2) := by decide +kernel

def GapCase2Row3 : LPoly := [(1, (-1, 0, 0, 0, 0)), (1, (-1, 0, 0, 1, 0)), (1, (0, -1, 0, 0, 0)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 1)), (1304, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, -1)), (1, (0, 0, 1, 0, 0)), (1, (0, 1, 0, 0, 0)), (1, (1, 0, 0, -1, 0)), (1, (1, 0, 0, 0, 0))]
def GapCase2CertRow3 : CertRow := ([], [(2, (0, 0, 0, 1, -1)), (2, (1, 0, 0, -1, 0)), (2, (0, 0, -1, 0, 0)), (2, (0, -1, 0, 0, 0)), (2, (-1, 0, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase2CompRow3 :
    normGapLP GapCase2Row3 = normGapLP (compLP GapCase2CertRow3.1 GapCase2CertRow3.2) := by decide +kernel

def GapCase2Row4 : LPoly := [(14, (-1, 0, 0, 0, 0)), (12, (-1, 0, 0, 1, 0)), (15, (0, -1, 0, 0, 0)), (15, (0, 0, -1, 0, 0)), (16, (0, 0, 0, -1, 1)), (4206, (0, 0, 0, 0, 0)), (16, (0, 0, 0, 1, -1)), (15, (0, 0, 1, 0, 0)), (15, (0, 1, 0, 0, 0)), (12, (1, 0, 0, -1, 0)), (14, (1, 0, 0, 0, 0))]
def GapCase2CertRow4 : CertRow := ([], [(32, (0, 0, 0, 1, -1)), (24, (1, 0, 0, -1, 0)), (30, (0, 0, -1, 0, 0)), (30, (0, -1, 0, 0, 0)), (28, (-1, 0, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase2CompRow4 :
    normGapLP GapCase2Row4 = normGapLP (compLP GapCase2CertRow4.1 GapCase2CertRow4.2) := by decide +kernel

def GapCase2Row5 : LPoly := [(1, (-1, -1, 0, 0, 0)), (1, (-1, 0, -1, 0, 0)), (75, (-1, 0, 0, 0, 0)), (1, (-1, 0, 0, 0, 1)), (56, (-1, 0, 0, 1, 0)), (1, (-1, 0, 1, 1, 0)), (1, (-1, 1, 0, 1, 0)), (86, (0, -1, 0, 0, 0)), (86, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (98, (0, 0, 0, -1, 1)), (8256, (0, 0, 0, 0, 0)), (98, (0, 0, 0, 1, -1)), (1, (0, 0, 0, 1, 0)), (86, (0, 0, 1, 0, 0)), (86, (0, 1, 0, 0, 0)), (1, (1, -1, 0, -1, 0)), (1, (1, 0, -1, -1, 0)), (56, (1, 0, 0, -1, 0)), (1, (1, 0, 0, 0, -1)), (75, (1, 0, 0, 0, 0)), (1, (1, 0, 1, 0, 0)), (1, (1, 1, 0, 0, 0))]
def GapCase2CertRow5 : CertRow := ([], [(196, (0, 0, 0, 1, -1)), (112, (1, 0, 0, -1, 0)), (2, (1, 0, 0, 0, -1)), (172, (0, 0, -1, 0, 0)), (2, (1, 0, -1, -1, 0)), (172, (0, -1, 0, 0, 0)), (2, (1, -1, 0, -1, 0)), (150, (-1, 0, 0, 0, 0)), (2, (0, 0, 0, -1, 0)), (2, (-1, 0, -1, 0, 0)), (2, (-1, -1, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase2CompRow5 :
    normGapLP GapCase2Row5 = normGapLP (compLP GapCase2CertRow5.1 GapCase2CertRow5.2) := by decide +kernel

def GapCase2Row6 : LPoly := [(10, (-1, -1, 0, 0, 0)), (10, (-1, 0, -1, 0, 0)), (1, (-1, 0, 0, -1, 1)), (195, (-1, 0, 0, 0, 0)), (9, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, -1)), (128, (-1, 0, 0, 1, 0)), (8, (-1, 0, 1, 1, 0)), (8, (-1, 1, 0, 1, 0)), (1, (0, -1, -1, 0, 0)), (-1, (0, -1, 0, -1, 0)), (1, (0, -1, 0, -1, 1)), (238, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, -1)), (1, (0, -1, 1, 0, 0)), (-1, (0, 0, -1, -1, 0)), (1, (0, 0, -1, -1, 1)), (238, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, -1)), (7, (0, 0, 0, -1, 0)), (291, (0, 0, 0, -1, 1)), (9713, (0, 0, 0, 0, 0)), (291, (0, 0, 0, 1, -1)), (7, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, 1)), (238, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, -1)), (-1, (0, 0, 1, 1, 0)), (1, (0, 1, -1, 0, 0)), (1, (0, 1, 0, -1, 1)), (238, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, -1)), (-1, (0, 1, 0, 1, 0)), (1, (0, 1, 1, 0, 0)), (8, (1, -1, 0, -1, 0)), (8, (1, 0, -1, -1, 0)), (128, (1, 0, 0, -1, 0)), (1, (1, 0, 0, -1, 1)), (9, (1, 0, 0, 0, -1)), (195, (1, 0, 0, 0, 0)), (1, (1, 0, 0, 1, -1)), (10, (1, 0, 1, 0, 0)), (10, (1, 1, 0, 0, 0))]
def GapCase2CertRow6 : CertRow := ([(2, (1, 0, 0, -1, 0), (-1, 0, -1, 0, 0)), (2, (1, 0, 0, -1, 0), (-1, -1, 0, 0, 0))], [(582, (0, 0, 0, 1, -1)), (248, (1, 0, 0, -1, 0)), (18, (1, 0, 0, 0, -1)), (2, (0, 0, -1, -1, 1)), (476, (0, 0, -1, 0, 0)), (2, (0, 0, -1, 1, -1)), (16, (1, 0, -1, -1, 0)), (2, (0, -1, 1, 0, 0)), (2, (0, -1, 0, -1, 1)), (476, (0, -1, 0, 0, 0)), (2, (0, -1, 0, 1, -1)), (16, (1, -1, 0, -1, 0)), (2, (0, -1, -1, 0, 0)), (2, (-1, 0, 0, -1, 1)), (390, (-1, 0, 0, 0, 0)), (2, (-1, 0, 0, 1, -1)), (14, (0, 0, 0, -1, 0)), (16, (-1, 0, -1, 0, 0)), (16, (-1, -1, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase2CompRow6 :
    normGapLP GapCase2Row6 = normGapLP (compLP GapCase2CertRow6.1 GapCase2CertRow6.2) := by decide +kernel

def GapCase2Row7 : LPoly := [(1, (-1, -1, -1, 0, 0)), (34, (-1, -1, 0, 0, 0)), (34, (-1, 0, -1, 0, 0)), (6, (-1, 0, 0, -1, 1)), (255, (-1, 0, 0, 0, 0)), (28, (-1, 0, 0, 0, 1)), (6, (-1, 0, 0, 1, -1)), (148, (-1, 0, 0, 1, 0)), (1, (-1, 0, 1, 0, 1)), (22, (-1, 0, 1, 1, 0)), (1, (-1, 1, 0, 0, 1)), (22, (-1, 1, 0, 1, 0)), (1, (-1, 1, 1, 1, 0)), (1, (0, -1, -1, -1, 0)), (7, (0, -1, -1, 0, 0)), (-5, (0, -1, 0, -1, 0)), (8, (0, -1, 0, -1, 1)), (330, (0, -1, 0, 0, 0)), (8, (0, -1, 0, 1, -1)), (7, (0, -1, 1, 0, 0)), (-5, (0, 0, -1, -1, 0)), (8, (0, 0, -1, -1, 1)), (330, (0, 0, -1, 0, 0)), (8, (0, 0, -1, 1, -1)), (17, (0, 0, 0, -1, 0)), (435, (0, 0, 0, -1, 1)), (1, (0, 0, 0, 0, -1)), (6484, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 1)), (435, (0, 0, 0, 1, -1)), (17, (0, 0, 0, 1, 0)), (8, (0, 0, 1, -1, 1)), (330, (0, 0, 1, 0, 0)), (8, (0, 0, 1, 1, -1)), (-5, (0, 0, 1, 1, 0)), (7, (0, 1, -1, 0, 0)), (8, (0, 1, 0, -1, 1)), (330, (0, 1, 0, 0, 0)), (8, (0, 1, 0, 1, -1)), (-5, (0, 1, 0, 1, 0)), (7, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 1, 0)), (1, (1, -1, -1, -1, 0)), (22, (1, -1, 0, -1, 0)), (1, (1, -1, 0, 0, -1)), (22, (1, 0, -1, -1, 0)), (1, (1, 0, -1, 0, -1)), (148, (1, 0, 0, -1, 0)), (6, (1, 0, 0, -1, 1)), (28, (1, 0, 0, 0, -1)), (255, (1, 0, 0, 0, 0)), (6, (1, 0, 0, 1, -1)), (34, (1, 0, 1, 0, 0)), (34, (1, 1, 0, 0, 0)), (1, (1, 1, 1, 0, 0))]
def GapCase2CertRow7 : CertRow := ([(10, (1, 0, 0, -1, 0), (-1, 0, -1, 0, 0)), (10, (1, 0, 0, -1, 0), (-1, -1, 0, 0, 0))], [(870, (0, 0, 0, 1, -1)), (256, (1, 0, 0, -1, 0)), (56, (1, 0, 0, 0, -1)), (16, (0, 0, -1, -1, 1)), (660, (0, 0, -1, 0, 0)), (16, (0, 0, -1, 1, -1)), (44, (1, 0, -1, -1, 0)), (2, (1, 0, -1, 0, -1)), (14, (0, -1, 1, 0, 0)), (16, (0, -1, 0, -1, 1)), (660, (0, -1, 0, 0, 0)), (16, (0, -1, 0, 1, -1)), (44, (1, -1, 0, -1, 0)), (2, (1, -1, 0, 0, -1)), (14, (0, -1, -1, 0, 0)), (2, (1, -1, -1, -1, 0)), (12, (-1, 0, 0, -1, 1)), (510, (-1, 0, 0, 0, 0)), (12, (-1, 0, 0, 1, -1)), (34, (0, 0, 0, -1, 0)), (2, (0, 0, 0, 0, -1)), (48, (-1, 0, -1, 0, 0)), (48, (-1, -1, 0, 0, 0)), (2, (-1, -1, -1, 0, 0)), (2, (0, -1, -1, -1, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase2CompRow7 :
    normGapLP GapCase2Row7 = normGapLP (compLP GapCase2CertRow7.1 GapCase2CertRow7.2) := by decide +kernel

def GapCase2Row8 : LPoly := [(6, (-1, -1, -1, 0, 0)), (1, (-1, -1, 0, -1, 1)), (46, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 1, -1)), (1, (-1, 0, -1, -1, 1)), (46, (-1, 0, -1, 0, 0)), (1, (-1, 0, -1, 1, -1)), (11, (-1, 0, 0, -1, 1)), (156, (-1, 0, 0, 0, 0)), (35, (-1, 0, 0, 0, 1)), (11, (-1, 0, 0, 1, -1)), (81, (-1, 0, 0, 1, 0)), (5, (-1, 0, 1, 0, 1)), (24, (-1, 0, 1, 1, 0)), (5, (-1, 1, 0, 0, 1)), (24, (-1, 1, 0, 1, 0)), (4, (-1, 1, 1, 1, 0)), (4, (0, -1, -1, -1, 0)), (15, (0, -1, -1, 0, 0)), (-7, (0, -1, 0, -1, 0)), (19, (0, -1, 0, -1, 1)), (-1, (0, -1, 0, 0, -1)), (215, (0, -1, 0, 0, 0)), (19, (0, -1, 0, 1, -1)), (15, (0, -1, 1, 0, 0)), (-7, (0, 0, -1, -1, 0)), (19, (0, 0, -1, -1, 1)), (-1, (0, 0, -1, 0, -1)), (215, (0, 0, -1, 0, 0)), (19, (0, 0, -1, 1, -1)), (16, (0, 0, 0, -1, 0)), (305, (0, 0, 0, -1, 1)), (4, (0, 0, 0, 0, -1)), (2201, (0, 0, 0, 0, 0)), (4, (0, 0, 0, 0, 1)), (305, (0, 0, 0, 1, -1)), (16, (0, 0, 0, 1, 0)), (19, (0, 0, 1, -1, 1)), (215, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 0, 1)), (19, (0, 0, 1, 1, -1)), (-7, (0, 0, 1, 1, 0)), (15, (0, 1, -1, 0, 0)), (19, (0, 1, 0, -1, 1)), (215, (0, 1, 0, 0, 0)), (-1, (0, 1, 0, 0, 1)), (19, (0, 1, 0, 1, -1)), (-7, (0, 1, 0, 1, 0)), (15, (0, 1, 1, 0, 0)), (4, (0, 1, 1, 1, 0)), (4, (1, -1, -1, -1, 0)), (24, (1, -1, 0, -1, 0)), (5, (1, -1, 0, 0, -1)), (24, (1, 0, -1, -1, 0)), (5, (1, 0, -1, 0, -1)), (81, (1, 0, 0, -1, 0)), (11, (1, 0, 0, -1, 1)), (35, (1, 0, 0, 0, -1)), (156, (1, 0, 0, 0, 0)), (11, (1, 0, 0, 1, -1)), (1, (1, 0, 1, -1, 1)), (46, (1, 0, 1, 0, 0)), (1, (1, 0, 1, 1, -1)), (1, (1, 1, 0, -1, 1)), (46, (1, 1, 0, 0, 0)), (1, (1, 1, 0, 1, -1)), (6, (1, 1, 1, 0, 0))]
def GapCase2CertRow8 : CertRow := ([(14, (0, 0, -1, 0, 0), (0, 0, 0, -1, 0)), (2, (1, 0, -1, 0, -1), (-1, 0, 0, 0, 0)), (10, (1, 0, 0, -1, 0), (-1, -1, 0, 0, 0)), (4, (0, -1, 0, -1, 1), (0, 0, 0, 0, -1)), (2, (0, -1, 0, 1, -1), (0, 0, 0, -1, 0))], [(610, (0, 0, 0, 1, -1)), (142, (1, 0, 0, -1, 0)), (70, (1, 0, 0, 0, -1)), (38, (0, 0, -1, -1, 1)), (402, (0, 0, -1, 0, 0)), (38, (0, 0, -1, 1, -1)), (48, (1, 0, -1, -1, 0)), (6, (1, 0, -1, 0, -1)), (30, (0, -1, 1, 0, 0)), (30, (0, -1, 0, -1, 1)), (430, (0, -1, 0, 0, 0)), (34, (0, -1, 0, 1, -1)), (48, (1, -1, 0, -1, 0)), (10, (1, -1, 0, 0, -1)), (30, (0, -1, -1, 0, 0)), (8, (1, -1, -1, -1, 0)), (22, (-1, 0, 0, -1, 1)), (308, (-1, 0, 0, 0, 0)), (22, (-1, 0, 0, 1, -1)), (2, (-1, 0, -1, -1, 1)), (92, (-1, 0, -1, 0, 0)), (2, (-1, 0, -1, 1, -1)), (2, (-1, -1, 0, -1, 1)), (72, (-1, -1, 0, 0, 0)), (2, (-1, -1, 0, 1, -1)), (12, (-1, -1, -1, 0, 0)), (8, (0, -1, -1, -1, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase2CompRow8 :
    normGapLP GapCase2Row8 = normGapLP (compLP GapCase2CertRow8.1 GapCase2CertRow8.2) := by decide +kernel

def GapCase2Row9 : LPoly := [(9, (-1, -1, -1, 0, 0)), (3, (-1, -1, 0, -1, 1)), (21, (-1, -1, 0, 0, 0)), (3, (-1, -1, 0, 1, -1)), (3, (-1, 0, -1, -1, 1)), (21, (-1, 0, -1, 0, 0)), (3, (-1, 0, -1, 1, -1)), (6, (-1, 0, 0, -1, 1)), (37, (-1, 0, 0, 0, 0)), (15, (-1, 0, 0, 0, 1)), (6, (-1, 0, 0, 1, -1)), (18, (-1, 0, 0, 1, 0)), (6, (-1, 0, 1, 0, 1)), (9, (-1, 0, 1, 1, 0)), (6, (-1, 1, 0, 0, 1)), (9, (-1, 1, 0, 1, 0)), (1, (-1, 1, 1, 0, 1)), (4, (-1, 1, 1, 1, 0)), (4, (0, -1, -1, -1, 0)), (1, (0, -1, -1, -1, 1)), (1, (0, -1, -1, 0, -1)), (11, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 1, -1)), (-2, (0, -1, 0, -1, 0)), (14, (0, -1, 0, -1, 1)), (-2, (0, -1, 0, 0, -1)), (55, (0, -1, 0, 0, 0)), (14, (0, -1, 0, 1, -1)), (1, (0, -1, 1, -1, 1)), (11, (0, -1, 1, 0, 0)), (1, (0, -1, 1, 1, -1)), (-2, (0, 0, -1, -1, 0)), (14, (0, 0, -1, -1, 1)), (-2, (0, 0, -1, 0, -1)), (55, (0, 0, -1, 0, 0)), (14, (0, 0, -1, 1, -1)), (4, (0, 0, 0, -1, 0)), (82, (0, 0, 0, -1, 1)), (4, (0, 0, 0, 0, -1)), (308, (0, 0, 0, 0, 0)), (4, (0, 0, 0, 0, 1)), (82, (0, 0, 0, 1, -1)), (4, (0, 0, 0, 1, 0)), (14, (0, 0, 1, -1, 1)), (55, (0, 0, 1, 0, 0)), (-2, (0, 0, 1, 0, 1)), (14, (0, 0, 1, 1, -1)), (-2, (0, 0, 1, 1, 0)), (1, (0, 1, -1, -1, 1)), (11, (0, 1, -1, 0, 0)), (1, (0, 1, -1, 1, -1)), (14, (0, 1, 0, -1, 1)), (55, (0, 1, 0, 0, 0)), (-2, (0, 1, 0, 0, 1)), (14, (0, 1, 0, 1, -1)), (-2, (0, 1, 0, 1, 0)), (1, (0, 1, 1, -1, 1)), (11, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 0, 1)), (1, (0, 1, 1, 1, -1)), (4, (0, 1, 1, 1, 0)), (4, (1, -1, -1, -1, 0)), (1, (1, -1, -1, 0, -1)), (9, (1, -1, 0, -1, 0)), (6, (1, -1, 0, 0, -1)), (9, (1, 0, -1, -1, 0)), (6, (1, 0, -1, 0, -1)), (18, (1, 0, 0, -1, 0)), (6, (1, 0, 0, -1, 1)), (15, (1, 0, 0, 0, -1)), (37, (1, 0, 0, 0, 0)), (6, (1, 0, 0, 1, -1)), (3, (1, 0, 1, -1, 1)), (21, (1, 0, 1, 0, 0)), (3, (1, 0, 1, 1, -1)), (3, (1, 1, 0, -1, 1)), (21, (1, 1, 0, 0, 0)), (3, (1, 1, 0, 1, -1)), (9, (1, 1, 1, 0, 0))]
def GapCase2CertRow9 : CertRow := ([(4, (0, 0, -1, -1, 1), (0, 0, 0, 0, -1)), (4, (1, 0, -1, 0, -1), (-1, 0, 0, 0, 0)), (4, (0, -1, 0, 0, 0), (0, 0, 0, -1, 0)), (4, (0, 0, 1, 1, -1), (0, -1, -1, -1, 0))], [(164, (0, 0, 0, 1, -1)), (36, (1, 0, 0, -1, 0)), (30, (1, 0, 0, 0, -1)), (12, (0, 0, -1, -1, 1)), (110, (0, 0, -1, 0, 0)), (28, (0, 0, -1, 1, -1)), (18, (1, 0, -1, -1, 0)), (4, (1, 0, -1, 0, -1)), (2, (0, -1, 1, -1, 1)), (22, (0, -1, 1, 0, 0)), (2, (0, -1, 1, 1, -1)), (28, (0, -1, 0, -1, 1)), (102, (0, -1, 0, 0, 0)), (28, (0, -1, 0, 1, -1)), (18, (1, -1, 0, -1, 0)), (12, (1, -1, 0, 0, -1)), (2, (0, -1, -1, -1, 1)), (22, (0, -1, -1, 0, 0)), (2, (0, -1, -1, 1, -1)), (8, (1, -1, -1, -1, 0)), (2, (1, -1, -1, 0, -1)), (12, (-1, 0, 0, -1, 1)), (66, (-1, 0, 0, 0, 0)), (12, (-1, 0, 0, 1, -1)), (6, (-1, 0, -1, -1, 1)), (42, (-1, 0, -1, 0, 0)), (6, (-1, 0, -1, 1, -1)), (6, (-1, -1, 0, -1, 1)), (42, (-1, -1, 0, 0, 0)), (6, (-1, -1, 0, 1, -1)), (18, (-1, -1, -1, 0, 0)), (2, (0, -1, -1, 0, -1))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase2CompRow9 :
    normGapLP GapCase2Row9 = normGapLP (compLP GapCase2CertRow9.1 GapCase2CertRow9.2) := by decide +kernel

def GapCase2Row10 : LPoly := [(1, (-1, -1, -1, -1, 1)), (2, (-1, -1, -1, 0, 0)), (1, (-1, -1, -1, 1, -1)), (1, (-1, -1, 0, -1, 1)), (2, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 1, -1)), (1, (-1, 0, -1, -1, 1)), (2, (-1, 0, -1, 0, 0)), (1, (-1, 0, -1, 1, -1)), (1, (-1, 0, 0, -1, 1)), (2, (-1, 0, 0, 0, 0)), (1, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, -1)), (1, (-1, 0, 0, 1, 0)), (1, (-1, 0, 1, 0, 1)), (1, (-1, 0, 1, 1, 0)), (1, (-1, 1, 0, 0, 1)), (1, (-1, 1, 0, 1, 0)), (1, (-1, 1, 1, 0, 1)), (1, (-1, 1, 1, 1, 0)), (1, (0, -1, -1, -1, 0)), (1, (0, -1, -1, -1, 1)), (1, (0, -1, -1, 0, -1)), (2, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 1, -1)), (2, (0, -1, 0, -1, 1)), (4, (0, -1, 0, 0, 0)), (2, (0, -1, 0, 1, -1)), (1, (0, -1, 1, -1, 1)), (2, (0, -1, 1, 0, 0)), (1, (0, -1, 1, 1, -1)), (2, (0, 0, -1, -1, 1)), (4, (0, 0, -1, 0, 0)), (2, (0, 0, -1, 1, -1)), (5, (0, 0, 0, -1, 1)), (11, (0, 0, 0, 0, 0)), (5, (0, 0, 0, 1, -1)), (2, (0, 0, 1, -1, 1)), (4, (0, 0, 1, 0, 0)), (2, (0, 0, 1, 1, -1)), (1, (0, 1, -1, -1, 1)), (2, (0, 1, -1, 0, 0)), (1, (0, 1, -1, 1, -1)), (2, (0, 1, 0, -1, 1)), (4, (0, 1, 0, 0, 0)), (2, (0, 1, 0, 1, -1)), (1, (0, 1, 1, -1, 1)), (2, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 0, 1)), (1, (0, 1, 1, 1, -1)), (1, (0, 1, 1, 1, 0)), (1, (1, -1, -1, -1, 0)), (1, (1, -1, -1, 0, -1)), (1, (1, -1, 0, -1, 0)), (1, (1, -1, 0, 0, -1)), (1, (1, 0, -1, -1, 0)), (1, (1, 0, -1, 0, -1)), (1, (1, 0, 0, -1, 0)), (1, (1, 0, 0, -1, 1)), (1, (1, 0, 0, 0, -1)), (2, (1, 0, 0, 0, 0)), (1, (1, 0, 0, 1, -1)), (1, (1, 0, 1, -1, 1)), (2, (1, 0, 1, 0, 0)), (1, (1, 0, 1, 1, -1)), (1, (1, 1, 0, -1, 1)), (2, (1, 1, 0, 0, 0)), (1, (1, 1, 0, 1, -1)), (1, (1, 1, 1, -1, 1)), (2, (1, 1, 1, 0, 0)), (1, (1, 1, 1, 1, -1))]
def GapCase2CertRow10 : CertRow := ([], [(10, (0, 0, 0, 1, -1)), (2, (1, 0, 0, -1, 0)), (2, (1, 0, 0, 0, -1)), (4, (0, 0, -1, -1, 1)), (8, (0, 0, -1, 0, 0)), (4, (0, 0, -1, 1, -1)), (2, (1, 0, -1, -1, 0)), (2, (1, 0, -1, 0, -1)), (2, (0, -1, 1, -1, 1)), (4, (0, -1, 1, 0, 0)), (2, (0, -1, 1, 1, -1)), (4, (0, -1, 0, -1, 1)), (8, (0, -1, 0, 0, 0)), (4, (0, -1, 0, 1, -1)), (2, (1, -1, 0, -1, 0)), (2, (1, -1, 0, 0, -1)), (2, (0, -1, -1, -1, 1)), (4, (0, -1, -1, 0, 0)), (2, (0, -1, -1, 1, -1)), (2, (1, -1, -1, -1, 0)), (2, (1, -1, -1, 0, -1)), (2, (-1, 0, 0, -1, 1)), (4, (-1, 0, 0, 0, 0)), (2, (-1, 0, 0, 1, -1)), (2, (-1, 0, -1, -1, 1)), (4, (-1, 0, -1, 0, 0)), (2, (-1, 0, -1, 1, -1)), (2, (-1, -1, 0, -1, 1)), (4, (-1, -1, 0, 0, 0)), (2, (-1, -1, 0, 1, -1)), (2, (-1, -1, -1, -1, 1)), (4, (-1, -1, -1, 0, 0)), (2, (-1, -1, -1, 1, -1)), (2, (0, -1, -1, -1, 0)), (2, (0, -1, -1, 0, -1))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase2CompRow10 :
    normGapLP GapCase2Row10 = normGapLP (compLP GapCase2CertRow10.1 GapCase2CertRow10.2) := by decide +kernel

def GapCase2UP : UPoly := [(0, GapCase2Row0), (1, GapCase2Row1), (2, GapCase2Row2), (3, GapCase2Row3), (4, GapCase2Row4), (5, GapCase2Row5), (6, GapCase2Row6), (7, GapCase2Row7), (8, GapCase2Row8), (9, GapCase2Row9), (10, GapCase2Row10)]
def GapCase2Cert : List CertRow := [GapCase2CertRow0, GapCase2CertRow1, GapCase2CertRow2, GapCase2CertRow3, GapCase2CertRow4, GapCase2CertRow5, GapCase2CertRow6, GapCase2CertRow7, GapCase2CertRow8, GapCase2CertRow9, GapCase2CertRow10]

lemma GapCase2CompEq : normUP GapCase2UP = normCert GapCase2Cert := by
  change [normGapLP GapCase2Row0, normGapLP GapCase2Row1, normGapLP GapCase2Row2, normGapLP GapCase2Row3, normGapLP GapCase2Row4, normGapLP GapCase2Row5, normGapLP GapCase2Row6, normGapLP GapCase2Row7, normGapLP GapCase2Row8, normGapLP GapCase2Row9, normGapLP GapCase2Row10] =
    [normGapLP (compLP GapCase2CertRow0.1 GapCase2CertRow0.2), normGapLP (compLP GapCase2CertRow1.1 GapCase2CertRow1.2), normGapLP (compLP GapCase2CertRow2.1 GapCase2CertRow2.2), normGapLP (compLP GapCase2CertRow3.1 GapCase2CertRow3.2), normGapLP (compLP GapCase2CertRow4.1 GapCase2CertRow4.2), normGapLP (compLP GapCase2CertRow5.1 GapCase2CertRow5.2), normGapLP (compLP GapCase2CertRow6.1 GapCase2CertRow6.2), normGapLP (compLP GapCase2CertRow7.1 GapCase2CertRow7.2), normGapLP (compLP GapCase2CertRow8.1 GapCase2CertRow8.2), normGapLP (compLP GapCase2CertRow9.1 GapCase2CertRow9.2), normGapLP (compLP GapCase2CertRow10.1 GapCase2CertRow10.2)]
  rw [GapCase2CompRow0, GapCase2CompRow1, GapCase2CompRow2, GapCase2CompRow3, GapCase2CompRow4, GapCase2CompRow5, GapCase2CompRow6, GapCase2CompRow7, GapCase2CompRow8, GapCase2CompRow9, GapCase2CompRow10]

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

def GapCase3Row0 : LPoly := [(1, (0, 0, 0, 0, 0))]
def GapCase3CertRow0 : CertRow := ([], [])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase3CompRow0 :
    normGapLP GapCase3Row0 = normGapLP (compLP GapCase3CertRow0.1 GapCase3CertRow0.2) := by decide +kernel

def GapCase3Row1 : LPoly := [(24, (0, 0, 0, 0, 0))]
def GapCase3CertRow1 : CertRow := ([], [])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase3CompRow1 :
    normGapLP GapCase3Row1 = normGapLP (compLP GapCase3CertRow1.1 GapCase3CertRow1.2) := by decide +kernel

def GapCase3Row2 : LPoly := [(240, (0, 0, 0, 0, 0))]
def GapCase3CertRow2 : CertRow := ([], [])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase3CompRow2 :
    normGapLP GapCase3Row2 = normGapLP (compLP GapCase3CertRow2.1 GapCase3CertRow2.2) := by decide +kernel

def GapCase3Row3 : LPoly := [(1, (-1, 0, 0, 0, 0)), (1, (-1, 0, 1, 0, 0)), (1, (0, -1, 0, 0, 0)), (1, (0, 0, -1, 0, 1)), (1, (0, 0, 0, -1, 0)), (1304, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, -1)), (1, (0, 1, 0, 0, 0)), (1, (1, 0, -1, 0, 0)), (1, (1, 0, 0, 0, 0))]
def GapCase3CertRow3 : CertRow := ([], [(2, (0, 0, 1, 0, -1)), (2, (0, 0, 0, -1, 0)), (2, (1, 0, -1, 0, 0)), (2, (0, -1, 0, 0, 0)), (2, (-1, 0, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase3CompRow3 :
    normGapLP GapCase3Row3 = normGapLP (compLP GapCase3CertRow3.1 GapCase3CertRow3.2) := by decide +kernel

def GapCase3Row4 : LPoly := [(15, (-1, 0, 0, 0, 0)), (12, (-1, 0, 1, 0, 0)), (15, (0, -1, 0, 0, 0)), (15, (0, 0, -1, 0, 1)), (15, (0, 0, 0, -1, 0)), (4206, (0, 0, 0, 0, 0)), (15, (0, 0, 0, 1, 0)), (15, (0, 0, 1, 0, -1)), (15, (0, 1, 0, 0, 0)), (12, (1, 0, -1, 0, 0)), (15, (1, 0, 0, 0, 0))]
def GapCase3CertRow4 : CertRow := ([], [(30, (0, 0, 1, 0, -1)), (30, (0, 0, 0, -1, 0)), (24, (1, 0, -1, 0, 0)), (30, (0, -1, 0, 0, 0)), (30, (-1, 0, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase3CompRow4 :
    normGapLP GapCase3Row4 = normGapLP (compLP GapCase3CertRow4.1 GapCase3CertRow4.2) := by decide +kernel

def GapCase3Row5 : LPoly := [(1, (-1, -1, 0, 0, 0)), (86, (-1, 0, 0, 0, 0)), (1, (-1, 0, 0, 0, 1)), (56, (-1, 0, 1, 0, 0)), (1, (-1, 0, 1, 1, 0)), (1, (-1, 1, 1, 0, 0)), (86, (0, -1, 0, 0, 0)), (1, (0, 0, -1, 0, 0)), (86, (0, 0, -1, 0, 1)), (1, (0, 0, -1, 1, 1)), (86, (0, 0, 0, -1, 0)), (8254, (0, 0, 0, 0, 0)), (86, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, -1)), (86, (0, 0, 1, 0, -1)), (1, (0, 0, 1, 0, 0)), (86, (0, 1, 0, 0, 0)), (1, (1, -1, -1, 0, 0)), (1, (1, 0, -1, -1, 0)), (56, (1, 0, -1, 0, 0)), (1, (1, 0, 0, 0, -1)), (86, (1, 0, 0, 0, 0)), (1, (1, 1, 0, 0, 0))]
def GapCase3CertRow5 : CertRow := ([], [(172, (0, 0, 1, 0, -1)), (172, (0, 0, 0, -1, 0)), (2, (0, 0, 1, -1, -1)), (112, (1, 0, -1, 0, 0)), (2, (1, 0, 0, 0, -1)), (2, (1, 0, -1, -1, 0)), (172, (0, -1, 0, 0, 0)), (2, (1, -1, -1, 0, 0)), (172, (-1, 0, 0, 0, 0)), (2, (0, 0, -1, 0, 0)), (2, (-1, -1, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase3CompRow5 :
    normGapLP GapCase3Row5 = normGapLP (compLP GapCase3CertRow5.1 GapCase3CertRow5.2) := by decide +kernel

def GapCase3Row6 : LPoly := [(11, (-1, -1, 0, 0, 0)), (1, (-1, 0, -1, 0, 1)), (1, (-1, 0, 0, -1, 0)), (239, (-1, 0, 0, 0, 0)), (8, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 0)), (-1, (-1, 0, 0, 1, 1)), (1, (-1, 0, 1, 0, -1)), (128, (-1, 0, 1, 0, 0)), (8, (-1, 0, 1, 1, 0)), (8, (-1, 1, 1, 0, 0)), (-1, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 0, 1)), (1, (0, -1, 0, -1, 0)), (239, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, 0)), (1, (0, -1, 1, 0, -1)), (8, (0, 0, -1, 0, 0)), (239, (0, 0, -1, 0, 1)), (11, (0, 0, -1, 1, 1)), (239, (0, 0, 0, -1, 0)), (9697, (0, 0, 0, 0, 0)), (239, (0, 0, 0, 1, 0)), (11, (0, 0, 1, -1, -1)), (239, (0, 0, 1, 0, -1)), (8, (0, 0, 1, 0, 0)), (1, (0, 1, -1, 0, 1)), (1, (0, 1, 0, -1, 0)), (239, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, 0)), (1, (0, 1, 1, 0, -1)), (-1, (0, 1, 1, 0, 0)), (8, (1, -1, -1, 0, 0)), (8, (1, 0, -1, -1, 0)), (128, (1, 0, -1, 0, 0)), (1, (1, 0, -1, 0, 1)), (-1, (1, 0, 0, -1, -1)), (1, (1, 0, 0, -1, 0)), (8, (1, 0, 0, 0, -1)), (239, (1, 0, 0, 0, 0)), (1, (1, 0, 0, 1, 0)), (1, (1, 0, 1, 0, -1)), (11, (1, 1, 0, 0, 0))]
def GapCase3CertRow6 : CertRow := ([(2, (0, 0, 1, 0, -1), (1, 0, -1, -1, 0)), (2, (1, 0, -1, 0, 0), (-1, -1, 0, 0, 0))], [(474, (0, 0, 1, 0, -1)), (478, (0, 0, 0, -1, 0)), (22, (0, 0, 1, -1, -1)), (252, (1, 0, -1, 0, 0)), (16, (1, 0, 0, 0, -1)), (12, (1, 0, -1, -1, 0)), (2, (0, -1, 0, 1, 0)), (2, (0, -1, -1, 0, 1)), (478, (0, -1, 0, 0, 0)), (2, (0, -1, 1, 0, -1)), (2, (0, -1, 0, -1, 0)), (16, (1, -1, -1, 0, 0)), (2, (-1, 0, 0, 1, 0)), (2, (-1, 0, -1, 0, 1)), (478, (-1, 0, 0, 0, 0)), (2, (-1, 0, 1, 0, -1)), (2, (-1, 0, 0, -1, 0)), (16, (0, 0, -1, 0, 0)), (18, (-1, -1, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase3CompRow6 :
    normGapLP GapCase3Row6 = normGapLP (compLP GapCase3CertRow6.1 GapCase3CertRow6.2) := by decide +kernel

def GapCase3Row7 : LPoly := [(41, (-1, -1, 0, 0, 0)), (6, (-1, 0, -1, 0, 1)), (7, (-1, 0, 0, -1, 0)), (334, (-1, 0, 0, 0, 0)), (22, (-1, 0, 0, 0, 1)), (7, (-1, 0, 0, 1, 0)), (-6, (-1, 0, 0, 1, 1)), (6, (-1, 0, 1, 0, -1)), (148, (-1, 0, 1, 0, 0)), (22, (-1, 0, 1, 1, 0)), (1, (-1, 1, 0, 0, 1)), (22, (-1, 1, 1, 0, 0)), (1, (-1, 1, 1, 1, 0)), (-6, (0, -1, -1, 0, 0)), (7, (0, -1, -1, 0, 1)), (6, (0, -1, 0, -1, 0)), (334, (0, -1, 0, 0, 0)), (6, (0, -1, 0, 1, 0)), (7, (0, -1, 1, 0, -1)), (1, (0, 0, -1, -1, 0)), (22, (0, 0, -1, 0, 0)), (334, (0, 0, -1, 0, 1)), (41, (0, 0, -1, 1, 1)), (334, (0, 0, 0, -1, 0)), (1, (0, 0, 0, 0, -1)), (6438, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 1)), (334, (0, 0, 0, 1, 0)), (41, (0, 0, 1, -1, -1)), (334, (0, 0, 1, 0, -1)), (22, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0)), (7, (0, 1, -1, 0, 1)), (6, (0, 1, 0, -1, 0)), (334, (0, 1, 0, 0, 0)), (6, (0, 1, 0, 1, 0)), (7, (0, 1, 1, 0, -1)), (-6, (0, 1, 1, 0, 0)), (1, (1, -1, -1, -1, 0)), (22, (1, -1, -1, 0, 0)), (1, (1, -1, 0, 0, -1)), (22, (1, 0, -1, -1, 0)), (148, (1, 0, -1, 0, 0)), (6, (1, 0, -1, 0, 1)), (-6, (1, 0, 0, -1, -1)), (7, (1, 0, 0, -1, 0)), (22, (1, 0, 0, 0, -1)), (334, (1, 0, 0, 0, 0)), (7, (1, 0, 0, 1, 0)), (6, (1, 0, 1, 0, -1)), (41, (1, 1, 0, 0, 0))]
def GapCase3CertRow7 : CertRow := ([(12, (0, 0, 1, 0, -1), (1, 0, -1, -1, 0)), (12, (1, 0, -1, 0, 0), (-1, -1, 0, 0, 0))], [(644, (0, 0, 1, 0, -1)), (668, (0, 0, 0, -1, 0)), (82, (0, 0, 1, -1, -1)), (272, (1, 0, -1, 0, 0)), (44, (1, 0, 0, 0, -1)), (20, (1, 0, -1, -1, 0)), (12, (0, -1, 0, 1, 0)), (14, (0, -1, -1, 0, 1)), (668, (0, -1, 0, 0, 0)), (14, (0, -1, 1, 0, -1)), (12, (0, -1, 0, -1, 0)), (44, (1, -1, -1, 0, 0)), (2, (1, -1, 0, 0, -1)), (2, (1, -1, -1, -1, 0)), (14, (-1, 0, 0, 1, 0)), (12, (-1, 0, -1, 0, 1)), (668, (-1, 0, 0, 0, 0)), (12, (-1, 0, 1, 0, -1)), (14, (-1, 0, 0, -1, 0)), (44, (0, 0, -1, 0, 0)), (2, (0, 0, 0, 0, -1)), (2, (0, 0, -1, -1, 0)), (58, (-1, -1, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase3CompRow7 :
    normGapLP GapCase3Row7 = normGapLP (compLP GapCase3CertRow7.1 GapCase3CertRow7.2) := by decide +kernel

def GapCase3Row8 : LPoly := [(1, (-1, -1, -1, 0, 1)), (1, (-1, -1, 0, -1, 0)), (61, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 1, 0)), (1, (-1, -1, 1, 0, -1)), (11, (-1, 0, -1, 0, 1)), (1, (-1, 0, -1, 1, 1)), (15, (-1, 0, 0, -1, 0)), (218, (-1, 0, 0, 0, 0)), (24, (-1, 0, 0, 0, 1)), (15, (-1, 0, 0, 1, 0)), (-10, (-1, 0, 0, 1, 1)), (1, (-1, 0, 1, -1, -1)), (11, (-1, 0, 1, 0, -1)), (80, (-1, 0, 1, 0, 0)), (24, (-1, 0, 1, 1, 0)), (4, (-1, 1, 0, 0, 1)), (-1, (-1, 1, 0, 1, 1)), (24, (-1, 1, 1, 0, 0)), (4, (-1, 1, 1, 1, 0)), (-1, (0, -1, -1, -1, 0)), (-10, (0, -1, -1, 0, 0)), (15, (0, -1, -1, 0, 1)), (1, (0, -1, -1, 1, 1)), (11, (0, -1, 0, -1, 0)), (-1, (0, -1, 0, 0, -1)), (218, (0, -1, 0, 0, 0)), (11, (0, -1, 0, 1, 0)), (1, (0, -1, 1, -1, -1)), (15, (0, -1, 1, 0, -1)), (4, (0, 0, -1, -1, 0)), (24, (0, 0, -1, 0, 0)), (218, (0, 0, -1, 0, 1)), (61, (0, 0, -1, 1, 1)), (-1, (0, 0, 0, -1, -1)), (218, (0, 0, 0, -1, 0)), (4, (0, 0, 0, 0, -1)), (2147, (0, 0, 0, 0, 0)), (4, (0, 0, 0, 0, 1)), (218, (0, 0, 0, 1, 0)), (-1, (0, 0, 0, 1, 1)), (61, (0, 0, 1, -1, -1)), (218, (0, 0, 1, 0, -1)), (24, (0, 0, 1, 0, 0)), (4, (0, 0, 1, 1, 0)), (15, (0, 1, -1, 0, 1)), (1, (0, 1, -1, 1, 1)), (11, (0, 1, 0, -1, 0)), (218, (0, 1, 0, 0, 0)), (-1, (0, 1, 0, 0, 1)), (11, (0, 1, 0, 1, 0)), (1, (0, 1, 1, -1, -1)), (15, (0, 1, 1, 0, -1)), (-10, (0, 1, 1, 0, 0)), (-1, (0, 1, 1, 1, 0)), (4, (1, -1, -1, -1, 0)), (24, (1, -1, -1, 0, 0)), (-1, (1, -1, 0, -1, -1)), (4, (1, -1, 0, 0, -1)), (24, (1, 0, -1, -1, 0)), (80, (1, 0, -1, 0, 0)), (11, (1, 0, -1, 0, 1)), (1, (1, 0, -1, 1, 1)), (-10, (1, 0, 0, -1, -1)), (15, (1, 0, 0, -1, 0)), (24, (1, 0, 0, 0, -1)), (218, (1, 0, 0, 0, 0)), (15, (1, 0, 0, 1, 0)), (1, (1, 0, 1, -1, -1)), (11, (1, 0, 1, 0, -1)), (1, (1, 1, -1, 0, 1)), (1, (1, 1, 0, -1, 0)), (61, (1, 1, 0, 0, 0)), (1, (1, 1, 0, 1, 0)), (1, (1, 1, 1, 0, -1))]
def GapCase3CertRow8 : CertRow := ([(4, (1, 0, 1, 0, -1), (0, 0, -1, -1, 0)), (16, (0, 0, 1, -1, -1), (1, 0, -1, 0, 0)), (2, (0, 0, 1, -1, -1), (1, -1, -1, 0, 0)), (2, (0, 0, 1, -1, -1), (0, 0, -1, 0, 0)), (20, (0, -1, 0, 0, 0), (0, 0, -1, 0, 0)), (2, (1, 0, 0, 0, -1), (-1, -1, 0, 0, 0)), (2, (0, -1, 0, -1, 0), (0, 0, -1, 0, 0))], [(436, (0, 0, 1, 0, -1)), (436, (0, 0, 0, -1, 0)), (82, (0, 0, 1, -1, -1)), (128, (1, 0, -1, 0, 0)), (44, (1, 0, 0, 0, -1)), (48, (1, 0, -1, -1, 0)), (2, (0, -1, -1, 1, 1)), (22, (0, -1, 0, 1, 0)), (30, (0, -1, -1, 0, 1)), (396, (0, -1, 0, 0, 0)), (30, (0, -1, 1, 0, -1)), (18, (0, -1, 0, -1, 0)), (2, (0, -1, 1, -1, -1)), (44, (1, -1, -1, 0, 0)), (8, (1, -1, 0, 0, -1)), (8, (1, -1, -1, -1, 0)), (2, (-1, 0, -1, 1, 1)), (30, (-1, 0, 0, 1, 0)), (14, (-1, 0, -1, 0, 1)), (436, (-1, 0, 0, 0, 0)), (22, (-1, 0, 1, 0, -1)), (30, (-1, 0, 0, -1, 0)), (2, (-1, 0, 1, -1, -1)), (8, (0, 0, 0, 0, -1)), (2, (-1, -1, 0, 1, 0)), (2, (-1, -1, -1, 0, 1)), (118, (-1, -1, 0, 0, 0)), (2, (-1, -1, 1, 0, -1)), (2, (-1, -1, 0, -1, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase3CompRow8 :
    normGapLP GapCase3Row8 = normGapLP (compLP GapCase3CertRow8.1 GapCase3CertRow8.2) := by decide +kernel

def GapCase3Row9 : LPoly := [(3, (-1, -1, -1, 0, 1)), (3, (-1, -1, 0, -1, 0)), (31, (-1, -1, 0, 0, 0)), (3, (-1, -1, 0, 1, 0)), (3, (-1, -1, 1, 0, -1)), (6, (-1, 0, -1, 0, 1)), (3, (-1, 0, -1, 1, 1)), (10, (-1, 0, 0, -1, 0)), (54, (-1, 0, 0, 0, 0)), (8, (-1, 0, 0, 0, 1)), (10, (-1, 0, 0, 1, 0)), (-4, (-1, 0, 0, 1, 1)), (3, (-1, 0, 1, -1, -1)), (6, (-1, 0, 1, 0, -1)), (16, (-1, 0, 1, 0, 0)), (8, (-1, 0, 1, 1, 0)), (4, (-1, 1, 0, 0, 1)), (-2, (-1, 1, 0, 1, 1)), (8, (-1, 1, 1, 0, 0)), (4, (-1, 1, 1, 1, 0)), (-2, (0, -1, -1, -1, 0)), (-4, (0, -1, -1, 0, 0)), (10, (0, -1, -1, 0, 1)), (3, (0, -1, -1, 1, 1)), (1, (0, -1, 0, -1, -1)), (6, (0, -1, 0, -1, 0)), (-2, (0, -1, 0, 0, -1)), (54, (0, -1, 0, 0, 0)), (6, (0, -1, 0, 1, 0)), (3, (0, -1, 1, -1, -1)), (10, (0, -1, 1, 0, -1)), (4, (0, 0, -1, -1, 0)), (8, (0, 0, -1, 0, 0)), (54, (0, 0, -1, 0, 1)), (31, (0, 0, -1, 1, 1)), (-2, (0, 0, 0, -1, -1)), (54, (0, 0, 0, -1, 0)), (4, (0, 0, 0, 0, -1)), (284, (0, 0, 0, 0, 0)), (4, (0, 0, 0, 0, 1)), (54, (0, 0, 0, 1, 0)), (-2, (0, 0, 0, 1, 1)), (31, (0, 0, 1, -1, -1)), (54, (0, 0, 1, 0, -1)), (8, (0, 0, 1, 0, 0)), (4, (0, 0, 1, 1, 0)), (10, (0, 1, -1, 0, 1)), (3, (0, 1, -1, 1, 1)), (6, (0, 1, 0, -1, 0)), (54, (0, 1, 0, 0, 0)), (-2, (0, 1, 0, 0, 1)), (6, (0, 1, 0, 1, 0)), (1, (0, 1, 0, 1, 1)), (3, (0, 1, 1, -1, -1)), (10, (0, 1, 1, 0, -1)), (-4, (0, 1, 1, 0, 0)), (-2, (0, 1, 1, 1, 0)), (4, (1, -1, -1, -1, 0)), (8, (1, -1, -1, 0, 0)), (-2, (1, -1, 0, -1, -1)), (4, (1, -1, 0, 0, -1)), (8, (1, 0, -1, -1, 0)), (16, (1, 0, -1, 0, 0)), (6, (1, 0, -1, 0, 1)), (3, (1, 0, -1, 1, 1)), (-4, (1, 0, 0, -1, -1)), (10, (1, 0, 0, -1, 0)), (8, (1, 0, 0, 0, -1)), (54, (1, 0, 0, 0, 0)), (10, (1, 0, 0, 1, 0)), (3, (1, 0, 1, -1, -1)), (6, (1, 0, 1, 0, -1)), (3, (1, 1, -1, 0, 1)), (3, (1, 1, 0, -1, 0)), (31, (1, 1, 0, 0, 0)), (3, (1, 1, 0, 1, 0)), (3, (1, 1, 1, 0, -1))]
def GapCase3CertRow9 : CertRow := ([(2, (1, 0, 1, -1, -1), (0, 0, -1, 0, 0)), (6, (0, 0, 0, -1, 0), (1, 0, 0, 0, -1)), (2, (1, 0, -1, 0, 0), (0, -1, 1, -1, -1)), (2, (1, 0, 0, 0, -1), (0, -1, 0, -1, 0)), (4, (0, 0, 1, 0, -1), (0, 0, -1, -1, 0)), (6, (1, 0, -1, 0, 0), (-1, -1, 0, 0, 0)), (2, (1, 0, -1, -1, 0), (-1, -1, 0, 1, 0)), (4, (1, -1, -1, 0, 0), (-1, 0, 1, 0, -1)), (4, (1, -1, -1, 0, 0), (-1, 0, 0, -1, 0))], [(100, (0, 0, 1, 0, -1)), (96, (0, 0, 0, -1, 0)), (62, (0, 0, 1, -1, -1)), (16, (1, 0, -1, 0, 0)), (12, (1, 0, -1, -1, 0)), (6, (0, -1, -1, 1, 1)), (12, (0, -1, 0, 1, 0)), (20, (0, -1, -1, 0, 1)), (108, (0, -1, 0, 0, 0)), (20, (0, -1, 1, 0, -1)), (8, (0, -1, 0, -1, 0)), (2, (0, -1, 1, -1, -1)), (8, (1, -1, 0, 0, -1)), (8, (1, -1, -1, -1, 0)), (2, (-1, 0, -1, 1, 1)), (20, (-1, 0, 0, 1, 0)), (12, (-1, 0, -1, 0, 1)), (108, (-1, 0, 0, 0, 0)), (4, (-1, 0, 1, 0, -1)), (12, (-1, 0, 0, -1, 0)), (6, (-1, 0, 1, -1, -1)), (12, (0, 0, -1, 0, 0)), (8, (0, 0, 0, 0, -1)), (2, (-1, -1, 0, 1, 0)), (6, (-1, -1, -1, 0, 1)), (50, (-1, -1, 0, 0, 0)), (6, (-1, -1, 1, 0, -1)), (6, (-1, -1, 0, -1, 0)), (2, (0, -1, 0, -1, -1))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase3CompRow9 :
    normGapLP GapCase3Row9 = normGapLP (compLP GapCase3CertRow9.1 GapCase3CertRow9.2) := by decide +kernel

def GapCase3Row10 : LPoly := [(1, (-1, -1, -1, 0, 1)), (1, (-1, -1, -1, 1, 1)), (1, (-1, -1, 0, -1, 0)), (3, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 1, 0)), (1, (-1, -1, 1, -1, -1)), (1, (-1, -1, 1, 0, -1)), (1, (-1, 0, -1, 0, 1)), (1, (-1, 0, -1, 1, 1)), (1, (-1, 0, 0, -1, 0)), (3, (-1, 0, 0, 0, 0)), (1, (-1, 0, 0, 1, 0)), (1, (-1, 0, 1, -1, -1)), (1, (-1, 0, 1, 0, -1)), (1, (0, -1, -1, 0, 1)), (1, (0, -1, -1, 1, 1)), (1, (0, -1, 0, -1, 0)), (3, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, 0)), (1, (0, -1, 1, -1, -1)), (1, (0, -1, 1, 0, -1)), (3, (0, 0, -1, 0, 1)), (3, (0, 0, -1, 1, 1)), (3, (0, 0, 0, -1, 0)), (9, (0, 0, 0, 0, 0)), (3, (0, 0, 0, 1, 0)), (3, (0, 0, 1, -1, -1)), (3, (0, 0, 1, 0, -1)), (1, (0, 1, -1, 0, 1)), (1, (0, 1, -1, 1, 1)), (1, (0, 1, 0, -1, 0)), (3, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, 0)), (1, (0, 1, 1, -1, -1)), (1, (0, 1, 1, 0, -1)), (1, (1, 0, -1, 0, 1)), (1, (1, 0, -1, 1, 1)), (1, (1, 0, 0, -1, 0)), (3, (1, 0, 0, 0, 0)), (1, (1, 0, 0, 1, 0)), (1, (1, 0, 1, -1, -1)), (1, (1, 0, 1, 0, -1)), (1, (1, 1, -1, 0, 1)), (1, (1, 1, -1, 1, 1)), (1, (1, 1, 0, -1, 0)), (3, (1, 1, 0, 0, 0)), (1, (1, 1, 0, 1, 0)), (1, (1, 1, 1, -1, -1)), (1, (1, 1, 1, 0, -1))]
def GapCase3CertRow10 : CertRow := ([], [(6, (0, 0, 1, 0, -1)), (6, (0, 0, 0, -1, 0)), (6, (0, 0, 1, -1, -1)), (2, (0, -1, -1, 1, 1)), (2, (0, -1, 0, 1, 0)), (2, (0, -1, -1, 0, 1)), (6, (0, -1, 0, 0, 0)), (2, (0, -1, 1, 0, -1)), (2, (0, -1, 0, -1, 0)), (2, (0, -1, 1, -1, -1)), (2, (-1, 0, -1, 1, 1)), (2, (-1, 0, 0, 1, 0)), (2, (-1, 0, -1, 0, 1)), (6, (-1, 0, 0, 0, 0)), (2, (-1, 0, 1, 0, -1)), (2, (-1, 0, 0, -1, 0)), (2, (-1, 0, 1, -1, -1)), (2, (-1, -1, -1, 1, 1)), (2, (-1, -1, 0, 1, 0)), (2, (-1, -1, -1, 0, 1)), (6, (-1, -1, 0, 0, 0)), (2, (-1, -1, 1, 0, -1)), (2, (-1, -1, 0, -1, 0)), (2, (-1, -1, 1, -1, -1))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma GapCase3CompRow10 :
    normGapLP GapCase3Row10 = normGapLP (compLP GapCase3CertRow10.1 GapCase3CertRow10.2) := by decide +kernel

def GapCase3UP : UPoly := [(0, GapCase3Row0), (1, GapCase3Row1), (2, GapCase3Row2), (3, GapCase3Row3), (4, GapCase3Row4), (5, GapCase3Row5), (6, GapCase3Row6), (7, GapCase3Row7), (8, GapCase3Row8), (9, GapCase3Row9), (10, GapCase3Row10)]
def GapCase3Cert : List CertRow := [GapCase3CertRow0, GapCase3CertRow1, GapCase3CertRow2, GapCase3CertRow3, GapCase3CertRow4, GapCase3CertRow5, GapCase3CertRow6, GapCase3CertRow7, GapCase3CertRow8, GapCase3CertRow9, GapCase3CertRow10]

lemma GapCase3CompEq : normUP GapCase3UP = normCert GapCase3Cert := by
  change [normGapLP GapCase3Row0, normGapLP GapCase3Row1, normGapLP GapCase3Row2, normGapLP GapCase3Row3, normGapLP GapCase3Row4, normGapLP GapCase3Row5, normGapLP GapCase3Row6, normGapLP GapCase3Row7, normGapLP GapCase3Row8, normGapLP GapCase3Row9, normGapLP GapCase3Row10] =
    [normGapLP (compLP GapCase3CertRow0.1 GapCase3CertRow0.2), normGapLP (compLP GapCase3CertRow1.1 GapCase3CertRow1.2), normGapLP (compLP GapCase3CertRow2.1 GapCase3CertRow2.2), normGapLP (compLP GapCase3CertRow3.1 GapCase3CertRow3.2), normGapLP (compLP GapCase3CertRow4.1 GapCase3CertRow4.2), normGapLP (compLP GapCase3CertRow5.1 GapCase3CertRow5.2), normGapLP (compLP GapCase3CertRow6.1 GapCase3CertRow6.2), normGapLP (compLP GapCase3CertRow7.1 GapCase3CertRow7.2), normGapLP (compLP GapCase3CertRow8.1 GapCase3CertRow8.2), normGapLP (compLP GapCase3CertRow9.1 GapCase3CertRow9.2), normGapLP (compLP GapCase3CertRow10.1 GapCase3CertRow10.2)]
  rw [GapCase3CompRow0, GapCase3CompRow1, GapCase3CompRow2, GapCase3CompRow3, GapCase3CompRow4, GapCase3CompRow5, GapCase3CompRow6, GapCase3CompRow7, GapCase3CompRow8, GapCase3CompRow9, GapCase3CompRow10]

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

open scoped BigOperators Matrix ComplexConjugate

def Case0M (i k : Fin 10) : Entry :=
  match i.val, k.val with
  | 0, 0 => Entry.diag 2
  | 0, 1 => Entry.off (0, 0, 0, 0, 0)
  | 0, 4 => Entry.off (0, 0, 0, 0, 0)
  | 0, 5 => Entry.off (0, 0, 0, 0, 0)
  | 1, 0 => Entry.off (0, 0, 0, 0, 0)
  | 1, 1 => Entry.diag 3
  | 1, 2 => Entry.off (0, 0, 0, 0, 0)
  | 1, 5 => Entry.off (-1, 0, 0, 0, 0)
  | 1, 6 => Entry.off (0, 0, 0, 0, 0)
  | 2, 1 => Entry.off (0, 0, 0, 0, 0)
  | 2, 2 => Entry.diag 3
  | 2, 3 => Entry.off (0, 0, 0, 0, 0)
  | 2, 6 => Entry.off (0, -1, 0, 0, 0)
  | 2, 7 => Entry.off (0, 0, 0, 0, 0)
  | 3, 2 => Entry.off (0, 0, 0, 0, 0)
  | 3, 3 => Entry.diag 2
  | 3, 7 => Entry.off (0, 0, -1, 0, 0)
  | 4, 0 => Entry.off (0, 0, 0, 0, 0)
  | 4, 4 => Entry.diag 2
  | 4, 5 => Entry.off (0, 0, 0, 0, 0)
  | 4, 8 => Entry.off (0, 0, 0, 0, 0)
  | 5, 0 => Entry.off (0, 0, 0, 0, 0)
  | 5, 1 => Entry.off (1, 0, 0, 0, 0)
  | 5, 4 => Entry.off (0, 0, 0, 0, 0)
  | 5, 5 => Entry.diag 3
  | 5, 6 => Entry.off (1, 0, 0, 0, 0)
  | 5, 8 => Entry.off (0, 0, 0, -1, 0)
  | 5, 9 => Entry.off (0, 0, 0, 0, 0)
  | 6, 1 => Entry.off (0, 0, 0, 0, 0)
  | 6, 2 => Entry.off (0, 1, 0, 0, 0)
  | 6, 5 => Entry.off (-1, 0, 0, 0, 0)
  | 6, 6 => Entry.diag 3
  | 6, 7 => Entry.off (0, 1, 0, 0, 0)
  | 6, 9 => Entry.off (0, 0, 0, 0, -1)
  | 7, 2 => Entry.off (0, 0, 0, 0, 0)
  | 7, 3 => Entry.off (0, 0, 1, 0, 0)
  | 7, 6 => Entry.off (0, -1, 0, 0, 0)
  | 7, 7 => Entry.diag 2
  | 8, 4 => Entry.off (0, 0, 0, 0, 0)
  | 8, 5 => Entry.off (0, 0, 0, 1, 0)
  | 8, 8 => Entry.diag 2
  | 8, 9 => Entry.off (0, 0, 0, 1, 0)
  | 9, 5 => Entry.off (0, 0, 0, 0, 0)
  | 9, 6 => Entry.off (0, 0, 0, 0, 1)
  | 9, 8 => Entry.off (0, 0, 0, -1, 0)
  | 9, 9 => Entry.diag 2
  | _, _ => Entry.zero
def Case0UP : UPoly := GapCase0UP
def Case0DetS3_0123489Val : UPoly := [(3, [(1, (0, 0, 0, 0, 0))]), (4, [(-1, (0, 0, -1, 0, 0)), (7, (0, 0, 0, 0, 0))]), (5, [(-5, (0, 0, -1, 0, 0)), (16, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0))]), (6, [(1, (-1, 0, 0, 1, 1)), (-6, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 1, 0)), (13, (0, 0, 0, 0, 0)), (3, (0, 0, 0, 1, 0))]), (7, [(-1, (-1, 0, -1, 1, 1)), (2, (-1, 0, 0, 1, 1)), (-1, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 1, 0)), (2, (0, 0, 0, 0, 0)), (2, (0, 0, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0123489 : detFuel 7 Case0M [0, 1, 2, 3, 4, 8, 9] 3 = Case0DetS3_0123489Val := by
  all_goals rfl

def Case0DetS3_0123589Val : UPoly := [(3, [(-1, (0, 0, 0, 0, 0))]), (4, [(1, (0, 0, -1, 0, 0)), (-7, (0, 0, 0, 0, 0))]), (5, [(-1, (-1, 0, 0, 0, 1)), (5, (0, 0, -1, 0, 0)), (-1, (0, 0, 0, -1, 0)), (-15, (0, 0, 0, 0, 0))]), (6, [(1, (-1, 0, -1, 0, 1)), (-3, (-1, 0, 0, 0, 1)), (1, (0, 0, -1, -1, 0)), (5, (0, 0, -1, 0, 0)), (-3, (0, 0, 0, -1, 0)), (-11, (0, 0, 0, 0, 0))]), (7, [(1, (-1, 0, -1, 0, 1)), (-2, (-1, 0, 0, 0, 1)), (1, (0, 0, -1, -1, 0)), (1, (0, 0, -1, 0, 0)), (-2, (0, 0, 0, -1, 0)), (-2, (0, 0, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0123589 : detFuel 7 Case0M [0, 1, 2, 3, 5, 8, 9] 3 = Case0DetS3_0123589Val := by
  all_goals rfl

def Case0DetS3_0123689Val : UPoly := [(3, [(1, (-1, 0, 0, 0, 0))]), (4, [(-1, (-1, 0, -1, 0, 0)), (7, (-1, 0, 0, 0, 0))]), (5, [(-6, (-1, 0, -1, 0, 0)), (16, (-1, 0, 0, 0, 0)), (1, (0, 0, 0, 0, -1))]), (6, [(-10, (-1, 0, -1, 0, 0)), (13, (-1, 0, 0, 0, 0)), (-1, (0, 0, -1, 0, -1)), (1, (0, 0, 0, -1, -1)), (3, (0, 0, 0, 0, -1))]), (7, [(-4, (-1, 0, -1, 0, 0)), (2, (-1, 0, 0, 0, 0)), (-1, (0, 0, -1, -1, -1)), (-1, (0, 0, -1, 0, -1)), (2, (0, 0, 0, -1, -1)), (2, (0, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0123689 : detFuel 7 Case0M [0, 1, 2, 3, 6, 8, 9] 3 = Case0DetS3_0123689Val := by
  all_goals rfl

def Case0DetS3_0123789Val : UPoly := [(3, [(-1, (-1, -1, 0, 0, 0))]), (4, [(-7, (-1, -1, 0, 0, 0))]), (5, [(-1, (-1, -1, -1, 0, 0)), (-16, (-1, -1, 0, 0, 0))]), (6, [(-4, (-1, -1, -1, 0, 0)), (-13, (-1, -1, 0, 0, 0))]), (7, [(-3, (-1, -1, -1, 0, 0)), (-3, (-1, -1, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0123789 : detFuel 7 Case0M [0, 1, 2, 3, 7, 8, 9] 3 = Case0DetS3_0123789Val := by
  all_goals rfl

def Case0DetS3_0124789Val : UPoly := [(3, [(1, (0, 0, 0, 0, 0))]), (4, [(7, (0, 0, 0, 0, 0)), (-1, (0, 0, 1, 0, 0))]), (5, [(16, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (-5, (0, 0, 1, 0, 0))]), (6, [(1, (-1, 0, 0, 1, 1)), (13, (0, 0, 0, 0, 0)), (3, (0, 0, 0, 1, 0)), (-6, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 1, 0))]), (7, [(2, (-1, 0, 0, 1, 1)), (-1, (-1, 0, 1, 1, 1)), (2, (0, 0, 0, 0, 0)), (2, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0124789 : detFuel 7 Case0M [0, 1, 2, 4, 7, 8, 9] 3 = Case0DetS3_0124789Val := by
  all_goals rfl

def Case0DetS3_0125789Val : UPoly := [(3, [(-1, (0, 0, 0, 0, 0))]), (4, [(-7, (0, 0, 0, 0, 0)), (1, (0, 0, 1, 0, 0))]), (5, [(-1, (-1, 0, 0, 0, 1)), (-1, (0, 0, 0, -1, 0)), (-15, (0, 0, 0, 0, 0)), (5, (0, 0, 1, 0, 0))]), (6, [(-3, (-1, 0, 0, 0, 1)), (1, (-1, 0, 1, 0, 1)), (-3, (0, 0, 0, -1, 0)), (-11, (0, 0, 0, 0, 0)), (1, (0, 0, 1, -1, 0)), (5, (0, 0, 1, 0, 0))]), (7, [(-2, (-1, 0, 0, 0, 1)), (1, (-1, 0, 1, 0, 1)), (-2, (0, 0, 0, -1, 0)), (-2, (0, 0, 0, 0, 0)), (1, (0, 0, 1, -1, 0)), (1, (0, 0, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0125789 : detFuel 7 Case0M [0, 1, 2, 5, 7, 8, 9] 3 = Case0DetS3_0125789Val := by
  all_goals rfl

def Case0DetS3_0126789Val : UPoly := [(3, [(1, (-1, 0, 0, 0, 0))]), (4, [(8, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 1, 0, 0))]), (5, [(21, (-1, 0, 0, 0, 0)), (-5, (-1, 0, 1, 0, 0)), (1, (0, 0, 0, 0, -1))]), (6, [(20, (-1, 0, 0, 0, 0)), (-6, (-1, 0, 1, 0, 0)), (1, (0, 0, 0, -1, -1)), (3, (0, 0, 0, 0, -1)), (-1, (0, 0, 1, 0, -1))]), (7, [(5, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 1, 0, 0)), (2, (0, 0, 0, -1, -1)), (2, (0, 0, 0, 0, -1)), (-1, (0, 0, 1, -1, -1)), (-1, (0, 0, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0126789 : detFuel 7 Case0M [0, 1, 2, 6, 7, 8, 9] 3 = Case0DetS3_0126789Val := by
  all_goals rfl

def Case0DetS3_0134689Val : UPoly := [(3, [(1, (0, 1, 0, 0, 0))]), (4, [(7, (0, 1, 0, 0, 0))]), (5, [(16, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, 0))]), (6, [(1, (-1, 1, 0, 1, 1)), (13, (0, 1, 0, 0, 0)), (3, (0, 1, 0, 1, 0))]), (7, [(2, (-1, 1, 0, 1, 1)), (2, (0, 1, 0, 0, 0)), (2, (0, 1, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0134689 : detFuel 7 Case0M [0, 1, 3, 4, 6, 8, 9] 3 = Case0DetS3_0134689Val := by
  all_goals rfl

def Case0DetS3_0134789Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(9, (0, 0, 0, 0, 0))]), (4, [(29, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0))]), (5, [(1, (-1, 0, 0, 1, 1)), (40, (0, 0, 0, 0, 0)), (5, (0, 0, 0, 1, 0))]), (6, [(4, (-1, 0, 0, 1, 1)), (22, (0, 0, 0, 0, 0)), (7, (0, 0, 0, 1, 0))]), (7, [(3, (-1, 0, 0, 1, 1)), (3, (0, 0, 0, 0, 0)), (3, (0, 0, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0134789 : detFuel 7 Case0M [0, 1, 3, 4, 7, 8, 9] 3 = Case0DetS3_0134789Val := by
  all_goals rfl

def Case0DetS3_0135689Val : UPoly := [(3, [(-1, (0, 1, 0, 0, 0))]), (4, [(-7, (0, 1, 0, 0, 0))]), (5, [(-1, (-1, 1, 0, 0, 1)), (-1, (0, 1, 0, -1, 0)), (-15, (0, 1, 0, 0, 0))]), (6, [(-3, (-1, 1, 0, 0, 1)), (-3, (0, 1, 0, -1, 0)), (-11, (0, 1, 0, 0, 0))]), (7, [(-2, (-1, 1, 0, 0, 1)), (-2, (0, 1, 0, -1, 0)), (-2, (0, 1, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0135689 : detFuel 7 Case0M [0, 1, 3, 5, 6, 8, 9] 3 = Case0DetS3_0135689Val := by
  all_goals rfl

def Case0DetS3_0135789Val : UPoly := [(2, [(-1, (0, 0, 0, 0, 0))]), (3, [(-9, (0, 0, 0, 0, 0))]), (4, [(-1, (-1, 0, 0, 0, 1)), (-1, (0, 0, 0, -1, 0)), (-28, (0, 0, 0, 0, 0))]), (5, [(-5, (-1, 0, 0, 0, 1)), (-5, (0, 0, 0, -1, 0)), (-36, (0, 0, 0, 0, 0))]), (6, [(-7, (-1, 0, 0, 0, 1)), (-7, (0, 0, 0, -1, 0)), (-19, (0, 0, 0, 0, 0))]), (7, [(-3, (-1, 0, 0, 0, 1)), (-3, (0, 0, 0, -1, 0)), (-3, (0, 0, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0135789 : detFuel 7 Case0M [0, 1, 3, 5, 7, 8, 9] 3 = Case0DetS3_0135789Val := by
  all_goals rfl

def Case0DetS3_0136789Val : UPoly := [(2, [(1, (-1, 0, 0, 0, 0))]), (3, [(10, (-1, 0, 0, 0, 0))]), (4, [(36, (-1, 0, 0, 0, 0)), (1, (0, 0, 0, 0, -1))]), (5, [(56, (-1, 0, 0, 0, 0)), (1, (0, 0, 0, -1, -1)), (5, (0, 0, 0, 0, -1))]), (6, [(35, (-1, 0, 0, 0, 0)), (4, (0, 0, 0, -1, -1)), (7, (0, 0, 0, 0, -1))]), (7, [(6, (-1, 0, 0, 0, 0)), (3, (0, 0, 0, -1, -1)), (3, (0, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0136789 : detFuel 7 Case0M [0, 1, 3, 6, 7, 8, 9] 3 = Case0DetS3_0136789Val := by
  all_goals rfl

def Case0DetS3_0146789Val : UPoly := [(4, [(1, (0, 1, 1, 0, 0))]), (5, [(5, (0, 1, 1, 0, 0))]), (6, [(6, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 1, 0))]), (7, [(1, (-1, 1, 1, 1, 1)), (1, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0146789 : detFuel 7 Case0M [0, 1, 4, 6, 7, 8, 9] 3 = Case0DetS3_0146789Val := by
  all_goals rfl

def Case0DetS3_0156789Val : UPoly := [(4, [(-1, (0, 1, 1, 0, 0))]), (5, [(-5, (0, 1, 1, 0, 0))]), (6, [(-1, (-1, 1, 1, 0, 1)), (-1, (0, 1, 1, -1, 0)), (-5, (0, 1, 1, 0, 0))]), (7, [(-1, (-1, 1, 1, 0, 1)), (-1, (0, 1, 1, -1, 0)), (-1, (0, 1, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0156789 : detFuel 7 Case0M [0, 1, 5, 6, 7, 8, 9] 3 = Case0DetS3_0156789Val := by
  all_goals rfl

def Case0DetS3_0234589Val : UPoly := [(3, [(-1, (1, 0, 0, 0, 0))]), (4, [(1, (0, 0, 0, 0, 1)), (1, (1, 0, -1, 0, 0)), (-7, (1, 0, 0, 0, 0))]), (5, [(-1, (0, 0, -1, 0, 1)), (4, (0, 0, 0, 0, 1)), (-1, (0, 0, 0, 1, 1)), (5, (1, 0, -1, 0, 0)), (-16, (1, 0, 0, 0, 0)), (-1, (1, 0, 0, 1, 0))]), (6, [(-2, (0, 0, -1, 0, 1)), (1, (0, 0, -1, 1, 1)), (4, (0, 0, 0, 0, 1)), (-3, (0, 0, 0, 1, 1)), (6, (1, 0, -1, 0, 0)), (1, (1, 0, -1, 1, 0)), (-13, (1, 0, 0, 0, 0)), (-3, (1, 0, 0, 1, 0))]), (7, [(1, (0, 0, -1, 1, 1)), (-2, (0, 0, 0, 1, 1)), (1, (1, 0, -1, 0, 0)), (1, (1, 0, -1, 1, 0)), (-2, (1, 0, 0, 0, 0)), (-2, (1, 0, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0234589 : detFuel 7 Case0M [0, 2, 3, 4, 5, 8, 9] 3 = Case0DetS3_0234589Val := by
  all_goals rfl

def Case0DetS3_0234689Val : UPoly := [(2, [(-1, (0, 0, 0, 0, 0))]), (3, [(1, (0, 0, -1, 0, 0)), (-9, (0, 0, 0, 0, 0))]), (4, [(8, (0, 0, -1, 0, 0)), (-29, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, 0))]), (5, [(20, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, 0)), (-40, (0, 0, 0, 0, 0)), (-5, (0, 0, 0, 1, 0))]), (6, [(-1, (-1, 0, 0, 1, 1)), (16, (0, 0, -1, 0, 0)), (4, (0, 0, -1, 1, 0)), (-21, (0, 0, 0, 0, 0)), (-7, (0, 0, 0, 1, 0))]), (7, [(1, (-1, 0, -1, 1, 1)), (-2, (-1, 0, 0, 1, 1)), (2, (0, 0, -1, 0, 0)), (2, (0, 0, -1, 1, 0)), (-2, (0, 0, 0, 0, 0)), (-2, (0, 0, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0234689 : detFuel 7 Case0M [0, 2, 3, 4, 6, 8, 9] 3 = Case0DetS3_0234689Val := by
  all_goals rfl

def Case0DetS3_0234789Val : UPoly := [(2, [(1, (0, -1, 0, 0, 0))]), (3, [(8, (0, -1, 0, 0, 0))]), (4, [(1, (0, -1, -1, 0, 0)), (22, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, 0))]), (5, [(5, (0, -1, -1, 0, 0)), (24, (0, -1, 0, 0, 0)), (4, (0, -1, 0, 1, 0))]), (6, [(6, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 1, 0)), (9, (0, -1, 0, 0, 0)), (4, (0, -1, 0, 1, 0))]), (7, [(1, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 1, 0)), (1, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0234789 : detFuel 7 Case0M [0, 2, 3, 4, 7, 8, 9] 3 = Case0DetS3_0234789Val := by
  all_goals rfl

def Case0DetS3_0235689Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(-1, (0, 0, -1, 0, 0)), (10, (0, 0, 0, 0, 0))]), (4, [(-9, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (35, (0, 0, 0, 0, 0))]), (5, [(1, (-1, 0, 0, 0, 1)), (-1, (0, 0, -1, -1, 0)), (-25, (0, 0, -1, 0, 0)), (5, (0, 0, 0, -1, 0)), (52, (0, 0, 0, 0, 0)), (1, (1, 0, 0, 0, -1))]), (6, [(-1, (-1, 0, -1, 0, 1)), (3, (-1, 0, 0, 0, 1)), (-4, (0, 0, -1, -1, 0)), (-23, (0, 0, -1, 0, 0)), (7, (0, 0, 0, -1, 0)), (30, (0, 0, 0, 0, 0)), (-1, (1, 0, -1, 0, -1)), (1, (1, 0, 0, -1, -1)), (3, (1, 0, 0, 0, -1))]), (7, [(-1, (-1, 0, -1, 0, 1)), (2, (-1, 0, 0, 0, 1)), (-2, (0, 0, -1, -1, 0)), (-6, (0, 0, -1, 0, 0)), (2, (0, 0, 0, -1, 0)), (4, (0, 0, 0, 0, 0)), (-1, (1, 0, -1, -1, -1)), (-1, (1, 0, -1, 0, -1)), (2, (1, 0, 0, -1, -1)), (2, (1, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0235689 : detFuel 7 Case0M [0, 2, 3, 5, 6, 8, 9] 3 = Case0DetS3_0235689Val := by
  all_goals rfl

def Case0DetS3_0235789Val : UPoly := [(2, [(-1, (0, -1, 0, 0, 0))]), (3, [(-9, (0, -1, 0, 0, 0))]), (4, [(-1, (0, -1, -1, 0, 0)), (-1, (0, -1, 0, -1, 0)), (-28, (0, -1, 0, 0, 0))]), (5, [(-6, (0, -1, -1, 0, 0)), (-4, (0, -1, 0, -1, 0)), (-37, (0, -1, 0, 0, 0))]), (6, [(-1, (0, -1, -1, -1, 0)), (-9, (0, -1, -1, 0, 0)), (-4, (0, -1, 0, -1, 0)), (-21, (0, -1, 0, 0, 0))]), (7, [(-1, (0, -1, -1, -1, 0)), (-4, (0, -1, -1, 0, 0)), (-1, (0, -1, 0, -1, 0)), (-4, (0, -1, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0235789 : detFuel 7 Case0M [0, 2, 3, 5, 7, 8, 9] 3 = Case0DetS3_0235789Val := by
  all_goals rfl

def Case0DetS3_0236789Val : UPoly := [(3, [(-1, (-1, -1, 0, 0, 0))]), (4, [(-7, (-1, -1, 0, 0, 0)), (1, (0, -1, 0, 0, -1))]), (5, [(-1, (-1, -1, -1, 0, 0)), (-16, (-1, -1, 0, 0, 0)), (1, (0, -1, 0, -1, -1)), (4, (0, -1, 0, 0, -1))]), (6, [(-4, (-1, -1, -1, 0, 0)), (-13, (-1, -1, 0, 0, 0)), (1, (0, -1, -1, 0, -1)), (3, (0, -1, 0, -1, -1)), (4, (0, -1, 0, 0, -1))]), (7, [(-3, (-1, -1, -1, 0, 0)), (-3, (-1, -1, 0, 0, 0)), (1, (0, -1, -1, -1, -1)), (1, (0, -1, -1, 0, -1)), (1, (0, -1, 0, -1, -1)), (1, (0, -1, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0236789 : detFuel 7 Case0M [0, 2, 3, 6, 7, 8, 9] 3 = Case0DetS3_0236789Val := by
  all_goals rfl

def Case0DetS3_0245789Val : UPoly := [(3, [(1, (1, 0, 0, 0, 0))]), (4, [(-1, (0, 0, 0, 0, 1)), (7, (1, 0, 0, 0, 0)), (-1, (1, 0, 1, 0, 0))]), (5, [(-4, (0, 0, 0, 0, 1)), (1, (0, 0, 0, 1, 1)), (1, (0, 0, 1, 0, 1)), (16, (1, 0, 0, 0, 0)), (1, (1, 0, 0, 1, 0)), (-5, (1, 0, 1, 0, 0))]), (6, [(-4, (0, 0, 0, 0, 1)), (3, (0, 0, 0, 1, 1)), (2, (0, 0, 1, 0, 1)), (-1, (0, 0, 1, 1, 1)), (13, (1, 0, 0, 0, 0)), (3, (1, 0, 0, 1, 0)), (-6, (1, 0, 1, 0, 0)), (-1, (1, 0, 1, 1, 0))]), (7, [(2, (0, 0, 0, 1, 1)), (-1, (0, 0, 1, 1, 1)), (2, (1, 0, 0, 0, 0)), (2, (1, 0, 0, 1, 0)), (-1, (1, 0, 1, 0, 0)), (-1, (1, 0, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0245789 : detFuel 7 Case0M [0, 2, 4, 5, 7, 8, 9] 3 = Case0DetS3_0245789Val := by
  all_goals rfl

def Case0DetS3_0246789Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(10, (0, 0, 0, 0, 0)), (-1, (0, 0, 1, 0, 0))]), (4, [(35, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (-7, (0, 0, 1, 0, 0))]), (5, [(51, (0, 0, 0, 0, 0)), (6, (0, 0, 0, 1, 0)), (-15, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 1, 0))]), (6, [(1, (-1, 0, 0, 1, 1)), (28, (0, 0, 0, 0, 0)), (9, (0, 0, 0, 1, 0)), (-10, (0, 0, 1, 0, 0)), (-3, (0, 0, 1, 1, 0))]), (7, [(2, (-1, 0, 0, 1, 1)), (-1, (-1, 0, 1, 1, 1)), (3, (0, 0, 0, 0, 0)), (3, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0246789 : detFuel 7 Case0M [0, 2, 4, 6, 7, 8, 9] 3 = Case0DetS3_0246789Val := by
  all_goals rfl

def Case0DetS3_0256789Val : UPoly := [(2, [(-1, (0, 0, 0, 0, 0))]), (3, [(-11, (0, 0, 0, 0, 0)), (1, (0, 0, 1, 0, 0))]), (4, [(-1, (0, 0, 0, -1, 0)), (-42, (0, 0, 0, 0, 0)), (8, (0, 0, 1, 0, 0))]), (5, [(-1, (-1, 0, 0, 0, 1)), (-6, (0, 0, 0, -1, 0)), (-67, (0, 0, 0, 0, 0)), (1, (0, 0, 1, -1, 0)), (19, (0, 0, 1, 0, 0)), (-1, (1, 0, 0, 0, -1))]), (6, [(-3, (-1, 0, 0, 0, 1)), (1, (-1, 0, 1, 0, 1)), (-9, (0, 0, 0, -1, 0)), (-43, (0, 0, 0, 0, 0)), (3, (0, 0, 1, -1, 0)), (14, (0, 0, 1, 0, 0)), (-1, (1, 0, 0, -1, -1)), (-3, (1, 0, 0, 0, -1)), (1, (1, 0, 1, 0, -1))]), (7, [(-2, (-1, 0, 0, 0, 1)), (1, (-1, 0, 1, 0, 1)), (-3, (0, 0, 0, -1, 0)), (-8, (0, 0, 0, 0, 0)), (1, (0, 0, 1, -1, 0)), (2, (0, 0, 1, 0, 0)), (-2, (1, 0, 0, -1, -1)), (-2, (1, 0, 0, 0, -1)), (1, (1, 0, 1, -1, -1)), (1, (1, 0, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0256789 : detFuel 7 Case0M [0, 2, 5, 6, 7, 8, 9] 3 = Case0DetS3_0256789Val := by
  all_goals rfl

def Case0DetS3_0345689Val : UPoly := [(3, [(1, (1, 1, 0, 0, 0))]), (4, [(-1, (0, 1, 0, 0, 1)), (7, (1, 1, 0, 0, 0))]), (5, [(-4, (0, 1, 0, 0, 1)), (1, (0, 1, 0, 1, 1)), (16, (1, 1, 0, 0, 0)), (1, (1, 1, 0, 1, 0))]), (6, [(-4, (0, 1, 0, 0, 1)), (3, (0, 1, 0, 1, 1)), (13, (1, 1, 0, 0, 0)), (3, (1, 1, 0, 1, 0))]), (7, [(2, (0, 1, 0, 1, 1)), (2, (1, 1, 0, 0, 0)), (2, (1, 1, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0345689 : detFuel 7 Case0M [0, 3, 4, 5, 6, 8, 9] 3 = Case0DetS3_0345689Val := by
  all_goals rfl

def Case0DetS3_0345789Val : UPoly := [(2, [(1, (1, 0, 0, 0, 0))]), (3, [(-1, (0, 0, 0, 0, 1)), (9, (1, 0, 0, 0, 0))]), (4, [(-6, (0, 0, 0, 0, 1)), (1, (0, 0, 0, 1, 1)), (29, (1, 0, 0, 0, 0)), (1, (1, 0, 0, 1, 0))]), (5, [(-11, (0, 0, 0, 0, 1)), (5, (0, 0, 0, 1, 1)), (40, (1, 0, 0, 0, 0)), (5, (1, 0, 0, 1, 0))]), (6, [(-6, (0, 0, 0, 0, 1)), (7, (0, 0, 0, 1, 1)), (22, (1, 0, 0, 0, 0)), (7, (1, 0, 0, 1, 0))]), (7, [(3, (0, 0, 0, 1, 1)), (3, (1, 0, 0, 0, 0)), (3, (1, 0, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0345789 : detFuel 7 Case0M [0, 3, 4, 5, 7, 8, 9] 3 = Case0DetS3_0345789Val := by
  all_goals rfl

def Case0DetS3_0346789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(12, (0, 0, 0, 0, 0))]), (3, [(54, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0))]), (4, [(113, (0, 0, 0, 0, 0)), (8, (0, 0, 0, 1, 0))]), (5, [(1, (-1, 0, 0, 1, 1)), (110, (0, 0, 0, 0, 0)), (20, (0, 0, 0, 1, 0))]), (6, [(4, (-1, 0, 0, 1, 1)), (43, (0, 0, 0, 0, 0)), (17, (0, 0, 0, 1, 0))]), (7, [(3, (-1, 0, 0, 1, 1)), (4, (0, 0, 0, 0, 0)), (4, (0, 0, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0346789 : detFuel 7 Case0M [0, 3, 4, 6, 7, 8, 9] 3 = Case0DetS3_0346789Val := by
  all_goals rfl

def Case0DetS3_0356789Val : UPoly := [(1, [(-1, (0, 0, 0, 0, 0))]), (2, [(-13, (0, 0, 0, 0, 0))]), (3, [(-1, (0, 0, 0, -1, 0)), (-63, (0, 0, 0, 0, 0))]), (4, [(-1, (-1, 0, 0, 0, 1)), (-8, (0, 0, 0, -1, 0)), (-142, (0, 0, 0, 0, 0)), (-1, (1, 0, 0, 0, -1))]), (5, [(-5, (-1, 0, 0, 0, 1)), (-20, (0, 0, 0, -1, 0)), (-152, (0, 0, 0, 0, 0)), (-1, (1, 0, 0, -1, -1)), (-5, (1, 0, 0, 0, -1))]), (6, [(-7, (-1, 0, 0, 0, 1)), (-17, (0, 0, 0, -1, 0)), (-71, (0, 0, 0, 0, 0)), (-4, (1, 0, 0, -1, -1)), (-7, (1, 0, 0, 0, -1))]), (7, [(-3, (-1, 0, 0, 0, 1)), (-4, (0, 0, 0, -1, 0)), (-10, (0, 0, 0, 0, 0)), (-3, (1, 0, 0, -1, -1)), (-3, (1, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0356789 : detFuel 7 Case0M [0, 3, 5, 6, 7, 8, 9] 3 = Case0DetS3_0356789Val := by
  all_goals rfl

def Case0DetS3_0456789Val : UPoly := [(4, [(-1, (1, 1, 1, 0, 0))]), (5, [(1, (0, 1, 1, 0, 1)), (-5, (1, 1, 1, 0, 0))]), (6, [(2, (0, 1, 1, 0, 1)), (-1, (0, 1, 1, 1, 1)), (-6, (1, 1, 1, 0, 0)), (-1, (1, 1, 1, 1, 0))]), (7, [(-1, (0, 1, 1, 1, 1)), (-1, (1, 1, 1, 0, 0)), (-1, (1, 1, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_0456789 : detFuel 7 Case0M [0, 4, 5, 6, 7, 8, 9] 3 = Case0DetS3_0456789Val := by
  all_goals rfl

def Case0DetS3_1234589Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(-1, (0, 0, -1, 0, 0)), (10, (0, 0, 0, 0, 0))]), (4, [(1, (-1, 0, 0, 0, 1)), (-8, (0, 0, -1, 0, 0)), (35, (0, 0, 0, 0, 0))]), (5, [(-1, (-1, 0, -1, 0, 1)), (5, (-1, 0, 0, 0, 1)), (-19, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (52, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0))]), (6, [(-3, (-1, 0, -1, 0, 1)), (7, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 1)), (-1, (0, 0, -1, -1, 0)), (-14, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 1, 0)), (3, (0, 0, 0, -1, 0)), (30, (0, 0, 0, 0, 0)), (3, (0, 0, 0, 1, 0))]), (7, [(-1, (-1, 0, -1, 0, 1)), (-1, (-1, 0, -1, 1, 1)), (2, (-1, 0, 0, 0, 1)), (2, (-1, 0, 0, 1, 1)), (-1, (0, 0, -1, -1, 0)), (-2, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 1, 0)), (2, (0, 0, 0, -1, 0)), (4, (0, 0, 0, 0, 0)), (2, (0, 0, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_1234589 : detFuel 7 Case0M [1, 2, 3, 4, 5, 8, 9] 3 = Case0DetS3_1234589Val := by
  all_goals rfl

def Case0DetS3_1234689Val : UPoly := [(2, [(-1, (-1, 0, 0, 0, 0))]), (3, [(1, (-1, 0, -1, 0, 0)), (-9, (-1, 0, 0, 0, 0))]), (4, [(8, (-1, 0, -1, 0, 0)), (-29, (-1, 0, 0, 0, 0)), (-1, (0, 0, 0, 0, -1))]), (5, [(21, (-1, 0, -1, 0, 0)), (-40, (-1, 0, 0, 0, 0)), (1, (0, 0, -1, 0, -1)), (-5, (0, 0, 0, 0, -1))]), (6, [(20, (-1, 0, -1, 0, 0)), (-21, (-1, 0, 0, 0, 0)), (3, (0, 0, -1, 0, -1)), (-1, (0, 0, 0, -1, -1)), (-7, (0, 0, 0, 0, -1))]), (7, [(5, (-1, 0, -1, 0, 0)), (-2, (-1, 0, 0, 0, 0)), (1, (0, 0, -1, -1, -1)), (1, (0, 0, -1, 0, -1)), (-2, (0, 0, 0, -1, -1)), (-2, (0, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_1234689 : detFuel 7 Case0M [1, 2, 3, 4, 6, 8, 9] 3 = Case0DetS3_1234689Val := by
  all_goals rfl

def Case0DetS3_1234789Val : UPoly := [(2, [(1, (-1, -1, 0, 0, 0))]), (3, [(9, (-1, -1, 0, 0, 0))]), (4, [(1, (-1, -1, -1, 0, 0)), (29, (-1, -1, 0, 0, 0))]), (5, [(6, (-1, -1, -1, 0, 0)), (40, (-1, -1, 0, 0, 0))]), (6, [(10, (-1, -1, -1, 0, 0)), (22, (-1, -1, 0, 0, 0))]), (7, [(4, (-1, -1, -1, 0, 0)), (4, (-1, -1, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_1234789 : detFuel 7 Case0M [1, 2, 3, 4, 7, 8, 9] 3 = Case0DetS3_1234789Val := by
  all_goals rfl

def Case0DetS3_1235689Val : UPoly := [(3, [(-1, (-1, 0, 0, 0, 0))]), (4, [(1, (-1, 0, -1, 0, 0)), (1, (-1, 0, 0, -1, 0)), (-7, (-1, 0, 0, 0, 0))]), (5, [(-1, (-1, 0, -1, -1, 0)), (6, (-1, 0, -1, 0, 0)), (4, (-1, 0, 0, -1, 0)), (-16, (-1, 0, 0, 0, 0)), (-1, (0, 0, 0, -1, -1)), (-1, (0, 0, 0, 0, -1))]), (6, [(-3, (-1, 0, -1, -1, 0)), (10, (-1, 0, -1, 0, 0)), (4, (-1, 0, 0, -1, 0)), (-13, (-1, 0, 0, 0, 0)), (1, (0, 0, -1, -1, -1)), (1, (0, 0, -1, 0, -1)), (-3, (0, 0, 0, -1, -1)), (-3, (0, 0, 0, 0, -1))]), (7, [(-1, (-1, 0, -1, -1, 0)), (4, (-1, 0, -1, 0, 0)), (-2, (-1, 0, 0, 0, 0)), (1, (0, 0, -1, -1, -1)), (1, (0, 0, -1, 0, -1)), (-2, (0, 0, 0, -1, -1)), (-2, (0, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_1235689 : detFuel 7 Case0M [1, 2, 3, 5, 6, 8, 9] 3 = Case0DetS3_1235689Val := by
  all_goals rfl

def Case0DetS3_1235789Val : UPoly := [(3, [(1, (-1, -1, 0, 0, 0))]), (4, [(-1, (-1, -1, 0, -1, 0)), (7, (-1, -1, 0, 0, 0))]), (5, [(1, (-1, -1, -1, 0, 0)), (-4, (-1, -1, 0, -1, 0)), (16, (-1, -1, 0, 0, 0))]), (6, [(-1, (-1, -1, -1, -1, 0)), (4, (-1, -1, -1, 0, 0)), (-4, (-1, -1, 0, -1, 0)), (13, (-1, -1, 0, 0, 0))]), (7, [(-1, (-1, -1, -1, -1, 0)), (3, (-1, -1, -1, 0, 0)), (-1, (-1, -1, 0, -1, 0)), (3, (-1, -1, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_1235789 : detFuel 7 Case0M [1, 2, 3, 5, 7, 8, 9] 3 = Case0DetS3_1235789Val := by
  all_goals rfl

def Case0DetS3_1245789Val : UPoly := [(2, [(-1, (0, 0, 0, 0, 0))]), (3, [(-10, (0, 0, 0, 0, 0)), (1, (0, 0, 1, 0, 0))]), (4, [(-1, (-1, 0, 0, 0, 1)), (-35, (0, 0, 0, 0, 0)), (8, (0, 0, 1, 0, 0))]), (5, [(-5, (-1, 0, 0, 0, 1)), (1, (-1, 0, 1, 0, 1)), (-1, (0, 0, 0, -1, 0)), (-52, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, 0)), (19, (0, 0, 1, 0, 0))]), (6, [(-7, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 0, 1, 1)), (3, (-1, 0, 1, 0, 1)), (-3, (0, 0, 0, -1, 0)), (-30, (0, 0, 0, 0, 0)), (-3, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, 0)), (14, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0))]), (7, [(-2, (-1, 0, 0, 0, 1)), (-2, (-1, 0, 0, 1, 1)), (1, (-1, 0, 1, 0, 1)), (1, (-1, 0, 1, 1, 1)), (-2, (0, 0, 0, -1, 0)), (-4, (0, 0, 0, 0, 0)), (-2, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, 0)), (2, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_1245789 : detFuel 7 Case0M [1, 2, 4, 5, 7, 8, 9] 3 = Case0DetS3_1245789Val := by
  all_goals rfl

def Case0DetS3_1246789Val : UPoly := [(2, [(1, (-1, 0, 0, 0, 0))]), (3, [(10, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 1, 0, 0))]), (4, [(36, (-1, 0, 0, 0, 0)), (-7, (-1, 0, 1, 0, 0)), (1, (0, 0, 0, 0, -1))]), (5, [(56, (-1, 0, 0, 0, 0)), (-15, (-1, 0, 1, 0, 0)), (5, (0, 0, 0, 0, -1)), (-1, (0, 0, 1, 0, -1))]), (6, [(35, (-1, 0, 0, 0, 0)), (-10, (-1, 0, 1, 0, 0)), (1, (0, 0, 0, -1, -1)), (7, (0, 0, 0, 0, -1)), (-3, (0, 0, 1, 0, -1))]), (7, [(6, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 1, 0, 0)), (2, (0, 0, 0, -1, -1)), (2, (0, 0, 0, 0, -1)), (-1, (0, 0, 1, -1, -1)), (-1, (0, 0, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_1246789 : detFuel 7 Case0M [1, 2, 4, 6, 7, 8, 9] 3 = Case0DetS3_1246789Val := by
  all_goals rfl

def Case0DetS3_1256789Val : UPoly := [(3, [(1, (-1, 0, 0, 0, 0))]), (4, [(-1, (-1, 0, 0, -1, 0)), (8, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 1, 0, 0))]), (5, [(-5, (-1, 0, 0, -1, 0)), (21, (-1, 0, 0, 0, 0)), (1, (-1, 0, 1, -1, 0)), (-5, (-1, 0, 1, 0, 0)), (1, (0, 0, 0, -1, -1)), (1, (0, 0, 0, 0, -1))]), (6, [(-6, (-1, 0, 0, -1, 0)), (20, (-1, 0, 0, 0, 0)), (2, (-1, 0, 1, -1, 0)), (-6, (-1, 0, 1, 0, 0)), (3, (0, 0, 0, -1, -1)), (3, (0, 0, 0, 0, -1)), (-1, (0, 0, 1, -1, -1)), (-1, (0, 0, 1, 0, -1))]), (7, [(-1, (-1, 0, 0, -1, 0)), (5, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 1, 0, 0)), (2, (0, 0, 0, -1, -1)), (2, (0, 0, 0, 0, -1)), (-1, (0, 0, 1, -1, -1)), (-1, (0, 0, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_1256789 : detFuel 7 Case0M [1, 2, 5, 6, 7, 8, 9] 3 = Case0DetS3_1256789Val := by
  all_goals rfl

def Case0DetS3_1345689Val : UPoly := [(2, [(-1, (0, 1, 0, 0, 0))]), (3, [(-10, (0, 1, 0, 0, 0))]), (4, [(-1, (-1, 1, 0, 0, 1)), (-35, (0, 1, 0, 0, 0))]), (5, [(-5, (-1, 1, 0, 0, 1)), (-1, (0, 1, 0, -1, 0)), (-52, (0, 1, 0, 0, 0)), (-1, (0, 1, 0, 1, 0))]), (6, [(-7, (-1, 1, 0, 0, 1)), (-1, (-1, 1, 0, 1, 1)), (-3, (0, 1, 0, -1, 0)), (-30, (0, 1, 0, 0, 0)), (-3, (0, 1, 0, 1, 0))]), (7, [(-2, (-1, 1, 0, 0, 1)), (-2, (-1, 1, 0, 1, 1)), (-2, (0, 1, 0, -1, 0)), (-4, (0, 1, 0, 0, 0)), (-2, (0, 1, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_1345689 : detFuel 7 Case0M [1, 3, 4, 5, 6, 8, 9] 3 = Case0DetS3_1345689Val := by
  all_goals rfl

def Case0DetS3_1345789Val : UPoly := [(1, [(-1, (0, 0, 0, 0, 0))]), (2, [(-12, (0, 0, 0, 0, 0))]), (3, [(-1, (-1, 0, 0, 0, 1)), (-54, (0, 0, 0, 0, 0))]), (4, [(-7, (-1, 0, 0, 0, 1)), (-1, (0, 0, 0, -1, 0)), (-114, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, 0))]), (5, [(-16, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 0, 1, 1)), (-5, (0, 0, 0, -1, 0)), (-115, (0, 0, 0, 0, 0)), (-5, (0, 0, 0, 1, 0))]), (6, [(-13, (-1, 0, 0, 0, 1)), (-4, (-1, 0, 0, 1, 1)), (-7, (0, 0, 0, -1, 0)), (-50, (0, 0, 0, 0, 0)), (-7, (0, 0, 0, 1, 0))]), (7, [(-3, (-1, 0, 0, 0, 1)), (-3, (-1, 0, 0, 1, 1)), (-3, (0, 0, 0, -1, 0)), (-6, (0, 0, 0, 0, 0)), (-3, (0, 0, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_1345789 : detFuel 7 Case0M [1, 3, 4, 5, 7, 8, 9] 3 = Case0DetS3_1345789Val := by
  all_goals rfl

def Case0DetS3_1346789Val : UPoly := [(1, [(1, (-1, 0, 0, 0, 0))]), (2, [(12, (-1, 0, 0, 0, 0))]), (3, [(55, (-1, 0, 0, 0, 0)), (1, (0, 0, 0, 0, -1))]), (4, [(120, (-1, 0, 0, 0, 0)), (7, (0, 0, 0, 0, -1))]), (5, [(126, (-1, 0, 0, 0, 0)), (1, (0, 0, 0, -1, -1)), (16, (0, 0, 0, 0, -1))]), (6, [(56, (-1, 0, 0, 0, 0)), (4, (0, 0, 0, -1, -1)), (13, (0, 0, 0, 0, -1))]), (7, [(7, (-1, 0, 0, 0, 0)), (3, (0, 0, 0, -1, -1)), (3, (0, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_1346789 : detFuel 7 Case0M [1, 3, 4, 6, 7, 8, 9] 3 = Case0DetS3_1346789Val := by
  all_goals rfl

def Case0DetS3_1356789Val : UPoly := [(2, [(1, (-1, 0, 0, 0, 0))]), (3, [(-1, (-1, 0, 0, -1, 0)), (10, (-1, 0, 0, 0, 0))]), (4, [(-7, (-1, 0, 0, -1, 0)), (36, (-1, 0, 0, 0, 0)), (1, (0, 0, 0, -1, -1)), (1, (0, 0, 0, 0, -1))]), (5, [(-15, (-1, 0, 0, -1, 0)), (56, (-1, 0, 0, 0, 0)), (5, (0, 0, 0, -1, -1)), (5, (0, 0, 0, 0, -1))]), (6, [(-10, (-1, 0, 0, -1, 0)), (35, (-1, 0, 0, 0, 0)), (7, (0, 0, 0, -1, -1)), (7, (0, 0, 0, 0, -1))]), (7, [(-1, (-1, 0, 0, -1, 0)), (6, (-1, 0, 0, 0, 0)), (3, (0, 0, 0, -1, -1)), (3, (0, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_1356789 : detFuel 7 Case0M [1, 3, 5, 6, 7, 8, 9] 3 = Case0DetS3_1356789Val := by
  all_goals rfl

def Case0DetS3_1456789Val : UPoly := [(3, [(1, (0, 1, 1, 0, 0))]), (4, [(8, (0, 1, 1, 0, 0))]), (5, [(1, (-1, 1, 1, 0, 1)), (19, (0, 1, 1, 0, 0))]), (6, [(3, (-1, 1, 1, 0, 1)), (1, (0, 1, 1, -1, 0)), (14, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 1, 0))]), (7, [(1, (-1, 1, 1, 0, 1)), (1, (-1, 1, 1, 1, 1)), (1, (0, 1, 1, -1, 0)), (2, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_1456789 : detFuel 7 Case0M [1, 4, 5, 6, 7, 8, 9] 3 = Case0DetS3_1456789Val := by
  all_goals rfl

def Case0DetS3_2345689Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(-1, (0, 0, -1, 0, 0)), (13, (0, 0, 0, 0, 0))]), (3, [(-12, (0, 0, -1, 0, 0)), (63, (0, 0, 0, 0, 0))]), (4, [(1, (-1, 0, 0, 0, 1)), (-50, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (143, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (1, 0, 0, 0, -1))]), (5, [(-1, (-1, 0, -1, 0, 1)), (5, (-1, 0, 0, 0, 1)), (-1, (0, 0, -1, -1, 0)), (-86, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 1, 0)), (5, (0, 0, 0, -1, 0)), (153, (0, 0, 0, 0, 0)), (5, (0, 0, 0, 1, 0)), (-1, (1, 0, -1, 0, -1)), (5, (1, 0, 0, 0, -1))]), (6, [(-3, (-1, 0, -1, 0, 1)), (7, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 1)), (-4, (0, 0, -1, -1, 0)), (-55, (0, 0, -1, 0, 0)), (-4, (0, 0, -1, 1, 0)), (7, (0, 0, 0, -1, 0)), (65, (0, 0, 0, 0, 0)), (7, (0, 0, 0, 1, 0)), (-3, (1, 0, -1, 0, -1)), (1, (1, 0, 0, -1, -1)), (7, (1, 0, 0, 0, -1))]), (7, [(-1, (-1, 0, -1, 0, 1)), (-1, (-1, 0, -1, 1, 1)), (2, (-1, 0, 0, 0, 1)), (2, (-1, 0, 0, 1, 1)), (-2, (0, 0, -1, -1, 0)), (-9, (0, 0, -1, 0, 0)), (-2, (0, 0, -1, 1, 0)), (2, (0, 0, 0, -1, 0)), (6, (0, 0, 0, 0, 0)), (2, (0, 0, 0, 1, 0)), (-1, (1, 0, -1, -1, -1)), (-1, (1, 0, -1, 0, -1)), (2, (1, 0, 0, -1, -1)), (2, (1, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_2345689 : detFuel 7 Case0M [2, 3, 4, 5, 6, 8, 9] 3 = Case0DetS3_2345689Val := by
  all_goals rfl

def Case0DetS3_2345789Val : UPoly := [(1, [(-1, (0, -1, 0, 0, 0))]), (2, [(-12, (0, -1, 0, 0, 0))]), (3, [(-1, (0, -1, -1, 0, 0)), (-53, (0, -1, 0, 0, 0))]), (4, [(-9, (0, -1, -1, 0, 0)), (-1, (0, -1, 0, -1, 0)), (-108, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 1, 0))]), (5, [(-25, (0, -1, -1, 0, 0)), (-4, (0, -1, 0, -1, 0)), (-103, (0, -1, 0, 0, 0)), (-4, (0, -1, 0, 1, 0))]), (6, [(-1, (0, -1, -1, -1, 0)), (-24, (0, -1, -1, 0, 0)), (-1, (0, -1, -1, 1, 0)), (-4, (0, -1, 0, -1, 0)), (-42, (0, -1, 0, 0, 0)), (-4, (0, -1, 0, 1, 0))]), (7, [(-1, (0, -1, -1, -1, 0)), (-6, (0, -1, -1, 0, 0)), (-1, (0, -1, -1, 1, 0)), (-1, (0, -1, 0, -1, 0)), (-6, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_2345789 : detFuel 7 Case0M [2, 3, 4, 5, 7, 8, 9] 3 = Case0DetS3_2345789Val := by
  all_goals rfl

def Case0DetS3_2346789Val : UPoly := [(2, [(-1, (-1, -1, 0, 0, 0))]), (3, [(-9, (-1, -1, 0, 0, 0)), (1, (0, -1, 0, 0, -1))]), (4, [(-1, (-1, -1, -1, 0, 0)), (-29, (-1, -1, 0, 0, 0)), (6, (0, -1, 0, 0, -1))]), (5, [(-6, (-1, -1, -1, 0, 0)), (-40, (-1, -1, 0, 0, 0)), (1, (0, -1, -1, 0, -1)), (1, (0, -1, 0, -1, -1)), (11, (0, -1, 0, 0, -1))]), (6, [(-10, (-1, -1, -1, 0, 0)), (-22, (-1, -1, 0, 0, 0)), (3, (0, -1, -1, 0, -1)), (3, (0, -1, 0, -1, -1)), (6, (0, -1, 0, 0, -1))]), (7, [(-4, (-1, -1, -1, 0, 0)), (-4, (-1, -1, 0, 0, 0)), (1, (0, -1, -1, -1, -1)), (1, (0, -1, -1, 0, -1)), (1, (0, -1, 0, -1, -1)), (1, (0, -1, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_2346789 : detFuel 7 Case0M [2, 3, 4, 6, 7, 8, 9] 3 = Case0DetS3_2346789Val := by
  all_goals rfl

def Case0DetS3_2356789Val : UPoly := [(3, [(-1, (-1, -1, 0, 0, 0))]), (4, [(1, (-1, -1, 0, -1, 0)), (-7, (-1, -1, 0, 0, 0)), (1, (0, -1, 0, -1, -1)), (1, (0, -1, 0, 0, -1))]), (5, [(-1, (-1, -1, -1, 0, 0)), (4, (-1, -1, 0, -1, 0)), (-16, (-1, -1, 0, 0, 0)), (5, (0, -1, 0, -1, -1)), (4, (0, -1, 0, 0, -1))]), (6, [(1, (-1, -1, -1, -1, 0)), (-4, (-1, -1, -1, 0, 0)), (4, (-1, -1, 0, -1, 0)), (-13, (-1, -1, 0, 0, 0)), (1, (0, -1, -1, -1, -1)), (1, (0, -1, -1, 0, -1)), (7, (0, -1, 0, -1, -1)), (4, (0, -1, 0, 0, -1))]), (7, [(1, (-1, -1, -1, -1, 0)), (-3, (-1, -1, -1, 0, 0)), (1, (-1, -1, 0, -1, 0)), (-3, (-1, -1, 0, 0, 0)), (2, (0, -1, -1, -1, -1)), (1, (0, -1, -1, 0, -1)), (2, (0, -1, 0, -1, -1)), (1, (0, -1, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_2356789 : detFuel 7 Case0M [2, 3, 5, 6, 7, 8, 9] 3 = Case0DetS3_2356789Val := by
  all_goals rfl

def Case0DetS3_2456789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(14, (0, 0, 0, 0, 0)), (-1, (0, 0, 1, 0, 0))]), (3, [(73, (0, 0, 0, 0, 0)), (-11, (0, 0, 1, 0, 0))]), (4, [(1, (-1, 0, 0, 0, 1)), (1, (0, 0, 0, -1, 0)), (177, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (-41, (0, 0, 1, 0, 0)), (1, (1, 0, 0, 0, -1))]), (5, [(5, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 1, 0, 1)), (6, (0, 0, 0, -1, 0)), (202, (0, 0, 0, 0, 0)), (6, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, -1, 0)), (-61, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 1, 0)), (5, (1, 0, 0, 0, -1)), (-1, (1, 0, 1, 0, -1))]), (6, [(7, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 1)), (-3, (-1, 0, 1, 0, 1)), (9, (0, 0, 0, -1, 0)), (95, (0, 0, 0, 0, 0)), (9, (0, 0, 0, 1, 0)), (-3, (0, 0, 1, -1, 0)), (-31, (0, 0, 1, 0, 0)), (-3, (0, 0, 1, 1, 0)), (1, (1, 0, 0, -1, -1)), (7, (1, 0, 0, 0, -1)), (-3, (1, 0, 1, 0, -1))]), (7, [(2, (-1, 0, 0, 0, 1)), (2, (-1, 0, 0, 1, 1)), (-1, (-1, 0, 1, 0, 1)), (-1, (-1, 0, 1, 1, 1)), (3, (0, 0, 0, -1, 0)), (12, (0, 0, 0, 0, 0)), (3, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, -1, 0)), (-3, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 1, 0)), (2, (1, 0, 0, -1, -1)), (2, (1, 0, 0, 0, -1)), (-1, (1, 0, 1, -1, -1)), (-1, (1, 0, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_2456789 : detFuel 7 Case0M [2, 4, 5, 6, 7, 8, 9] 3 = Case0DetS3_2456789Val := by
  all_goals rfl

def Case0DetS3_3456789Val : UPoly := [(0, [(1, (0, 0, 0, 0, 0))]), (1, [(16, (0, 0, 0, 0, 0))]), (2, [(100, (0, 0, 0, 0, 0))]), (3, [(1, (-1, 0, 0, 0, 1)), (1, (0, 0, 0, -1, 0)), (311, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (1, 0, 0, 0, -1))]), (4, [(7, (-1, 0, 0, 0, 1)), (8, (0, 0, 0, -1, 0)), (506, (0, 0, 0, 0, 0)), (8, (0, 0, 0, 1, 0)), (7, (1, 0, 0, 0, -1))]), (5, [(16, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 1)), (20, (0, 0, 0, -1, 0)), (413, (0, 0, 0, 0, 0)), (20, (0, 0, 0, 1, 0)), (1, (1, 0, 0, -1, -1)), (16, (1, 0, 0, 0, -1))]), (6, [(13, (-1, 0, 0, 0, 1)), (4, (-1, 0, 0, 1, 1)), (17, (0, 0, 0, -1, 0)), (147, (0, 0, 0, 0, 0)), (17, (0, 0, 0, 1, 0)), (4, (1, 0, 0, -1, -1)), (13, (1, 0, 0, 0, -1))]), (7, [(3, (-1, 0, 0, 0, 1)), (3, (-1, 0, 0, 1, 1)), (4, (0, 0, 0, -1, 0)), (15, (0, 0, 0, 0, 0)), (4, (0, 0, 0, 1, 0)), (3, (1, 0, 0, -1, -1)), (3, (1, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS3_3456789 : detFuel 7 Case0M [3, 4, 5, 6, 7, 8, 9] 3 = Case0DetS3_3456789Val := by
  all_goals rfl

def Case0DetS2_01234789Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(-1, (0, -1, 0, 0, 0)), (12, (0, 0, 0, 0, 0))]), (4, [(-8, (0, -1, 0, 0, 0)), (54, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0))]), (5, [(1, (-1, 0, 0, 1, 1)), (-1, (0, -1, -1, 0, 0)), (-22, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 1, 0)), (1, (0, 0, -1, 0, 0)), (113, (0, 0, 0, 0, 0)), (8, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0))]), (6, [(7, (-1, 0, 0, 1, 1)), (-5, (0, -1, -1, 0, 0)), (-24, (0, -1, 0, 0, 0)), (-4, (0, -1, 0, 1, 0)), (5, (0, 0, -1, 0, 0)), (110, (0, 0, 0, 0, 0)), (20, (0, 0, 0, 1, 0)), (5, (0, 0, 1, 0, 0))]), (7, [(13, (-1, 0, 0, 1, 1)), (-6, (0, -1, -1, 0, 0)), (-1, (0, -1, -1, 1, 0)), (-9, (0, -1, 0, 0, 0)), (-4, (0, -1, 0, 1, 0)), (6, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, 0)), (43, (0, 0, 0, 0, 0)), (18, (0, 0, 0, 1, 0)), (6, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0))]), (8, [(1, (-1, 0, -1, 1, 1)), (5, (-1, 0, 0, 1, 1)), (1, (-1, 0, 1, 1, 1)), (-1, (0, -1, -1, 0, 0)), (-1, (0, -1, -1, 1, 0)), (-1, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 1, 0)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, 0)), (5, (0, 0, 0, 0, 0)), (5, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS2_01234789 : detFuel 8 Case0M [0, 1, 2, 3, 4, 7, 8, 9] 2 = Case0DetS2_01234789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [0, 2, 3, 4, 7, 8, 9] 3))) (addUP (mulEntry (Entry.diag 3) (detFuel 7 Case0M [0, 1, 3, 4, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [0, 1, 2, 4, 7, 8, 9] 3))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [0, 1, 2, 3, 4, 8, 9] 3))) ([])))) = Case0DetS2_01234789Val
  rw [Case0DetS3_0234789, Case0DetS3_0134789, Case0DetS3_0124789, Case0DetS3_0123489]
  all_goals rfl

def Case0DetS2_01235789Val : UPoly := [(2, [(-1, (0, 0, 0, 0, 0))]), (3, [(1, (0, -1, 0, 0, 0)), (-12, (0, 0, 0, 0, 0))]), (4, [(-1, (-1, 0, 0, 0, 1)), (9, (0, -1, 0, 0, 0)), (-1, (0, 0, 0, -1, 0)), (-53, (0, 0, 0, 0, 0))]), (5, [(-8, (-1, 0, 0, 0, 1)), (1, (0, -1, -1, 0, 0)), (1, (0, -1, 0, -1, 0)), (28, (0, -1, 0, 0, 0)), (-1, (0, 0, -1, 0, 0)), (-8, (0, 0, 0, -1, 0)), (-106, (0, 0, 0, 0, 0)), (-1, (0, 0, 1, 0, 0))]), (6, [(-20, (-1, 0, 0, 0, 1)), (6, (0, -1, -1, 0, 0)), (4, (0, -1, 0, -1, 0)), (37, (0, -1, 0, 0, 0)), (-5, (0, 0, -1, 0, 0)), (-20, (0, 0, 0, -1, 0)), (-97, (0, 0, 0, 0, 0)), (-5, (0, 0, 1, 0, 0))]), (7, [(-1, (-1, 0, -1, 0, 1)), (-18, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 1, 0, 1)), (1, (0, -1, -1, -1, 0)), (9, (0, -1, -1, 0, 0)), (4, (0, -1, 0, -1, 0)), (21, (0, -1, 0, 0, 0)), (-1, (0, 0, -1, -1, 0)), (-5, (0, 0, -1, 0, 0)), (-18, (0, 0, 0, -1, 0)), (-38, (0, 0, 0, 0, 0)), (-1, (0, 0, 1, -1, 0)), (-5, (0, 0, 1, 0, 0))]), (8, [(-1, (-1, 0, -1, 0, 1)), (-5, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 1, 0, 1)), (1, (0, -1, -1, -1, 0)), (4, (0, -1, -1, 0, 0)), (1, (0, -1, 0, -1, 0)), (4, (0, -1, 0, 0, 0)), (-1, (0, 0, -1, -1, 0)), (-1, (0, 0, -1, 0, 0)), (-5, (0, 0, 0, -1, 0)), (-5, (0, 0, 0, 0, 0)), (-1, (0, 0, 1, -1, 0)), (-1, (0, 0, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS2_01235789 : detFuel 8 Case0M [0, 1, 2, 3, 5, 7, 8, 9] 2 = Case0DetS2_01235789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [0, 2, 3, 5, 7, 8, 9] 3))) (addUP (mulEntry (Entry.diag 3) (detFuel 7 Case0M [0, 1, 3, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [0, 1, 2, 5, 7, 8, 9] 3))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [0, 1, 2, 3, 5, 8, 9] 3))) ([])))) = Case0DetS2_01235789Val
  rw [Case0DetS3_0235789, Case0DetS3_0135789, Case0DetS3_0125789, Case0DetS3_0123589]
  all_goals rfl

def Case0DetS2_01236789Val : UPoly := [(2, [(1, (-1, 0, 0, 0, 0))]), (3, [(13, (-1, 0, 0, 0, 0))]), (4, [(1, (-1, -1, 0, 0, 0)), (63, (-1, 0, 0, 0, 0)), (1, (0, 0, 0, 0, -1))]), (5, [(7, (-1, -1, 0, 0, 0)), (1, (-1, 0, -1, 0, 0)), (142, (-1, 0, 0, 0, 0)), (1, (-1, 0, 1, 0, 0)), (-1, (0, -1, 0, 0, -1)), (1, (0, 0, 0, -1, -1)), (8, (0, 0, 0, 0, -1))]), (6, [(1, (-1, -1, -1, 0, 0)), (16, (-1, -1, 0, 0, 0)), (5, (-1, 0, -1, 0, 0)), (150, (-1, 0, 0, 0, 0)), (5, (-1, 0, 1, 0, 0)), (-1, (0, -1, 0, -1, -1)), (-4, (0, -1, 0, 0, -1)), (7, (0, 0, 0, -1, -1)), (20, (0, 0, 0, 0, -1))]), (7, [(4, (-1, -1, -1, 0, 0)), (13, (-1, -1, 0, 0, 0)), (6, (-1, 0, -1, 0, 0)), (65, (-1, 0, 0, 0, 0)), (6, (-1, 0, 1, 0, 0)), (-1, (0, -1, -1, 0, -1)), (-3, (0, -1, 0, -1, -1)), (-4, (0, -1, 0, 0, -1)), (1, (0, 0, -1, 0, -1)), (13, (0, 0, 0, -1, -1)), (18, (0, 0, 0, 0, -1)), (1, (0, 0, 1, 0, -1))]), (8, [(3, (-1, -1, -1, 0, 0)), (3, (-1, -1, 0, 0, 0)), (1, (-1, 0, -1, 0, 0)), (8, (-1, 0, 0, 0, 0)), (1, (-1, 0, 1, 0, 0)), (-1, (0, -1, -1, -1, -1)), (-1, (0, -1, -1, 0, -1)), (-1, (0, -1, 0, -1, -1)), (-1, (0, -1, 0, 0, -1)), (1, (0, 0, -1, -1, -1)), (1, (0, 0, -1, 0, -1)), (5, (0, 0, 0, -1, -1)), (5, (0, 0, 0, 0, -1)), (1, (0, 0, 1, -1, -1)), (1, (0, 0, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS2_01236789 : detFuel 8 Case0M [0, 1, 2, 3, 6, 7, 8, 9] 2 = Case0DetS2_01236789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [0, 2, 3, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.diag 3) (detFuel 7 Case0M [0, 1, 3, 6, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [0, 1, 2, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 Case0M [0, 1, 2, 3, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [0, 1, 2, 3, 6, 8, 9] 3))) ([]))))) = Case0DetS2_01236789Val
  rw [Case0DetS3_0236789, Case0DetS3_0136789, Case0DetS3_0126789, Case0DetS3_0123789, Case0DetS3_0123689]
  all_goals rfl

def Case0DetS2_01346789Val : UPoly := [(2, [(-1, (0, 0, 0, 0, 0))]), (3, [(-12, (0, 0, 0, 0, 0)), (1, (0, 1, 0, 0, 0))]), (4, [(-54, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, 0)), (8, (0, 1, 0, 0, 0))]), (5, [(-113, (0, 0, 0, 0, 0)), (-8, (0, 0, 0, 1, 0)), (22, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, 0)), (1, (0, 1, 1, 0, 0))]), (6, [(-1, (-1, 0, 0, 1, 1)), (1, (-1, 1, 0, 1, 1)), (-110, (0, 0, 0, 0, 0)), (-20, (0, 0, 0, 1, 0)), (24, (0, 1, 0, 0, 0)), (4, (0, 1, 0, 1, 0)), (5, (0, 1, 1, 0, 0))]), (7, [(-4, (-1, 0, 0, 1, 1)), (3, (-1, 1, 0, 1, 1)), (-43, (0, 0, 0, 0, 0)), (-17, (0, 0, 0, 1, 0)), (9, (0, 1, 0, 0, 0)), (4, (0, 1, 0, 1, 0)), (6, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 1, 0))]), (8, [(-3, (-1, 0, 0, 1, 1)), (1, (-1, 1, 0, 1, 1)), (1, (-1, 1, 1, 1, 1)), (-4, (0, 0, 0, 0, 0)), (-4, (0, 0, 0, 1, 0)), (1, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, 0)), (1, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS2_01346789 : detFuel 8 Case0M [0, 1, 3, 4, 6, 7, 8, 9] 2 = Case0DetS2_01346789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [0, 3, 4, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [0, 1, 4, 6, 7, 8, 9] 3)) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 Case0M [0, 1, 3, 4, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [0, 1, 3, 4, 6, 8, 9] 3))) ([])))) = Case0DetS2_01346789Val
  rw [Case0DetS3_0346789, Case0DetS3_0146789, Case0DetS3_0134789, Case0DetS3_0134689]
  all_goals rfl

def Case0DetS2_01356789Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(13, (0, 0, 0, 0, 0)), (-1, (0, 1, 0, 0, 0))]), (4, [(1, (0, 0, 0, -1, 0)), (63, (0, 0, 0, 0, 0)), (-8, (0, 1, 0, 0, 0))]), (5, [(1, (-1, 0, 0, 0, 1)), (-1, (-1, 1, 0, 0, 1)), (8, (0, 0, 0, -1, 0)), (142, (0, 0, 0, 0, 0)), (-1, (0, 1, 0, -1, 0)), (-21, (0, 1, 0, 0, 0)), (-1, (0, 1, 1, 0, 0)), (1, (1, 0, 0, 0, -1))]), (6, [(5, (-1, 0, 0, 0, 1)), (-4, (-1, 1, 0, 0, 1)), (20, (0, 0, 0, -1, 0)), (152, (0, 0, 0, 0, 0)), (-4, (0, 1, 0, -1, 0)), (-21, (0, 1, 0, 0, 0)), (-5, (0, 1, 1, 0, 0)), (1, (1, 0, 0, -1, -1)), (5, (1, 0, 0, 0, -1))]), (7, [(7, (-1, 0, 0, 0, 1)), (-4, (-1, 1, 0, 0, 1)), (-1, (-1, 1, 1, 0, 1)), (17, (0, 0, 0, -1, 0)), (71, (0, 0, 0, 0, 0)), (-4, (0, 1, 0, -1, 0)), (-8, (0, 1, 0, 0, 0)), (-1, (0, 1, 1, -1, 0)), (-5, (0, 1, 1, 0, 0)), (4, (1, 0, 0, -1, -1)), (7, (1, 0, 0, 0, -1))]), (8, [(3, (-1, 0, 0, 0, 1)), (-1, (-1, 1, 0, 0, 1)), (-1, (-1, 1, 1, 0, 1)), (4, (0, 0, 0, -1, 0)), (10, (0, 0, 0, 0, 0)), (-1, (0, 1, 0, -1, 0)), (-1, (0, 1, 0, 0, 0)), (-1, (0, 1, 1, -1, 0)), (-1, (0, 1, 1, 0, 0)), (3, (1, 0, 0, -1, -1)), (3, (1, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS2_01356789 : detFuel 8 Case0M [0, 1, 3, 5, 6, 7, 8, 9] 2 = Case0DetS2_01356789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [0, 3, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [0, 1, 5, 6, 7, 8, 9] 3)) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 Case0M [0, 1, 3, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [0, 1, 3, 5, 6, 8, 9] 3))) ([])))) = Case0DetS2_01356789Val
  rw [Case0DetS3_0356789, Case0DetS3_0156789, Case0DetS3_0135789, Case0DetS3_0135689]
  all_goals rfl

def Case0DetS2_02345789Val : UPoly := [(2, [(-1, (1, 0, 0, 0, 0))]), (3, [(1, (0, 0, 0, 0, 1)), (-12, (1, 0, 0, 0, 0))]), (4, [(9, (0, 0, 0, 0, 1)), (-1, (0, 0, 0, 1, 1)), (-54, (1, 0, 0, 0, 0)), (-1, (1, 0, 0, 1, 0))]), (5, [(27, (0, 0, 0, 0, 1)), (-8, (0, 0, 0, 1, 1)), (-1, (1, 0, -1, 0, 0)), (-113, (1, 0, 0, 0, 0)), (-8, (1, 0, 0, 1, 0)), (-1, (1, 0, 1, 0, 0))]), (6, [(1, (0, 0, -1, 0, 1)), (31, (0, 0, 0, 0, 1)), (-20, (0, 0, 0, 1, 1)), (1, (0, 0, 1, 0, 1)), (-5, (1, 0, -1, 0, 0)), (-110, (1, 0, 0, 0, 0)), (-20, (1, 0, 0, 1, 0)), (-5, (1, 0, 1, 0, 0))]), (7, [(2, (0, 0, -1, 0, 1)), (-1, (0, 0, -1, 1, 1)), (10, (0, 0, 0, 0, 1)), (-18, (0, 0, 0, 1, 1)), (2, (0, 0, 1, 0, 1)), (-1, (0, 0, 1, 1, 1)), (-6, (1, 0, -1, 0, 0)), (-1, (1, 0, -1, 1, 0)), (-43, (1, 0, 0, 0, 0)), (-18, (1, 0, 0, 1, 0)), (-6, (1, 0, 1, 0, 0)), (-1, (1, 0, 1, 1, 0))]), (8, [(-1, (0, 0, -1, 1, 1)), (-5, (0, 0, 0, 1, 1)), (-1, (0, 0, 1, 1, 1)), (-1, (1, 0, -1, 0, 0)), (-1, (1, 0, -1, 1, 0)), (-5, (1, 0, 0, 0, 0)), (-5, (1, 0, 0, 1, 0)), (-1, (1, 0, 1, 0, 0)), (-1, (1, 0, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS2_02345789 : detFuel 8 Case0M [0, 2, 3, 4, 5, 7, 8, 9] 2 = Case0DetS2_02345789Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 Case0M [0, 3, 4, 5, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [0, 2, 4, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [0, 2, 3, 4, 5, 8, 9] 3))) ([]))) = Case0DetS2_02345789Val
  rw [Case0DetS3_0345789, Case0DetS3_0245789, Case0DetS3_0234589]
  all_goals rfl

def Case0DetS2_02346789Val : UPoly := [(1, [(-1, (0, 0, 0, 0, 0))]), (2, [(-15, (0, 0, 0, 0, 0))]), (3, [(-87, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, 0))]), (4, [(-1, (0, 0, -1, 0, 0)), (-248, (0, 0, 0, 0, 0)), (-11, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, 0, 0))]), (5, [(-1, (-1, 0, 0, 1, 1)), (-7, (0, 0, -1, 0, 0)), (-363, (0, 0, 0, 0, 0)), (-41, (0, 0, 0, 1, 0)), (-7, (0, 0, 1, 0, 0))]), (6, [(-7, (-1, 0, 0, 1, 1)), (-15, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 1, 0)), (-258, (0, 0, 0, 0, 0)), (-62, (0, 0, 0, 1, 0)), (-15, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 1, 0))]), (7, [(-13, (-1, 0, 0, 1, 1)), (-10, (0, 0, -1, 0, 0)), (-3, (0, 0, -1, 1, 0)), (-75, (0, 0, 0, 0, 0)), (-35, (0, 0, 0, 1, 0)), (-10, (0, 0, 1, 0, 0)), (-3, (0, 0, 1, 1, 0))]), (8, [(-1, (-1, 0, -1, 1, 1)), (-5, (-1, 0, 0, 1, 1)), (-1, (-1, 0, 1, 1, 1)), (-1, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 1, 0)), (-6, (0, 0, 0, 0, 0)), (-6, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS2_02346789 : detFuel 8 Case0M [0, 2, 3, 4, 6, 7, 8, 9] 2 = Case0DetS2_02346789Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 Case0M [0, 3, 4, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [0, 2, 4, 6, 7, 8, 9] 3)) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 Case0M [0, 2, 3, 4, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [0, 2, 3, 4, 6, 8, 9] 3))) ([])))) = Case0DetS2_02346789Val
  rw [Case0DetS3_0346789, Case0DetS3_0246789, Case0DetS3_0234789, Case0DetS3_0234689]
  all_goals rfl

def Case0DetS2_02356789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(16, (0, 0, 0, 0, 0))]), (3, [(1, (0, 0, 0, -1, 0)), (99, (0, 0, 0, 0, 0))]), (4, [(1, (-1, 0, 0, 0, 1)), (1, (0, 0, -1, 0, 0)), (11, (0, 0, 0, -1, 0)), (301, (0, 0, 0, 0, 0)), (1, (0, 0, 1, 0, 0)), (1, (1, 0, 0, 0, -1))]), (5, [(8, (-1, 0, 0, 0, 1)), (8, (0, 0, -1, 0, 0)), (41, (0, 0, 0, -1, 0)), (473, (0, 0, 0, 0, 0)), (8, (0, 0, 1, 0, 0)), (1, (1, 0, 0, -1, -1)), (8, (1, 0, 0, 0, -1))]), (6, [(20, (-1, 0, 0, 0, 1)), (1, (0, 0, -1, -1, 0)), (19, (0, 0, -1, 0, 0)), (62, (0, 0, 0, -1, 0)), (371, (0, 0, 0, 0, 0)), (1, (0, 0, 1, -1, 0)), (19, (0, 0, 1, 0, 0)), (7, (1, 0, 0, -1, -1)), (20, (1, 0, 0, 0, -1))]), (7, [(1, (-1, 0, -1, 0, 1)), (18, (-1, 0, 0, 0, 1)), (1, (-1, 0, 1, 0, 1)), (3, (0, 0, -1, -1, 0)), (14, (0, 0, -1, 0, 0)), (35, (0, 0, 0, -1, 0)), (129, (0, 0, 0, 0, 0)), (3, (0, 0, 1, -1, 0)), (14, (0, 0, 1, 0, 0)), (1, (1, 0, -1, 0, -1)), (13, (1, 0, 0, -1, -1)), (18, (1, 0, 0, 0, -1)), (1, (1, 0, 1, 0, -1))]), (8, [(1, (-1, 0, -1, 0, 1)), (5, (-1, 0, 0, 0, 1)), (1, (-1, 0, 1, 0, 1)), (1, (0, 0, -1, -1, 0)), (2, (0, 0, -1, 0, 0)), (6, (0, 0, 0, -1, 0)), (14, (0, 0, 0, 0, 0)), (1, (0, 0, 1, -1, 0)), (2, (0, 0, 1, 0, 0)), (1, (1, 0, -1, -1, -1)), (1, (1, 0, -1, 0, -1)), (5, (1, 0, 0, -1, -1)), (5, (1, 0, 0, 0, -1)), (1, (1, 0, 1, -1, -1)), (1, (1, 0, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS2_02356789 : detFuel 8 Case0M [0, 2, 3, 5, 6, 7, 8, 9] 2 = Case0DetS2_02356789Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 Case0M [0, 3, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [0, 2, 5, 6, 7, 8, 9] 3)) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 Case0M [0, 2, 3, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [0, 2, 3, 5, 6, 8, 9] 3))) ([])))) = Case0DetS2_02356789Val
  rw [Case0DetS3_0356789, Case0DetS3_0256789, Case0DetS3_0235789, Case0DetS3_0235689]
  all_goals rfl

def Case0DetS2_03456789Val : UPoly := [(3, [(1, (1, 1, 0, 0, 0))]), (4, [(-1, (0, 1, 0, 0, 1)), (8, (1, 1, 0, 0, 0))]), (5, [(-5, (0, 1, 0, 0, 1)), (1, (0, 1, 0, 1, 1)), (22, (1, 1, 0, 0, 0)), (1, (1, 1, 0, 1, 0)), (1, (1, 1, 1, 0, 0))]), (6, [(-7, (0, 1, 0, 0, 1)), (4, (0, 1, 0, 1, 1)), (-1, (0, 1, 1, 0, 1)), (24, (1, 1, 0, 0, 0)), (4, (1, 1, 0, 1, 0)), (5, (1, 1, 1, 0, 0))]), (7, [(-2, (0, 1, 0, 0, 1)), (4, (0, 1, 0, 1, 1)), (-2, (0, 1, 1, 0, 1)), (1, (0, 1, 1, 1, 1)), (9, (1, 1, 0, 0, 0)), (4, (1, 1, 0, 1, 0)), (6, (1, 1, 1, 0, 0)), (1, (1, 1, 1, 1, 0))]), (8, [(1, (0, 1, 0, 1, 1)), (1, (0, 1, 1, 1, 1)), (1, (1, 1, 0, 0, 0)), (1, (1, 1, 0, 1, 0)), (1, (1, 1, 1, 0, 0)), (1, (1, 1, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS2_03456789 : detFuel 8 Case0M [0, 3, 4, 5, 6, 7, 8, 9] 2 = Case0DetS2_03456789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [0, 4, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 Case0M [0, 3, 4, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [0, 3, 4, 5, 6, 8, 9] 3))) ([]))) = Case0DetS2_03456789Val
  rw [Case0DetS3_0456789, Case0DetS3_0345789, Case0DetS3_0345689]
  all_goals rfl

def Case0DetS2_12345789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(-1, (0, -1, 0, 0, 0)), (15, (0, 0, 0, 0, 0))]), (3, [(1, (-1, 0, 0, 0, 1)), (-12, (0, -1, 0, 0, 0)), (88, (0, 0, 0, 0, 0))]), (4, [(10, (-1, 0, 0, 0, 1)), (-1, (0, -1, -1, 0, 0)), (-53, (0, -1, 0, 0, 0)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (256, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0))]), (5, [(35, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 1)), (-9, (0, -1, -1, 0, 0)), (-1, (0, -1, 0, -1, 0)), (-108, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 1, 0)), (8, (0, 0, -1, 0, 0)), (8, (0, 0, 0, -1, 0)), (387, (0, 0, 0, 0, 0)), (8, (0, 0, 0, 1, 0)), (8, (0, 0, 1, 0, 0))]), (6, [(1, (-1, 0, -1, 0, 1)), (51, (-1, 0, 0, 0, 1)), (7, (-1, 0, 0, 1, 1)), (1, (-1, 0, 1, 0, 1)), (-25, (0, -1, -1, 0, 0)), (-4, (0, -1, 0, -1, 0)), (-103, (0, -1, 0, 0, 0)), (-4, (0, -1, 0, 1, 0)), (19, (0, 0, -1, 0, 0)), (20, (0, 0, 0, -1, 0)), (291, (0, 0, 0, 0, 0)), (20, (0, 0, 0, 1, 0)), (19, (0, 0, 1, 0, 0))]), (7, [(3, (-1, 0, -1, 0, 1)), (28, (-1, 0, 0, 0, 1)), (13, (-1, 0, 0, 1, 1)), (3, (-1, 0, 1, 0, 1)), (-1, (0, -1, -1, -1, 0)), (-24, (0, -1, -1, 0, 0)), (-1, (0, -1, -1, 1, 0)), (-4, (0, -1, 0, -1, 0)), (-42, (0, -1, 0, 0, 0)), (-4, (0, -1, 0, 1, 0)), (1, (0, 0, -1, -1, 0)), (14, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, 0)), (18, (0, 0, 0, -1, 0)), (96, (0, 0, 0, 0, 0)), (18, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, 0)), (14, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0))]), (8, [(1, (-1, 0, -1, 0, 1)), (1, (-1, 0, -1, 1, 1)), (5, (-1, 0, 0, 0, 1)), (5, (-1, 0, 0, 1, 1)), (1, (-1, 0, 1, 0, 1)), (1, (-1, 0, 1, 1, 1)), (-1, (0, -1, -1, -1, 0)), (-6, (0, -1, -1, 0, 0)), (-1, (0, -1, -1, 1, 0)), (-1, (0, -1, 0, -1, 0)), (-6, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 1, 0)), (1, (0, 0, -1, -1, 0)), (2, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, 0)), (5, (0, 0, 0, -1, 0)), (10, (0, 0, 0, 0, 0)), (5, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, 0)), (2, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS2_12345789 : detFuel 8 Case0M [1, 2, 3, 4, 5, 7, 8, 9] 2 = Case0DetS2_12345789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [2, 3, 4, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 Case0M [1, 3, 4, 5, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [1, 2, 4, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [1, 2, 3, 4, 5, 8, 9] 3))) ([])))) = Case0DetS2_12345789Val
  rw [Case0DetS3_2345789, Case0DetS3_1345789, Case0DetS3_1245789, Case0DetS3_1234589]
  all_goals rfl

def Case0DetS2_12346789Val : UPoly := [(1, [(-1, (-1, 0, 0, 0, 0))]), (2, [(-15, (-1, 0, 0, 0, 0))]), (3, [(-1, (-1, -1, 0, 0, 0)), (-88, (-1, 0, 0, 0, 0)), (-1, (0, 0, 0, 0, -1))]), (4, [(-9, (-1, -1, 0, 0, 0)), (-1, (-1, 0, -1, 0, 0)), (-257, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 1, 0, 0)), (1, (0, -1, 0, 0, -1)), (-10, (0, 0, 0, 0, -1))]), (5, [(-1, (-1, -1, -1, 0, 0)), (-29, (-1, -1, 0, 0, 0)), (-7, (-1, 0, -1, 0, 0)), (-392, (-1, 0, 0, 0, 0)), (-7, (-1, 0, 1, 0, 0)), (6, (0, -1, 0, 0, -1)), (-1, (0, 0, 0, -1, -1)), (-35, (0, 0, 0, 0, -1))]), (6, [(-6, (-1, -1, -1, 0, 0)), (-40, (-1, -1, 0, 0, 0)), (-15, (-1, 0, -1, 0, 0)), (-298, (-1, 0, 0, 0, 0)), (-15, (-1, 0, 1, 0, 0)), (1, (0, -1, -1, 0, -1)), (1, (0, -1, 0, -1, -1)), (11, (0, -1, 0, 0, -1)), (-1, (0, 0, -1, 0, -1)), (-7, (0, 0, 0, -1, -1)), (-51, (0, 0, 0, 0, -1)), (-1, (0, 0, 1, 0, -1))]), (7, [(-10, (-1, -1, -1, 0, 0)), (-22, (-1, -1, 0, 0, 0)), (-10, (-1, 0, -1, 0, 0)), (-97, (-1, 0, 0, 0, 0)), (-10, (-1, 0, 1, 0, 0)), (3, (0, -1, -1, 0, -1)), (3, (0, -1, 0, -1, -1)), (6, (0, -1, 0, 0, -1)), (-3, (0, 0, -1, 0, -1)), (-13, (0, 0, 0, -1, -1)), (-28, (0, 0, 0, 0, -1)), (-3, (0, 0, 1, 0, -1))]), (8, [(-4, (-1, -1, -1, 0, 0)), (-4, (-1, -1, 0, 0, 0)), (-1, (-1, 0, -1, 0, 0)), (-9, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 1, 0, 0)), (1, (0, -1, -1, -1, -1)), (1, (0, -1, -1, 0, -1)), (1, (0, -1, 0, -1, -1)), (1, (0, -1, 0, 0, -1)), (-1, (0, 0, -1, -1, -1)), (-1, (0, 0, -1, 0, -1)), (-5, (0, 0, 0, -1, -1)), (-5, (0, 0, 0, 0, -1)), (-1, (0, 0, 1, -1, -1)), (-1, (0, 0, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS2_12346789 : detFuel 8 Case0M [1, 2, 3, 4, 6, 7, 8, 9] 2 = Case0DetS2_12346789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [2, 3, 4, 6, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 Case0M [1, 3, 4, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [1, 2, 4, 6, 7, 8, 9] 3)) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 Case0M [1, 2, 3, 4, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [1, 2, 3, 4, 6, 8, 9] 3))) ([]))))) = Case0DetS2_12346789Val
  rw [Case0DetS3_2346789, Case0DetS3_1346789, Case0DetS3_1246789, Case0DetS3_1234789, Case0DetS3_1234689]
  all_goals rfl

def Case0DetS2_12356789Val : UPoly := [(2, [(-1, (-1, 0, 0, 0, 0))]), (3, [(1, (-1, 0, 0, -1, 0)), (-13, (-1, 0, 0, 0, 0))]), (4, [(-1, (-1, -1, 0, 0, 0)), (10, (-1, 0, 0, -1, 0)), (-63, (-1, 0, 0, 0, 0)), (-1, (0, 0, 0, -1, -1)), (-1, (0, 0, 0, 0, -1))]), (5, [(1, (-1, -1, 0, -1, 0)), (-7, (-1, -1, 0, 0, 0)), (-1, (-1, 0, -1, 0, 0)), (33, (-1, 0, 0, -1, 0)), (-142, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 1, 0, 0)), (1, (0, -1, 0, -1, -1)), (1, (0, -1, 0, 0, -1)), (-8, (0, 0, 0, -1, -1)), (-8, (0, 0, 0, 0, -1))]), (6, [(-1, (-1, -1, -1, 0, 0)), (4, (-1, -1, 0, -1, 0)), (-16, (-1, -1, 0, 0, 0)), (1, (-1, 0, -1, -1, 0)), (-5, (-1, 0, -1, 0, 0)), (42, (-1, 0, 0, -1, 0)), (-150, (-1, 0, 0, 0, 0)), (1, (-1, 0, 1, -1, 0)), (-5, (-1, 0, 1, 0, 0)), (5, (0, -1, 0, -1, -1)), (4, (0, -1, 0, 0, -1)), (-20, (0, 0, 0, -1, -1)), (-20, (0, 0, 0, 0, -1))]), (7, [(1, (-1, -1, -1, -1, 0)), (-4, (-1, -1, -1, 0, 0)), (4, (-1, -1, 0, -1, 0)), (-13, (-1, -1, 0, 0, 0)), (2, (-1, 0, -1, -1, 0)), (-6, (-1, 0, -1, 0, 0)), (17, (-1, 0, 0, -1, 0)), (-65, (-1, 0, 0, 0, 0)), (2, (-1, 0, 1, -1, 0)), (-6, (-1, 0, 1, 0, 0)), (1, (0, -1, -1, -1, -1)), (1, (0, -1, -1, 0, -1)), (7, (0, -1, 0, -1, -1)), (4, (0, -1, 0, 0, -1)), (-1, (0, 0, -1, -1, -1)), (-1, (0, 0, -1, 0, -1)), (-18, (0, 0, 0, -1, -1)), (-18, (0, 0, 0, 0, -1)), (-1, (0, 0, 1, -1, -1)), (-1, (0, 0, 1, 0, -1))]), (8, [(1, (-1, -1, -1, -1, 0)), (-3, (-1, -1, -1, 0, 0)), (1, (-1, -1, 0, -1, 0)), (-3, (-1, -1, 0, 0, 0)), (-1, (-1, 0, -1, 0, 0)), (1, (-1, 0, 0, -1, 0)), (-8, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 1, 0, 0)), (2, (0, -1, -1, -1, -1)), (1, (0, -1, -1, 0, -1)), (2, (0, -1, 0, -1, -1)), (1, (0, -1, 0, 0, -1)), (-1, (0, 0, -1, -1, -1)), (-1, (0, 0, -1, 0, -1)), (-5, (0, 0, 0, -1, -1)), (-5, (0, 0, 0, 0, -1)), (-1, (0, 0, 1, -1, -1)), (-1, (0, 0, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS2_12356789 : detFuel 8 Case0M [1, 2, 3, 5, 6, 7, 8, 9] 2 = Case0DetS2_12356789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [2, 3, 5, 6, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 Case0M [1, 3, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [1, 2, 5, 6, 7, 8, 9] 3)) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 Case0M [1, 2, 3, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [1, 2, 3, 5, 6, 8, 9] 3))) ([]))))) = Case0DetS2_12356789Val
  rw [Case0DetS3_2356789, Case0DetS3_1356789, Case0DetS3_1256789, Case0DetS3_1235789, Case0DetS3_1235689]
  all_goals rfl

def Case0DetS2_13456789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(16, (0, 0, 0, 0, 0)), (-1, (0, 1, 0, 0, 0))]), (3, [(100, (0, 0, 0, 0, 0)), (-11, (0, 1, 0, 0, 0))]), (4, [(1, (-1, 0, 0, 0, 1)), (-1, (-1, 1, 0, 0, 1)), (1, (0, 0, 0, -1, 0)), (311, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (-44, (0, 1, 0, 0, 0)), (-1, (0, 1, 1, 0, 0)), (1, (1, 0, 0, 0, -1))]), (5, [(7, (-1, 0, 0, 0, 1)), (-6, (-1, 1, 0, 0, 1)), (8, (0, 0, 0, -1, 0)), (506, (0, 0, 0, 0, 0)), (8, (0, 0, 0, 1, 0)), (-1, (0, 1, 0, -1, 0)), (-79, (0, 1, 0, 0, 0)), (-1, (0, 1, 0, 1, 0)), (-8, (0, 1, 1, 0, 0)), (7, (1, 0, 0, 0, -1))]), (6, [(16, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 1)), (-11, (-1, 1, 0, 0, 1)), (-1, (-1, 1, 0, 1, 1)), (-1, (-1, 1, 1, 0, 1)), (20, (0, 0, 0, -1, 0)), (413, (0, 0, 0, 0, 0)), (20, (0, 0, 0, 1, 0)), (-4, (0, 1, 0, -1, 0)), (-63, (0, 1, 0, 0, 0)), (-4, (0, 1, 0, 1, 0)), (-19, (0, 1, 1, 0, 0)), (1, (1, 0, 0, -1, -1)), (16, (1, 0, 0, 0, -1))]), (7, [(13, (-1, 0, 0, 0, 1)), (4, (-1, 0, 0, 1, 1)), (-6, (-1, 1, 0, 0, 1)), (-3, (-1, 1, 0, 1, 1)), (-3, (-1, 1, 1, 0, 1)), (17, (0, 0, 0, -1, 0)), (147, (0, 0, 0, 0, 0)), (17, (0, 0, 0, 1, 0)), (-4, (0, 1, 0, -1, 0)), (-20, (0, 1, 0, 0, 0)), (-4, (0, 1, 0, 1, 0)), (-1, (0, 1, 1, -1, 0)), (-14, (0, 1, 1, 0, 0)), (-1, (0, 1, 1, 1, 0)), (4, (1, 0, 0, -1, -1)), (13, (1, 0, 0, 0, -1))]), (8, [(3, (-1, 0, 0, 0, 1)), (3, (-1, 0, 0, 1, 1)), (-1, (-1, 1, 0, 0, 1)), (-1, (-1, 1, 0, 1, 1)), (-1, (-1, 1, 1, 0, 1)), (-1, (-1, 1, 1, 1, 1)), (4, (0, 0, 0, -1, 0)), (15, (0, 0, 0, 0, 0)), (4, (0, 0, 0, 1, 0)), (-1, (0, 1, 0, -1, 0)), (-2, (0, 1, 0, 0, 0)), (-1, (0, 1, 0, 1, 0)), (-1, (0, 1, 1, -1, 0)), (-2, (0, 1, 1, 0, 0)), (-1, (0, 1, 1, 1, 0)), (3, (1, 0, 0, -1, -1)), (3, (1, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS2_13456789 : detFuel 8 Case0M [1, 3, 4, 5, 6, 7, 8, 9] 2 = Case0DetS2_13456789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [3, 4, 5, 6, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [1, 4, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 Case0M [1, 3, 4, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [1, 3, 4, 5, 6, 8, 9] 3))) ([])))) = Case0DetS2_13456789Val
  rw [Case0DetS3_3456789, Case0DetS3_1456789, Case0DetS3_1345789, Case0DetS3_1345689]
  all_goals rfl

def Case0DetS2_23456789Val : UPoly := [(0, [(1, (0, 0, 0, 0, 0))]), (1, [(19, (0, 0, 0, 0, 0))]), (2, [(145, (0, 0, 0, 0, 0))]), (3, [(1, (-1, 0, 0, 0, 1)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (572, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0)), (1, (1, 0, 0, 0, -1))]), (4, [(10, (-1, 0, 0, 0, 1)), (11, (0, 0, -1, 0, 0)), (11, (0, 0, 0, -1, 0)), (1250, (0, 0, 0, 0, 0)), (11, (0, 0, 0, 1, 0)), (11, (0, 0, 1, 0, 0)), (10, (1, 0, 0, 0, -1))]), (5, [(35, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 1)), (41, (0, 0, -1, 0, 0)), (41, (0, 0, 0, -1, 0)), (1503, (0, 0, 0, 0, 0)), (41, (0, 0, 0, 1, 0)), (41, (0, 0, 1, 0, 0)), (1, (1, 0, 0, -1, -1)), (35, (1, 0, 0, 0, -1))]), (6, [(1, (-1, 0, -1, 0, 1)), (51, (-1, 0, 0, 0, 1)), (7, (-1, 0, 0, 1, 1)), (1, (-1, 0, 1, 0, 1)), (1, (0, 0, -1, -1, 0)), (61, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, 0)), (62, (0, 0, 0, -1, 0)), (928, (0, 0, 0, 0, 0)), (62, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, 0)), (61, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0)), (1, (1, 0, -1, 0, -1)), (7, (1, 0, 0, -1, -1)), (51, (1, 0, 0, 0, -1)), (1, (1, 0, 1, 0, -1))]), (7, [(3, (-1, 0, -1, 0, 1)), (28, (-1, 0, 0, 0, 1)), (13, (-1, 0, 0, 1, 1)), (3, (-1, 0, 1, 0, 1)), (3, (0, 0, -1, -1, 0)), (31, (0, 0, -1, 0, 0)), (3, (0, 0, -1, 1, 0)), (35, (0, 0, 0, -1, 0)), (254, (0, 0, 0, 0, 0)), (35, (0, 0, 0, 1, 0)), (3, (0, 0, 1, -1, 0)), (31, (0, 0, 1, 0, 0)), (3, (0, 0, 1, 1, 0)), (3, (1, 0, -1, 0, -1)), (13, (1, 0, 0, -1, -1)), (28, (1, 0, 0, 0, -1)), (3, (1, 0, 1, 0, -1))]), (8, [(1, (-1, 0, -1, 0, 1)), (1, (-1, 0, -1, 1, 1)), (5, (-1, 0, 0, 0, 1)), (5, (-1, 0, 0, 1, 1)), (1, (-1, 0, 1, 0, 1)), (1, (-1, 0, 1, 1, 1)), (1, (0, 0, -1, -1, 0)), (3, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, 0)), (6, (0, 0, 0, -1, 0)), (21, (0, 0, 0, 0, 0)), (6, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, 0)), (3, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0)), (1, (1, 0, -1, -1, -1)), (1, (1, 0, -1, 0, -1)), (5, (1, 0, 0, -1, -1)), (5, (1, 0, 0, 0, -1)), (1, (1, 0, 1, -1, -1)), (1, (1, 0, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS2_23456789 : detFuel 8 Case0M [2, 3, 4, 5, 6, 7, 8, 9] 2 = Case0DetS2_23456789Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 7 Case0M [3, 4, 5, 6, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [2, 4, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 Case0M [2, 3, 4, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case0M [2, 3, 4, 5, 6, 8, 9] 3))) ([])))) = Case0DetS2_23456789Val
  rw [Case0DetS3_3456789, Case0DetS3_2456789, Case0DetS3_2345789, Case0DetS3_2345689]
  all_goals rfl

def Case0DetS1_012346789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(-1, (-1, 0, 0, 0, 0)), (18, (0, 0, 0, 0, 0))]), (3, [(-15, (-1, 0, 0, 0, 0)), (130, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0))]), (4, [(-1, (-1, -1, 0, 0, 0)), (-88, (-1, 0, 0, 0, 0)), (1, (0, -1, 0, 0, 0)), (1, (0, 0, -1, 0, 0)), (-1, (0, 0, 0, 0, -1)), (485, (0, 0, 0, 0, 0)), (14, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0)), (1, (0, 1, 0, 0, 0))]), (5, [(-9, (-1, -1, 0, 0, 0)), (-1, (-1, 0, -1, 0, 0)), (-257, (-1, 0, 0, 0, 0)), (1, (-1, 0, 0, 1, 1)), (-1, (-1, 0, 1, 0, 0)), (1, (0, -1, 0, 0, -1)), (8, (0, -1, 0, 0, 0)), (10, (0, 0, -1, 0, 0)), (-10, (0, 0, 0, 0, -1)), (999, (0, 0, 0, 0, 0)), (72, (0, 0, 0, 1, 0)), (10, (0, 0, 1, 0, 0)), (8, (0, 1, 0, 0, 0))]), (6, [(-1, (-1, -1, -1, 0, 0)), (-29, (-1, -1, 0, 0, 0)), (-7, (-1, 0, -1, 0, 0)), (-392, (-1, 0, 0, 0, 0)), (9, (-1, 0, 0, 1, 1)), (-7, (-1, 0, 1, 0, 0)), (1, (0, -1, -1, 0, 0)), (6, (0, -1, 0, 0, -1)), (22, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, 0)), (35, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, 0)), (-1, (0, 0, 0, -1, -1)), (-35, (0, 0, 0, 0, -1)), (1121, (0, 0, 0, 0, 0)), (169, (0, 0, 0, 1, 0)), (35, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0)), (22, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, 0)), (1, (0, 1, 1, 0, 0))]), (7, [(-6, (-1, -1, -1, 0, 0)), (-40, (-1, -1, 0, 0, 0)), (-15, (-1, 0, -1, 0, 0)), (-298, (-1, 0, 0, 0, 0)), (26, (-1, 0, 0, 1, 1)), (-15, (-1, 0, 1, 0, 0)), (1, (-1, 1, 0, 1, 1)), (1, (0, -1, -1, 0, -1)), (5, (0, -1, -1, 0, 0)), (1, (0, -1, 0, -1, -1)), (11, (0, -1, 0, 0, -1)), (24, (0, -1, 0, 0, 0)), (4, (0, -1, 0, 1, 0)), (-1, (0, 0, -1, 0, -1)), (50, (0, 0, -1, 0, 0)), (6, (0, 0, -1, 1, 0)), (-7, (0, 0, 0, -1, -1)), (-51, (0, 0, 0, 0, -1)), (629, (0, 0, 0, 0, 0)), (181, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, 0, -1)), (50, (0, 0, 1, 0, 0)), (6, (0, 0, 1, 1, 0)), (24, (0, 1, 0, 0, 0)), (4, (0, 1, 0, 1, 0)), (5, (0, 1, 1, 0, 0))]), (8, [(-10, (-1, -1, -1, 0, 0)), (-22, (-1, -1, 0, 0, 0)), (-10, (-1, 0, -1, 0, 0)), (1, (-1, 0, -1, 1, 1)), (-97, (-1, 0, 0, 0, 0)), (27, (-1, 0, 0, 1, 1)), (-10, (-1, 0, 1, 0, 0)), (1, (-1, 0, 1, 1, 1)), (3, (-1, 1, 0, 1, 1)), (3, (0, -1, -1, 0, -1)), (6, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 1, 0)), (3, (0, -1, 0, -1, -1)), (6, (0, -1, 0, 0, -1)), (9, (0, -1, 0, 0, 0)), (4, (0, -1, 0, 1, 0)), (-3, (0, 0, -1, 0, -1)), (25, (0, 0, -1, 0, 0)), (9, (0, 0, -1, 1, 0)), (-13, (0, 0, 0, -1, -1)), (-28, (0, 0, 0, 0, -1)), (145, (0, 0, 0, 0, 0)), (76, (0, 0, 0, 1, 0)), (-3, (0, 0, 1, 0, -1)), (25, (0, 0, 1, 0, 0)), (9, (0, 0, 1, 1, 0)), (9, (0, 1, 0, 0, 0)), (4, (0, 1, 0, 1, 0)), (6, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 1, 0))]), (9, [(-4, (-1, -1, -1, 0, 0)), (-4, (-1, -1, 0, 0, 0)), (-1, (-1, 0, -1, 0, 0)), (2, (-1, 0, -1, 1, 1)), (-9, (-1, 0, 0, 0, 0)), (7, (-1, 0, 0, 1, 1)), (-1, (-1, 0, 1, 0, 0)), (2, (-1, 0, 1, 1, 1)), (1, (-1, 1, 0, 1, 1)), (1, (-1, 1, 1, 1, 1)), (1, (0, -1, -1, -1, -1)), (1, (0, -1, -1, 0, -1)), (1, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 1, 0)), (1, (0, -1, 0, -1, -1)), (1, (0, -1, 0, 0, -1)), (1, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, 0)), (-1, (0, 0, -1, -1, -1)), (-1, (0, 0, -1, 0, -1)), (2, (0, 0, -1, 0, 0)), (2, (0, 0, -1, 1, 0)), (-5, (0, 0, 0, -1, -1)), (-5, (0, 0, 0, 0, -1)), (9, (0, 0, 0, 0, 0)), (9, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, -1, -1)), (-1, (0, 0, 1, 0, -1)), (2, (0, 0, 1, 0, 0)), (2, (0, 0, 1, 1, 0)), (1, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, 0)), (1, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS1_012346789 : detFuel 9 Case0M [0, 1, 2, 3, 4, 6, 7, 8, 9] 1 = Case0DetS1_012346789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case0M [1, 2, 3, 4, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 8 Case0M [0, 2, 3, 4, 6, 7, 8, 9] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case0M [0, 1, 3, 4, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case0M [0, 1, 2, 3, 4, 7, 8, 9] 2))) ([])))) = Case0DetS1_012346789Val
  rw [Case0DetS2_12346789, Case0DetS2_02346789, Case0DetS2_01346789, Case0DetS2_01234789]
  all_goals rfl

def Case0DetS1_012356789Val : UPoly := [(1, [(-1, (0, 0, 0, 0, 0))]), (2, [(-19, (0, 0, 0, 0, 0))]), (3, [(-1, (-1, 0, 0, 0, 0)), (-1, (0, 0, 0, -1, 0)), (-144, (0, 0, 0, 0, 0))]), (4, [(1, (-1, 0, 0, -1, 0)), (-13, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 0, 0, 1)), (-1, (0, -1, 0, 0, 0)), (-1, (0, 0, -1, 0, 0)), (-14, (0, 0, 0, -1, 0)), (-560, (0, 0, 0, 0, 0)), (-1, (0, 0, 1, 0, 0)), (-1, (0, 1, 0, 0, 0)), (-1, (1, 0, 0, 0, -1))]), (5, [(-1, (-1, -1, 0, 0, 0)), (10, (-1, 0, 0, -1, 0)), (-63, (-1, 0, 0, 0, 0)), (-10, (-1, 0, 0, 0, 1)), (-8, (0, -1, 0, 0, 0)), (-11, (0, 0, -1, 0, 0)), (-1, (0, 0, 0, -1, -1)), (-72, (0, 0, 0, -1, 0)), (-1, (0, 0, 0, 0, -1)), (-1197, (0, 0, 0, 0, 0)), (-11, (0, 0, 1, 0, 0)), (-8, (0, 1, 0, 0, 0)), (-1, (1, 0, 0, -1, -1)), (-10, (1, 0, 0, 0, -1))]), (6, [(1, (-1, -1, 0, -1, 0)), (-7, (-1, -1, 0, 0, 0)), (-1, (-1, 0, -1, 0, 0)), (33, (-1, 0, 0, -1, 0)), (-142, (-1, 0, 0, 0, 0)), (-35, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 1, 0, 0)), (-1, (-1, 1, 0, 0, 1)), (-1, (0, -1, -1, 0, 0)), (1, (0, -1, 0, -1, -1)), (-1, (0, -1, 0, -1, 0)), (1, (0, -1, 0, 0, -1)), (-21, (0, -1, 0, 0, 0)), (-1, (0, 0, -1, -1, 0)), (-41, (0, 0, -1, 0, 0)), (-8, (0, 0, 0, -1, -1)), (-169, (0, 0, 0, -1, 0)), (-8, (0, 0, 0, 0, -1)), (-1400, (0, 0, 0, 0, 0)), (-1, (0, 0, 1, -1, 0)), (-41, (0, 0, 1, 0, 0)), (-1, (0, 1, 0, -1, 0)), (-21, (0, 1, 0, 0, 0)), (-1, (0, 1, 1, 0, 0)), (-1, (1, -1, 0, 0, -1)), (-9, (1, 0, 0, -1, -1)), (-35, (1, 0, 0, 0, -1))]), (7, [(-1, (-1, -1, -1, 0, 0)), (4, (-1, -1, 0, -1, 0)), (-16, (-1, -1, 0, 0, 0)), (1, (-1, 0, -1, -1, 0)), (-5, (-1, 0, -1, 0, 0)), (-1, (-1, 0, -1, 0, 1)), (42, (-1, 0, 0, -1, 0)), (-150, (-1, 0, 0, 0, 0)), (-53, (-1, 0, 0, 0, 1)), (1, (-1, 0, 1, -1, 0)), (-5, (-1, 0, 1, 0, 0)), (-1, (-1, 0, 1, 0, 1)), (-4, (-1, 1, 0, 0, 1)), (-5, (0, -1, -1, 0, 0)), (5, (0, -1, 0, -1, -1)), (-4, (0, -1, 0, -1, 0)), (4, (0, -1, 0, 0, -1)), (-21, (0, -1, 0, 0, 0)), (-6, (0, 0, -1, -1, 0)), (-61, (0, 0, -1, 0, 0)), (-20, (0, 0, 0, -1, -1)), (-181, (0, 0, 0, -1, 0)), (-20, (0, 0, 0, 0, -1)), (-843, (0, 0, 0, 0, 0)), (-6, (0, 0, 1, -1, 0)), (-61, (0, 0, 1, 0, 0)), (-4, (0, 1, 0, -1, 0)), (-21, (0, 1, 0, 0, 0)), (-5, (0, 1, 1, 0, 0)), (-1, (1, -1, 0, -1, -1)), (-4, (1, -1, 0, 0, -1)), (-1, (1, 0, -1, 0, -1)), (-26, (1, 0, 0, -1, -1)), (-53, (1, 0, 0, 0, -1)), (-1, (1, 0, 1, 0, -1))]), (8, [(1, (-1, -1, -1, -1, 0)), (-4, (-1, -1, -1, 0, 0)), (4, (-1, -1, 0, -1, 0)), (-13, (-1, -1, 0, 0, 0)), (2, (-1, 0, -1, -1, 0)), (-6, (-1, 0, -1, 0, 0)), (-3, (-1, 0, -1, 0, 1)), (17, (-1, 0, 0, -1, 0)), (-65, (-1, 0, 0, 0, 0)), (-34, (-1, 0, 0, 0, 1)), (2, (-1, 0, 1, -1, 0)), (-6, (-1, 0, 1, 0, 0)), (-3, (-1, 0, 1, 0, 1)), (-4, (-1, 1, 0, 0, 1)), (-1, (-1, 1, 1, 0, 1)), (1, (0, -1, -1, -1, -1)), (-1, (0, -1, -1, -1, 0)), (1, (0, -1, -1, 0, -1)), (-5, (0, -1, -1, 0, 0)), (7, (0, -1, 0, -1, -1)), (-4, (0, -1, 0, -1, 0)), (4, (0, -1, 0, 0, -1)), (-8, (0, -1, 0, 0, 0)), (-1, (0, 0, -1, -1, -1)), (-9, (0, 0, -1, -1, 0)), (-1, (0, 0, -1, 0, -1)), (-33, (0, 0, -1, 0, 0)), (-18, (0, 0, 0, -1, -1)), (-76, (0, 0, 0, -1, 0)), (-18, (0, 0, 0, 0, -1)), (-227, (0, 0, 0, 0, 0)), (-1, (0, 0, 1, -1, -1)), (-9, (0, 0, 1, -1, 0)), (-1, (0, 0, 1, 0, -1)), (-33, (0, 0, 1, 0, 0)), (-4, (0, 1, 0, -1, 0)), (-8, (0, 1, 0, 0, 0)), (-1, (0, 1, 1, -1, 0)), (-5, (0, 1, 1, 0, 0)), (-1, (1, -1, -1, 0, -1)), (-3, (1, -1, 0, -1, -1)), (-4, (1, -1, 0, 0, -1)), (-1, (1, 0, -1, -1, -1)), (-3, (1, 0, -1, 0, -1)), (-27, (1, 0, 0, -1, -1)), (-34, (1, 0, 0, 0, -1)), (-1, (1, 0, 1, -1, -1)), (-3, (1, 0, 1, 0, -1))]), (9, [(1, (-1, -1, -1, -1, 0)), (-3, (-1, -1, -1, 0, 0)), (1, (-1, -1, 0, -1, 0)), (-3, (-1, -1, 0, 0, 0)), (-1, (-1, 0, -1, 0, 0)), (-2, (-1, 0, -1, 0, 1)), (1, (-1, 0, 0, -1, 0)), (-8, (-1, 0, 0, 0, 0)), (-7, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 1, 0, 0)), (-2, (-1, 0, 1, 0, 1)), (-1, (-1, 1, 0, 0, 1)), (-1, (-1, 1, 1, 0, 1)), (2, (0, -1, -1, -1, -1)), (-1, (0, -1, -1, -1, 0)), (1, (0, -1, -1, 0, -1)), (-1, (0, -1, -1, 0, 0)), (2, (0, -1, 0, -1, -1)), (-1, (0, -1, 0, -1, 0)), (1, (0, -1, 0, 0, -1)), (-1, (0, -1, 0, 0, 0)), (-1, (0, 0, -1, -1, -1)), (-2, (0, 0, -1, -1, 0)), (-1, (0, 0, -1, 0, -1)), (-4, (0, 0, -1, 0, 0)), (-5, (0, 0, 0, -1, -1)), (-9, (0, 0, 0, -1, 0)), (-5, (0, 0, 0, 0, -1)), (-19, (0, 0, 0, 0, 0)), (-1, (0, 0, 1, -1, -1)), (-2, (0, 0, 1, -1, 0)), (-1, (0, 0, 1, 0, -1)), (-4, (0, 0, 1, 0, 0)), (-1, (0, 1, 0, -1, 0)), (-1, (0, 1, 0, 0, 0)), (-1, (0, 1, 1, -1, 0)), (-1, (0, 1, 1, 0, 0)), (-1, (1, -1, -1, -1, -1)), (-1, (1, -1, -1, 0, -1)), (-1, (1, -1, 0, -1, -1)), (-1, (1, -1, 0, 0, -1)), (-2, (1, 0, -1, -1, -1)), (-2, (1, 0, -1, 0, -1)), (-7, (1, 0, 0, -1, -1)), (-7, (1, 0, 0, 0, -1)), (-2, (1, 0, 1, -1, -1)), (-2, (1, 0, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS1_012356789 : detFuel 9 Case0M [0, 1, 2, 3, 5, 6, 7, 8, 9] 1 = Case0DetS1_012356789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case0M [1, 2, 3, 5, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 8 Case0M [0, 2, 3, 5, 6, 7, 8, 9] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case0M [0, 1, 3, 5, 6, 7, 8, 9] 2)) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0)) (detFuel 8 Case0M [0, 1, 2, 3, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case0M [0, 1, 2, 3, 5, 7, 8, 9] 2))) ([]))))) = Case0DetS1_012356789Val
  rw [Case0DetS2_12356789, Case0DetS2_02356789, Case0DetS2_01356789, Case0DetS2_01236789, Case0DetS2_01235789]
  all_goals rfl

def Case0DetS1_023456789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(19, (0, 0, 0, 0, 0)), (-1, (1, 0, 0, 0, 0))]), (3, [(145, (0, 0, 0, 0, 0)), (-14, (1, 0, 0, 0, 0))]), (4, [(1, (-1, 0, 0, 0, 1)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (572, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 0, 1)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0)), (1, (1, 0, 0, 0, -1)), (-75, (1, 0, 0, 0, 0)), (-1, (1, 0, 0, 1, 0)), (-1, (1, 1, 0, 0, 0))]), (5, [(10, (-1, 0, 0, 0, 1)), (11, (0, 0, -1, 0, 0)), (11, (0, 0, 0, -1, 0)), (1250, (0, 0, 0, 0, 0)), (-9, (0, 0, 0, 0, 1)), (11, (0, 0, 0, 1, 0)), (1, (0, 0, 0, 1, 1)), (11, (0, 0, 1, 0, 0)), (1, (0, 1, 0, 0, 1)), (-1, (1, 0, -1, 0, 0)), (10, (1, 0, 0, 0, -1)), (-194, (1, 0, 0, 0, 0)), (-10, (1, 0, 0, 1, 0)), (-1, (1, 0, 1, 0, 0)), (-8, (1, 1, 0, 0, 0))]), (6, [(35, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 1)), (41, (0, 0, -1, 0, 0)), (41, (0, 0, 0, -1, 0)), (1503, (0, 0, 0, 0, 0)), (-27, (0, 0, 0, 0, 1)), (41, (0, 0, 0, 1, 0)), (7, (0, 0, 0, 1, 1)), (41, (0, 0, 1, 0, 0)), (5, (0, 1, 0, 0, 1)), (-1, (0, 1, 0, 1, 1)), (-6, (1, 0, -1, 0, 0)), (1, (1, 0, 0, -1, -1)), (35, (1, 0, 0, 0, -1)), (-250, (1, 0, 0, 0, 0)), (-33, (1, 0, 0, 1, 0)), (-6, (1, 0, 1, 0, 0)), (-22, (1, 1, 0, 0, 0)), (-1, (1, 1, 0, 1, 0)), (-1, (1, 1, 1, 0, 0))]), (7, [(1, (-1, 0, -1, 0, 1)), (51, (-1, 0, 0, 0, 1)), (7, (-1, 0, 0, 1, 1)), (1, (-1, 0, 1, 0, 1)), (1, (0, 0, -1, -1, 0)), (61, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 0, 1)), (1, (0, 0, -1, 1, 0)), (62, (0, 0, 0, -1, 0)), (928, (0, 0, 0, 0, 0)), (-31, (0, 0, 0, 0, 1)), (62, (0, 0, 0, 1, 0)), (13, (0, 0, 0, 1, 1)), (1, (0, 0, 1, -1, 0)), (61, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 0, 1)), (1, (0, 0, 1, 1, 0)), (7, (0, 1, 0, 0, 1)), (-4, (0, 1, 0, 1, 1)), (1, (0, 1, 1, 0, 1)), (1, (1, 0, -1, 0, -1)), (-10, (1, 0, -1, 0, 0)), (-1, (1, 0, -1, 1, 0)), (7, (1, 0, 0, -1, -1)), (51, (1, 0, 0, 0, -1)), (-148, (1, 0, 0, 0, 0)), (-42, (1, 0, 0, 1, 0)), (1, (1, 0, 1, 0, -1)), (-10, (1, 0, 1, 0, 0)), (-1, (1, 0, 1, 1, 0)), (-24, (1, 1, 0, 0, 0)), (-4, (1, 1, 0, 1, 0)), (-5, (1, 1, 1, 0, 0))]), (8, [(3, (-1, 0, -1, 0, 1)), (28, (-1, 0, 0, 0, 1)), (13, (-1, 0, 0, 1, 1)), (3, (-1, 0, 1, 0, 1)), (3, (0, 0, -1, -1, 0)), (31, (0, 0, -1, 0, 0)), (-2, (0, 0, -1, 0, 1)), (3, (0, 0, -1, 1, 0)), (1, (0, 0, -1, 1, 1)), (35, (0, 0, 0, -1, 0)), (254, (0, 0, 0, 0, 0)), (-10, (0, 0, 0, 0, 1)), (35, (0, 0, 0, 1, 0)), (5, (0, 0, 0, 1, 1)), (3, (0, 0, 1, -1, 0)), (31, (0, 0, 1, 0, 0)), (-2, (0, 0, 1, 0, 1)), (3, (0, 0, 1, 1, 0)), (1, (0, 0, 1, 1, 1)), (2, (0, 1, 0, 0, 1)), (-4, (0, 1, 0, 1, 1)), (2, (0, 1, 1, 0, 1)), (-1, (0, 1, 1, 1, 1)), (3, (1, 0, -1, 0, -1)), (-4, (1, 0, -1, 0, 0)), (-2, (1, 0, -1, 1, 0)), (13, (1, 0, 0, -1, -1)), (28, (1, 0, 0, 0, -1)), (-32, (1, 0, 0, 0, 0)), (-17, (1, 0, 0, 1, 0)), (3, (1, 0, 1, 0, -1)), (-4, (1, 0, 1, 0, 0)), (-2, (1, 0, 1, 1, 0)), (-9, (1, 1, 0, 0, 0)), (-4, (1, 1, 0, 1, 0)), (-6, (1, 1, 1, 0, 0)), (-1, (1, 1, 1, 1, 0))]), (9, [(1, (-1, 0, -1, 0, 1)), (1, (-1, 0, -1, 1, 1)), (5, (-1, 0, 0, 0, 1)), (5, (-1, 0, 0, 1, 1)), (1, (-1, 0, 1, 0, 1)), (1, (-1, 0, 1, 1, 1)), (1, (0, 0, -1, -1, 0)), (3, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, 0)), (6, (0, 0, 0, -1, 0)), (21, (0, 0, 0, 0, 0)), (6, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, 0)), (3, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0)), (-1, (0, 1, 0, 1, 1)), (-1, (0, 1, 1, 1, 1)), (1, (1, 0, -1, -1, -1)), (1, (1, 0, -1, 0, -1)), (5, (1, 0, 0, -1, -1)), (5, (1, 0, 0, 0, -1)), (-1, (1, 0, 0, 0, 0)), (-1, (1, 0, 0, 1, 0)), (1, (1, 0, 1, -1, -1)), (1, (1, 0, 1, 0, -1)), (-1, (1, 1, 0, 0, 0)), (-1, (1, 1, 0, 1, 0)), (-1, (1, 1, 1, 0, 0)), (-1, (1, 1, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS1_023456789 : detFuel 9 Case0M [0, 2, 3, 4, 5, 6, 7, 8, 9] 1 = Case0DetS1_023456789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case0M [2, 3, 4, 5, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case0M [0, 3, 4, 5, 6, 7, 8, 9] 2))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0)) (detFuel 8 Case0M [0, 2, 3, 4, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case0M [0, 2, 3, 4, 5, 7, 8, 9] 2))) ([])))) = Case0DetS1_023456789Val
  rw [Case0DetS2_23456789, Case0DetS2_03456789, Case0DetS2_02346789, Case0DetS2_02345789]
  all_goals rfl

def Case0DetS1_123456789Val : UPoly := [(0, [(1, (0, 0, 0, 0, 0))]), (1, [(22, (0, 0, 0, 0, 0))]), (2, [(199, (0, 0, 0, 0, 0))]), (3, [(1, (-1, 0, 0, 0, 1)), (1, (0, -1, 0, 0, 0)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (961, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0)), (1, (0, 1, 0, 0, 0)), (1, (1, 0, 0, 0, -1))]), (4, [(12, (-1, 0, 0, 0, 1)), (11, (0, -1, 0, 0, 0)), (14, (0, 0, -1, 0, 0)), (14, (0, 0, 0, -1, 0)), (2690, (0, 0, 0, 0, 0)), (14, (0, 0, 0, 1, 0)), (14, (0, 0, 1, 0, 0)), (11, (0, 1, 0, 0, 0)), (12, (1, 0, 0, 0, -1))]), (5, [(54, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 1)), (1, (-1, 1, 0, 0, 1)), (1, (0, -1, -1, 0, 0)), (44, (0, -1, 0, 0, 0)), (72, (0, 0, -1, 0, 0)), (72, (0, 0, 0, -1, 0)), (4429, (0, 0, 0, 0, 0)), (72, (0, 0, 0, 1, 0)), (72, (0, 0, 1, 0, 0)), (44, (0, 1, 0, 0, 0)), (1, (0, 1, 1, 0, 0)), (1, (1, -1, 0, 0, -1)), (1, (1, 0, 0, -1, -1)), (54, (1, 0, 0, 0, -1))]), (6, [(1, (-1, 0, -1, 0, 1)), (114, (-1, 0, 0, 0, 1)), (9, (-1, 0, 0, 1, 1)), (1, (-1, 0, 1, 0, 1)), (6, (-1, 1, 0, 0, 1)), (8, (0, -1, -1, 0, 0)), (1, (0, -1, 0, -1, 0)), (79, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, 0)), (1, (0, 0, -1, -1, 0)), (169, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, 0)), (169, (0, 0, 0, -1, 0)), (4152, (0, 0, 0, 0, 0)), (169, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, 0)), (169, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0)), (1, (0, 1, 0, -1, 0)), (79, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, 0)), (8, (0, 1, 1, 0, 0)), (6, (1, -1, 0, 0, -1)), (1, (1, 0, -1, 0, -1)), (9, (1, 0, 0, -1, -1)), (114, (1, 0, 0, 0, -1)), (1, (1, 0, 1, 0, -1))]), (7, [(5, (-1, 0, -1, 0, 1)), (114, (-1, 0, 0, 0, 1)), (26, (-1, 0, 0, 1, 1)), (5, (-1, 0, 1, 0, 1)), (11, (-1, 1, 0, 0, 1)), (1, (-1, 1, 0, 1, 1)), (1, (-1, 1, 1, 0, 1)), (19, (0, -1, -1, 0, 0)), (4, (0, -1, 0, -1, 0)), (63, (0, -1, 0, 0, 0)), (4, (0, -1, 0, 1, 0)), (6, (0, 0, -1, -1, 0)), (180, (0, 0, -1, 0, 0)), (6, (0, 0, -1, 1, 0)), (181, (0, 0, 0, -1, 0)), (2036, (0, 0, 0, 0, 0)), (181, (0, 0, 0, 1, 0)), (6, (0, 0, 1, -1, 0)), (180, (0, 0, 1, 0, 0)), (6, (0, 0, 1, 1, 0)), (4, (0, 1, 0, -1, 0)), (63, (0, 1, 0, 0, 0)), (4, (0, 1, 0, 1, 0)), (19, (0, 1, 1, 0, 0)), (1, (1, -1, -1, 0, -1)), (1, (1, -1, 0, -1, -1)), (11, (1, -1, 0, 0, -1)), (5, (1, 0, -1, 0, -1)), (26, (1, 0, 0, -1, -1)), (114, (1, 0, 0, 0, -1)), (5, (1, 0, 1, 0, -1))]), (8, [(7, (-1, 0, -1, 0, 1)), (1, (-1, 0, -1, 1, 1)), (48, (-1, 0, 0, 0, 1)), (27, (-1, 0, 0, 1, 1)), (7, (-1, 0, 1, 0, 1)), (1, (-1, 0, 1, 1, 1)), (6, (-1, 1, 0, 0, 1)), (3, (-1, 1, 0, 1, 1)), (3, (-1, 1, 1, 0, 1)), (1, (0, -1, -1, -1, 0)), (14, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 1, 0)), (4, (0, -1, 0, -1, 0)), (20, (0, -1, 0, 0, 0)), (4, (0, -1, 0, 1, 0)), (9, (0, 0, -1, -1, 0)), (72, (0, 0, -1, 0, 0)), (9, (0, 0, -1, 1, 0)), (76, (0, 0, 0, -1, 0)), (443, (0, 0, 0, 0, 0)), (76, (0, 0, 0, 1, 0)), (9, (0, 0, 1, -1, 0)), (72, (0, 0, 1, 0, 0)), (9, (0, 0, 1, 1, 0)), (4, (0, 1, 0, -1, 0)), (20, (0, 1, 0, 0, 0)), (4, (0, 1, 0, 1, 0)), (1, (0, 1, 1, -1, 0)), (14, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 1, 0)), (3, (1, -1, -1, 0, -1)), (3, (1, -1, 0, -1, -1)), (6, (1, -1, 0, 0, -1)), (1, (1, 0, -1, -1, -1)), (7, (1, 0, -1, 0, -1)), (27, (1, 0, 0, -1, -1)), (48, (1, 0, 0, 0, -1)), (1, (1, 0, 1, -1, -1)), (7, (1, 0, 1, 0, -1))]), (9, [(2, (-1, 0, -1, 0, 1)), (2, (-1, 0, -1, 1, 1)), (7, (-1, 0, 0, 0, 1)), (7, (-1, 0, 0, 1, 1)), (2, (-1, 0, 1, 0, 1)), (2, (-1, 0, 1, 1, 1)), (1, (-1, 1, 0, 0, 1)), (1, (-1, 1, 0, 1, 1)), (1, (-1, 1, 1, 0, 1)), (1, (-1, 1, 1, 1, 1)), (1, (0, -1, -1, -1, 0)), (2, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 1, 0)), (1, (0, -1, 0, -1, 0)), (2, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, 0)), (2, (0, 0, -1, -1, 0)), (6, (0, 0, -1, 0, 0)), (2, (0, 0, -1, 1, 0)), (9, (0, 0, 0, -1, 0)), (29, (0, 0, 0, 0, 0)), (9, (0, 0, 0, 1, 0)), (2, (0, 0, 1, -1, 0)), (6, (0, 0, 1, 0, 0)), (2, (0, 0, 1, 1, 0)), (1, (0, 1, 0, -1, 0)), (2, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, 0)), (1, (0, 1, 1, -1, 0)), (2, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 1, 0)), (1, (1, -1, -1, -1, -1)), (1, (1, -1, -1, 0, -1)), (1, (1, -1, 0, -1, -1)), (1, (1, -1, 0, 0, -1)), (2, (1, 0, -1, -1, -1)), (2, (1, 0, -1, 0, -1)), (7, (1, 0, 0, -1, -1)), (7, (1, 0, 0, 0, -1)), (2, (1, 0, 1, -1, -1)), (2, (1, 0, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS1_123456789 : detFuel 9 Case0M [1, 2, 3, 4, 5, 6, 7, 8, 9] 1 = Case0DetS1_123456789Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 8 Case0M [2, 3, 4, 5, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case0M [1, 3, 4, 5, 6, 7, 8, 9] 2))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0)) (detFuel 8 Case0M [1, 2, 3, 4, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case0M [1, 2, 3, 4, 5, 7, 8, 9] 2))) ([])))) = Case0DetS1_123456789Val
  rw [Case0DetS2_23456789, Case0DetS2_13456789, Case0DetS2_12346789, Case0DetS2_12345789]
  all_goals rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case0DetS0_0123456789 : detFuel 10 Case0M [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] 0 = Case0UP := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 9 Case0M [1, 2, 3, 4, 5, 6, 7, 8, 9] 1)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 9 Case0M [0, 2, 3, 4, 5, 6, 7, 8, 9] 1))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 9 Case0M [0, 1, 2, 3, 5, 6, 7, 8, 9] 1)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 9 Case0M [0, 1, 2, 3, 4, 6, 7, 8, 9] 1))) ([])))) = Case0UP
  rw [Case0DetS1_123456789, Case0DetS1_023456789, Case0DetS1_012356789, Case0DetS1_012346789]
  all_goals rfl

lemma Case0DetEq : detFuel 10 Case0M (List.finRange 10) 0 = Case0UP :=
  Case0DetS0_0123456789

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

open scoped BigOperators Matrix ComplexConjugate

def Case1M (i k : Fin 9) : Entry :=
  match i.val, k.val with
  | 0, 0 => Entry.diag 2
  | 0, 1 => Entry.off (0, 0, 0, 0, 0)
  | 0, 4 => Entry.off (0, 0, 0, 0, 0)
  | 1, 0 => Entry.off (0, 0, 0, 0, 0)
  | 1, 1 => Entry.diag 3
  | 1, 2 => Entry.off (0, 0, 0, 0, 0)
  | 1, 4 => Entry.off (-1, 0, 0, 0, 0)
  | 1, 5 => Entry.off (0, 0, 0, 0, 0)
  | 2, 1 => Entry.off (0, 0, 0, 0, 0)
  | 2, 2 => Entry.diag 3
  | 2, 3 => Entry.off (0, 0, 0, 0, 0)
  | 2, 5 => Entry.off (0, -1, 0, 0, 0)
  | 2, 6 => Entry.off (0, 0, 0, 0, 0)
  | 3, 2 => Entry.off (0, 0, 0, 0, 0)
  | 3, 3 => Entry.diag 2
  | 3, 6 => Entry.off (0, 0, -1, 0, 0)
  | 4, 0 => Entry.off (0, 0, 0, 0, 0)
  | 4, 1 => Entry.off (1, 0, 0, 0, 0)
  | 4, 4 => Entry.diag 3
  | 4, 5 => Entry.off (1, 0, 0, 0, 0)
  | 4, 7 => Entry.off (0, 0, 0, 0, 0)
  | 5, 1 => Entry.off (0, 0, 0, 0, 0)
  | 5, 2 => Entry.off (0, 1, 0, 0, 0)
  | 5, 4 => Entry.off (-1, 0, 0, 0, 0)
  | 5, 5 => Entry.diag 3
  | 5, 6 => Entry.off (0, 1, 0, 0, 0)
  | 5, 7 => Entry.off (0, 0, 0, -1, 0)
  | 5, 8 => Entry.off (0, 0, 0, 0, 0)
  | 6, 2 => Entry.off (0, 0, 0, 0, 0)
  | 6, 3 => Entry.off (0, 0, 1, 0, 0)
  | 6, 5 => Entry.off (0, -1, 0, 0, 0)
  | 6, 6 => Entry.diag 3
  | 6, 8 => Entry.off (0, 0, 0, 0, -1)
  | 7, 4 => Entry.off (0, 0, 0, 0, 0)
  | 7, 5 => Entry.off (0, 0, 0, 1, 0)
  | 7, 7 => Entry.diag 2
  | 7, 8 => Entry.off (0, 0, 0, 1, 0)
  | 8, 5 => Entry.off (0, 0, 0, 0, 0)
  | 8, 6 => Entry.off (0, 0, 0, 0, 1)
  | 8, 7 => Entry.off (0, 0, 0, -1, 0)
  | 8, 8 => Entry.diag 2
  | _, _ => Entry.zero
def Case1UP : UPoly := GapCase1UP
def Case1DetS3_012378Val : UPoly := [(3, [(-1, (0, 0, 0, 0, 0))]), (4, [(1, (0, 0, -1, 0, 0)), (-6, (0, 0, 0, 0, 0))]), (5, [(4, (0, 0, -1, 0, 0)), (-11, (0, 0, 0, 0, 0))]), (6, [(3, (0, 0, -1, 0, 0)), (-6, (0, 0, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_012378 : detFuel 6 Case1M [0, 1, 2, 3, 7, 8] 3 = Case1DetS3_012378Val := by
  all_goals rfl

def Case1DetS3_012678Val : UPoly := [(3, [(1, (0, 0, 0, 0, 0))]), (4, [(7, (0, 0, 0, 0, 0)), (-1, (0, 0, 1, 0, 0))]), (5, [(14, (0, 0, 0, 0, 0)), (-4, (0, 0, 1, 0, 0))]), (6, [(7, (0, 0, 0, 0, 0)), (-3, (0, 0, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_012678 : detFuel 6 Case1M [0, 1, 2, 6, 7, 8] 3 = Case1DetS3_012678Val := by
  all_goals rfl

def Case1DetS3_013578Val : UPoly := [(3, [(1, (0, 1, 0, 0, 0))]), (4, [(-1, (0, 0, 0, 0, 1)), (6, (0, 1, 0, 0, 0))]), (5, [(-3, (0, 0, 0, 0, 1)), (11, (0, 1, 0, 0, 0))]), (6, [(-2, (0, 0, 0, 0, 1)), (6, (0, 1, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_013578 : detFuel 6 Case1M [0, 1, 3, 5, 7, 8] 3 = Case1DetS3_013578Val := by
  all_goals rfl

def Case1DetS3_013678Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(9, (0, 0, 0, 0, 0))]), (4, [(27, (0, 0, 0, 0, 0))]), (5, [(31, (0, 0, 0, 0, 0))]), (6, [(11, (0, 0, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_013678 : detFuel 6 Case1M [0, 1, 3, 6, 7, 8] 3 = Case1DetS3_013678Val := by
  all_goals rfl

def Case1DetS3_015678Val : UPoly := [(4, [(-1, (0, 1, 1, 0, 0))]), (5, [(1, (0, 0, 1, 0, 1)), (-4, (0, 1, 1, 0, 0))]), (6, [(1, (0, 0, 1, 0, 1)), (-3, (0, 1, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_015678 : detFuel 6 Case1M [0, 1, 5, 6, 7, 8] 3 = Case1DetS3_015678Val := by
  all_goals rfl

def Case1DetS3_023478Val : UPoly := [(3, [(-1, (1, 0, 0, 0, 0))]), (4, [(1, (0, 0, 0, 1, 0)), (1, (1, 0, -1, 0, 0)), (-6, (1, 0, 0, 0, 0))]), (5, [(1, (0, -1, 0, 1, 1)), (-1, (0, 0, -1, 1, 0)), (3, (0, 0, 0, 1, 0)), (4, (1, 0, -1, 0, 0)), (-11, (1, 0, 0, 0, 0))]), (6, [(2, (0, -1, 0, 1, 1)), (-1, (0, 0, -1, 1, 0)), (2, (0, 0, 0, 1, 0)), (3, (1, 0, -1, 0, 0)), (-6, (1, 0, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_023478 : detFuel 6 Case1M [0, 2, 3, 4, 7, 8] 3 = Case1DetS3_023478Val := by
  all_goals rfl

def Case1DetS3_023578Val : UPoly := [(2, [(-1, (0, 0, 0, 0, 0))]), (3, [(1, (0, 0, -1, 0, 0)), (-8, (0, 0, 0, 0, 0))]), (4, [(-1, (0, -1, 0, 0, 1)), (7, (0, 0, -1, 0, 0)), (-21, (0, 0, 0, 0, 0))]), (5, [(-3, (0, -1, 0, 0, 1)), (13, (0, 0, -1, 0, 0)), (-22, (0, 0, 0, 0, 0))]), (6, [(-2, (0, -1, 0, 0, 1)), (7, (0, 0, -1, 0, 0)), (-8, (0, 0, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_023578 : detFuel 6 Case1M [0, 2, 3, 5, 7, 8] 3 = Case1DetS3_023578Val := by
  all_goals rfl

def Case1DetS3_023678Val : UPoly := [(2, [(1, (0, -1, 0, 0, 0))]), (3, [(8, (0, -1, 0, 0, 0))]), (4, [(1, (0, -1, -1, 0, 0)), (21, (0, -1, 0, 0, 0)), (1, (0, 0, 0, 0, -1))]), (5, [(4, (0, -1, -1, 0, 0)), (20, (0, -1, 0, 0, 0)), (-1, (0, 0, -1, 0, -1)), (3, (0, 0, 0, 0, -1))]), (6, [(3, (0, -1, -1, 0, 0)), (5, (0, -1, 0, 0, 0)), (-1, (0, 0, -1, 0, -1)), (2, (0, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_023678 : detFuel 6 Case1M [0, 2, 3, 6, 7, 8] 3 = Case1DetS3_023678Val := by
  all_goals rfl

def Case1DetS3_024678Val : UPoly := [(3, [(-1, (1, 0, 0, 0, 0))]), (4, [(1, (0, 0, 0, 1, 0)), (-7, (1, 0, 0, 0, 0)), (1, (1, 0, 1, 0, 0))]), (5, [(4, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, 1, 0)), (-14, (1, 0, 0, 0, 0)), (4, (1, 0, 1, 0, 0))]), (6, [(1, (0, -1, 0, 1, 1)), (-1, (0, -1, 1, 1, 1)), (2, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, 1, 0)), (-7, (1, 0, 0, 0, 0)), (3, (1, 0, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_024678 : detFuel 6 Case1M [0, 2, 4, 6, 7, 8] 3 = Case1DetS3_024678Val := by
  all_goals rfl

def Case1DetS3_025678Val : UPoly := [(2, [(-1, (0, 0, 0, 0, 0))]), (3, [(-10, (0, 0, 0, 0, 0)), (1, (0, 0, 1, 0, 0))]), (4, [(-32, (0, 0, 0, 0, 0)), (6, (0, 0, 1, 0, 0))]), (5, [(-1, (0, -1, 0, 0, 1)), (1, (0, -1, 1, 0, 1)), (-37, (0, 0, 0, 0, 0)), (9, (0, 0, 1, 0, 0)), (-1, (0, 1, 0, 0, -1))]), (6, [(-1, (0, -1, 0, 0, 1)), (1, (0, -1, 1, 0, 1)), (-13, (0, 0, 0, 0, 0)), (4, (0, 0, 1, 0, 0)), (-1, (0, 1, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_025678 : detFuel 6 Case1M [0, 2, 5, 6, 7, 8] 3 = Case1DetS3_025678Val := by
  all_goals rfl

def Case1DetS3_034578Val : UPoly := [(3, [(-1, (1, 1, 0, 0, 0))]), (4, [(1, (0, 0, 0, 1, 1)), (1, (0, 1, 0, 1, 0)), (1, (1, 0, 0, 0, 1)), (-6, (1, 1, 0, 0, 0))]), (5, [(4, (0, 0, 0, 1, 1)), (3, (0, 1, 0, 1, 0)), (3, (1, 0, 0, 0, 1)), (-11, (1, 1, 0, 0, 0))]), (6, [(4, (0, 0, 0, 1, 1)), (2, (0, 1, 0, 1, 0)), (2, (1, 0, 0, 0, 1)), (-6, (1, 1, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_034578 : detFuel 6 Case1M [0, 3, 4, 5, 7, 8] 3 = Case1DetS3_034578Val := by
  all_goals rfl

def Case1DetS3_034678Val : UPoly := [(2, [(-1, (1, 0, 0, 0, 0))]), (3, [(1, (0, 0, 0, 1, 0)), (-9, (1, 0, 0, 0, 0))]), (4, [(6, (0, 0, 0, 1, 0)), (-27, (1, 0, 0, 0, 0))]), (5, [(1, (0, -1, 0, 1, 1)), (9, (0, 0, 0, 1, 0)), (-31, (1, 0, 0, 0, 0))]), (6, [(2, (0, -1, 0, 1, 1)), (3, (0, 0, 0, 1, 0)), (-11, (1, 0, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_034678 : detFuel 6 Case1M [0, 3, 4, 6, 7, 8] 3 = Case1DetS3_034678Val := by
  all_goals rfl

def Case1DetS3_035678Val : UPoly := [(1, [(-1, (0, 0, 0, 0, 0))]), (2, [(-12, (0, 0, 0, 0, 0))]), (3, [(-51, (0, 0, 0, 0, 0))]), (4, [(-1, (0, -1, 0, 0, 1)), (-94, (0, 0, 0, 0, 0)), (-1, (0, 1, 0, 0, -1))]), (5, [(-3, (0, -1, 0, 0, 1)), (-74, (0, 0, 0, 0, 0)), (-3, (0, 1, 0, 0, -1))]), (6, [(-2, (0, -1, 0, 0, 1)), (-19, (0, 0, 0, 0, 0)), (-2, (0, 1, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_035678 : detFuel 6 Case1M [0, 3, 5, 6, 7, 8] 3 = Case1DetS3_035678Val := by
  all_goals rfl

def Case1DetS3_045678Val : UPoly := [(4, [(-1, (1, 1, 1, 0, 0))]), (5, [(1, (0, 0, 1, 1, 1)), (1, (0, 1, 1, 1, 0)), (1, (1, 0, 1, 0, 1)), (-4, (1, 1, 1, 0, 0))]), (6, [(2, (0, 0, 1, 1, 1)), (1, (0, 1, 1, 1, 0)), (1, (1, 0, 1, 0, 1)), (-3, (1, 1, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_045678 : detFuel 6 Case1M [0, 4, 5, 6, 7, 8] 3 = Case1DetS3_045678Val := by
  all_goals rfl

def Case1DetS3_123478Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(-1, (0, 0, -1, 0, 0)), (8, (0, 0, 0, 0, 0))]), (4, [(1, (-1, 0, 0, 1, 0)), (-6, (0, 0, -1, 0, 0)), (22, (0, 0, 0, 0, 0))]), (5, [(1, (-1, -1, 0, 1, 1)), (-1, (-1, 0, -1, 1, 0)), (3, (-1, 0, 0, 1, 0)), (-10, (0, 0, -1, 0, 0)), (24, (0, 0, 0, 0, 0))]), (6, [(2, (-1, -1, 0, 1, 1)), (-1, (-1, 0, -1, 1, 0)), (2, (-1, 0, 0, 1, 0)), (-4, (0, 0, -1, 0, 0)), (8, (0, 0, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_123478 : detFuel 6 Case1M [1, 2, 3, 4, 7, 8] 3 = Case1DetS3_123478Val := by
  all_goals rfl

def Case1DetS3_123578Val : UPoly := [(2, [(-1, (-1, 0, 0, 0, 0))]), (3, [(1, (-1, 0, -1, 0, 0)), (-7, (-1, 0, 0, 0, 0))]), (4, [(-1, (-1, -1, 0, 0, 1)), (6, (-1, 0, -1, 0, 0)), (-15, (-1, 0, 0, 0, 0)), (-1, (0, 0, 0, -1, 0))]), (5, [(-3, (-1, -1, 0, 0, 1)), (9, (-1, 0, -1, 0, 0)), (-11, (-1, 0, 0, 0, 0)), (1, (0, 0, -1, -1, 0)), (-3, (0, 0, 0, -1, 0))]), (6, [(-2, (-1, -1, 0, 0, 1)), (4, (-1, 0, -1, 0, 0)), (-2, (-1, 0, 0, 0, 0)), (1, (0, 0, -1, -1, 0)), (-2, (0, 0, 0, -1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_123578 : detFuel 6 Case1M [1, 2, 3, 5, 7, 8] 3 = Case1DetS3_123578Val := by
  all_goals rfl

def Case1DetS3_123678Val : UPoly := [(2, [(1, (-1, -1, 0, 0, 0))]), (3, [(8, (-1, -1, 0, 0, 0))]), (4, [(1, (-1, -1, -1, 0, 0)), (21, (-1, -1, 0, 0, 0)), (1, (-1, 0, 0, 0, -1))]), (5, [(4, (-1, -1, -1, 0, 0)), (20, (-1, -1, 0, 0, 0)), (-1, (-1, 0, -1, 0, -1)), (3, (-1, 0, 0, 0, -1)), (1, (0, 0, 0, -1, -1))]), (6, [(3, (-1, -1, -1, 0, 0)), (5, (-1, -1, 0, 0, 0)), (-1, (-1, 0, -1, 0, -1)), (2, (-1, 0, 0, 0, -1)), (-1, (0, 0, -1, -1, -1)), (2, (0, 0, 0, -1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_123678 : detFuel 6 Case1M [1, 2, 3, 6, 7, 8] 3 = Case1DetS3_123678Val := by
  all_goals rfl

def Case1DetS3_124678Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(9, (0, 0, 0, 0, 0)), (-1, (0, 0, 1, 0, 0))]), (4, [(1, (-1, 0, 0, 1, 0)), (27, (0, 0, 0, 0, 0)), (-6, (0, 0, 1, 0, 0))]), (5, [(4, (-1, 0, 0, 1, 0)), (-1, (-1, 0, 1, 1, 0)), (30, (0, 0, 0, 0, 0)), (-10, (0, 0, 1, 0, 0))]), (6, [(1, (-1, -1, 0, 1, 1)), (-1, (-1, -1, 1, 1, 1)), (2, (-1, 0, 0, 1, 0)), (-1, (-1, 0, 1, 1, 0)), (9, (0, 0, 0, 0, 0)), (-4, (0, 0, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_124678 : detFuel 6 Case1M [1, 2, 4, 6, 7, 8] 3 = Case1DetS3_124678Val := by
  all_goals rfl

def Case1DetS3_125678Val : UPoly := [(2, [(-1, (-1, 0, 0, 0, 0))]), (3, [(-9, (-1, 0, 0, 0, 0)), (1, (-1, 0, 1, 0, 0))]), (4, [(-25, (-1, 0, 0, 0, 0)), (5, (-1, 0, 1, 0, 0)), (-1, (0, 0, 0, -1, 0))]), (5, [(-1, (-1, -1, 0, 0, 1)), (1, (-1, -1, 1, 0, 1)), (-23, (-1, 0, 0, 0, 0)), (5, (-1, 0, 1, 0, 0)), (-1, (-1, 1, 0, 0, -1)), (-4, (0, 0, 0, -1, 0)), (1, (0, 0, 1, -1, 0))]), (6, [(-1, (-1, -1, 0, 0, 1)), (1, (-1, -1, 1, 0, 1)), (-6, (-1, 0, 0, 0, 0)), (1, (-1, 0, 1, 0, 0)), (-1, (-1, 1, 0, 0, -1)), (-2, (0, 0, 0, -1, 0)), (1, (0, 0, 1, -1, 0)), (-1, (0, 1, 0, -1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_125678 : detFuel 6 Case1M [1, 2, 5, 6, 7, 8] 3 = Case1DetS3_125678Val := by
  all_goals rfl

def Case1DetS3_134578Val : UPoly := [(2, [(1, (0, 1, 0, 0, 0))]), (3, [(-1, (0, 0, 0, 0, 1)), (8, (0, 1, 0, 0, 0))]), (4, [(1, (-1, 0, 0, 1, 1)), (1, (-1, 1, 0, 1, 0)), (-5, (0, 0, 0, 0, 1)), (22, (0, 1, 0, 0, 0))]), (5, [(3, (-1, 0, 0, 1, 1)), (3, (-1, 1, 0, 1, 0)), (-7, (0, 0, 0, 0, 1)), (24, (0, 1, 0, 0, 0))]), (6, [(2, (-1, 0, 0, 1, 1)), (2, (-1, 1, 0, 1, 0)), (-2, (0, 0, 0, 0, 1)), (8, (0, 1, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_134578 : detFuel 6 Case1M [1, 3, 4, 5, 7, 8] 3 = Case1DetS3_134578Val := by
  all_goals rfl

def Case1DetS3_134678Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(11, (0, 0, 0, 0, 0))]), (3, [(1, (-1, 0, 0, 1, 0)), (44, (0, 0, 0, 0, 0))]), (4, [(6, (-1, 0, 0, 1, 0)), (78, (0, 0, 0, 0, 0))]), (5, [(1, (-1, -1, 0, 1, 1)), (9, (-1, 0, 0, 1, 0)), (59, (0, 0, 0, 0, 0))]), (6, [(2, (-1, -1, 0, 1, 1)), (3, (-1, 0, 0, 1, 0)), (14, (0, 0, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_134678 : detFuel 6 Case1M [1, 3, 4, 6, 7, 8] 3 = Case1DetS3_134678Val := by
  all_goals rfl

def Case1DetS3_135678Val : UPoly := [(1, [(-1, (-1, 0, 0, 0, 0))]), (2, [(-11, (-1, 0, 0, 0, 0))]), (3, [(-42, (-1, 0, 0, 0, 0)), (-1, (0, 0, 0, -1, 0))]), (4, [(-1, (-1, -1, 0, 0, 1)), (-67, (-1, 0, 0, 0, 0)), (-1, (-1, 1, 0, 0, -1)), (-6, (0, 0, 0, -1, 0))]), (5, [(-3, (-1, -1, 0, 0, 1)), (-43, (-1, 0, 0, 0, 0)), (-3, (-1, 1, 0, 0, -1)), (-9, (0, 0, 0, -1, 0)), (-1, (0, 1, 0, -1, -1))]), (6, [(-2, (-1, -1, 0, 0, 1)), (-8, (-1, 0, 0, 0, 0)), (-2, (-1, 1, 0, 0, -1)), (-3, (0, 0, 0, -1, 0)), (-2, (0, 1, 0, -1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_135678 : detFuel 6 Case1M [1, 3, 5, 6, 7, 8] 3 = Case1DetS3_135678Val := by
  all_goals rfl

def Case1DetS3_145678Val : UPoly := [(3, [(1, (0, 1, 1, 0, 0))]), (4, [(-1, (0, 0, 1, 0, 1)), (6, (0, 1, 1, 0, 0))]), (5, [(1, (-1, 0, 1, 1, 1)), (1, (-1, 1, 1, 1, 0)), (-3, (0, 0, 1, 0, 1)), (10, (0, 1, 1, 0, 0))]), (6, [(1, (-1, 0, 1, 1, 1)), (1, (-1, 1, 1, 1, 0)), (-1, (0, 0, 1, 0, 1)), (4, (0, 1, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_145678 : detFuel 6 Case1M [1, 4, 5, 6, 7, 8] 3 = Case1DetS3_145678Val := by
  all_goals rfl

def Case1DetS3_234578Val : UPoly := [(1, [(-1, (0, 0, 0, 0, 0))]), (2, [(1, (0, 0, -1, 0, 0)), (-11, (0, 0, 0, 0, 0))]), (3, [(-1, (0, -1, 0, 0, 1)), (10, (0, 0, -1, 0, 0)), (-43, (0, 0, 0, 0, 0))]), (4, [(-1, (-1, 0, 0, 1, 0)), (-6, (0, -1, 0, 0, 1)), (32, (0, 0, -1, 0, 0)), (-73, (0, 0, 0, 0, 0)), (-1, (1, 0, 0, -1, 0))]), (5, [(-1, (-1, -1, 0, 1, 1)), (1, (-1, 0, -1, 1, 0)), (-3, (-1, 0, 0, 1, 0)), (-10, (0, -1, 0, 0, 1)), (37, (0, 0, -1, 0, 0)), (-52, (0, 0, 0, 0, 0)), (1, (1, 0, -1, -1, 0)), (-3, (1, 0, 0, -1, 0))]), (6, [(-2, (-1, -1, 0, 1, 1)), (1, (-1, 0, -1, 1, 0)), (-2, (-1, 0, 0, 1, 0)), (-4, (0, -1, 0, 0, 1)), (13, (0, 0, -1, 0, 0)), (-12, (0, 0, 0, 0, 0)), (1, (1, 0, -1, -1, 0)), (-2, (1, 0, 0, -1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_234578 : detFuel 6 Case1M [2, 3, 4, 5, 7, 8] 3 = Case1DetS3_234578Val := by
  all_goals rfl

def Case1DetS3_234678Val : UPoly := [(1, [(1, (0, -1, 0, 0, 0))]), (2, [(11, (0, -1, 0, 0, 0))]), (3, [(1, (0, -1, -1, 0, 0)), (44, (0, -1, 0, 0, 0)), (1, (0, 0, 0, 0, -1))]), (4, [(7, (0, -1, -1, 0, 0)), (77, (0, -1, 0, 0, 0)), (-1, (0, 0, -1, 0, -1)), (6, (0, 0, 0, 0, -1))]), (5, [(14, (0, -1, -1, 0, 0)), (55, (0, -1, 0, 0, 0)), (-4, (0, 0, -1, 0, -1)), (10, (0, 0, 0, 0, -1)), (1, (1, 0, 0, -1, -1))]), (6, [(7, (0, -1, -1, 0, 0)), (11, (0, -1, 0, 0, 0)), (-2, (0, 0, -1, 0, -1)), (4, (0, 0, 0, 0, -1)), (-1, (1, 0, -1, -1, -1)), (2, (1, 0, 0, -1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_234678 : detFuel 6 Case1M [2, 3, 4, 6, 7, 8] 3 = Case1DetS3_234678Val := by
  all_goals rfl

def Case1DetS3_235678Val : UPoly := [(2, [(1, (-1, -1, 0, 0, 0))]), (3, [(8, (-1, -1, 0, 0, 0)), (-1, (0, -1, 0, -1, 0))]), (4, [(1, (-1, -1, -1, 0, 0)), (21, (-1, -1, 0, 0, 0)), (1, (-1, 0, 0, 0, -1)), (-5, (0, -1, 0, -1, 0)), (1, (0, 0, 0, -1, -1))]), (5, [(4, (-1, -1, -1, 0, 0)), (20, (-1, -1, 0, 0, 0)), (-1, (-1, 0, -1, 0, -1)), (3, (-1, 0, 0, 0, -1)), (-1, (0, -1, -1, -1, 0)), (-6, (0, -1, 0, -1, 0)), (-1, (0, 0, -1, -1, -1)), (3, (0, 0, 0, -1, -1))]), (6, [(3, (-1, -1, -1, 0, 0)), (5, (-1, -1, 0, 0, 0)), (-1, (-1, 0, -1, 0, -1)), (2, (-1, 0, 0, 0, -1)), (-1, (0, -1, -1, -1, 0)), (-1, (0, -1, 0, -1, 0)), (-2, (0, 0, -1, -1, -1)), (2, (0, 0, 0, -1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_235678 : detFuel 6 Case1M [2, 3, 5, 6, 7, 8] 3 = Case1DetS3_235678Val := by
  all_goals rfl

def Case1DetS3_245678Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(13, (0, 0, 0, 0, 0)), (-1, (0, 0, 1, 0, 0))]), (3, [(60, (0, 0, 0, 0, 0)), (-9, (0, 0, 1, 0, 0))]), (4, [(1, (-1, 0, 0, 1, 0)), (1, (0, -1, 0, 0, 1)), (-1, (0, -1, 1, 0, 1)), (118, (0, 0, 0, 0, 0)), (-25, (0, 0, 1, 0, 0)), (1, (0, 1, 0, 0, -1)), (1, (1, 0, 0, -1, 0))]), (5, [(4, (-1, 0, 0, 1, 0)), (-1, (-1, 0, 1, 1, 0)), (4, (0, -1, 0, 0, 1)), (-4, (0, -1, 1, 0, 1)), (92, (0, 0, 0, 0, 0)), (-23, (0, 0, 1, 0, 0)), (4, (0, 1, 0, 0, -1)), (4, (1, 0, 0, -1, 0)), (-1, (1, 0, 1, -1, 0))]), (6, [(1, (-1, -1, 0, 1, 1)), (-1, (-1, -1, 1, 1, 1)), (2, (-1, 0, 0, 1, 0)), (-1, (-1, 0, 1, 1, 0)), (2, (0, -1, 0, 0, 1)), (-2, (0, -1, 1, 0, 1)), (22, (0, 0, 0, 0, 0)), (-6, (0, 0, 1, 0, 0)), (2, (0, 1, 0, 0, -1)), (2, (1, 0, 0, -1, 0)), (-1, (1, 0, 1, -1, 0)), (1, (1, 1, 0, -1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_245678 : detFuel 6 Case1M [2, 4, 5, 6, 7, 8] 3 = Case1DetS3_245678Val := by
  all_goals rfl

def Case1DetS3_345678Val : UPoly := [(0, [(1, (0, 0, 0, 0, 0))]), (1, [(15, (0, 0, 0, 0, 0))]), (2, [(85, (0, 0, 0, 0, 0))]), (3, [(1, (-1, 0, 0, 1, 0)), (1, (0, -1, 0, 0, 1)), (228, (0, 0, 0, 0, 0)), (1, (0, 1, 0, 0, -1)), (1, (1, 0, 0, -1, 0))]), (4, [(6, (-1, 0, 0, 1, 0)), (6, (0, -1, 0, 0, 1)), (296, (0, 0, 0, 0, 0)), (6, (0, 1, 0, 0, -1)), (6, (1, 0, 0, -1, 0))]), (5, [(1, (-1, -1, 0, 1, 1)), (9, (-1, 0, 0, 1, 0)), (10, (0, -1, 0, 0, 1)), (169, (0, 0, 0, 0, 0)), (10, (0, 1, 0, 0, -1)), (9, (1, 0, 0, -1, 0)), (1, (1, 1, 0, -1, -1))]), (6, [(2, (-1, -1, 0, 1, 1)), (3, (-1, 0, 0, 1, 0)), (4, (0, -1, 0, 0, 1)), (31, (0, 0, 0, 0, 0)), (4, (0, 1, 0, 0, -1)), (3, (1, 0, 0, -1, 0)), (2, (1, 1, 0, -1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS3_345678 : detFuel 6 Case1M [3, 4, 5, 6, 7, 8] 3 = Case1DetS3_345678Val := by
  all_goals rfl

def Case1DetS2_0123678Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(-1, (0, -1, 0, 0, 0)), (12, (0, 0, 0, 0, 0))]), (4, [(-8, (0, -1, 0, 0, 0)), (52, (0, 0, 0, 0, 0))]), (5, [(-1, (0, -1, -1, 0, 0)), (-21, (0, -1, 0, 0, 0)), (1, (0, 0, -1, 0, 0)), (-1, (0, 0, 0, 0, -1)), (99, (0, 0, 0, 0, 0)), (1, (0, 0, 1, 0, 0))]), (6, [(-4, (0, -1, -1, 0, 0)), (-20, (0, -1, 0, 0, 0)), (1, (0, 0, -1, 0, -1)), (4, (0, 0, -1, 0, 0)), (-3, (0, 0, 0, 0, -1)), (79, (0, 0, 0, 0, 0)), (4, (0, 0, 1, 0, 0))]), (7, [(-3, (0, -1, -1, 0, 0)), (-5, (0, -1, 0, 0, 0)), (1, (0, 0, -1, 0, -1)), (3, (0, 0, -1, 0, 0)), (-2, (0, 0, 0, 0, -1)), (20, (0, 0, 0, 0, 0)), (3, (0, 0, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS2_0123678 : detFuel 7 Case1M [0, 1, 2, 3, 6, 7, 8] 2 = Case1DetS2_0123678Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 6 Case1M [0, 2, 3, 6, 7, 8] 3))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 Case1M [0, 1, 3, 6, 7, 8] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 6 Case1M [0, 1, 2, 6, 7, 8] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 6 Case1M [0, 1, 2, 3, 7, 8] 3)) ([])))) = Case1DetS2_0123678Val
  rw [Case1DetS3_023678, Case1DetS3_013678, Case1DetS3_012678, Case1DetS3_012378]
  all_goals rfl

def Case1DetS2_0135678Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(12, (0, 0, 0, 0, 0)), (-1, (0, 1, 0, 0, 0))]), (4, [(51, (0, 0, 0, 0, 0)), (-8, (0, 1, 0, 0, 0))]), (5, [(1, (0, -1, 0, 0, 1)), (94, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 0, 1)), (1, (0, 1, 0, 0, -1)), (-21, (0, 1, 0, 0, 0)), (-1, (0, 1, 1, 0, 0))]), (6, [(3, (0, -1, 0, 0, 1)), (74, (0, 0, 0, 0, 0)), (-3, (0, 0, 0, 0, 1)), (1, (0, 0, 1, 0, 1)), (3, (0, 1, 0, 0, -1)), (-20, (0, 1, 0, 0, 0)), (-4, (0, 1, 1, 0, 0))]), (7, [(2, (0, -1, 0, 0, 1)), (19, (0, 0, 0, 0, 0)), (-2, (0, 0, 0, 0, 1)), (1, (0, 0, 1, 0, 1)), (2, (0, 1, 0, 0, -1)), (-5, (0, 1, 0, 0, 0)), (-3, (0, 1, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS2_0135678 : detFuel 7 Case1M [0, 1, 3, 5, 6, 7, 8] 2 = Case1DetS2_0135678Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 6 Case1M [0, 3, 5, 6, 7, 8] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 6 Case1M [0, 1, 5, 6, 7, 8] 3)) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 6 Case1M [0, 1, 3, 6, 7, 8] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 6 Case1M [0, 1, 3, 5, 7, 8] 3)) ([])))) = Case1DetS2_0135678Val
  rw [Case1DetS3_035678, Case1DetS3_015678, Case1DetS3_013678, Case1DetS3_013578]
  all_goals rfl

def Case1DetS2_0234678Val : UPoly := [(2, [(1, (1, 0, 0, 0, 0))]), (3, [(-1, (0, 0, 0, 1, 0)), (12, (1, 0, 0, 0, 0))]), (4, [(-9, (0, 0, 0, 1, 0)), (52, (1, 0, 0, 0, 0))]), (5, [(-1, (0, -1, 0, 1, 1)), (-25, (0, 0, 0, 1, 0)), (1, (1, 0, -1, 0, 0)), (99, (1, 0, 0, 0, 0)), (1, (1, 0, 1, 0, 0))]), (6, [(-4, (0, -1, 0, 1, 1)), (-1, (0, 0, -1, 1, 0)), (-23, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, 1, 0)), (4, (1, 0, -1, 0, 0)), (79, (1, 0, 0, 0, 0)), (4, (1, 0, 1, 0, 0))]), (7, [(-3, (0, -1, 0, 1, 1)), (-1, (0, -1, 1, 1, 1)), (-1, (0, 0, -1, 1, 0)), (-5, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, 1, 0)), (3, (1, 0, -1, 0, 0)), (20, (1, 0, 0, 0, 0)), (3, (1, 0, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS2_0234678 : detFuel 7 Case1M [0, 2, 3, 4, 6, 7, 8] 2 = Case1DetS2_0234678Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 Case1M [0, 3, 4, 6, 7, 8] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 6 Case1M [0, 2, 4, 6, 7, 8] 3)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 6 Case1M [0, 2, 3, 4, 7, 8] 3)) ([]))) = Case1DetS2_0234678Val
  rw [Case1DetS3_034678, Case1DetS3_024678, Case1DetS3_023478]
  all_goals rfl

def Case1DetS2_0235678Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(15, (0, 0, 0, 0, 0))]), (3, [(84, (0, 0, 0, 0, 0))]), (4, [(1, (0, -1, 0, 0, 1)), (1, (0, 0, -1, 0, 0)), (221, (0, 0, 0, 0, 0)), (1, (0, 0, 1, 0, 0)), (1, (0, 1, 0, 0, -1))]), (5, [(5, (0, -1, 0, 0, 1)), (6, (0, 0, -1, 0, 0)), (282, (0, 0, 0, 0, 0)), (6, (0, 0, 1, 0, 0)), (5, (0, 1, 0, 0, -1))]), (6, [(7, (0, -1, 0, 0, 1)), (1, (0, -1, 1, 0, 1)), (9, (0, 0, -1, 0, 0)), (162, (0, 0, 0, 0, 0)), (9, (0, 0, 1, 0, 0)), (1, (0, 1, -1, 0, -1)), (7, (0, 1, 0, 0, -1))]), (7, [(3, (0, -1, 0, 0, 1)), (1, (0, -1, 1, 0, 1)), (4, (0, 0, -1, 0, 0)), (31, (0, 0, 0, 0, 0)), (4, (0, 0, 1, 0, 0)), (1, (0, 1, -1, 0, -1)), (3, (0, 1, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS2_0235678 : detFuel 7 Case1M [0, 2, 3, 5, 6, 7, 8] 2 = Case1DetS2_0235678Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 Case1M [0, 3, 5, 6, 7, 8] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 6 Case1M [0, 2, 5, 6, 7, 8] 3)) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 6 Case1M [0, 2, 3, 6, 7, 8] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 6 Case1M [0, 2, 3, 5, 7, 8] 3)) ([])))) = Case1DetS2_0235678Val
  rw [Case1DetS3_035678, Case1DetS3_025678, Case1DetS3_023678, Case1DetS3_023578]
  all_goals rfl

def Case1DetS2_0345678Val : UPoly := [(3, [(1, (1, 1, 0, 0, 0))]), (4, [(-1, (0, 1, 0, 1, 0)), (8, (1, 1, 0, 0, 0))]), (5, [(1, (0, 0, 0, 1, 1)), (-5, (0, 1, 0, 1, 0)), (1, (1, 0, 0, 0, 1)), (21, (1, 1, 0, 0, 0)), (1, (1, 1, 1, 0, 0))]), (6, [(3, (0, 0, 0, 1, 1)), (-1, (0, 0, 1, 1, 1)), (-6, (0, 1, 0, 1, 0)), (-1, (0, 1, 1, 1, 0)), (3, (1, 0, 0, 0, 1)), (-1, (1, 0, 1, 0, 1)), (20, (1, 1, 0, 0, 0)), (4, (1, 1, 1, 0, 0))]), (7, [(2, (0, 0, 0, 1, 1)), (-2, (0, 0, 1, 1, 1)), (-1, (0, 1, 0, 1, 0)), (-1, (0, 1, 1, 1, 0)), (2, (1, 0, 0, 0, 1)), (-1, (1, 0, 1, 0, 1)), (5, (1, 1, 0, 0, 0)), (3, (1, 1, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS2_0345678 : detFuel 7 Case1M [0, 3, 4, 5, 6, 7, 8] 2 = Case1DetS2_0345678Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 6 Case1M [0, 4, 5, 6, 7, 8] 3))) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 6 Case1M [0, 3, 4, 6, 7, 8] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 6 Case1M [0, 3, 4, 5, 7, 8] 3)) ([]))) = Case1DetS2_0345678Val
  rw [Case1DetS3_045678, Case1DetS3_034678, Case1DetS3_034578]
  all_goals rfl

def Case1DetS2_1234678Val : UPoly := [(1, [(-1, (0, 0, 0, 0, 0))]), (2, [(1, (0, -1, 0, 0, 0)), (-14, (0, 0, 0, 0, 0))]), (3, [(-1, (-1, 0, 0, 1, 0)), (11, (0, -1, 0, 0, 0)), (-75, (0, 0, 0, 0, 0))]), (4, [(-9, (-1, 0, 0, 1, 0)), (1, (0, -1, -1, 0, 0)), (44, (0, -1, 0, 0, 0)), (-1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, 0, -1)), (-193, (0, 0, 0, 0, 0)), (-1, (0, 0, 1, 0, 0))]), (5, [(-1, (-1, -1, 0, 1, 1)), (-25, (-1, 0, 0, 1, 0)), (7, (0, -1, -1, 0, 0)), (77, (0, -1, 0, 0, 0)), (-1, (0, 0, -1, 0, -1)), (-6, (0, 0, -1, 0, 0)), (6, (0, 0, 0, 0, -1)), (-244, (0, 0, 0, 0, 0)), (-6, (0, 0, 1, 0, 0))]), (6, [(-4, (-1, -1, 0, 1, 1)), (-1, (-1, 0, -1, 1, 0)), (-23, (-1, 0, 0, 1, 0)), (-1, (-1, 0, 1, 1, 0)), (14, (0, -1, -1, 0, 0)), (55, (0, -1, 0, 0, 0)), (-4, (0, 0, -1, 0, -1)), (-10, (0, 0, -1, 0, 0)), (10, (0, 0, 0, 0, -1)), (-137, (0, 0, 0, 0, 0)), (-10, (0, 0, 1, 0, 0)), (1, (1, 0, 0, -1, -1))]), (7, [(-3, (-1, -1, 0, 1, 1)), (-1, (-1, -1, 1, 1, 1)), (-1, (-1, 0, -1, 1, 0)), (-5, (-1, 0, 0, 1, 0)), (-1, (-1, 0, 1, 1, 0)), (7, (0, -1, -1, 0, 0)), (11, (0, -1, 0, 0, 0)), (-2, (0, 0, -1, 0, -1)), (-4, (0, 0, -1, 0, 0)), (4, (0, 0, 0, 0, -1)), (-25, (0, 0, 0, 0, 0)), (-4, (0, 0, 1, 0, 0)), (-1, (1, 0, -1, -1, -1)), (2, (1, 0, 0, -1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS2_1234678 : detFuel 7 Case1M [1, 2, 3, 4, 6, 7, 8] 2 = Case1DetS2_1234678Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 6 Case1M [2, 3, 4, 6, 7, 8] 3)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 Case1M [1, 3, 4, 6, 7, 8] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 6 Case1M [1, 2, 4, 6, 7, 8] 3)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 6 Case1M [1, 2, 3, 4, 7, 8] 3)) ([])))) = Case1DetS2_1234678Val
  rw [Case1DetS3_234678, Case1DetS3_134678, Case1DetS3_124678, Case1DetS3_123478]
  all_goals rfl

def Case1DetS2_1235678Val : UPoly := [(1, [(1, (-1, 0, 0, 0, 0))]), (2, [(14, (-1, 0, 0, 0, 0))]), (3, [(1, (-1, -1, 0, 0, 0)), (72, (-1, 0, 0, 0, 0)), (1, (0, 0, 0, -1, 0))]), (4, [(8, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 0, 1)), (1, (-1, 0, -1, 0, 0)), (169, (-1, 0, 0, 0, 0)), (1, (-1, 0, 1, 0, 0)), (1, (-1, 1, 0, 0, -1)), (-1, (0, -1, 0, -1, 0)), (9, (0, 0, 0, -1, 0))]), (5, [(1, (-1, -1, -1, 0, 0)), (21, (-1, -1, 0, 0, 0)), (5, (-1, -1, 0, 0, 1)), (5, (-1, 0, -1, 0, 0)), (1, (-1, 0, 0, 0, -1)), (183, (-1, 0, 0, 0, 0)), (5, (-1, 0, 1, 0, 0)), (5, (-1, 1, 0, 0, -1)), (-5, (0, -1, 0, -1, 0)), (1, (0, 0, 0, -1, -1)), (25, (0, 0, 0, -1, 0)), (1, (0, 1, 0, -1, -1))]), (6, [(4, (-1, -1, -1, 0, 0)), (20, (-1, -1, 0, 0, 0)), (7, (-1, -1, 0, 0, 1)), (1, (-1, -1, 1, 0, 1)), (-1, (-1, 0, -1, 0, -1)), (5, (-1, 0, -1, 0, 0)), (3, (-1, 0, 0, 0, -1)), (83, (-1, 0, 0, 0, 0)), (5, (-1, 0, 1, 0, 0)), (1, (-1, 1, -1, 0, -1)), (7, (-1, 1, 0, 0, -1)), (-1, (0, -1, -1, -1, 0)), (-6, (0, -1, 0, -1, 0)), (-1, (0, 0, -1, -1, -1)), (1, (0, 0, -1, -1, 0)), (3, (0, 0, 0, -1, -1)), (23, (0, 0, 0, -1, 0)), (1, (0, 0, 1, -1, 0)), (4, (0, 1, 0, -1, -1))]), (7, [(3, (-1, -1, -1, 0, 0)), (5, (-1, -1, 0, 0, 0)), (3, (-1, -1, 0, 0, 1)), (1, (-1, -1, 1, 0, 1)), (-1, (-1, 0, -1, 0, -1)), (1, (-1, 0, -1, 0, 0)), (2, (-1, 0, 0, 0, -1)), (11, (-1, 0, 0, 0, 0)), (1, (-1, 0, 1, 0, 0)), (1, (-1, 1, -1, 0, -1)), (3, (-1, 1, 0, 0, -1)), (-1, (0, -1, -1, -1, 0)), (-1, (0, -1, 0, -1, 0)), (-2, (0, 0, -1, -1, -1)), (1, (0, 0, -1, -1, 0)), (2, (0, 0, 0, -1, -1)), (5, (0, 0, 0, -1, 0)), (1, (0, 0, 1, -1, 0)), (1, (0, 1, -1, -1, -1)), (3, (0, 1, 0, -1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS2_1235678 : detFuel 7 Case1M [1, 2, 3, 5, 6, 7, 8] 2 = Case1DetS2_1235678Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 6 Case1M [2, 3, 5, 6, 7, 8] 3)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 Case1M [1, 3, 5, 6, 7, 8] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 6 Case1M [1, 2, 5, 6, 7, 8] 3)) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 6 Case1M [1, 2, 3, 6, 7, 8] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 6 Case1M [1, 2, 3, 5, 7, 8] 3)) ([]))))) = Case1DetS2_1235678Val
  rw [Case1DetS3_235678, Case1DetS3_135678, Case1DetS3_125678, Case1DetS3_123678, Case1DetS3_123578]
  all_goals rfl

def Case1DetS2_1345678Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(15, (0, 0, 0, 0, 0)), (-1, (0, 1, 0, 0, 0))]), (3, [(85, (0, 0, 0, 0, 0)), (-10, (0, 1, 0, 0, 0))]), (4, [(1, (-1, 0, 0, 1, 0)), (-1, (-1, 1, 0, 1, 0)), (1, (0, -1, 0, 0, 1)), (228, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 0, 1)), (1, (0, 1, 0, 0, -1)), (-36, (0, 1, 0, 0, 0)), (-1, (0, 1, 1, 0, 0)), (1, (1, 0, 0, -1, 0))]), (5, [(6, (-1, 0, 0, 1, 0)), (1, (-1, 0, 0, 1, 1)), (-5, (-1, 1, 0, 1, 0)), (6, (0, -1, 0, 0, 1)), (296, (0, 0, 0, 0, 0)), (-5, (0, 0, 0, 0, 1)), (1, (0, 0, 1, 0, 1)), (6, (0, 1, 0, 0, -1)), (-56, (0, 1, 0, 0, 0)), (-6, (0, 1, 1, 0, 0)), (6, (1, 0, 0, -1, 0))]), (6, [(1, (-1, -1, 0, 1, 1)), (9, (-1, 0, 0, 1, 0)), (2, (-1, 0, 0, 1, 1)), (-1, (-1, 0, 1, 1, 1)), (-6, (-1, 1, 0, 1, 0)), (-1, (-1, 1, 1, 1, 0)), (10, (0, -1, 0, 0, 1)), (169, (0, 0, 0, 0, 0)), (-7, (0, 0, 0, 0, 1)), (3, (0, 0, 1, 0, 1)), (10, (0, 1, 0, 0, -1)), (-35, (0, 1, 0, 0, 0)), (-10, (0, 1, 1, 0, 0)), (9, (1, 0, 0, -1, 0)), (1, (1, 1, 0, -1, -1))]), (7, [(2, (-1, -1, 0, 1, 1)), (3, (-1, 0, 0, 1, 0)), (-1, (-1, 0, 1, 1, 1)), (-1, (-1, 1, 0, 1, 0)), (-1, (-1, 1, 1, 1, 0)), (4, (0, -1, 0, 0, 1)), (31, (0, 0, 0, 0, 0)), (-2, (0, 0, 0, 0, 1)), (1, (0, 0, 1, 0, 1)), (4, (0, 1, 0, 0, -1)), (-6, (0, 1, 0, 0, 0)), (-4, (0, 1, 1, 0, 0)), (3, (1, 0, 0, -1, 0)), (2, (1, 1, 0, -1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS2_1345678 : detFuel 7 Case1M [1, 3, 4, 5, 6, 7, 8] 2 = Case1DetS2_1345678Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 6 Case1M [3, 4, 5, 6, 7, 8] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 6 Case1M [1, 4, 5, 6, 7, 8] 3))) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 6 Case1M [1, 3, 4, 6, 7, 8] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 6 Case1M [1, 3, 4, 5, 7, 8] 3)) ([])))) = Case1DetS2_1345678Val
  rw [Case1DetS3_345678, Case1DetS3_145678, Case1DetS3_134678, Case1DetS3_134578]
  all_goals rfl

def Case1DetS2_2345678Val : UPoly := [(0, [(1, (0, 0, 0, 0, 0))]), (1, [(18, (0, 0, 0, 0, 0))]), (2, [(127, (0, 0, 0, 0, 0))]), (3, [(1, (-1, 0, 0, 1, 0)), (1, (0, -1, 0, 0, 1)), (1, (0, 0, -1, 0, 0)), (448, (0, 0, 0, 0, 0)), (1, (0, 0, 1, 0, 0)), (1, (0, 1, 0, 0, -1)), (1, (1, 0, 0, -1, 0))]), (4, [(9, (-1, 0, 0, 1, 0)), (8, (0, -1, 0, 0, 1)), (9, (0, 0, -1, 0, 0)), (833, (0, 0, 0, 0, 0)), (9, (0, 0, 1, 0, 0)), (8, (0, 1, 0, 0, -1)), (9, (1, 0, 0, -1, 0))]), (5, [(1, (-1, -1, 0, 1, 1)), (25, (-1, 0, 0, 1, 0)), (21, (0, -1, 0, 0, 1)), (1, (0, -1, 1, 0, 1)), (25, (0, 0, -1, 0, 0)), (789, (0, 0, 0, 0, 0)), (25, (0, 0, 1, 0, 0)), (1, (0, 1, -1, 0, -1)), (21, (0, 1, 0, 0, -1)), (25, (1, 0, 0, -1, 0)), (1, (1, 1, 0, -1, -1))]), (6, [(4, (-1, -1, 0, 1, 1)), (1, (-1, 0, -1, 1, 0)), (23, (-1, 0, 0, 1, 0)), (1, (-1, 0, 1, 1, 0)), (20, (0, -1, 0, 0, 1)), (4, (0, -1, 1, 0, 1)), (23, (0, 0, -1, 0, 0)), (339, (0, 0, 0, 0, 0)), (23, (0, 0, 1, 0, 0)), (4, (0, 1, -1, 0, -1)), (20, (0, 1, 0, 0, -1)), (1, (1, 0, -1, -1, 0)), (23, (1, 0, 0, -1, 0)), (1, (1, 0, 1, -1, 0)), (4, (1, 1, 0, -1, -1))]), (7, [(3, (-1, -1, 0, 1, 1)), (1, (-1, -1, 1, 1, 1)), (1, (-1, 0, -1, 1, 0)), (5, (-1, 0, 0, 1, 0)), (1, (-1, 0, 1, 1, 0)), (6, (0, -1, 0, 0, 1)), (2, (0, -1, 1, 0, 1)), (6, (0, 0, -1, 0, 0)), (48, (0, 0, 0, 0, 0)), (6, (0, 0, 1, 0, 0)), (2, (0, 1, -1, 0, -1)), (6, (0, 1, 0, 0, -1)), (1, (1, 0, -1, -1, 0)), (5, (1, 0, 0, -1, 0)), (1, (1, 0, 1, -1, 0)), (1, (1, 1, -1, -1, -1)), (3, (1, 1, 0, -1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS2_2345678 : detFuel 7 Case1M [2, 3, 4, 5, 6, 7, 8] 2 = Case1DetS2_2345678Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 6 Case1M [3, 4, 5, 6, 7, 8] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 6 Case1M [2, 4, 5, 6, 7, 8] 3))) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 6 Case1M [2, 3, 4, 6, 7, 8] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 6 Case1M [2, 3, 4, 5, 7, 8] 3)) ([])))) = Case1DetS2_2345678Val
  rw [Case1DetS3_345678, Case1DetS3_245678, Case1DetS3_234678, Case1DetS3_234578]
  all_goals rfl

def Case1DetS1_01235678Val : UPoly := [(1, [(-1, (0, 0, 0, 0, 0))]), (2, [(1, (-1, 0, 0, 0, 0)), (-18, (0, 0, 0, 0, 0))]), (3, [(14, (-1, 0, 0, 0, 0)), (-127, (0, 0, 0, 0, 0))]), (4, [(1, (-1, -1, 0, 0, 0)), (72, (-1, 0, 0, 0, 0)), (-1, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 0, 1)), (-1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (-449, (0, 0, 0, 0, 0)), (-1, (0, 0, 1, 0, 0)), (-1, (0, 1, 0, 0, -1)), (-1, (0, 1, 0, 0, 0))]), (5, [(8, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 0, 1)), (1, (-1, 0, -1, 0, 0)), (169, (-1, 0, 0, 0, 0)), (1, (-1, 0, 1, 0, 0)), (1, (-1, 1, 0, 0, -1)), (-1, (0, -1, 0, -1, 0)), (-8, (0, -1, 0, 0, 0)), (-8, (0, -1, 0, 0, 1)), (-9, (0, 0, -1, 0, 0)), (9, (0, 0, 0, -1, 0)), (-842, (0, 0, 0, 0, 0)), (-9, (0, 0, 1, 0, 0)), (-8, (0, 1, 0, 0, -1)), (-8, (0, 1, 0, 0, 0))]), (6, [(1, (-1, -1, -1, 0, 0)), (21, (-1, -1, 0, 0, 0)), (5, (-1, -1, 0, 0, 1)), (5, (-1, 0, -1, 0, 0)), (1, (-1, 0, 0, 0, -1)), (183, (-1, 0, 0, 0, 0)), (5, (-1, 0, 1, 0, 0)), (5, (-1, 1, 0, 0, -1)), (-1, (0, -1, -1, 0, 0)), (-5, (0, -1, 0, -1, 0)), (-21, (0, -1, 0, 0, 0)), (-21, (0, -1, 0, 0, 1)), (-1, (0, -1, 1, 0, 1)), (-26, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, -1)), (25, (0, 0, 0, -1, 0)), (-1, (0, 0, 0, 0, -1)), (-815, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 0, 1)), (-26, (0, 0, 1, 0, 0)), (-1, (0, 1, -1, 0, -1)), (1, (0, 1, 0, -1, -1)), (-21, (0, 1, 0, 0, -1)), (-21, (0, 1, 0, 0, 0)), (-1, (0, 1, 1, 0, 0))]), (7, [(4, (-1, -1, -1, 0, 0)), (20, (-1, -1, 0, 0, 0)), (7, (-1, -1, 0, 0, 1)), (1, (-1, -1, 1, 0, 1)), (-1, (-1, 0, -1, 0, -1)), (5, (-1, 0, -1, 0, 0)), (3, (-1, 0, 0, 0, -1)), (83, (-1, 0, 0, 0, 0)), (5, (-1, 0, 1, 0, 0)), (1, (-1, 1, -1, 0, -1)), (7, (-1, 1, 0, 0, -1)), (-1, (0, -1, -1, -1, 0)), (-4, (0, -1, -1, 0, 0)), (-6, (0, -1, 0, -1, 0)), (-20, (0, -1, 0, 0, 0)), (-21, (0, -1, 0, 0, 1)), (-4, (0, -1, 1, 0, 1)), (-1, (0, 0, -1, -1, -1)), (1, (0, 0, -1, -1, 0)), (1, (0, 0, -1, 0, -1)), (-27, (0, 0, -1, 0, 0)), (3, (0, 0, 0, -1, -1)), (23, (0, 0, 0, -1, 0)), (-3, (0, 0, 0, 0, -1)), (-364, (0, 0, 0, 0, 0)), (-3, (0, 0, 0, 0, 1)), (1, (0, 0, 1, -1, 0)), (-27, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 0, 1)), (-4, (0, 1, -1, 0, -1)), (4, (0, 1, 0, -1, -1)), (-21, (0, 1, 0, 0, -1)), (-20, (0, 1, 0, 0, 0)), (-4, (0, 1, 1, 0, 0))]), (8, [(3, (-1, -1, -1, 0, 0)), (5, (-1, -1, 0, 0, 0)), (3, (-1, -1, 0, 0, 1)), (1, (-1, -1, 1, 0, 1)), (-1, (-1, 0, -1, 0, -1)), (1, (-1, 0, -1, 0, 0)), (2, (-1, 0, 0, 0, -1)), (11, (-1, 0, 0, 0, 0)), (1, (-1, 0, 1, 0, 0)), (1, (-1, 1, -1, 0, -1)), (3, (-1, 1, 0, 0, -1)), (-1, (0, -1, -1, -1, 0)), (-3, (0, -1, -1, 0, 0)), (-1, (0, -1, 0, -1, 0)), (-5, (0, -1, 0, 0, 0)), (-7, (0, -1, 0, 0, 1)), (-3, (0, -1, 1, 0, 1)), (-2, (0, 0, -1, -1, -1)), (1, (0, 0, -1, -1, 0)), (1, (0, 0, -1, 0, -1)), (-9, (0, 0, -1, 0, 0)), (2, (0, 0, 0, -1, -1)), (5, (0, 0, 0, -1, 0)), (-2, (0, 0, 0, 0, -1)), (-54, (0, 0, 0, 0, 0)), (-2, (0, 0, 0, 0, 1)), (1, (0, 0, 1, -1, 0)), (-9, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 0, 1)), (1, (0, 1, -1, -1, -1)), (-3, (0, 1, -1, 0, -1)), (3, (0, 1, 0, -1, -1)), (-7, (0, 1, 0, 0, -1)), (-5, (0, 1, 0, 0, 0)), (-3, (0, 1, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS1_01235678 : detFuel 8 Case1M [0, 1, 2, 3, 5, 6, 7, 8] 1 = Case1DetS1_01235678Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case1M [1, 2, 3, 5, 6, 7, 8] 2)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 Case1M [0, 2, 3, 5, 6, 7, 8] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case1M [0, 1, 3, 5, 6, 7, 8] 2)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case1M [0, 1, 2, 3, 6, 7, 8] 2)) ([])))) = Case1DetS1_01235678Val
  rw [Case1DetS2_1235678, Case1DetS2_0235678, Case1DetS2_0135678, Case1DetS2_0123678]
  all_goals rfl

def Case1DetS1_02345678Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(18, (0, 0, 0, 0, 0)), (-1, (1, 0, 0, 0, 0))]), (3, [(127, (0, 0, 0, 0, 0)), (-14, (1, 0, 0, 0, 0))]), (4, [(1, (-1, 0, 0, 1, 0)), (1, (0, -1, 0, 0, 1)), (1, (0, 0, -1, 0, 0)), (448, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0)), (1, (0, 1, 0, 0, -1)), (1, (1, 0, 0, -1, 0)), (-72, (1, 0, 0, 0, 0)), (-1, (1, 1, 0, 0, 0))]), (5, [(9, (-1, 0, 0, 1, 0)), (8, (0, -1, 0, 0, 1)), (9, (0, 0, -1, 0, 0)), (833, (0, 0, 0, 0, 0)), (-9, (0, 0, 0, 1, 0)), (9, (0, 0, 1, 0, 0)), (8, (0, 1, 0, 0, -1)), (1, (0, 1, 0, 1, 0)), (-1, (1, -1, 0, 0, 1)), (-1, (1, 0, -1, 0, 0)), (9, (1, 0, 0, -1, 0)), (-169, (1, 0, 0, 0, 0)), (-1, (1, 0, 1, 0, 0)), (-1, (1, 1, 0, 0, -1)), (-8, (1, 1, 0, 0, 0))]), (6, [(1, (-1, -1, 0, 1, 1)), (25, (-1, 0, 0, 1, 0)), (21, (0, -1, 0, 0, 1)), (-1, (0, -1, 0, 1, 1)), (1, (0, -1, 1, 0, 1)), (25, (0, 0, -1, 0, 0)), (789, (0, 0, 0, 0, 0)), (-25, (0, 0, 0, 1, 0)), (-1, (0, 0, 0, 1, 1)), (25, (0, 0, 1, 0, 0)), (1, (0, 1, -1, 0, -1)), (21, (0, 1, 0, 0, -1)), (5, (0, 1, 0, 1, 0)), (-5, (1, -1, 0, 0, 1)), (-5, (1, 0, -1, 0, 0)), (25, (1, 0, 0, -1, 0)), (-183, (1, 0, 0, 0, 0)), (-1, (1, 0, 0, 0, 1)), (-5, (1, 0, 1, 0, 0)), (1, (1, 1, 0, -1, -1)), (-5, (1, 1, 0, 0, -1)), (-21, (1, 1, 0, 0, 0)), (-1, (1, 1, 1, 0, 0))]), (7, [(4, (-1, -1, 0, 1, 1)), (1, (-1, 0, -1, 1, 0)), (23, (-1, 0, 0, 1, 0)), (1, (-1, 0, 1, 1, 0)), (20, (0, -1, 0, 0, 1)), (-4, (0, -1, 0, 1, 1)), (4, (0, -1, 1, 0, 1)), (23, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 1, 0)), (339, (0, 0, 0, 0, 0)), (-23, (0, 0, 0, 1, 0)), (-3, (0, 0, 0, 1, 1)), (23, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 1, 0)), (1, (0, 0, 1, 1, 1)), (4, (0, 1, -1, 0, -1)), (20, (0, 1, 0, 0, -1)), (6, (0, 1, 0, 1, 0)), (1, (0, 1, 1, 1, 0)), (-7, (1, -1, 0, 0, 1)), (-1, (1, -1, 1, 0, 1)), (1, (1, 0, -1, -1, 0)), (-5, (1, 0, -1, 0, 0)), (23, (1, 0, 0, -1, 0)), (-83, (1, 0, 0, 0, 0)), (-3, (1, 0, 0, 0, 1)), (1, (1, 0, 1, -1, 0)), (-5, (1, 0, 1, 0, 0)), (1, (1, 0, 1, 0, 1)), (-1, (1, 1, -1, 0, -1)), (4, (1, 1, 0, -1, -1)), (-7, (1, 1, 0, 0, -1)), (-20, (1, 1, 0, 0, 0)), (-4, (1, 1, 1, 0, 0))]), (8, [(3, (-1, -1, 0, 1, 1)), (1, (-1, -1, 1, 1, 1)), (1, (-1, 0, -1, 1, 0)), (5, (-1, 0, 0, 1, 0)), (1, (-1, 0, 1, 1, 0)), (6, (0, -1, 0, 0, 1)), (-3, (0, -1, 0, 1, 1)), (2, (0, -1, 1, 0, 1)), (-1, (0, -1, 1, 1, 1)), (6, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 1, 0)), (48, (0, 0, 0, 0, 0)), (-5, (0, 0, 0, 1, 0)), (-2, (0, 0, 0, 1, 1)), (6, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 1, 0)), (2, (0, 0, 1, 1, 1)), (2, (0, 1, -1, 0, -1)), (6, (0, 1, 0, 0, -1)), (1, (0, 1, 0, 1, 0)), (1, (0, 1, 1, 1, 0)), (-3, (1, -1, 0, 0, 1)), (-1, (1, -1, 1, 0, 1)), (1, (1, 0, -1, -1, 0)), (-1, (1, 0, -1, 0, 0)), (5, (1, 0, 0, -1, 0)), (-11, (1, 0, 0, 0, 0)), (-2, (1, 0, 0, 0, 1)), (1, (1, 0, 1, -1, 0)), (-1, (1, 0, 1, 0, 0)), (1, (1, 0, 1, 0, 1)), (1, (1, 1, -1, -1, -1)), (-1, (1, 1, -1, 0, -1)), (3, (1, 1, 0, -1, -1)), (-3, (1, 1, 0, 0, -1)), (-5, (1, 1, 0, 0, 0)), (-3, (1, 1, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS1_02345678 : detFuel 8 Case1M [0, 2, 3, 4, 5, 6, 7, 8] 1 = Case1DetS1_02345678Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case1M [2, 3, 4, 5, 6, 7, 8] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case1M [0, 3, 4, 5, 6, 7, 8] 2))) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0)) (detFuel 7 Case1M [0, 2, 3, 5, 6, 7, 8] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case1M [0, 2, 3, 4, 6, 7, 8] 2)) ([])))) = Case1DetS1_02345678Val
  rw [Case1DetS2_2345678, Case1DetS2_0345678, Case1DetS2_0235678, Case1DetS2_0234678]
  all_goals rfl

def Case1DetS1_12345678Val : UPoly := [(0, [(1, (0, 0, 0, 0, 0))]), (1, [(21, (0, 0, 0, 0, 0))]), (2, [(178, (0, 0, 0, 0, 0))]), (3, [(1, (-1, 0, 0, 1, 0)), (1, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 0, 1)), (1, (0, 0, -1, 0, 0)), (786, (0, 0, 0, 0, 0)), (1, (0, 0, 1, 0, 0)), (1, (0, 1, 0, 0, -1)), (1, (0, 1, 0, 0, 0)), (1, (1, 0, 0, -1, 0))]), (4, [(11, (-1, 0, 0, 1, 0)), (10, (0, -1, 0, 0, 0)), (11, (0, -1, 0, 0, 1)), (12, (0, 0, -1, 0, 0)), (1945, (0, 0, 0, 0, 0)), (12, (0, 0, 1, 0, 0)), (11, (0, 1, 0, 0, -1)), (10, (0, 1, 0, 0, 0)), (11, (1, 0, 0, -1, 0))]), (5, [(1, (-1, -1, 0, 1, 1)), (42, (-1, 0, 0, 1, 0)), (1, (-1, 1, 0, 1, 0)), (1, (0, -1, -1, 0, 0)), (36, (0, -1, 0, 0, 0)), (43, (0, -1, 0, 0, 1)), (1, (0, -1, 1, 0, 1)), (50, (0, 0, -1, 0, 0)), (1, (0, 0, 0, 0, -1)), (2698, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 1)), (50, (0, 0, 1, 0, 0)), (1, (0, 1, -1, 0, -1)), (43, (0, 1, 0, 0, -1)), (36, (0, 1, 0, 0, 0)), (1, (0, 1, 1, 0, 0)), (1, (1, -1, 0, -1, 0)), (42, (1, 0, 0, -1, 0)), (1, (1, 1, 0, -1, -1))]), (6, [(6, (-1, -1, 0, 1, 1)), (1, (-1, 0, -1, 1, 0)), (67, (-1, 0, 0, 1, 0)), (-1, (-1, 0, 0, 1, 1)), (1, (-1, 0, 1, 1, 0)), (5, (-1, 1, 0, 1, 0)), (6, (0, -1, -1, 0, 0)), (56, (0, -1, 0, 0, 0)), (72, (0, -1, 0, 0, 1)), (7, (0, -1, 1, 0, 1)), (-1, (0, 0, -1, 0, -1)), (87, (0, 0, -1, 0, 0)), (5, (0, 0, 0, 0, -1)), (1983, (0, 0, 0, 0, 0)), (5, (0, 0, 0, 0, 1)), (87, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 0, 1)), (7, (0, 1, -1, 0, -1)), (72, (0, 1, 0, 0, -1)), (56, (0, 1, 0, 0, 0)), (6, (0, 1, 1, 0, 0)), (5, (1, -1, 0, -1, 0)), (1, (1, 0, -1, -1, 0)), (-1, (1, 0, 0, -1, -1)), (67, (1, 0, 0, -1, 0)), (1, (1, 0, 1, -1, 0)), (6, (1, 1, 0, -1, -1))]), (7, [(10, (-1, -1, 0, 1, 1)), (1, (-1, -1, 1, 1, 1)), (3, (-1, 0, -1, 1, 0)), (42, (-1, 0, 0, 1, 0)), (-2, (-1, 0, 0, 1, 1)), (3, (-1, 0, 1, 1, 0)), (1, (-1, 0, 1, 1, 1)), (6, (-1, 1, 0, 1, 0)), (1, (-1, 1, 1, 1, 0)), (10, (0, -1, -1, 0, 0)), (35, (0, -1, 0, 0, 0)), (49, (0, -1, 0, 0, 1)), (13, (0, -1, 1, 0, 1)), (-3, (0, 0, -1, 0, -1)), (60, (0, 0, -1, 0, 0)), (7, (0, 0, 0, 0, -1)), (676, (0, 0, 0, 0, 0)), (7, (0, 0, 0, 0, 1)), (60, (0, 0, 1, 0, 0)), (-3, (0, 0, 1, 0, 1)), (13, (0, 1, -1, 0, -1)), (49, (0, 1, 0, 0, -1)), (35, (0, 1, 0, 0, 0)), (10, (0, 1, 1, 0, 0)), (1, (1, -1, -1, -1, 0)), (6, (1, -1, 0, -1, 0)), (1, (1, 0, -1, -1, -1)), (3, (1, 0, -1, -1, 0)), (-2, (1, 0, 0, -1, -1)), (42, (1, 0, 0, -1, 0)), (3, (1, 0, 1, -1, 0)), (1, (1, 1, -1, -1, -1)), (10, (1, 1, 0, -1, -1))]), (8, [(4, (-1, -1, 0, 1, 1)), (2, (-1, -1, 1, 1, 1)), (2, (-1, 0, -1, 1, 0)), (7, (-1, 0, 0, 1, 0)), (2, (-1, 0, 1, 1, 0)), (1, (-1, 0, 1, 1, 1)), (1, (-1, 1, 0, 1, 0)), (1, (-1, 1, 1, 1, 0)), (4, (0, -1, -1, 0, 0)), (6, (0, -1, 0, 0, 0)), (11, (0, -1, 0, 0, 1)), (5, (0, -1, 1, 0, 1)), (-1, (0, 0, -1, 0, -1)), (13, (0, 0, -1, 0, 0)), (2, (0, 0, 0, 0, -1)), (77, (0, 0, 0, 0, 0)), (2, (0, 0, 0, 0, 1)), (13, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 0, 1)), (5, (0, 1, -1, 0, -1)), (11, (0, 1, 0, 0, -1)), (6, (0, 1, 0, 0, 0)), (4, (0, 1, 1, 0, 0)), (1, (1, -1, -1, -1, 0)), (1, (1, -1, 0, -1, 0)), (1, (1, 0, -1, -1, -1)), (2, (1, 0, -1, -1, 0)), (7, (1, 0, 0, -1, 0)), (2, (1, 0, 1, -1, 0)), (2, (1, 1, -1, -1, -1)), (4, (1, 1, 0, -1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS1_12345678 : detFuel 8 Case1M [1, 2, 3, 4, 5, 6, 7, 8] 1 = Case1DetS1_12345678Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 7 Case1M [2, 3, 4, 5, 6, 7, 8] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case1M [1, 3, 4, 5, 6, 7, 8] 2))) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0)) (detFuel 7 Case1M [1, 2, 3, 5, 6, 7, 8] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case1M [1, 2, 3, 4, 6, 7, 8] 2)) ([])))) = Case1DetS1_12345678Val
  rw [Case1DetS2_2345678, Case1DetS2_1345678, Case1DetS2_1235678, Case1DetS2_1234678]
  all_goals rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case1DetS0_012345678 : detFuel 9 Case1M [0, 1, 2, 3, 4, 5, 6, 7, 8] 0 = Case1UP := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 8 Case1M [1, 2, 3, 4, 5, 6, 7, 8] 1)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case1M [0, 2, 3, 4, 5, 6, 7, 8] 1))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case1M [0, 1, 2, 3, 5, 6, 7, 8] 1)) ([]))) = Case1UP
  rw [Case1DetS1_12345678, Case1DetS1_02345678, Case1DetS1_01235678]
  all_goals rfl

lemma Case1DetEq : detFuel 9 Case1M (List.finRange 9) 0 = Case1UP :=
  Case1DetS0_012345678

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

open scoped BigOperators Matrix ComplexConjugate

def Case2M (i k : Fin 10) : Entry :=
  match i.val, k.val with
  | 0, 0 => Entry.diag 2
  | 0, 1 => Entry.off (0, 0, 0, 0, 0)
  | 0, 3 => Entry.off (0, 0, 0, 0, 0)
  | 0, 4 => Entry.off (0, 0, 0, 0, 0)
  | 1, 0 => Entry.off (0, 0, 0, 0, 0)
  | 1, 1 => Entry.diag 3
  | 1, 2 => Entry.off (0, 0, 0, 0, 0)
  | 1, 4 => Entry.off (-1, 0, 0, 0, 0)
  | 1, 5 => Entry.off (0, 0, 0, 0, 0)
  | 2, 1 => Entry.off (0, 0, 0, 0, 0)
  | 2, 2 => Entry.diag 2
  | 2, 5 => Entry.off (0, -1, 0, 0, 0)
  | 3, 0 => Entry.off (0, 0, 0, 0, 0)
  | 3, 3 => Entry.diag 2
  | 3, 4 => Entry.off (0, 0, 0, 0, 0)
  | 3, 6 => Entry.off (0, 0, 0, 0, 0)
  | 4, 0 => Entry.off (0, 0, 0, 0, 0)
  | 4, 1 => Entry.off (1, 0, 0, 0, 0)
  | 4, 3 => Entry.off (0, 0, 0, 0, 0)
  | 4, 4 => Entry.diag 3
  | 4, 5 => Entry.off (1, 0, 0, 0, 0)
  | 4, 6 => Entry.off (0, 0, -1, 0, 0)
  | 4, 7 => Entry.off (0, 0, 0, 0, 0)
  | 5, 1 => Entry.off (0, 0, 0, 0, 0)
  | 5, 2 => Entry.off (0, 1, 0, 0, 0)
  | 5, 4 => Entry.off (-1, 0, 0, 0, 0)
  | 5, 5 => Entry.diag 3
  | 5, 7 => Entry.off (0, 0, 0, -1, 0)
  | 5, 8 => Entry.off (0, 0, 0, 0, 0)
  | 6, 3 => Entry.off (0, 0, 0, 0, 0)
  | 6, 4 => Entry.off (0, 0, 1, 0, 0)
  | 6, 6 => Entry.diag 2
  | 6, 7 => Entry.off (0, 0, 1, 0, 0)
  | 7, 4 => Entry.off (0, 0, 0, 0, 0)
  | 7, 5 => Entry.off (0, 0, 0, 1, 0)
  | 7, 6 => Entry.off (0, 0, -1, 0, 0)
  | 7, 7 => Entry.diag 3
  | 7, 8 => Entry.off (0, 0, 0, 1, 0)
  | 7, 9 => Entry.off (0, 0, 0, 0, 0)
  | 8, 5 => Entry.off (0, 0, 0, 0, 0)
  | 8, 7 => Entry.off (0, 0, 0, -1, 0)
  | 8, 8 => Entry.diag 2
  | 8, 9 => Entry.off (0, 0, 0, 0, -1)
  | 9, 7 => Entry.off (0, 0, 0, 0, 0)
  | 9, 8 => Entry.off (0, 0, 0, 0, 1)
  | 9, 9 => Entry.diag 2
  | _, _ => Entry.zero
def Case2UP : UPoly := GapCase2UP
def Case2DetS3_0126789Val : UPoly := [(3, [(1, (-1, -1, 0, 0, 0))]), (4, [(9, (-1, -1, 0, 0, 0))]), (5, [(26, (-1, -1, 0, 0, 0))]), (6, [(1, (-1, -1, 0, -1, 1)), (27, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 1, -1))]), (7, [(2, (-1, -1, 0, -1, 1)), (7, (-1, -1, 0, 0, 0)), (2, (-1, -1, 0, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS3_0126789 : detFuel 7 Case2M [0, 1, 2, 6, 7, 8, 9] 3 = Case2DetS3_0126789Val := by
  all_goals rfl

def Case2DetS3_0136789Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(10, (0, 0, 0, 0, 0))]), (4, [(34, (0, 0, 0, 0, 0)), (1, (0, 0, 1, 0, 0))]), (5, [(1, (-1, 0, 1, 1, 0)), (1, (0, 0, 0, -1, 1)), (46, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, -1)), (6, (0, 0, 1, 0, 0))]), (6, [(3, (-1, 0, 1, 1, 0)), (3, (0, 0, 0, -1, 1)), (21, (0, 0, 0, 0, 0)), (3, (0, 0, 0, 1, -1)), (9, (0, 0, 1, 0, 0))]), (7, [(1, (-1, 0, 1, 0, 1)), (1, (-1, 0, 1, 1, 0)), (1, (0, 0, 0, -1, 1)), (2, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, -1)), (1, (0, 0, 1, -1, 1)), (2, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS3_0136789 : detFuel 7 Case2M [0, 1, 3, 6, 7, 8, 9] 3 = Case2DetS3_0136789Val := by
  all_goals rfl

def Case2DetS3_0146789Val : UPoly := [(2, [(-1, (0, 0, 0, 0, 0))]), (3, [(-10, (0, 0, 0, 0, 0))]), (4, [(-1, (-1, 0, 0, 1, 0)), (-1, (0, 0, -1, 0, 0)), (-33, (0, 0, 0, 0, 0))]), (5, [(-4, (-1, 0, 0, 1, 0)), (-6, (0, 0, -1, 0, 0)), (-1, (0, 0, 0, -1, 1)), (-42, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, -1))]), (6, [(-1, (-1, 0, 0, 0, 1)), (-4, (-1, 0, 0, 1, 0)), (-9, (0, 0, -1, 0, 0)), (-3, (0, 0, 0, -1, 1)), (-18, (0, 0, 0, 0, 0)), (-3, (0, 0, 0, 1, -1))]), (7, [(-1, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 0, 1, 0)), (-1, (0, 0, -1, -1, 1)), (-2, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 1, -1)), (-1, (0, 0, 0, -1, 1)), (-2, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS3_0146789 : detFuel 7 Case2M [0, 1, 4, 6, 7, 8, 9] 3 = Case2DetS3_0146789Val := by
  all_goals rfl

def Case2DetS3_0156789Val : UPoly := [(2, [(1, (-1, 0, 0, 0, 0))]), (3, [(11, (-1, 0, 0, 0, 0))]), (4, [(42, (-1, 0, 0, 0, 0)), (1, (0, 0, 0, -1, 0))]), (5, [(1, (-1, 0, 0, -1, 1)), (68, (-1, 0, 0, 0, 0)), (1, (-1, 0, 0, 1, -1)), (1, (0, 0, -1, -1, 0)), (4, (0, 0, 0, -1, 0))]), (6, [(3, (-1, 0, 0, -1, 1)), (44, (-1, 0, 0, 0, 0)), (3, (-1, 0, 0, 1, -1)), (3, (0, 0, -1, -1, 0)), (4, (0, 0, 0, -1, 0)), (1, (0, 0, 0, 0, -1))]), (7, [(2, (-1, 0, 0, -1, 1)), (8, (-1, 0, 0, 0, 0)), (2, (-1, 0, 0, 1, -1)), (1, (0, 0, -1, -1, 0)), (1, (0, 0, -1, 0, -1)), (1, (0, 0, 0, -1, 0)), (1, (0, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS3_0156789 : detFuel 7 Case2M [0, 1, 5, 6, 7, 8, 9] 3 = Case2DetS3_0156789Val := by
  all_goals rfl

def Case2DetS3_0236789Val : UPoly := [(2, [(1, (0, -1, 0, 0, 0))]), (3, [(10, (0, -1, 0, 0, 0))]), (4, [(34, (0, -1, 0, 0, 0)), (1, (0, -1, 1, 0, 0))]), (5, [(1, (0, -1, 0, -1, 1)), (46, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, -1)), (6, (0, -1, 1, 0, 0))]), (6, [(3, (0, -1, 0, -1, 1)), (21, (0, -1, 0, 0, 0)), (3, (0, -1, 0, 1, -1)), (9, (0, -1, 1, 0, 0))]), (7, [(1, (0, -1, 0, -1, 1)), (2, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, -1)), (1, (0, -1, 1, -1, 1)), (2, (0, -1, 1, 0, 0)), (1, (0, -1, 1, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS3_0236789 : detFuel 7 Case2M [0, 2, 3, 6, 7, 8, 9] 3 = Case2DetS3_0236789Val := by
  all_goals rfl

def Case2DetS3_0246789Val : UPoly := [(2, [(-1, (0, -1, 0, 0, 0))]), (3, [(-11, (0, -1, 0, 0, 0))]), (4, [(-1, (0, -1, -1, 0, 0)), (-42, (0, -1, 0, 0, 0))]), (5, [(-6, (0, -1, -1, 0, 0)), (-1, (0, -1, 0, -1, 1)), (-68, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 1, -1))]), (6, [(-9, (0, -1, -1, 0, 0)), (-4, (0, -1, 0, -1, 1)), (-45, (0, -1, 0, 0, 0)), (-4, (0, -1, 0, 1, -1))]), (7, [(-1, (0, -1, -1, -1, 1)), (-2, (0, -1, -1, 0, 0)), (-1, (0, -1, -1, 1, -1)), (-3, (0, -1, 0, -1, 1)), (-9, (0, -1, 0, 0, 0)), (-3, (0, -1, 0, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS3_0246789 : detFuel 7 Case2M [0, 2, 4, 6, 7, 8, 9] 3 = Case2DetS3_0246789Val := by
  all_goals rfl

def Case2DetS3_0256789Val : UPoly := [(3, [(-1, (-1, -1, 0, 0, 0))]), (4, [(-9, (-1, -1, 0, 0, 0)), (1, (0, -1, 0, -1, 0))]), (5, [(-26, (-1, -1, 0, 0, 0)), (1, (0, -1, -1, -1, 0)), (4, (0, -1, 0, -1, 0))]), (6, [(-1, (-1, -1, 0, -1, 1)), (-27, (-1, -1, 0, 0, 0)), (-1, (-1, -1, 0, 1, -1)), (3, (0, -1, -1, -1, 0)), (4, (0, -1, 0, -1, 0)), (1, (0, -1, 0, 0, -1))]), (7, [(-2, (-1, -1, 0, -1, 1)), (-7, (-1, -1, 0, 0, 0)), (-2, (-1, -1, 0, 1, -1)), (1, (0, -1, -1, -1, 0)), (1, (0, -1, -1, 0, -1)), (1, (0, -1, 0, -1, 0)), (1, (0, -1, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS3_0256789 : detFuel 7 Case2M [0, 2, 5, 6, 7, 8, 9] 3 = Case2DetS3_0256789Val := by
  all_goals rfl

def Case2DetS3_0346789Val : UPoly := [(2, [(-1, (1, 0, 0, 0, 0))]), (3, [(1, (0, 0, 0, 1, 0)), (-10, (1, 0, 0, 0, 0))]), (4, [(5, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, 1, 0)), (-34, (1, 0, 0, 0, 0)), (-1, (1, 0, 1, 0, 0))]), (5, [(1, (0, 0, 0, 0, 1)), (7, (0, 0, 0, 1, 0)), (-4, (0, 0, 1, 1, 0)), (-1, (1, 0, 0, -1, 1)), (-46, (1, 0, 0, 0, 0)), (-1, (1, 0, 0, 1, -1)), (-6, (1, 0, 1, 0, 0))]), (6, [(2, (0, 0, 0, 0, 1)), (2, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, 0, 1)), (-4, (0, 0, 1, 1, 0)), (-3, (1, 0, 0, -1, 1)), (-21, (1, 0, 0, 0, 0)), (-3, (1, 0, 0, 1, -1)), (-9, (1, 0, 1, 0, 0))]), (7, [(-1, (0, 0, 1, 0, 1)), (-1, (0, 0, 1, 1, 0)), (-1, (1, 0, 0, -1, 1)), (-2, (1, 0, 0, 0, 0)), (-1, (1, 0, 0, 1, -1)), (-1, (1, 0, 1, -1, 1)), (-2, (1, 0, 1, 0, 0)), (-1, (1, 0, 1, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS3_0346789 : detFuel 7 Case2M [0, 3, 4, 6, 7, 8, 9] 3 = Case2DetS3_0346789Val := by
  all_goals rfl

def Case2DetS3_0356789Val : UPoly := [(1, [(-1, (0, 0, 0, 0, 0))]), (2, [(-13, (0, 0, 0, 0, 0))]), (3, [(-62, (0, 0, 0, 0, 0)), (-1, (0, 0, 1, 0, 0))]), (4, [(-1, (0, 0, 0, -1, 1)), (-135, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, -1)), (-9, (0, 0, 1, 0, 0))]), (5, [(-1, (-1, 0, 1, 1, 0)), (-5, (0, 0, 0, -1, 1)), (-133, (0, 0, 0, 0, 0)), (-5, (0, 0, 0, 1, -1)), (-25, (0, 0, 1, 0, 0))]), (6, [(-3, (-1, 0, 1, 1, 0)), (-7, (0, 0, 0, -1, 1)), (-49, (0, 0, 0, 0, 0)), (-7, (0, 0, 0, 1, -1)), (-1, (0, 0, 1, -1, 1)), (-23, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 1, -1))]), (7, [(-1, (-1, 0, 1, 0, 1)), (-1, (-1, 0, 1, 1, 0)), (-2, (0, 0, 0, -1, 1)), (-4, (0, 0, 0, 0, 0)), (-2, (0, 0, 0, 1, -1)), (-2, (0, 0, 1, -1, 1)), (-4, (0, 0, 1, 0, 0)), (-2, (0, 0, 1, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS3_0356789 : detFuel 7 Case2M [0, 3, 5, 6, 7, 8, 9] 3 = Case2DetS3_0356789Val := by
  all_goals rfl

def Case2DetS3_0456789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(14, (0, 0, 0, 0, 0))]), (3, [(1, (0, 0, -1, 0, 0)), (72, (0, 0, 0, 0, 0))]), (4, [(1, (-1, 0, 0, 1, 0)), (9, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 1)), (170, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, -1)), (1, (1, 0, 0, -1, 0))]), (5, [(4, (-1, 0, 0, 1, 0)), (25, (0, 0, -1, 0, 0)), (6, (0, 0, 0, -1, 1)), (187, (0, 0, 0, 0, 0)), (6, (0, 0, 0, 1, -1)), (1, (1, 0, -1, -1, 0)), (4, (1, 0, 0, -1, 0))]), (6, [(1, (-1, 0, 0, 0, 1)), (4, (-1, 0, 0, 1, 0)), (1, (0, 0, -1, -1, 1)), (23, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, -1)), (10, (0, 0, 0, -1, 1)), (86, (0, 0, 0, 0, 0)), (10, (0, 0, 0, 1, -1)), (3, (1, 0, -1, -1, 0)), (4, (1, 0, 0, -1, 0)), (1, (1, 0, 0, 0, -1))]), (7, [(1, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 0)), (2, (0, 0, -1, -1, 1)), (4, (0, 0, -1, 0, 0)), (2, (0, 0, -1, 1, -1)), (4, (0, 0, 0, -1, 1)), (12, (0, 0, 0, 0, 0)), (4, (0, 0, 0, 1, -1)), (1, (1, 0, -1, -1, 0)), (1, (1, 0, -1, 0, -1)), (1, (1, 0, 0, -1, 0)), (1, (1, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS3_0456789 : detFuel 7 Case2M [0, 4, 5, 6, 7, 8, 9] 3 = Case2DetS3_0456789Val := by
  all_goals rfl

def Case2DetS3_1236789Val : UPoly := [(2, [(1, (-1, -1, 0, 0, 0))]), (3, [(11, (-1, -1, 0, 0, 0))]), (4, [(43, (-1, -1, 0, 0, 0))]), (5, [(1, (-1, -1, 0, -1, 1)), (72, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 1, -1))]), (6, [(4, (-1, -1, 0, -1, 1)), (48, (-1, -1, 0, 0, 0)), (4, (-1, -1, 0, 1, -1))]), (7, [(3, (-1, -1, 0, -1, 1)), (9, (-1, -1, 0, 0, 0)), (3, (-1, -1, 0, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS3_1236789 : detFuel 7 Case2M [1, 2, 3, 6, 7, 8, 9] 3 = Case2DetS3_1236789Val := by
  all_goals rfl

def Case2DetS3_1246789Val : UPoly := [(3, [(1, (-1, -1, 0, 0, 0))]), (4, [(-1, (-1, -1, -1, 0, 0)), (9, (-1, -1, 0, 0, 0))]), (5, [(-6, (-1, -1, -1, 0, 0)), (26, (-1, -1, 0, 0, 0))]), (6, [(-9, (-1, -1, -1, 0, 0)), (1, (-1, -1, 0, -1, 1)), (27, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 1, -1))]), (7, [(-1, (-1, -1, -1, -1, 1)), (-2, (-1, -1, -1, 0, 0)), (-1, (-1, -1, -1, 1, -1)), (2, (-1, -1, 0, -1, 1)), (7, (-1, -1, 0, 0, 0)), (2, (-1, -1, 0, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS3_1246789 : detFuel 7 Case2M [1, 2, 4, 6, 7, 8, 9] 3 = Case2DetS3_1246789Val := by
  all_goals rfl

def Case2DetS3_1346789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(13, (0, 0, 0, 0, 0))]), (3, [(1, (-1, 0, 0, 1, 0)), (62, (0, 0, 0, 0, 0))]), (4, [(6, (-1, 0, 0, 1, 0)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 1)), (134, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, -1)), (1, (0, 0, 1, 0, 0))]), (5, [(1, (-1, 0, 0, 0, 1)), (11, (-1, 0, 0, 1, 0)), (1, (-1, 0, 1, 1, 0)), (6, (0, 0, -1, 0, 0)), (6, (0, 0, 0, -1, 1)), (129, (0, 0, 0, 0, 0)), (6, (0, 0, 0, 1, -1)), (6, (0, 0, 1, 0, 0))]), (6, [(3, (-1, 0, 0, 0, 1)), (6, (-1, 0, 0, 1, 0)), (3, (-1, 0, 1, 1, 0)), (9, (0, 0, -1, 0, 0)), (9, (0, 0, 0, -1, 1)), (45, (0, 0, 0, 0, 0)), (9, (0, 0, 0, 1, -1)), (9, (0, 0, 1, 0, 0))]), (7, [(1, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 0)), (1, (-1, 0, 1, 0, 1)), (1, (-1, 0, 1, 1, 0)), (1, (0, 0, -1, -1, 1)), (2, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, -1)), (2, (0, 0, 0, -1, 1)), (4, (0, 0, 0, 0, 0)), (2, (0, 0, 0, 1, -1)), (1, (0, 0, 1, -1, 1)), (2, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS3_1346789 : detFuel 7 Case2M [1, 3, 4, 6, 7, 8, 9] 3 = Case2DetS3_1346789Val := by
  all_goals rfl

def Case2DetS3_1356789Val : UPoly := [(1, [(-1, (-1, 0, 0, 0, 0))]), (2, [(-13, (-1, 0, 0, 0, 0))]), (3, [(-63, (-1, 0, 0, 0, 0)), (-1, (0, 0, 0, -1, 0))]), (4, [(-1, (-1, 0, 0, -1, 1)), (-143, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 0, 1, -1)), (-6, (0, 0, 0, -1, 0))]), (5, [(-5, (-1, 0, 0, -1, 1)), (-155, (-1, 0, 0, 0, 0)), (-5, (-1, 0, 0, 1, -1)), (-1, (0, 0, -1, -1, 0)), (-11, (0, 0, 0, -1, 0)), (-1, (0, 0, 0, 0, -1))]), (6, [(-7, (-1, 0, 0, -1, 1)), (-72, (-1, 0, 0, 0, 0)), (-7, (-1, 0, 0, 1, -1)), (-3, (0, 0, -1, -1, 0)), (-6, (0, 0, 0, -1, 0)), (-3, (0, 0, 0, 0, -1))]), (7, [(-3, (-1, 0, 0, -1, 1)), (-10, (-1, 0, 0, 0, 0)), (-3, (-1, 0, 0, 1, -1)), (-1, (0, 0, -1, -1, 0)), (-1, (0, 0, -1, 0, -1)), (-1, (0, 0, 0, -1, 0)), (-1, (0, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS3_1356789 : detFuel 7 Case2M [1, 3, 5, 6, 7, 8, 9] 3 = Case2DetS3_1356789Val := by
  all_goals rfl

def Case2DetS3_1456789Val : UPoly := [(2, [(-1, (-1, 0, 0, 0, 0))]), (3, [(1, (-1, 0, -1, 0, 0)), (-11, (-1, 0, 0, 0, 0))]), (4, [(8, (-1, 0, -1, 0, 0)), (-42, (-1, 0, 0, 0, 0)), (-1, (0, 0, -1, -1, 0)), (-1, (0, 0, 0, -1, 0))]), (5, [(19, (-1, 0, -1, 0, 0)), (-1, (-1, 0, 0, -1, 1)), (-68, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 0, 1, -1)), (-4, (0, 0, -1, -1, 0)), (-4, (0, 0, 0, -1, 0))]), (6, [(1, (-1, 0, -1, -1, 1)), (14, (-1, 0, -1, 0, 0)), (1, (-1, 0, -1, 1, -1)), (-3, (-1, 0, 0, -1, 1)), (-44, (-1, 0, 0, 0, 0)), (-3, (-1, 0, 0, 1, -1)), (-4, (0, 0, -1, -1, 0)), (-1, (0, 0, -1, 0, -1)), (-4, (0, 0, 0, -1, 0)), (-1, (0, 0, 0, 0, -1))]), (7, [(1, (-1, 0, -1, -1, 1)), (2, (-1, 0, -1, 0, 0)), (1, (-1, 0, -1, 1, -1)), (-2, (-1, 0, 0, -1, 1)), (-8, (-1, 0, 0, 0, 0)), (-2, (-1, 0, 0, 1, -1)), (-1, (0, 0, -1, -1, 0)), (-1, (0, 0, -1, 0, -1)), (-1, (0, 0, 0, -1, 0)), (-1, (0, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS3_1456789 : detFuel 7 Case2M [1, 4, 5, 6, 7, 8, 9] 3 = Case2DetS3_1456789Val := by
  all_goals rfl

def Case2DetS3_2346789Val : UPoly := [(1, [(1, (0, -1, 0, 0, 0))]), (2, [(14, (0, -1, 0, 0, 0))]), (3, [(73, (0, -1, 0, 0, 0))]), (4, [(1, (0, -1, -1, 0, 0)), (1, (0, -1, 0, -1, 1)), (177, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, -1)), (1, (0, -1, 1, 0, 0))]), (5, [(6, (0, -1, -1, 0, 0)), (7, (0, -1, 0, -1, 1)), (201, (0, -1, 0, 0, 0)), (7, (0, -1, 0, 1, -1)), (6, (0, -1, 1, 0, 0))]), (6, [(9, (0, -1, -1, 0, 0)), (13, (0, -1, 0, -1, 1)), (93, (0, -1, 0, 0, 0)), (13, (0, -1, 0, 1, -1)), (9, (0, -1, 1, 0, 0))]), (7, [(1, (0, -1, -1, -1, 1)), (2, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 1, -1)), (5, (0, -1, 0, -1, 1)), (13, (0, -1, 0, 0, 0)), (5, (0, -1, 0, 1, -1)), (1, (0, -1, 1, -1, 1)), (2, (0, -1, 1, 0, 0)), (1, (0, -1, 1, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS3_2346789 : detFuel 7 Case2M [2, 3, 4, 6, 7, 8, 9] 3 = Case2DetS3_2346789Val := by
  all_goals rfl

def Case2DetS3_2356789Val : UPoly := [(2, [(1, (-1, -1, 0, 0, 0))]), (3, [(11, (-1, -1, 0, 0, 0)), (-1, (0, -1, 0, -1, 0))]), (4, [(43, (-1, -1, 0, 0, 0)), (-6, (0, -1, 0, -1, 0))]), (5, [(1, (-1, -1, 0, -1, 1)), (72, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 1, -1)), (-1, (0, -1, -1, -1, 0)), (-11, (0, -1, 0, -1, 0)), (-1, (0, -1, 0, 0, -1))]), (6, [(4, (-1, -1, 0, -1, 1)), (48, (-1, -1, 0, 0, 0)), (4, (-1, -1, 0, 1, -1)), (-3, (0, -1, -1, -1, 0)), (-6, (0, -1, 0, -1, 0)), (-3, (0, -1, 0, 0, -1))]), (7, [(3, (-1, -1, 0, -1, 1)), (9, (-1, -1, 0, 0, 0)), (3, (-1, -1, 0, 1, -1)), (-1, (0, -1, -1, -1, 0)), (-1, (0, -1, -1, 0, -1)), (-1, (0, -1, 0, -1, 0)), (-1, (0, -1, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS3_2356789 : detFuel 7 Case2M [2, 3, 5, 6, 7, 8, 9] 3 = Case2DetS3_2356789Val := by
  all_goals rfl

def Case2DetS3_2456789Val : UPoly := [(3, [(1, (-1, -1, 0, 0, 0))]), (4, [(-1, (-1, -1, -1, 0, 0)), (9, (-1, -1, 0, 0, 0)), (-1, (0, -1, -1, -1, 0)), (-1, (0, -1, 0, -1, 0))]), (5, [(-6, (-1, -1, -1, 0, 0)), (26, (-1, -1, 0, 0, 0)), (-5, (0, -1, -1, -1, 0)), (-4, (0, -1, 0, -1, 0))]), (6, [(-9, (-1, -1, -1, 0, 0)), (1, (-1, -1, 0, -1, 1)), (27, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 1, -1)), (-7, (0, -1, -1, -1, 0)), (-1, (0, -1, -1, 0, -1)), (-4, (0, -1, 0, -1, 0)), (-1, (0, -1, 0, 0, -1))]), (7, [(-1, (-1, -1, -1, -1, 1)), (-2, (-1, -1, -1, 0, 0)), (-1, (-1, -1, -1, 1, -1)), (2, (-1, -1, 0, -1, 1)), (7, (-1, -1, 0, 0, 0)), (2, (-1, -1, 0, 1, -1)), (-2, (0, -1, -1, -1, 0)), (-2, (0, -1, -1, 0, -1)), (-1, (0, -1, 0, -1, 0)), (-1, (0, -1, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS3_2456789 : detFuel 7 Case2M [2, 4, 5, 6, 7, 8, 9] 3 = Case2DetS3_2456789Val := by
  all_goals rfl

def Case2DetS3_3456789Val : UPoly := [(0, [(1, (0, 0, 0, 0, 0))]), (1, [(17, (0, 0, 0, 0, 0))]), (2, [(112, (0, 0, 0, 0, 0))]), (3, [(1, (-1, 0, 0, 1, 0)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 1)), (364, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, -1)), (1, (0, 0, 1, 0, 0)), (1, (1, 0, 0, -1, 0))]), (4, [(6, (-1, 0, 0, 1, 0)), (9, (0, 0, -1, 0, 0)), (9, (0, 0, 0, -1, 1)), (612, (0, 0, 0, 0, 0)), (9, (0, 0, 0, 1, -1)), (9, (0, 0, 1, 0, 0)), (6, (1, 0, 0, -1, 0))]), (5, [(1, (-1, 0, 0, 0, 1)), (11, (-1, 0, 0, 1, 0)), (1, (-1, 0, 1, 1, 0)), (25, (0, 0, -1, 0, 0)), (26, (0, 0, 0, -1, 1)), (506, (0, 0, 0, 0, 0)), (26, (0, 0, 0, 1, -1)), (25, (0, 0, 1, 0, 0)), (1, (1, 0, -1, -1, 0)), (11, (1, 0, 0, -1, 0)), (1, (1, 0, 0, 0, -1))]), (6, [(3, (-1, 0, 0, 0, 1)), (6, (-1, 0, 0, 1, 0)), (3, (-1, 0, 1, 1, 0)), (1, (0, 0, -1, -1, 1)), (23, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, -1)), (27, (0, 0, 0, -1, 1)), (175, (0, 0, 0, 0, 0)), (27, (0, 0, 0, 1, -1)), (1, (0, 0, 1, -1, 1)), (23, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, -1)), (3, (1, 0, -1, -1, 0)), (6, (1, 0, 0, -1, 0)), (3, (1, 0, 0, 0, -1))]), (7, [(1, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 0)), (1, (-1, 0, 1, 0, 1)), (1, (-1, 0, 1, 1, 0)), (2, (0, 0, -1, -1, 1)), (4, (0, 0, -1, 0, 0)), (2, (0, 0, -1, 1, -1)), (7, (0, 0, 0, -1, 1)), (18, (0, 0, 0, 0, 0)), (7, (0, 0, 0, 1, -1)), (2, (0, 0, 1, -1, 1)), (4, (0, 0, 1, 0, 0)), (2, (0, 0, 1, 1, -1)), (1, (1, 0, -1, -1, 0)), (1, (1, 0, -1, 0, -1)), (1, (1, 0, 0, -1, 0)), (1, (1, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS3_3456789 : detFuel 7 Case2M [3, 4, 5, 6, 7, 8, 9] 3 = Case2DetS3_3456789Val := by
  all_goals rfl

def Case2DetS2_01236789Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(-1, (0, -1, 0, 0, 0)), (12, (0, 0, 0, 0, 0))]), (4, [(-10, (0, -1, 0, 0, 0)), (54, (0, 0, 0, 0, 0)), (1, (0, 0, 1, 0, 0))]), (5, [(1, (-1, 0, 1, 1, 0)), (-34, (0, -1, 0, 0, 0)), (-1, (0, -1, 1, 0, 0)), (1, (0, 0, 0, -1, 1)), (114, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, -1)), (8, (0, 0, 1, 0, 0))]), (6, [(5, (-1, 0, 1, 1, 0)), (-1, (0, -1, 0, -1, 1)), (-46, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 1, -1)), (-6, (0, -1, 1, 0, 0)), (5, (0, 0, 0, -1, 1)), (113, (0, 0, 0, 0, 0)), (5, (0, 0, 0, 1, -1)), (21, (0, 0, 1, 0, 0))]), (7, [(1, (-1, 0, 1, 0, 1)), (7, (-1, 0, 1, 1, 0)), (-3, (0, -1, 0, -1, 1)), (-21, (0, -1, 0, 0, 0)), (-3, (0, -1, 0, 1, -1)), (-9, (0, -1, 1, 0, 0)), (7, (0, 0, 0, -1, 1)), (44, (0, 0, 0, 0, 0)), (7, (0, 0, 0, 1, -1)), (1, (0, 0, 1, -1, 1)), (20, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, -1))]), (8, [(2, (-1, 0, 1, 0, 1)), (2, (-1, 0, 1, 1, 0)), (-1, (0, -1, 0, -1, 1)), (-2, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 1, -1)), (-1, (0, -1, 1, -1, 1)), (-2, (0, -1, 1, 0, 0)), (-1, (0, -1, 1, 1, -1)), (2, (0, 0, 0, -1, 1)), (4, (0, 0, 0, 0, 0)), (2, (0, 0, 0, 1, -1)), (2, (0, 0, 1, -1, 1)), (4, (0, 0, 1, 0, 0)), (2, (0, 0, 1, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS2_01236789 : detFuel 8 Case2M [0, 1, 2, 3, 6, 7, 8, 9] 2 = Case2DetS2_01236789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case2M [0, 2, 3, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.diag 2) (detFuel 7 Case2M [0, 1, 3, 6, 7, 8, 9] 3)) ([])) = Case2DetS2_01236789Val
  rw [Case2DetS3_0236789, Case2DetS3_0136789]
  all_goals rfl

def Case2DetS2_01246789Val : UPoly := [(2, [(-1, (0, 0, 0, 0, 0))]), (3, [(1, (0, -1, 0, 0, 0)), (-12, (0, 0, 0, 0, 0))]), (4, [(-1, (-1, 0, 0, 1, 0)), (11, (0, -1, 0, 0, 0)), (-1, (0, 0, -1, 0, 0)), (-53, (0, 0, 0, 0, 0))]), (5, [(-6, (-1, 0, 0, 1, 0)), (1, (0, -1, -1, 0, 0)), (42, (0, -1, 0, 0, 0)), (-8, (0, 0, -1, 0, 0)), (-1, (0, 0, 0, -1, 1)), (-108, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, -1))]), (6, [(-1, (-1, 0, 0, 0, 1)), (-12, (-1, 0, 0, 1, 0)), (6, (0, -1, -1, 0, 0)), (1, (0, -1, 0, -1, 1)), (68, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, -1)), (-21, (0, 0, -1, 0, 0)), (-5, (0, 0, 0, -1, 1)), (-102, (0, 0, 0, 0, 0)), (-5, (0, 0, 0, 1, -1))]), (7, [(-3, (-1, 0, 0, 0, 1)), (-9, (-1, 0, 0, 1, 0)), (9, (0, -1, -1, 0, 0)), (4, (0, -1, 0, -1, 1)), (45, (0, -1, 0, 0, 0)), (4, (0, -1, 0, 1, -1)), (-1, (0, 0, -1, -1, 1)), (-20, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 1, -1)), (-7, (0, 0, 0, -1, 1)), (-38, (0, 0, 0, 0, 0)), (-7, (0, 0, 0, 1, -1))]), (8, [(-2, (-1, 0, 0, 0, 1)), (-2, (-1, 0, 0, 1, 0)), (1, (0, -1, -1, -1, 1)), (2, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 1, -1)), (3, (0, -1, 0, -1, 1)), (9, (0, -1, 0, 0, 0)), (3, (0, -1, 0, 1, -1)), (-2, (0, 0, -1, -1, 1)), (-4, (0, 0, -1, 0, 0)), (-2, (0, 0, -1, 1, -1)), (-2, (0, 0, 0, -1, 1)), (-4, (0, 0, 0, 0, 0)), (-2, (0, 0, 0, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS2_01246789 : detFuel 8 Case2M [0, 1, 2, 4, 6, 7, 8, 9] 2 = Case2DetS2_01246789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case2M [0, 2, 4, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.diag 2) (detFuel 7 Case2M [0, 1, 4, 6, 7, 8, 9] 3)) ([])) = Case2DetS2_01246789Val
  rw [Case2DetS3_0246789, Case2DetS3_0146789]
  all_goals rfl

def Case2DetS2_01256789Val : UPoly := [(2, [(1, (-1, 0, 0, 0, 0))]), (3, [(13, (-1, 0, 0, 0, 0))]), (4, [(1, (-1, -1, 0, 0, 0)), (63, (-1, 0, 0, 0, 0)), (1, (0, 0, 0, -1, 0))]), (5, [(9, (-1, -1, 0, 0, 0)), (1, (-1, 0, 0, -1, 1)), (143, (-1, 0, 0, 0, 0)), (1, (-1, 0, 0, 1, -1)), (-1, (0, -1, 0, -1, 0)), (1, (0, 0, -1, -1, 0)), (6, (0, 0, 0, -1, 0))]), (6, [(26, (-1, -1, 0, 0, 0)), (5, (-1, 0, 0, -1, 1)), (154, (-1, 0, 0, 0, 0)), (5, (-1, 0, 0, 1, -1)), (-1, (0, -1, -1, -1, 0)), (-4, (0, -1, 0, -1, 0)), (5, (0, 0, -1, -1, 0)), (12, (0, 0, 0, -1, 0)), (1, (0, 0, 0, 0, -1))]), (7, [(1, (-1, -1, 0, -1, 1)), (27, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 1, -1)), (7, (-1, 0, 0, -1, 1)), (69, (-1, 0, 0, 0, 0)), (7, (-1, 0, 0, 1, -1)), (-3, (0, -1, -1, -1, 0)), (-4, (0, -1, 0, -1, 0)), (-1, (0, -1, 0, 0, -1)), (7, (0, 0, -1, -1, 0)), (1, (0, 0, -1, 0, -1)), (9, (0, 0, 0, -1, 0)), (3, (0, 0, 0, 0, -1))]), (8, [(2, (-1, -1, 0, -1, 1)), (7, (-1, -1, 0, 0, 0)), (2, (-1, -1, 0, 1, -1)), (2, (-1, 0, 0, -1, 1)), (9, (-1, 0, 0, 0, 0)), (2, (-1, 0, 0, 1, -1)), (-1, (0, -1, -1, -1, 0)), (-1, (0, -1, -1, 0, -1)), (-1, (0, -1, 0, -1, 0)), (-1, (0, -1, 0, 0, -1)), (2, (0, 0, -1, -1, 0)), (2, (0, 0, -1, 0, -1)), (2, (0, 0, 0, -1, 0)), (2, (0, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS2_01256789 : detFuel 8 Case2M [0, 1, 2, 5, 6, 7, 8, 9] 2 = Case2DetS2_01256789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case2M [0, 2, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.diag 2) (detFuel 7 Case2M [0, 1, 5, 6, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 Case2M [0, 1, 2, 6, 7, 8, 9] 3))) ([]))) = Case2DetS2_01256789Val
  rw [Case2DetS3_0256789, Case2DetS3_0156789, Case2DetS3_0126789]
  all_goals rfl

def Case2DetS2_01356789Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(13, (0, 0, 0, 0, 0)), (-1, (0, 1, 0, 0, 0))]), (4, [(62, (0, 0, 0, 0, 0)), (1, (0, 0, 1, 0, 0)), (-10, (0, 1, 0, 0, 0))]), (5, [(1, (0, 0, 0, -1, 1)), (135, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, -1)), (9, (0, 0, 1, 0, 0)), (-34, (0, 1, 0, 0, 0)), (-1, (0, 1, 1, 0, 0))]), (6, [(1, (-1, 0, 1, 1, 0)), (-1, (-1, 1, 1, 1, 0)), (5, (0, 0, 0, -1, 1)), (133, (0, 0, 0, 0, 0)), (5, (0, 0, 0, 1, -1)), (25, (0, 0, 1, 0, 0)), (-1, (0, 1, 0, -1, 1)), (-46, (0, 1, 0, 0, 0)), (-1, (0, 1, 0, 1, -1)), (-6, (0, 1, 1, 0, 0))]), (7, [(3, (-1, 0, 1, 1, 0)), (-3, (-1, 1, 1, 1, 0)), (7, (0, 0, 0, -1, 1)), (49, (0, 0, 0, 0, 0)), (7, (0, 0, 0, 1, -1)), (1, (0, 0, 1, -1, 1)), (23, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, -1)), (-3, (0, 1, 0, -1, 1)), (-21, (0, 1, 0, 0, 0)), (-3, (0, 1, 0, 1, -1)), (-9, (0, 1, 1, 0, 0))]), (8, [(1, (-1, 0, 1, 0, 1)), (1, (-1, 0, 1, 1, 0)), (-1, (-1, 1, 1, 0, 1)), (-1, (-1, 1, 1, 1, 0)), (2, (0, 0, 0, -1, 1)), (4, (0, 0, 0, 0, 0)), (2, (0, 0, 0, 1, -1)), (2, (0, 0, 1, -1, 1)), (4, (0, 0, 1, 0, 0)), (2, (0, 0, 1, 1, -1)), (-1, (0, 1, 0, -1, 1)), (-2, (0, 1, 0, 0, 0)), (-1, (0, 1, 0, 1, -1)), (-1, (0, 1, 1, -1, 1)), (-2, (0, 1, 1, 0, 0)), (-1, (0, 1, 1, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS2_01356789 : detFuel 8 Case2M [0, 1, 3, 5, 6, 7, 8, 9] 2 = Case2DetS2_01356789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case2M [0, 3, 5, 6, 7, 8, 9] 3))) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 Case2M [0, 1, 3, 6, 7, 8, 9] 3))) ([])) = Case2DetS2_01356789Val
  rw [Case2DetS3_0356789, Case2DetS3_0136789]
  all_goals rfl

def Case2DetS2_01456789Val : UPoly := [(2, [(-1, (0, 0, 0, 0, 0))]), (3, [(-14, (0, 0, 0, 0, 0)), (1, (0, 1, 0, 0, 0))]), (4, [(-1, (0, 0, -1, 0, 0)), (-72, (0, 0, 0, 0, 0)), (10, (0, 1, 0, 0, 0))]), (5, [(-1, (-1, 0, 0, 1, 0)), (1, (-1, 1, 0, 1, 0)), (-9, (0, 0, -1, 0, 0)), (-1, (0, 0, 0, -1, 1)), (-170, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, -1)), (1, (0, 1, -1, 0, 0)), (33, (0, 1, 0, 0, 0)), (-1, (1, 0, 0, -1, 0))]), (6, [(-4, (-1, 0, 0, 1, 0)), (4, (-1, 1, 0, 1, 0)), (-25, (0, 0, -1, 0, 0)), (-6, (0, 0, 0, -1, 1)), (-187, (0, 0, 0, 0, 0)), (-6, (0, 0, 0, 1, -1)), (6, (0, 1, -1, 0, 0)), (1, (0, 1, 0, -1, 1)), (42, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, -1)), (-1, (1, 0, -1, -1, 0)), (-4, (1, 0, 0, -1, 0))]), (7, [(-1, (-1, 0, 0, 0, 1)), (-4, (-1, 0, 0, 1, 0)), (1, (-1, 1, 0, 0, 1)), (4, (-1, 1, 0, 1, 0)), (-1, (0, 0, -1, -1, 1)), (-23, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 1, -1)), (-10, (0, 0, 0, -1, 1)), (-86, (0, 0, 0, 0, 0)), (-10, (0, 0, 0, 1, -1)), (9, (0, 1, -1, 0, 0)), (3, (0, 1, 0, -1, 1)), (18, (0, 1, 0, 0, 0)), (3, (0, 1, 0, 1, -1)), (-3, (1, 0, -1, -1, 0)), (-4, (1, 0, 0, -1, 0)), (-1, (1, 0, 0, 0, -1))]), (8, [(-1, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 0, 1, 0)), (1, (-1, 1, 0, 0, 1)), (1, (-1, 1, 0, 1, 0)), (-2, (0, 0, -1, -1, 1)), (-4, (0, 0, -1, 0, 0)), (-2, (0, 0, -1, 1, -1)), (-4, (0, 0, 0, -1, 1)), (-12, (0, 0, 0, 0, 0)), (-4, (0, 0, 0, 1, -1)), (1, (0, 1, -1, -1, 1)), (2, (0, 1, -1, 0, 0)), (1, (0, 1, -1, 1, -1)), (1, (0, 1, 0, -1, 1)), (2, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, -1)), (-1, (1, 0, -1, -1, 0)), (-1, (1, 0, -1, 0, -1)), (-1, (1, 0, 0, -1, 0)), (-1, (1, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS2_01456789 : detFuel 8 Case2M [0, 1, 4, 5, 6, 7, 8, 9] 2 = Case2DetS2_01456789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case2M [0, 4, 5, 6, 7, 8, 9] 3))) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 Case2M [0, 1, 4, 6, 7, 8, 9] 3))) ([])) = Case2DetS2_01456789Val
  rw [Case2DetS3_0456789, Case2DetS3_0146789]
  all_goals rfl

def Case2DetS2_02346789Val : UPoly := [(2, [(1, (1, 0, 0, 0, 0))]), (3, [(-1, (0, 0, 0, 1, 0)), (12, (1, 0, 0, 0, 0))]), (4, [(-7, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 1, 0)), (54, (1, 0, 0, 0, 0)), (1, (1, 0, 1, 0, 0))]), (5, [(-1, (0, 0, 0, 0, 1)), (-17, (0, 0, 0, 1, 0)), (6, (0, 0, 1, 1, 0)), (1, (1, 0, 0, -1, 1)), (114, (1, 0, 0, 0, 0)), (1, (1, 0, 0, 1, -1)), (8, (1, 0, 1, 0, 0))]), (6, [(-4, (0, 0, 0, 0, 1)), (-16, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 1)), (12, (0, 0, 1, 1, 0)), (5, (1, 0, 0, -1, 1)), (113, (1, 0, 0, 0, 0)), (5, (1, 0, 0, 1, -1)), (21, (1, 0, 1, 0, 0))]), (7, [(-4, (0, 0, 0, 0, 1)), (-4, (0, 0, 0, 1, 0)), (3, (0, 0, 1, 0, 1)), (9, (0, 0, 1, 1, 0)), (7, (1, 0, 0, -1, 1)), (44, (1, 0, 0, 0, 0)), (7, (1, 0, 0, 1, -1)), (1, (1, 0, 1, -1, 1)), (20, (1, 0, 1, 0, 0)), (1, (1, 0, 1, 1, -1))]), (8, [(2, (0, 0, 1, 0, 1)), (2, (0, 0, 1, 1, 0)), (2, (1, 0, 0, -1, 1)), (4, (1, 0, 0, 0, 0)), (2, (1, 0, 0, 1, -1)), (2, (1, 0, 1, -1, 1)), (4, (1, 0, 1, 0, 0)), (2, (1, 0, 1, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS2_02346789 : detFuel 8 Case2M [0, 2, 3, 4, 6, 7, 8, 9] 2 = Case2DetS2_02346789Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 Case2M [0, 3, 4, 6, 7, 8, 9] 3))) ([]) = Case2DetS2_02346789Val
  rw [Case2DetS3_0346789]
  all_goals rfl

def Case2DetS2_02356789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(15, (0, 0, 0, 0, 0))]), (3, [(87, (0, 0, 0, 0, 0)), (1, (0, 0, 1, 0, 0))]), (4, [(1, (0, 0, 0, -1, 1)), (249, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, -1)), (11, (0, 0, 1, 0, 0))]), (5, [(1, (-1, 0, 1, 1, 0)), (7, (0, 0, 0, -1, 1)), (369, (0, 0, 0, 0, 0)), (7, (0, 0, 0, 1, -1)), (42, (0, 0, 1, 0, 0))]), (6, [(5, (-1, 0, 1, 1, 0)), (16, (0, 0, 0, -1, 1)), (269, (0, 0, 0, 0, 0)), (16, (0, 0, 0, 1, -1)), (1, (0, 0, 1, -1, 1)), (67, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, -1))]), (7, [(1, (-1, 0, 1, 0, 1)), (7, (-1, 0, 1, 1, 0)), (13, (0, 0, 0, -1, 1)), (81, (0, 0, 0, 0, 0)), (13, (0, 0, 0, 1, -1)), (4, (0, 0, 1, -1, 1)), (41, (0, 0, 1, 0, 0)), (4, (0, 0, 1, 1, -1))]), (8, [(2, (-1, 0, 1, 0, 1)), (2, (-1, 0, 1, 1, 0)), (3, (0, 0, 0, -1, 1)), (6, (0, 0, 0, 0, 0)), (3, (0, 0, 0, 1, -1)), (3, (0, 0, 1, -1, 1)), (6, (0, 0, 1, 0, 0)), (3, (0, 0, 1, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS2_02356789 : detFuel 8 Case2M [0, 2, 3, 5, 6, 7, 8, 9] 2 = Case2DetS2_02356789Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 Case2M [0, 3, 5, 6, 7, 8, 9] 3))) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 Case2M [0, 2, 3, 6, 7, 8, 9] 3))) ([])) = Case2DetS2_02356789Val
  rw [Case2DetS3_0356789, Case2DetS3_0236789]
  all_goals rfl

def Case2DetS2_02456789Val : UPoly := [(1, [(-1, (0, 0, 0, 0, 0))]), (2, [(-16, (0, 0, 0, 0, 0))]), (3, [(-1, (0, 0, -1, 0, 0)), (-99, (0, 0, 0, 0, 0))]), (4, [(-1, (-1, 0, 0, 1, 0)), (-11, (0, 0, -1, 0, 0)), (-1, (0, 0, 0, -1, 1)), (-303, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, -1)), (-1, (1, 0, 0, -1, 0))]), (5, [(-6, (-1, 0, 0, 1, 0)), (-42, (0, 0, -1, 0, 0)), (-8, (0, 0, 0, -1, 1)), (-485, (0, 0, 0, 0, 0)), (-8, (0, 0, 0, 1, -1)), (-1, (1, 0, -1, -1, 0)), (-6, (1, 0, 0, -1, 0))]), (6, [(-1, (-1, 0, 0, 0, 1)), (-12, (-1, 0, 0, 1, 0)), (-1, (0, 0, -1, -1, 1)), (-67, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 1, -1)), (-21, (0, 0, 0, -1, 1)), (-392, (0, 0, 0, 0, 0)), (-21, (0, 0, 0, 1, -1)), (-5, (1, 0, -1, -1, 0)), (-12, (1, 0, 0, -1, 0)), (-1, (1, 0, 0, 0, -1))]), (7, [(-3, (-1, 0, 0, 0, 1)), (-9, (-1, 0, 0, 1, 0)), (-4, (0, 0, -1, -1, 1)), (-41, (0, 0, -1, 0, 0)), (-4, (0, 0, -1, 1, -1)), (-20, (0, 0, 0, -1, 1)), (-139, (0, 0, 0, 0, 0)), (-20, (0, 0, 0, 1, -1)), (-7, (1, 0, -1, -1, 0)), (-1, (1, 0, -1, 0, -1)), (-9, (1, 0, 0, -1, 0)), (-3, (1, 0, 0, 0, -1))]), (8, [(-2, (-1, 0, 0, 0, 1)), (-2, (-1, 0, 0, 1, 0)), (-3, (0, 0, -1, -1, 1)), (-6, (0, 0, -1, 0, 0)), (-3, (0, 0, -1, 1, -1)), (-5, (0, 0, 0, -1, 1)), (-15, (0, 0, 0, 0, 0)), (-5, (0, 0, 0, 1, -1)), (-2, (1, 0, -1, -1, 0)), (-2, (1, 0, -1, 0, -1)), (-2, (1, 0, 0, -1, 0)), (-2, (1, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS2_02456789 : detFuel 8 Case2M [0, 2, 4, 5, 6, 7, 8, 9] 2 = Case2DetS2_02456789Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 Case2M [0, 4, 5, 6, 7, 8, 9] 3))) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 Case2M [0, 2, 4, 6, 7, 8, 9] 3))) ([])) = Case2DetS2_02456789Val
  rw [Case2DetS3_0456789, Case2DetS3_0246789]
  all_goals rfl

def Case2DetS2_03456789Val : UPoly := [(3, [(1, (1, 1, 0, 0, 0))]), (4, [(-1, (0, 1, 0, 1, 0)), (10, (1, 1, 0, 0, 0))]), (5, [(-5, (0, 1, 0, 1, 0)), (1, (0, 1, 1, 1, 0)), (34, (1, 1, 0, 0, 0)), (1, (1, 1, 1, 0, 0))]), (6, [(-1, (0, 1, 0, 0, 1)), (-7, (0, 1, 0, 1, 0)), (4, (0, 1, 1, 1, 0)), (1, (1, 1, 0, -1, 1)), (46, (1, 1, 0, 0, 0)), (1, (1, 1, 0, 1, -1)), (6, (1, 1, 1, 0, 0))]), (7, [(-2, (0, 1, 0, 0, 1)), (-2, (0, 1, 0, 1, 0)), (1, (0, 1, 1, 0, 1)), (4, (0, 1, 1, 1, 0)), (3, (1, 1, 0, -1, 1)), (21, (1, 1, 0, 0, 0)), (3, (1, 1, 0, 1, -1)), (9, (1, 1, 1, 0, 0))]), (8, [(1, (0, 1, 1, 0, 1)), (1, (0, 1, 1, 1, 0)), (1, (1, 1, 0, -1, 1)), (2, (1, 1, 0, 0, 0)), (1, (1, 1, 0, 1, -1)), (1, (1, 1, 1, -1, 1)), (2, (1, 1, 1, 0, 0)), (1, (1, 1, 1, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS2_03456789 : detFuel 8 Case2M [0, 3, 4, 5, 6, 7, 8, 9] 2 = Case2DetS2_03456789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 Case2M [0, 3, 4, 6, 7, 8, 9] 3))) ([]) = Case2DetS2_03456789Val
  rw [Case2DetS3_0346789]
  all_goals rfl

def Case2DetS2_12346789Val : UPoly := [(1, [(-1, (0, 0, 0, 0, 0))]), (2, [(1, (0, -1, 0, 0, 0)), (-15, (0, 0, 0, 0, 0))]), (3, [(-1, (-1, 0, 0, 1, 0)), (14, (0, -1, 0, 0, 0)), (-88, (0, 0, 0, 0, 0))]), (4, [(-8, (-1, 0, 0, 1, 0)), (73, (0, -1, 0, 0, 0)), (-1, (0, 0, -1, 0, 0)), (-1, (0, 0, 0, -1, 1)), (-258, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, -1)), (-1, (0, 0, 1, 0, 0))]), (5, [(-1, (-1, 0, 0, 0, 1)), (-23, (-1, 0, 0, 1, 0)), (-1, (-1, 0, 1, 1, 0)), (1, (0, -1, -1, 0, 0)), (1, (0, -1, 0, -1, 1)), (177, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, -1)), (1, (0, -1, 1, 0, 0)), (-8, (0, 0, -1, 0, 0)), (-8, (0, 0, 0, -1, 1)), (-397, (0, 0, 0, 0, 0)), (-8, (0, 0, 0, 1, -1)), (-8, (0, 0, 1, 0, 0))]), (6, [(-5, (-1, 0, 0, 0, 1)), (-28, (-1, 0, 0, 1, 0)), (-5, (-1, 0, 1, 1, 0)), (6, (0, -1, -1, 0, 0)), (7, (0, -1, 0, -1, 1)), (201, (0, -1, 0, 0, 0)), (7, (0, -1, 0, 1, -1)), (6, (0, -1, 1, 0, 0)), (-21, (0, 0, -1, 0, 0)), (-21, (0, 0, 0, -1, 1)), (-303, (0, 0, 0, 0, 0)), (-21, (0, 0, 0, 1, -1)), (-21, (0, 0, 1, 0, 0))]), (7, [(-7, (-1, 0, 0, 0, 1)), (-13, (-1, 0, 0, 1, 0)), (-1, (-1, 0, 1, 0, 1)), (-7, (-1, 0, 1, 1, 0)), (9, (0, -1, -1, 0, 0)), (13, (0, -1, 0, -1, 1)), (93, (0, -1, 0, 0, 0)), (13, (0, -1, 0, 1, -1)), (9, (0, -1, 1, 0, 0)), (-1, (0, 0, -1, -1, 1)), (-20, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 1, -1)), (-20, (0, 0, 0, -1, 1)), (-94, (0, 0, 0, 0, 0)), (-20, (0, 0, 0, 1, -1)), (-1, (0, 0, 1, -1, 1)), (-20, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 1, -1))]), (8, [(-2, (-1, 0, 0, 0, 1)), (-2, (-1, 0, 0, 1, 0)), (-2, (-1, 0, 1, 0, 1)), (-2, (-1, 0, 1, 1, 0)), (1, (0, -1, -1, -1, 1)), (2, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 1, -1)), (5, (0, -1, 0, -1, 1)), (13, (0, -1, 0, 0, 0)), (5, (0, -1, 0, 1, -1)), (1, (0, -1, 1, -1, 1)), (2, (0, -1, 1, 0, 0)), (1, (0, -1, 1, 1, -1)), (-2, (0, 0, -1, -1, 1)), (-4, (0, 0, -1, 0, 0)), (-2, (0, 0, -1, 1, -1)), (-4, (0, 0, 0, -1, 1)), (-8, (0, 0, 0, 0, 0)), (-4, (0, 0, 0, 1, -1)), (-2, (0, 0, 1, -1, 1)), (-4, (0, 0, 1, 0, 0)), (-2, (0, 0, 1, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS2_12346789 : detFuel 8 Case2M [1, 2, 3, 4, 6, 7, 8, 9] 2 = Case2DetS2_12346789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case2M [2, 3, 4, 6, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 Case2M [1, 3, 4, 6, 7, 8, 9] 3))) ([])) = Case2DetS2_12346789Val
  rw [Case2DetS3_2346789, Case2DetS3_1346789]
  all_goals rfl

def Case2DetS2_12356789Val : UPoly := [(1, [(1, (-1, 0, 0, 0, 0))]), (2, [(15, (-1, 0, 0, 0, 0))]), (3, [(1, (-1, -1, 0, 0, 0)), (88, (-1, 0, 0, 0, 0)), (1, (0, 0, 0, -1, 0))]), (4, [(11, (-1, -1, 0, 0, 0)), (1, (-1, 0, 0, -1, 1)), (258, (-1, 0, 0, 0, 0)), (1, (-1, 0, 0, 1, -1)), (-1, (0, -1, 0, -1, 0)), (8, (0, 0, 0, -1, 0))]), (5, [(43, (-1, -1, 0, 0, 0)), (7, (-1, 0, 0, -1, 1)), (398, (-1, 0, 0, 0, 0)), (7, (-1, 0, 0, 1, -1)), (-6, (0, -1, 0, -1, 0)), (1, (0, 0, -1, -1, 0)), (23, (0, 0, 0, -1, 0)), (1, (0, 0, 0, 0, -1))]), (6, [(1, (-1, -1, 0, -1, 1)), (72, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 1, -1)), (16, (-1, 0, 0, -1, 1)), (310, (-1, 0, 0, 0, 0)), (16, (-1, 0, 0, 1, -1)), (-1, (0, -1, -1, -1, 0)), (-11, (0, -1, 0, -1, 0)), (-1, (0, -1, 0, 0, -1)), (5, (0, 0, -1, -1, 0)), (28, (0, 0, 0, -1, 0)), (5, (0, 0, 0, 0, -1))]), (7, [(4, (-1, -1, 0, -1, 1)), (48, (-1, -1, 0, 0, 0)), (4, (-1, -1, 0, 1, -1)), (13, (-1, 0, 0, -1, 1)), (106, (-1, 0, 0, 0, 0)), (13, (-1, 0, 0, 1, -1)), (-3, (0, -1, -1, -1, 0)), (-6, (0, -1, 0, -1, 0)), (-3, (0, -1, 0, 0, -1)), (7, (0, 0, -1, -1, 0)), (1, (0, 0, -1, 0, -1)), (13, (0, 0, 0, -1, 0)), (7, (0, 0, 0, 0, -1))]), (8, [(3, (-1, -1, 0, -1, 1)), (9, (-1, -1, 0, 0, 0)), (3, (-1, -1, 0, 1, -1)), (3, (-1, 0, 0, -1, 1)), (11, (-1, 0, 0, 0, 0)), (3, (-1, 0, 0, 1, -1)), (-1, (0, -1, -1, -1, 0)), (-1, (0, -1, -1, 0, -1)), (-1, (0, -1, 0, -1, 0)), (-1, (0, -1, 0, 0, -1)), (2, (0, 0, -1, -1, 0)), (2, (0, 0, -1, 0, -1)), (2, (0, 0, 0, -1, 0)), (2, (0, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS2_12356789 : detFuel 8 Case2M [1, 2, 3, 5, 6, 7, 8, 9] 2 = Case2DetS2_12356789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case2M [2, 3, 5, 6, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 Case2M [1, 3, 5, 6, 7, 8, 9] 3))) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 Case2M [1, 2, 3, 6, 7, 8, 9] 3))) ([]))) = Case2DetS2_12356789Val
  rw [Case2DetS3_2356789, Case2DetS3_1356789, Case2DetS3_1236789]
  all_goals rfl

def Case2DetS2_12456789Val : UPoly := [(2, [(1, (-1, 0, 0, 0, 0))]), (3, [(-1, (-1, 0, -1, 0, 0)), (13, (-1, 0, 0, 0, 0))]), (4, [(1, (-1, -1, 0, 0, 0)), (-10, (-1, 0, -1, 0, 0)), (63, (-1, 0, 0, 0, 0)), (1, (0, 0, -1, -1, 0)), (1, (0, 0, 0, -1, 0))]), (5, [(-1, (-1, -1, -1, 0, 0)), (9, (-1, -1, 0, 0, 0)), (-34, (-1, 0, -1, 0, 0)), (1, (-1, 0, 0, -1, 1)), (143, (-1, 0, 0, 0, 0)), (1, (-1, 0, 0, 1, -1)), (-1, (0, -1, -1, -1, 0)), (-1, (0, -1, 0, -1, 0)), (6, (0, 0, -1, -1, 0)), (6, (0, 0, 0, -1, 0))]), (6, [(-6, (-1, -1, -1, 0, 0)), (26, (-1, -1, 0, 0, 0)), (-1, (-1, 0, -1, -1, 1)), (-46, (-1, 0, -1, 0, 0)), (-1, (-1, 0, -1, 1, -1)), (5, (-1, 0, 0, -1, 1)), (154, (-1, 0, 0, 0, 0)), (5, (-1, 0, 0, 1, -1)), (-5, (0, -1, -1, -1, 0)), (-4, (0, -1, 0, -1, 0)), (12, (0, 0, -1, -1, 0)), (1, (0, 0, -1, 0, -1)), (12, (0, 0, 0, -1, 0)), (1, (0, 0, 0, 0, -1))]), (7, [(-9, (-1, -1, -1, 0, 0)), (1, (-1, -1, 0, -1, 1)), (27, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 1, -1)), (-3, (-1, 0, -1, -1, 1)), (-21, (-1, 0, -1, 0, 0)), (-3, (-1, 0, -1, 1, -1)), (7, (-1, 0, 0, -1, 1)), (69, (-1, 0, 0, 0, 0)), (7, (-1, 0, 0, 1, -1)), (-7, (0, -1, -1, -1, 0)), (-1, (0, -1, -1, 0, -1)), (-4, (0, -1, 0, -1, 0)), (-1, (0, -1, 0, 0, -1)), (9, (0, 0, -1, -1, 0)), (3, (0, 0, -1, 0, -1)), (9, (0, 0, 0, -1, 0)), (3, (0, 0, 0, 0, -1))]), (8, [(-1, (-1, -1, -1, -1, 1)), (-2, (-1, -1, -1, 0, 0)), (-1, (-1, -1, -1, 1, -1)), (2, (-1, -1, 0, -1, 1)), (7, (-1, -1, 0, 0, 0)), (2, (-1, -1, 0, 1, -1)), (-1, (-1, 0, -1, -1, 1)), (-2, (-1, 0, -1, 0, 0)), (-1, (-1, 0, -1, 1, -1)), (2, (-1, 0, 0, -1, 1)), (9, (-1, 0, 0, 0, 0)), (2, (-1, 0, 0, 1, -1)), (-2, (0, -1, -1, -1, 0)), (-2, (0, -1, -1, 0, -1)), (-1, (0, -1, 0, -1, 0)), (-1, (0, -1, 0, 0, -1)), (2, (0, 0, -1, -1, 0)), (2, (0, 0, -1, 0, -1)), (2, (0, 0, 0, -1, 0)), (2, (0, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS2_12456789 : detFuel 8 Case2M [1, 2, 4, 5, 6, 7, 8, 9] 2 = Case2DetS2_12456789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case2M [2, 4, 5, 6, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 Case2M [1, 4, 5, 6, 7, 8, 9] 3))) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 Case2M [1, 2, 4, 6, 7, 8, 9] 3))) ([]))) = Case2DetS2_12456789Val
  rw [Case2DetS3_2456789, Case2DetS3_1456789, Case2DetS3_1246789]
  all_goals rfl

def Case2DetS2_13456789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(17, (0, 0, 0, 0, 0)), (-1, (0, 1, 0, 0, 0))]), (3, [(112, (0, 0, 0, 0, 0)), (-13, (0, 1, 0, 0, 0))]), (4, [(1, (-1, 0, 0, 1, 0)), (-1, (-1, 1, 0, 1, 0)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 1)), (364, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, -1)), (1, (0, 0, 1, 0, 0)), (-62, (0, 1, 0, 0, 0)), (1, (1, 0, 0, -1, 0))]), (5, [(6, (-1, 0, 0, 1, 0)), (-6, (-1, 1, 0, 1, 0)), (9, (0, 0, -1, 0, 0)), (9, (0, 0, 0, -1, 1)), (612, (0, 0, 0, 0, 0)), (9, (0, 0, 0, 1, -1)), (9, (0, 0, 1, 0, 0)), (-1, (0, 1, -1, 0, 0)), (-1, (0, 1, 0, -1, 1)), (-134, (0, 1, 0, 0, 0)), (-1, (0, 1, 0, 1, -1)), (-1, (0, 1, 1, 0, 0)), (6, (1, 0, 0, -1, 0))]), (6, [(1, (-1, 0, 0, 0, 1)), (11, (-1, 0, 0, 1, 0)), (1, (-1, 0, 1, 1, 0)), (-1, (-1, 1, 0, 0, 1)), (-11, (-1, 1, 0, 1, 0)), (-1, (-1, 1, 1, 1, 0)), (25, (0, 0, -1, 0, 0)), (26, (0, 0, 0, -1, 1)), (506, (0, 0, 0, 0, 0)), (26, (0, 0, 0, 1, -1)), (25, (0, 0, 1, 0, 0)), (-6, (0, 1, -1, 0, 0)), (-6, (0, 1, 0, -1, 1)), (-129, (0, 1, 0, 0, 0)), (-6, (0, 1, 0, 1, -1)), (-6, (0, 1, 1, 0, 0)), (1, (1, 0, -1, -1, 0)), (11, (1, 0, 0, -1, 0)), (1, (1, 0, 0, 0, -1))]), (7, [(3, (-1, 0, 0, 0, 1)), (6, (-1, 0, 0, 1, 0)), (3, (-1, 0, 1, 1, 0)), (-3, (-1, 1, 0, 0, 1)), (-6, (-1, 1, 0, 1, 0)), (-3, (-1, 1, 1, 1, 0)), (1, (0, 0, -1, -1, 1)), (23, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, -1)), (27, (0, 0, 0, -1, 1)), (175, (0, 0, 0, 0, 0)), (27, (0, 0, 0, 1, -1)), (1, (0, 0, 1, -1, 1)), (23, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, -1)), (-9, (0, 1, -1, 0, 0)), (-9, (0, 1, 0, -1, 1)), (-45, (0, 1, 0, 0, 0)), (-9, (0, 1, 0, 1, -1)), (-9, (0, 1, 1, 0, 0)), (3, (1, 0, -1, -1, 0)), (6, (1, 0, 0, -1, 0)), (3, (1, 0, 0, 0, -1))]), (8, [(1, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 0)), (1, (-1, 0, 1, 0, 1)), (1, (-1, 0, 1, 1, 0)), (-1, (-1, 1, 0, 0, 1)), (-1, (-1, 1, 0, 1, 0)), (-1, (-1, 1, 1, 0, 1)), (-1, (-1, 1, 1, 1, 0)), (2, (0, 0, -1, -1, 1)), (4, (0, 0, -1, 0, 0)), (2, (0, 0, -1, 1, -1)), (7, (0, 0, 0, -1, 1)), (18, (0, 0, 0, 0, 0)), (7, (0, 0, 0, 1, -1)), (2, (0, 0, 1, -1, 1)), (4, (0, 0, 1, 0, 0)), (2, (0, 0, 1, 1, -1)), (-1, (0, 1, -1, -1, 1)), (-2, (0, 1, -1, 0, 0)), (-1, (0, 1, -1, 1, -1)), (-2, (0, 1, 0, -1, 1)), (-4, (0, 1, 0, 0, 0)), (-2, (0, 1, 0, 1, -1)), (-1, (0, 1, 1, -1, 1)), (-2, (0, 1, 1, 0, 0)), (-1, (0, 1, 1, 1, -1)), (1, (1, 0, -1, -1, 0)), (1, (1, 0, -1, 0, -1)), (1, (1, 0, 0, -1, 0)), (1, (1, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS2_13456789 : detFuel 8 Case2M [1, 3, 4, 5, 6, 7, 8, 9] 2 = Case2DetS2_13456789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case2M [3, 4, 5, 6, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 Case2M [1, 3, 4, 6, 7, 8, 9] 3))) ([])) = Case2DetS2_13456789Val
  rw [Case2DetS3_3456789, Case2DetS3_1346789]
  all_goals rfl

def Case2DetS2_23456789Val : UPoly := [(0, [(1, (0, 0, 0, 0, 0))]), (1, [(19, (0, 0, 0, 0, 0))]), (2, [(145, (0, 0, 0, 0, 0))]), (3, [(1, (-1, 0, 0, 1, 0)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 1)), (574, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, -1)), (1, (0, 0, 1, 0, 0)), (1, (1, 0, 0, -1, 0))]), (4, [(8, (-1, 0, 0, 1, 0)), (11, (0, 0, -1, 0, 0)), (11, (0, 0, 0, -1, 1)), (1267, (0, 0, 0, 0, 0)), (11, (0, 0, 0, 1, -1)), (11, (0, 0, 1, 0, 0)), (8, (1, 0, 0, -1, 0))]), (5, [(1, (-1, 0, 0, 0, 1)), (23, (-1, 0, 0, 1, 0)), (1, (-1, 0, 1, 1, 0)), (42, (0, 0, -1, 0, 0)), (43, (0, 0, 0, -1, 1)), (1553, (0, 0, 0, 0, 0)), (43, (0, 0, 0, 1, -1)), (42, (0, 0, 1, 0, 0)), (1, (1, 0, -1, -1, 0)), (23, (1, 0, 0, -1, 0)), (1, (1, 0, 0, 0, -1))]), (6, [(5, (-1, 0, 0, 0, 1)), (28, (-1, 0, 0, 1, 0)), (5, (-1, 0, 1, 1, 0)), (1, (0, 0, -1, -1, 1)), (67, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, -1)), (72, (0, 0, 0, -1, 1)), (986, (0, 0, 0, 0, 0)), (72, (0, 0, 0, 1, -1)), (1, (0, 0, 1, -1, 1)), (67, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, -1)), (5, (1, 0, -1, -1, 0)), (28, (1, 0, 0, -1, 0)), (5, (1, 0, 0, 0, -1))]), (7, [(7, (-1, 0, 0, 0, 1)), (13, (-1, 0, 0, 1, 0)), (1, (-1, 0, 1, 0, 1)), (7, (-1, 0, 1, 1, 0)), (4, (0, 0, -1, -1, 1)), (41, (0, 0, -1, 0, 0)), (4, (0, 0, -1, 1, -1)), (48, (0, 0, 0, -1, 1)), (275, (0, 0, 0, 0, 0)), (48, (0, 0, 0, 1, -1)), (4, (0, 0, 1, -1, 1)), (41, (0, 0, 1, 0, 0)), (4, (0, 0, 1, 1, -1)), (7, (1, 0, -1, -1, 0)), (1, (1, 0, -1, 0, -1)), (13, (1, 0, 0, -1, 0)), (7, (1, 0, 0, 0, -1))]), (8, [(2, (-1, 0, 0, 0, 1)), (2, (-1, 0, 0, 1, 0)), (2, (-1, 0, 1, 0, 1)), (2, (-1, 0, 1, 1, 0)), (3, (0, 0, -1, -1, 1)), (6, (0, 0, -1, 0, 0)), (3, (0, 0, -1, 1, -1)), (9, (0, 0, 0, -1, 1)), (23, (0, 0, 0, 0, 0)), (9, (0, 0, 0, 1, -1)), (3, (0, 0, 1, -1, 1)), (6, (0, 0, 1, 0, 0)), (3, (0, 0, 1, 1, -1)), (2, (1, 0, -1, -1, 0)), (2, (1, 0, -1, 0, -1)), (2, (1, 0, 0, -1, 0)), (2, (1, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS2_23456789 : detFuel 8 Case2M [2, 3, 4, 5, 6, 7, 8, 9] 2 = Case2DetS2_23456789Val := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 7 Case2M [3, 4, 5, 6, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 Case2M [2, 3, 4, 6, 7, 8, 9] 3))) ([])) = Case2DetS2_23456789Val
  rw [Case2DetS3_3456789, Case2DetS3_2346789]
  all_goals rfl

def Case2DetS1_012356789Val : UPoly := [(1, [(-1, (0, 0, 0, 0, 0))]), (2, [(1, (-1, 0, 0, 0, 0)), (-18, (0, 0, 0, 0, 0))]), (3, [(15, (-1, 0, 0, 0, 0)), (-130, (0, 0, 0, 0, 0)), (-1, (0, 0, 1, 0, 0))]), (4, [(1, (-1, -1, 0, 0, 0)), (88, (-1, 0, 0, 0, 0)), (-1, (0, -1, 0, 0, 0)), (1, (0, 0, 0, -1, 0)), (-1, (0, 0, 0, -1, 1)), (-485, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, -1)), (-14, (0, 0, 1, 0, 0)), (-1, (0, 1, 0, 0, 0))]), (5, [(11, (-1, -1, 0, 0, 0)), (1, (-1, 0, 0, -1, 1)), (258, (-1, 0, 0, 0, 0)), (1, (-1, 0, 0, 1, -1)), (-1, (-1, 0, 1, 1, 0)), (-1, (0, -1, 0, -1, 0)), (-10, (0, -1, 0, 0, 0)), (8, (0, 0, 0, -1, 0)), (-10, (0, 0, 0, -1, 1)), (-1000, (0, 0, 0, 0, 0)), (-10, (0, 0, 0, 1, -1)), (-73, (0, 0, 1, 0, 0)), (-10, (0, 1, 0, 0, 0))]), (6, [(43, (-1, -1, 0, 0, 0)), (7, (-1, 0, 0, -1, 1)), (398, (-1, 0, 0, 0, 0)), (7, (-1, 0, 0, 1, -1)), (-7, (-1, 0, 1, 1, 0)), (-6, (0, -1, 0, -1, 0)), (-34, (0, -1, 0, 0, 0)), (-1, (0, -1, 1, 0, 0)), (1, (0, 0, -1, -1, 0)), (23, (0, 0, 0, -1, 0)), (-35, (0, 0, 0, -1, 1)), (1, (0, 0, 0, 0, -1)), (-1127, (0, 0, 0, 0, 0)), (-35, (0, 0, 0, 1, -1)), (-1, (0, 0, 1, -1, 1)), (-176, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 1, -1)), (-34, (0, 1, 0, 0, 0)), (-1, (0, 1, 1, 0, 0))]), (7, [(1, (-1, -1, 0, -1, 1)), (72, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 1, -1)), (16, (-1, 0, 0, -1, 1)), (310, (-1, 0, 0, 0, 0)), (16, (-1, 0, 0, 1, -1)), (-1, (-1, 0, 1, 0, 1)), (-16, (-1, 0, 1, 1, 0)), (-1, (-1, 1, 1, 1, 0)), (-1, (0, -1, -1, -1, 0)), (-11, (0, -1, 0, -1, 0)), (-1, (0, -1, 0, -1, 1)), (-1, (0, -1, 0, 0, -1)), (-46, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 1, -1)), (-6, (0, -1, 1, 0, 0)), (5, (0, 0, -1, -1, 0)), (28, (0, 0, 0, -1, 0)), (-51, (0, 0, 0, -1, 1)), (5, (0, 0, 0, 0, -1)), (-642, (0, 0, 0, 0, 0)), (-51, (0, 0, 0, 1, -1)), (-7, (0, 0, 1, -1, 1)), (-196, (0, 0, 1, 0, 0)), (-7, (0, 0, 1, 1, -1)), (-1, (0, 1, 0, -1, 1)), (-46, (0, 1, 0, 0, 0)), (-1, (0, 1, 0, 1, -1)), (-6, (0, 1, 1, 0, 0))]), (8, [(4, (-1, -1, 0, -1, 1)), (48, (-1, -1, 0, 0, 0)), (4, (-1, -1, 0, 1, -1)), (13, (-1, 0, 0, -1, 1)), (106, (-1, 0, 0, 0, 0)), (13, (-1, 0, 0, 1, -1)), (-4, (-1, 0, 1, 0, 1)), (-13, (-1, 0, 1, 1, 0)), (-3, (-1, 1, 1, 1, 0)), (-3, (0, -1, -1, -1, 0)), (-6, (0, -1, 0, -1, 0)), (-3, (0, -1, 0, -1, 1)), (-3, (0, -1, 0, 0, -1)), (-21, (0, -1, 0, 0, 0)), (-3, (0, -1, 0, 1, -1)), (-9, (0, -1, 1, 0, 0)), (7, (0, 0, -1, -1, 0)), (1, (0, 0, -1, 0, -1)), (13, (0, 0, 0, -1, 0)), (-28, (0, 0, 0, -1, 1)), (7, (0, 0, 0, 0, -1)), (-156, (0, 0, 0, 0, 0)), (-28, (0, 0, 0, 1, -1)), (-13, (0, 0, 1, -1, 1)), (-86, (0, 0, 1, 0, 0)), (-13, (0, 0, 1, 1, -1)), (-3, (0, 1, 0, -1, 1)), (-21, (0, 1, 0, 0, 0)), (-3, (0, 1, 0, 1, -1)), (-9, (0, 1, 1, 0, 0))]), (9, [(3, (-1, -1, 0, -1, 1)), (9, (-1, -1, 0, 0, 0)), (3, (-1, -1, 0, 1, -1)), (3, (-1, 0, 0, -1, 1)), (11, (-1, 0, 0, 0, 0)), (3, (-1, 0, 0, 1, -1)), (-3, (-1, 0, 1, 0, 1)), (-3, (-1, 0, 1, 1, 0)), (-1, (-1, 1, 1, 0, 1)), (-1, (-1, 1, 1, 1, 0)), (-1, (0, -1, -1, -1, 0)), (-1, (0, -1, -1, 0, -1)), (-1, (0, -1, 0, -1, 0)), (-1, (0, -1, 0, -1, 1)), (-1, (0, -1, 0, 0, -1)), (-2, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 1, -1)), (-1, (0, -1, 1, -1, 1)), (-2, (0, -1, 1, 0, 0)), (-1, (0, -1, 1, 1, -1)), (2, (0, 0, -1, -1, 0)), (2, (0, 0, -1, 0, -1)), (2, (0, 0, 0, -1, 0)), (-5, (0, 0, 0, -1, 1)), (2, (0, 0, 0, 0, -1)), (-10, (0, 0, 0, 0, 0)), (-5, (0, 0, 0, 1, -1)), (-5, (0, 0, 1, -1, 1)), (-10, (0, 0, 1, 0, 0)), (-5, (0, 0, 1, 1, -1)), (-1, (0, 1, 0, -1, 1)), (-2, (0, 1, 0, 0, 0)), (-1, (0, 1, 0, 1, -1)), (-1, (0, 1, 1, -1, 1)), (-2, (0, 1, 1, 0, 0)), (-1, (0, 1, 1, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS1_012356789 : detFuel 9 Case2M [0, 1, 2, 3, 5, 6, 7, 8, 9] 1 = Case2DetS1_012356789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case2M [1, 2, 3, 5, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 8 Case2M [0, 2, 3, 5, 6, 7, 8, 9] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case2M [0, 1, 3, 5, 6, 7, 8, 9] 2)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case2M [0, 1, 2, 3, 6, 7, 8, 9] 2)) ([])))) = Case2DetS1_012356789Val
  rw [Case2DetS2_12356789, Case2DetS2_02356789, Case2DetS2_01356789, Case2DetS2_01236789]
  all_goals rfl

def Case2DetS1_012456789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(19, (0, 0, 0, 0, 0))]), (3, [(1, (-1, 0, 0, 0, 0)), (1, (0, 0, -1, 0, 0)), (144, (0, 0, 0, 0, 0))]), (4, [(-1, (-1, 0, -1, 0, 0)), (13, (-1, 0, 0, 0, 0)), (1, (-1, 0, 0, 1, 0)), (1, (0, -1, 0, 0, 0)), (14, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 1)), (561, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, -1)), (1, (0, 1, 0, 0, 0)), (1, (1, 0, 0, -1, 0))]), (5, [(1, (-1, -1, 0, 0, 0)), (-10, (-1, 0, -1, 0, 0)), (63, (-1, 0, 0, 0, 0)), (8, (-1, 0, 0, 1, 0)), (10, (0, -1, 0, 0, 0)), (1, (0, 0, -1, -1, 0)), (73, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (11, (0, 0, 0, -1, 1)), (1206, (0, 0, 0, 0, 0)), (11, (0, 0, 0, 1, -1)), (10, (0, 1, 0, 0, 0)), (1, (1, 0, -1, -1, 0)), (8, (1, 0, 0, -1, 0))]), (6, [(-1, (-1, -1, -1, 0, 0)), (9, (-1, -1, 0, 0, 0)), (-34, (-1, 0, -1, 0, 0)), (1, (-1, 0, 0, -1, 1)), (143, (-1, 0, 0, 0, 0)), (1, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, -1)), (23, (-1, 0, 0, 1, 0)), (1, (-1, 1, 0, 1, 0)), (-1, (0, -1, -1, -1, 0)), (1, (0, -1, -1, 0, 0)), (-1, (0, -1, 0, -1, 0)), (33, (0, -1, 0, 0, 0)), (6, (0, 0, -1, -1, 0)), (1, (0, 0, -1, -1, 1)), (176, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, -1)), (6, (0, 0, 0, -1, 0)), (42, (0, 0, 0, -1, 1)), (1426, (0, 0, 0, 0, 0)), (42, (0, 0, 0, 1, -1)), (1, (0, 1, -1, 0, 0)), (33, (0, 1, 0, 0, 0)), (1, (1, -1, 0, -1, 0)), (7, (1, 0, -1, -1, 0)), (23, (1, 0, 0, -1, 0)), (1, (1, 0, 0, 0, -1))]), (7, [(-6, (-1, -1, -1, 0, 0)), (26, (-1, -1, 0, 0, 0)), (-1, (-1, 0, -1, -1, 1)), (-46, (-1, 0, -1, 0, 0)), (-1, (-1, 0, -1, 1, -1)), (5, (-1, 0, 0, -1, 1)), (154, (-1, 0, 0, 0, 0)), (5, (-1, 0, 0, 0, 1)), (5, (-1, 0, 0, 1, -1)), (29, (-1, 0, 0, 1, 0)), (4, (-1, 1, 0, 1, 0)), (-5, (0, -1, -1, -1, 0)), (6, (0, -1, -1, 0, 0)), (-4, (0, -1, 0, -1, 0)), (1, (0, -1, 0, -1, 1)), (42, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, -1)), (12, (0, 0, -1, -1, 0)), (7, (0, 0, -1, -1, 1)), (1, (0, 0, -1, 0, -1)), (196, (0, 0, -1, 0, 0)), (7, (0, 0, -1, 1, -1)), (12, (0, 0, 0, -1, 0)), (67, (0, 0, 0, -1, 1)), (1, (0, 0, 0, 0, -1)), (872, (0, 0, 0, 0, 0)), (67, (0, 0, 0, 1, -1)), (6, (0, 1, -1, 0, 0)), (1, (0, 1, 0, -1, 1)), (42, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, -1)), (1, (1, -1, -1, -1, 0)), (4, (1, -1, 0, -1, 0)), (16, (1, 0, -1, -1, 0)), (1, (1, 0, -1, 0, -1)), (29, (1, 0, 0, -1, 0)), (5, (1, 0, 0, 0, -1))]), (8, [(-9, (-1, -1, -1, 0, 0)), (1, (-1, -1, 0, -1, 1)), (27, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 1, -1)), (-3, (-1, 0, -1, -1, 1)), (-21, (-1, 0, -1, 0, 0)), (-3, (-1, 0, -1, 1, -1)), (7, (-1, 0, 0, -1, 1)), (69, (-1, 0, 0, 0, 0)), (7, (-1, 0, 0, 0, 1)), (7, (-1, 0, 0, 1, -1)), (16, (-1, 0, 0, 1, 0)), (1, (-1, 1, 0, 0, 1)), (4, (-1, 1, 0, 1, 0)), (-7, (0, -1, -1, -1, 0)), (-1, (0, -1, -1, 0, -1)), (9, (0, -1, -1, 0, 0)), (-4, (0, -1, 0, -1, 0)), (3, (0, -1, 0, -1, 1)), (-1, (0, -1, 0, 0, -1)), (18, (0, -1, 0, 0, 0)), (3, (0, -1, 0, 1, -1)), (9, (0, 0, -1, -1, 0)), (13, (0, 0, -1, -1, 1)), (3, (0, 0, -1, 0, -1)), (86, (0, 0, -1, 0, 0)), (13, (0, 0, -1, 1, -1)), (9, (0, 0, 0, -1, 0)), (41, (0, 0, 0, -1, 1)), (3, (0, 0, 0, 0, -1)), (239, (0, 0, 0, 0, 0)), (41, (0, 0, 0, 1, -1)), (9, (0, 1, -1, 0, 0)), (3, (0, 1, 0, -1, 1)), (18, (0, 1, 0, 0, 0)), (3, (0, 1, 0, 1, -1)), (3, (1, -1, -1, -1, 0)), (4, (1, -1, 0, -1, 0)), (1, (1, -1, 0, 0, -1)), (13, (1, 0, -1, -1, 0)), (4, (1, 0, -1, 0, -1)), (16, (1, 0, 0, -1, 0)), (7, (1, 0, 0, 0, -1))]), (9, [(-1, (-1, -1, -1, -1, 1)), (-2, (-1, -1, -1, 0, 0)), (-1, (-1, -1, -1, 1, -1)), (2, (-1, -1, 0, -1, 1)), (7, (-1, -1, 0, 0, 0)), (2, (-1, -1, 0, 1, -1)), (-1, (-1, 0, -1, -1, 1)), (-2, (-1, 0, -1, 0, 0)), (-1, (-1, 0, -1, 1, -1)), (2, (-1, 0, 0, -1, 1)), (9, (-1, 0, 0, 0, 0)), (3, (-1, 0, 0, 0, 1)), (2, (-1, 0, 0, 1, -1)), (3, (-1, 0, 0, 1, 0)), (1, (-1, 1, 0, 0, 1)), (1, (-1, 1, 0, 1, 0)), (-2, (0, -1, -1, -1, 0)), (1, (0, -1, -1, -1, 1)), (-2, (0, -1, -1, 0, -1)), (2, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 1, -1)), (-1, (0, -1, 0, -1, 0)), (1, (0, -1, 0, -1, 1)), (-1, (0, -1, 0, 0, -1)), (2, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, -1)), (2, (0, 0, -1, -1, 0)), (5, (0, 0, -1, -1, 1)), (2, (0, 0, -1, 0, -1)), (10, (0, 0, -1, 0, 0)), (5, (0, 0, -1, 1, -1)), (2, (0, 0, 0, -1, 0)), (7, (0, 0, 0, -1, 1)), (2, (0, 0, 0, 0, -1)), (20, (0, 0, 0, 0, 0)), (7, (0, 0, 0, 1, -1)), (1, (0, 1, -1, -1, 1)), (2, (0, 1, -1, 0, 0)), (1, (0, 1, -1, 1, -1)), (1, (0, 1, 0, -1, 1)), (2, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, -1)), (1, (1, -1, -1, -1, 0)), (1, (1, -1, -1, 0, -1)), (1, (1, -1, 0, -1, 0)), (1, (1, -1, 0, 0, -1)), (3, (1, 0, -1, -1, 0)), (3, (1, 0, -1, 0, -1)), (3, (1, 0, 0, -1, 0)), (3, (1, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS1_012456789 : detFuel 9 Case2M [0, 1, 2, 4, 5, 6, 7, 8, 9] 1 = Case2DetS1_012456789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case2M [1, 2, 4, 5, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 8 Case2M [0, 2, 4, 5, 6, 7, 8, 9] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case2M [0, 1, 4, 5, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0)) (detFuel 8 Case2M [0, 1, 2, 5, 6, 7, 8, 9] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case2M [0, 1, 2, 4, 6, 7, 8, 9] 2)) ([]))))) = Case2DetS1_012456789Val
  rw [Case2DetS2_12456789, Case2DetS2_02456789, Case2DetS2_01456789, Case2DetS2_01256789, Case2DetS2_01246789]
  all_goals rfl

def Case2DetS1_023456789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(19, (0, 0, 0, 0, 0)), (-1, (1, 0, 0, 0, 0))]), (3, [(145, (0, 0, 0, 0, 0)), (-14, (1, 0, 0, 0, 0))]), (4, [(1, (-1, 0, 0, 1, 0)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 1)), (574, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, -1)), (-1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0)), (1, (1, 0, 0, -1, 0)), (-75, (1, 0, 0, 0, 0)), (-1, (1, 0, 1, 0, 0)), (-1, (1, 1, 0, 0, 0))]), (5, [(8, (-1, 0, 0, 1, 0)), (11, (0, 0, -1, 0, 0)), (11, (0, 0, 0, -1, 1)), (1267, (0, 0, 0, 0, 0)), (11, (0, 0, 0, 1, -1)), (-7, (0, 0, 0, 1, 0)), (11, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0)), (1, (0, 1, 0, 1, 0)), (8, (1, 0, 0, -1, 0)), (-1, (1, 0, 0, -1, 1)), (-195, (1, 0, 0, 0, 0)), (-1, (1, 0, 0, 1, -1)), (-10, (1, 0, 1, 0, 0)), (-10, (1, 1, 0, 0, 0))]), (6, [(1, (-1, 0, 0, 0, 1)), (23, (-1, 0, 0, 1, 0)), (1, (-1, 0, 1, 1, 0)), (42, (0, 0, -1, 0, 0)), (43, (0, 0, 0, -1, 1)), (1553, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 0, 1)), (43, (0, 0, 0, 1, -1)), (-17, (0, 0, 0, 1, 0)), (42, (0, 0, 1, 0, 0)), (5, (0, 0, 1, 1, 0)), (5, (0, 1, 0, 1, 0)), (-1, (0, 1, 1, 1, 0)), (1, (1, 0, -1, -1, 0)), (23, (1, 0, 0, -1, 0)), (-6, (1, 0, 0, -1, 1)), (1, (1, 0, 0, 0, -1)), (-255, (1, 0, 0, 0, 0)), (-6, (1, 0, 0, 1, -1)), (-34, (1, 0, 1, 0, 0)), (-34, (1, 1, 0, 0, 0)), (-1, (1, 1, 1, 0, 0))]), (7, [(5, (-1, 0, 0, 0, 1)), (28, (-1, 0, 0, 1, 0)), (5, (-1, 0, 1, 1, 0)), (1, (0, 0, -1, -1, 1)), (67, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, -1)), (72, (0, 0, 0, -1, 1)), (986, (0, 0, 0, 0, 0)), (-4, (0, 0, 0, 0, 1)), (72, (0, 0, 0, 1, -1)), (-16, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, 1)), (67, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 0, 1)), (1, (0, 0, 1, 1, -1)), (7, (0, 0, 1, 1, 0)), (1, (0, 1, 0, 0, 1)), (7, (0, 1, 0, 1, 0)), (-4, (0, 1, 1, 1, 0)), (5, (1, 0, -1, -1, 0)), (28, (1, 0, 0, -1, 0)), (-11, (1, 0, 0, -1, 1)), (5, (1, 0, 0, 0, -1)), (-156, (1, 0, 0, 0, 0)), (-11, (1, 0, 0, 1, -1)), (-1, (1, 0, 1, -1, 1)), (-46, (1, 0, 1, 0, 0)), (-1, (1, 0, 1, 1, -1)), (-1, (1, 1, 0, -1, 1)), (-46, (1, 1, 0, 0, 0)), (-1, (1, 1, 0, 1, -1)), (-6, (1, 1, 1, 0, 0))]), (8, [(7, (-1, 0, 0, 0, 1)), (13, (-1, 0, 0, 1, 0)), (1, (-1, 0, 1, 0, 1)), (7, (-1, 0, 1, 1, 0)), (4, (0, 0, -1, -1, 1)), (41, (0, 0, -1, 0, 0)), (4, (0, 0, -1, 1, -1)), (48, (0, 0, 0, -1, 1)), (275, (0, 0, 0, 0, 0)), (-4, (0, 0, 0, 0, 1)), (48, (0, 0, 0, 1, -1)), (-4, (0, 0, 0, 1, 0)), (4, (0, 0, 1, -1, 1)), (41, (0, 0, 1, 0, 0)), (2, (0, 0, 1, 0, 1)), (4, (0, 0, 1, 1, -1)), (2, (0, 0, 1, 1, 0)), (2, (0, 1, 0, 0, 1)), (2, (0, 1, 0, 1, 0)), (-1, (0, 1, 1, 0, 1)), (-4, (0, 1, 1, 1, 0)), (7, (1, 0, -1, -1, 0)), (1, (1, 0, -1, 0, -1)), (13, (1, 0, 0, -1, 0)), (-6, (1, 0, 0, -1, 1)), (7, (1, 0, 0, 0, -1)), (-37, (1, 0, 0, 0, 0)), (-6, (1, 0, 0, 1, -1)), (-3, (1, 0, 1, -1, 1)), (-21, (1, 0, 1, 0, 0)), (-3, (1, 0, 1, 1, -1)), (-3, (1, 1, 0, -1, 1)), (-21, (1, 1, 0, 0, 0)), (-3, (1, 1, 0, 1, -1)), (-9, (1, 1, 1, 0, 0))]), (9, [(2, (-1, 0, 0, 0, 1)), (2, (-1, 0, 0, 1, 0)), (2, (-1, 0, 1, 0, 1)), (2, (-1, 0, 1, 1, 0)), (3, (0, 0, -1, -1, 1)), (6, (0, 0, -1, 0, 0)), (3, (0, 0, -1, 1, -1)), (9, (0, 0, 0, -1, 1)), (23, (0, 0, 0, 0, 0)), (9, (0, 0, 0, 1, -1)), (3, (0, 0, 1, -1, 1)), (6, (0, 0, 1, 0, 0)), (3, (0, 0, 1, 1, -1)), (-1, (0, 1, 1, 0, 1)), (-1, (0, 1, 1, 1, 0)), (2, (1, 0, -1, -1, 0)), (2, (1, 0, -1, 0, -1)), (2, (1, 0, 0, -1, 0)), (-1, (1, 0, 0, -1, 1)), (2, (1, 0, 0, 0, -1)), (-2, (1, 0, 0, 0, 0)), (-1, (1, 0, 0, 1, -1)), (-1, (1, 0, 1, -1, 1)), (-2, (1, 0, 1, 0, 0)), (-1, (1, 0, 1, 1, -1)), (-1, (1, 1, 0, -1, 1)), (-2, (1, 1, 0, 0, 0)), (-1, (1, 1, 0, 1, -1)), (-1, (1, 1, 1, -1, 1)), (-2, (1, 1, 1, 0, 0)), (-1, (1, 1, 1, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS1_023456789 : detFuel 9 Case2M [0, 2, 3, 4, 5, 6, 7, 8, 9] 1 = Case2DetS1_023456789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case2M [2, 3, 4, 5, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case2M [0, 3, 4, 5, 6, 7, 8, 9] 2))) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0)) (detFuel 8 Case2M [0, 2, 3, 5, 6, 7, 8, 9] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case2M [0, 2, 3, 4, 6, 7, 8, 9] 2)) ([])))) = Case2DetS1_023456789Val
  rw [Case2DetS2_23456789, Case2DetS2_03456789, Case2DetS2_02356789, Case2DetS2_02346789]
  all_goals rfl

def Case2DetS1_123456789Val : UPoly := [(0, [(1, (0, 0, 0, 0, 0))]), (1, [(22, (0, 0, 0, 0, 0))]), (2, [(199, (0, 0, 0, 0, 0))]), (3, [(1, (-1, 0, 0, 1, 0)), (1, (0, -1, 0, 0, 0)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 1)), (962, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, -1)), (1, (0, 0, 1, 0, 0)), (1, (0, 1, 0, 0, 0)), (1, (1, 0, 0, -1, 0))]), (4, [(10, (-1, 0, 0, 1, 0)), (13, (0, -1, 0, 0, 0)), (14, (0, 0, -1, 0, 0)), (14, (0, 0, 0, -1, 1)), (2701, (0, 0, 0, 0, 0)), (14, (0, 0, 0, 1, -1)), (14, (0, 0, 1, 0, 0)), (13, (0, 1, 0, 0, 0)), (10, (1, 0, 0, -1, 0))]), (5, [(1, (-1, 0, 0, 0, 1)), (38, (-1, 0, 0, 1, 0)), (1, (-1, 0, 1, 1, 0)), (1, (-1, 1, 0, 1, 0)), (62, (0, -1, 0, 0, 0)), (73, (0, 0, -1, 0, 0)), (73, (0, 0, 0, -1, 1)), (4474, (0, 0, 0, 0, 0)), (73, (0, 0, 0, 1, -1)), (73, (0, 0, 1, 0, 0)), (62, (0, 1, 0, 0, 0)), (1, (1, -1, 0, -1, 0)), (1, (1, 0, -1, -1, 0)), (38, (1, 0, 0, -1, 0)), (1, (1, 0, 0, 0, -1))]), (6, [(7, (-1, 0, 0, 0, 1)), (68, (-1, 0, 0, 1, 0)), (7, (-1, 0, 1, 1, 0)), (6, (-1, 1, 0, 1, 0)), (1, (0, -1, -1, 0, 0)), (1, (0, -1, 0, -1, 1)), (134, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, -1)), (1, (0, -1, 1, 0, 0)), (1, (0, 0, -1, -1, 1)), (176, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, -1)), (177, (0, 0, 0, -1, 1)), (4238, (0, 0, 0, 0, 0)), (177, (0, 0, 0, 1, -1)), (1, (0, 0, 1, -1, 1)), (176, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, -1)), (1, (0, 1, -1, 0, 0)), (1, (0, 1, 0, -1, 1)), (134, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, -1)), (1, (0, 1, 1, 0, 0)), (6, (1, -1, 0, -1, 0)), (7, (1, 0, -1, -1, 0)), (68, (1, 0, 0, -1, 0)), (7, (1, 0, 0, 0, -1))]), (7, [(16, (-1, 0, 0, 0, 1)), (58, (-1, 0, 0, 1, 0)), (1, (-1, 0, 1, 0, 1)), (16, (-1, 0, 1, 1, 0)), (1, (-1, 1, 0, 0, 1)), (11, (-1, 1, 0, 1, 0)), (1, (-1, 1, 1, 1, 0)), (6, (0, -1, -1, 0, 0)), (6, (0, -1, 0, -1, 1)), (129, (0, -1, 0, 0, 0)), (6, (0, -1, 0, 1, -1)), (6, (0, -1, 1, 0, 0)), (7, (0, 0, -1, -1, 1)), (196, (0, 0, -1, 0, 0)), (7, (0, 0, -1, 1, -1)), (201, (0, 0, 0, -1, 1)), (2114, (0, 0, 0, 0, 0)), (201, (0, 0, 0, 1, -1)), (7, (0, 0, 1, -1, 1)), (196, (0, 0, 1, 0, 0)), (7, (0, 0, 1, 1, -1)), (6, (0, 1, -1, 0, 0)), (6, (0, 1, 0, -1, 1)), (129, (0, 1, 0, 0, 0)), (6, (0, 1, 0, 1, -1)), (6, (0, 1, 1, 0, 0)), (1, (1, -1, -1, -1, 0)), (11, (1, -1, 0, -1, 0)), (1, (1, -1, 0, 0, -1)), (16, (1, 0, -1, -1, 0)), (1, (1, 0, -1, 0, -1)), (58, (1, 0, 0, -1, 0)), (16, (1, 0, 0, 0, -1))]), (8, [(13, (-1, 0, 0, 0, 1)), (22, (-1, 0, 0, 1, 0)), (4, (-1, 0, 1, 0, 1)), (13, (-1, 0, 1, 1, 0)), (3, (-1, 1, 0, 0, 1)), (6, (-1, 1, 0, 1, 0)), (3, (-1, 1, 1, 1, 0)), (9, (0, -1, -1, 0, 0)), (9, (0, -1, 0, -1, 1)), (45, (0, -1, 0, 0, 0)), (9, (0, -1, 0, 1, -1)), (9, (0, -1, 1, 0, 0)), (13, (0, 0, -1, -1, 1)), (86, (0, 0, -1, 0, 0)), (13, (0, 0, -1, 1, -1)), (93, (0, 0, 0, -1, 1)), (473, (0, 0, 0, 0, 0)), (93, (0, 0, 0, 1, -1)), (13, (0, 0, 1, -1, 1)), (86, (0, 0, 1, 0, 0)), (13, (0, 0, 1, 1, -1)), (9, (0, 1, -1, 0, 0)), (9, (0, 1, 0, -1, 1)), (45, (0, 1, 0, 0, 0)), (9, (0, 1, 0, 1, -1)), (9, (0, 1, 1, 0, 0)), (3, (1, -1, -1, -1, 0)), (6, (1, -1, 0, -1, 0)), (3, (1, -1, 0, 0, -1)), (13, (1, 0, -1, -1, 0)), (4, (1, 0, -1, 0, -1)), (22, (1, 0, 0, -1, 0)), (13, (1, 0, 0, 0, -1))]), (9, [(3, (-1, 0, 0, 0, 1)), (3, (-1, 0, 0, 1, 0)), (3, (-1, 0, 1, 0, 1)), (3, (-1, 0, 1, 1, 0)), (1, (-1, 1, 0, 0, 1)), (1, (-1, 1, 0, 1, 0)), (1, (-1, 1, 1, 0, 1)), (1, (-1, 1, 1, 1, 0)), (1, (0, -1, -1, -1, 1)), (2, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 1, -1)), (2, (0, -1, 0, -1, 1)), (4, (0, -1, 0, 0, 0)), (2, (0, -1, 0, 1, -1)), (1, (0, -1, 1, -1, 1)), (2, (0, -1, 1, 0, 0)), (1, (0, -1, 1, 1, -1)), (5, (0, 0, -1, -1, 1)), (10, (0, 0, -1, 0, 0)), (5, (0, 0, -1, 1, -1)), (13, (0, 0, 0, -1, 1)), (32, (0, 0, 0, 0, 0)), (13, (0, 0, 0, 1, -1)), (5, (0, 0, 1, -1, 1)), (10, (0, 0, 1, 0, 0)), (5, (0, 0, 1, 1, -1)), (1, (0, 1, -1, -1, 1)), (2, (0, 1, -1, 0, 0)), (1, (0, 1, -1, 1, -1)), (2, (0, 1, 0, -1, 1)), (4, (0, 1, 0, 0, 0)), (2, (0, 1, 0, 1, -1)), (1, (0, 1, 1, -1, 1)), (2, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 1, -1)), (1, (1, -1, -1, -1, 0)), (1, (1, -1, -1, 0, -1)), (1, (1, -1, 0, -1, 0)), (1, (1, -1, 0, 0, -1)), (3, (1, 0, -1, -1, 0)), (3, (1, 0, -1, 0, -1)), (3, (1, 0, 0, -1, 0)), (3, (1, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS1_123456789 : detFuel 9 Case2M [1, 2, 3, 4, 5, 6, 7, 8, 9] 1 = Case2DetS1_123456789Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 8 Case2M [2, 3, 4, 5, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case2M [1, 3, 4, 5, 6, 7, 8, 9] 2))) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0)) (detFuel 8 Case2M [1, 2, 3, 5, 6, 7, 8, 9] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case2M [1, 2, 3, 4, 6, 7, 8, 9] 2)) ([])))) = Case2DetS1_123456789Val
  rw [Case2DetS2_23456789, Case2DetS2_13456789, Case2DetS2_12356789, Case2DetS2_12346789]
  all_goals rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case2DetS0_0123456789 : detFuel 10 Case2M [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] 0 = Case2UP := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 9 Case2M [1, 2, 3, 4, 5, 6, 7, 8, 9] 1)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 9 Case2M [0, 2, 3, 4, 5, 6, 7, 8, 9] 1))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 9 Case2M [0, 1, 2, 4, 5, 6, 7, 8, 9] 1))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 9 Case2M [0, 1, 2, 3, 5, 6, 7, 8, 9] 1)) ([])))) = Case2UP
  rw [Case2DetS1_123456789, Case2DetS1_023456789, Case2DetS1_012456789, Case2DetS1_012356789]
  all_goals rfl

lemma Case2DetEq : detFuel 10 Case2M (List.finRange 10) 0 = Case2UP :=
  Case2DetS0_0123456789

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

open scoped BigOperators Matrix ComplexConjugate

def Case3M (i k : Fin 10) : Entry :=
  match i.val, k.val with
  | 0, 0 => Entry.diag 2
  | 0, 1 => Entry.off (0, 0, 0, 0, 0)
  | 0, 3 => Entry.off (0, 0, 0, 0, 0)
  | 1, 0 => Entry.off (0, 0, 0, 0, 0)
  | 1, 1 => Entry.diag 3
  | 1, 2 => Entry.off (0, 0, 0, 0, 0)
  | 1, 3 => Entry.off (-1, 0, 0, 0, 0)
  | 1, 4 => Entry.off (0, 0, 0, 0, 0)
  | 2, 1 => Entry.off (0, 0, 0, 0, 0)
  | 2, 2 => Entry.diag 2
  | 2, 4 => Entry.off (0, -1, 0, 0, 0)
  | 3, 0 => Entry.off (0, 0, 0, 0, 0)
  | 3, 1 => Entry.off (1, 0, 0, 0, 0)
  | 3, 3 => Entry.diag 3
  | 3, 4 => Entry.off (1, 0, 0, 0, 0)
  | 3, 5 => Entry.off (0, 0, 0, 0, 0)
  | 3, 6 => Entry.off (0, 0, 0, 0, 0)
  | 4, 1 => Entry.off (0, 0, 0, 0, 0)
  | 4, 2 => Entry.off (0, 1, 0, 0, 0)
  | 4, 3 => Entry.off (-1, 0, 0, 0, 0)
  | 4, 4 => Entry.diag 3
  | 4, 6 => Entry.off (0, 0, -1, 0, 0)
  | 4, 7 => Entry.off (0, 0, 0, 0, 0)
  | 5, 3 => Entry.off (0, 0, 0, 0, 0)
  | 5, 5 => Entry.diag 2
  | 5, 6 => Entry.off (0, 0, 0, 0, 0)
  | 5, 8 => Entry.off (0, 0, 0, 0, 0)
  | 6, 3 => Entry.off (0, 0, 0, 0, 0)
  | 6, 4 => Entry.off (0, 0, 1, 0, 0)
  | 6, 5 => Entry.off (0, 0, 0, 0, 0)
  | 6, 6 => Entry.diag 3
  | 6, 7 => Entry.off (0, 0, 1, 0, 0)
  | 6, 8 => Entry.off (0, 0, 0, -1, 0)
  | 6, 9 => Entry.off (0, 0, 0, 0, 0)
  | 7, 4 => Entry.off (0, 0, 0, 0, 0)
  | 7, 6 => Entry.off (0, 0, -1, 0, 0)
  | 7, 7 => Entry.diag 2
  | 7, 9 => Entry.off (0, 0, 0, 0, -1)
  | 8, 5 => Entry.off (0, 0, 0, 0, 0)
  | 8, 6 => Entry.off (0, 0, 0, 1, 0)
  | 8, 8 => Entry.diag 2
  | 8, 9 => Entry.off (0, 0, 0, 1, 0)
  | 9, 6 => Entry.off (0, 0, 0, 0, 0)
  | 9, 7 => Entry.off (0, 0, 0, 0, 1)
  | 9, 8 => Entry.off (0, 0, 0, -1, 0)
  | 9, 9 => Entry.diag 2
  | _, _ => Entry.zero
def Case3UP : UPoly := GapCase3UP
def Case3DetS3_0156789Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(11, (0, 0, 0, 0, 0))]), (4, [(41, (0, 0, 0, 0, 0))]), (5, [(1, (0, 0, -1, 0, 1)), (1, (0, 0, 0, -1, 0)), (61, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, -1))]), (6, [(3, (0, 0, -1, 0, 1)), (3, (0, 0, 0, -1, 0)), (31, (0, 0, 0, 0, 0)), (3, (0, 0, 0, 1, 0)), (3, (0, 0, 1, 0, -1))]), (7, [(1, (0, 0, -1, 0, 1)), (1, (0, 0, -1, 1, 1)), (1, (0, 0, 0, -1, 0)), (3, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, -1)), (1, (0, 0, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case3DetS3_0156789 : detFuel 7 Case3M [0, 1, 5, 6, 7, 8, 9] 3 = Case3DetS3_0156789Val := by
  all_goals rfl

def Case3DetS3_0256789Val : UPoly := [(2, [(1, (0, -1, 0, 0, 0))]), (3, [(11, (0, -1, 0, 0, 0))]), (4, [(41, (0, -1, 0, 0, 0))]), (5, [(1, (0, -1, -1, 0, 1)), (1, (0, -1, 0, -1, 0)), (61, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, 0)), (1, (0, -1, 1, 0, -1))]), (6, [(3, (0, -1, -1, 0, 1)), (3, (0, -1, 0, -1, 0)), (31, (0, -1, 0, 0, 0)), (3, (0, -1, 0, 1, 0)), (3, (0, -1, 1, 0, -1))]), (7, [(1, (0, -1, -1, 0, 1)), (1, (0, -1, -1, 1, 1)), (1, (0, -1, 0, -1, 0)), (3, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, 0)), (1, (0, -1, 1, -1, -1)), (1, (0, -1, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case3DetS3_0256789 : detFuel 7 Case3M [0, 2, 5, 6, 7, 8, 9] 3 = Case3DetS3_0256789Val := by
  all_goals rfl

def Case3DetS3_0356789Val : UPoly := [(2, [(1, (1, 0, 0, 0, 0))]), (3, [(-1, (0, 0, 1, 0, 0)), (11, (1, 0, 0, 0, 0))]), (4, [(-6, (0, 0, 1, 0, 0)), (41, (1, 0, 0, 0, 0))]), (5, [(-1, (0, 0, 0, 0, 1)), (-10, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 1, 0)), (1, (1, 0, -1, 0, 1)), (1, (1, 0, 0, -1, 0)), (61, (1, 0, 0, 0, 0)), (1, (1, 0, 0, 1, 0)), (1, (1, 0, 1, 0, -1))]), (6, [(-2, (0, 0, 0, 0, 1)), (1, (0, 0, 0, 1, 1)), (-4, (0, 0, 1, 0, 0)), (-2, (0, 0, 1, 1, 0)), (3, (1, 0, -1, 0, 1)), (3, (1, 0, 0, -1, 0)), (31, (1, 0, 0, 0, 0)), (3, (1, 0, 0, 1, 0)), (3, (1, 0, 1, 0, -1))]), (7, [(1, (1, 0, -1, 0, 1)), (1, (1, 0, -1, 1, 1)), (1, (1, 0, 0, -1, 0)), (3, (1, 0, 0, 0, 0)), (1, (1, 0, 0, 1, 0)), (1, (1, 0, 1, -1, -1)), (1, (1, 0, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case3DetS3_0356789 : detFuel 7 Case3M [0, 3, 5, 6, 7, 8, 9] 3 = Case3DetS3_0356789Val := by
  all_goals rfl

def Case3DetS3_0456789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(14, (0, 0, 0, 0, 0))]), (3, [(72, (0, 0, 0, 0, 0))]), (4, [(1, (0, 0, -1, 0, 1)), (1, (0, 0, 0, -1, 0)), (169, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, -1))]), (5, [(5, (0, 0, -1, 0, 1)), (6, (0, 0, 0, -1, 0)), (180, (0, 0, 0, 0, 0)), (6, (0, 0, 0, 1, 0)), (5, (0, 0, 1, 0, -1))]), (6, [(7, (0, 0, -1, 0, 1)), (1, (0, 0, -1, 1, 1)), (9, (0, 0, 0, -1, 0)), (72, (0, 0, 0, 0, 0)), (9, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, -1)), (7, (0, 0, 1, 0, -1))]), (7, [(2, (0, 0, -1, 0, 1)), (2, (0, 0, -1, 1, 1)), (2, (0, 0, 0, -1, 0)), (6, (0, 0, 0, 0, 0)), (2, (0, 0, 0, 1, 0)), (2, (0, 0, 1, -1, -1)), (2, (0, 0, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case3DetS3_0456789 : detFuel 7 Case3M [0, 4, 5, 6, 7, 8, 9] 3 = Case3DetS3_0456789Val := by
  all_goals rfl

def Case3DetS3_1256789Val : UPoly := [(2, [(1, (-1, -1, 0, 0, 0))]), (3, [(11, (-1, -1, 0, 0, 0))]), (4, [(41, (-1, -1, 0, 0, 0))]), (5, [(1, (-1, -1, -1, 0, 1)), (1, (-1, -1, 0, -1, 0)), (61, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 1, 0)), (1, (-1, -1, 1, 0, -1))]), (6, [(3, (-1, -1, -1, 0, 1)), (3, (-1, -1, 0, -1, 0)), (31, (-1, -1, 0, 0, 0)), (3, (-1, -1, 0, 1, 0)), (3, (-1, -1, 1, 0, -1))]), (7, [(1, (-1, -1, -1, 0, 1)), (1, (-1, -1, -1, 1, 1)), (1, (-1, -1, 0, -1, 0)), (3, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 1, 0)), (1, (-1, -1, 1, -1, -1)), (1, (-1, -1, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case3DetS3_1256789 : detFuel 7 Case3M [1, 2, 5, 6, 7, 8, 9] 3 = Case3DetS3_1256789Val := by
  all_goals rfl

def Case3DetS3_1356789Val : UPoly := [(1, [(-1, (0, 0, 0, 0, 0))]), (2, [(-13, (0, 0, 0, 0, 0))]), (3, [(-1, (-1, 0, 1, 0, 0)), (-61, (0, 0, 0, 0, 0))]), (4, [(-6, (-1, 0, 1, 0, 0)), (-1, (0, 0, -1, 0, 1)), (-1, (0, 0, 0, -1, 0)), (-128, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, 0, -1))]), (5, [(-1, (-1, 0, 0, 0, 1)), (-10, (-1, 0, 1, 0, 0)), (-1, (-1, 0, 1, 1, 0)), (-5, (0, 0, -1, 0, 1)), (-4, (0, 0, 0, -1, 0)), (-119, (0, 0, 0, 0, 0)), (-4, (0, 0, 0, 1, 0)), (-5, (0, 0, 1, 0, -1))]), (6, [(-2, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 1)), (-4, (-1, 0, 1, 0, 0)), (-2, (-1, 0, 1, 1, 0)), (-6, (0, 0, -1, 0, 1)), (-1, (0, 0, -1, 1, 1)), (-4, (0, 0, 0, -1, 0)), (-41, (0, 0, 0, 0, 0)), (-4, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, -1, -1)), (-6, (0, 0, 1, 0, -1))]), (7, [(-1, (0, 0, -1, 0, 1)), (-1, (0, 0, -1, 1, 1)), (-1, (0, 0, 0, -1, 0)), (-3, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, -1, -1)), (-1, (0, 0, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case3DetS3_1356789 : detFuel 7 Case3M [1, 3, 5, 6, 7, 8, 9] 3 = Case3DetS3_1356789Val := by
  all_goals rfl

def Case3DetS3_1456789Val : UPoly := [(1, [(1, (-1, 0, 0, 0, 0))]), (2, [(13, (-1, 0, 0, 0, 0))]), (3, [(61, (-1, 0, 0, 0, 0)), (1, (0, 0, -1, 0, 0))]), (4, [(1, (-1, 0, -1, 0, 1)), (1, (-1, 0, 0, -1, 0)), (128, (-1, 0, 0, 0, 0)), (1, (-1, 0, 0, 1, 0)), (1, (-1, 0, 1, 0, -1)), (6, (0, 0, -1, 0, 0))]), (5, [(4, (-1, 0, -1, 0, 1)), (5, (-1, 0, 0, -1, 0)), (119, (-1, 0, 0, 0, 0)), (5, (-1, 0, 0, 1, 0)), (4, (-1, 0, 1, 0, -1)), (1, (0, 0, -1, -1, 0)), (10, (0, 0, -1, 0, 0)), (1, (0, 0, 0, 0, -1))]), (6, [(4, (-1, 0, -1, 0, 1)), (1, (-1, 0, -1, 1, 1)), (6, (-1, 0, 0, -1, 0)), (41, (-1, 0, 0, 0, 0)), (6, (-1, 0, 0, 1, 0)), (1, (-1, 0, 1, -1, -1)), (4, (-1, 0, 1, 0, -1)), (2, (0, 0, -1, -1, 0)), (4, (0, 0, -1, 0, 0)), (-1, (0, 0, 0, -1, -1)), (2, (0, 0, 0, 0, -1))]), (7, [(1, (-1, 0, -1, 0, 1)), (1, (-1, 0, -1, 1, 1)), (1, (-1, 0, 0, -1, 0)), (3, (-1, 0, 0, 0, 0)), (1, (-1, 0, 0, 1, 0)), (1, (-1, 0, 1, -1, -1)), (1, (-1, 0, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case3DetS3_1456789 : detFuel 7 Case3M [1, 4, 5, 6, 7, 8, 9] 3 = Case3DetS3_1456789Val := by
  all_goals rfl

def Case3DetS3_2356789Val : UPoly := [(1, [(-1, (0, -1, 0, 0, 0))]), (2, [(-14, (0, -1, 0, 0, 0))]), (3, [(-72, (0, -1, 0, 0, 0))]), (4, [(-1, (0, -1, -1, 0, 1)), (-1, (0, -1, 0, -1, 0)), (-169, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 1, 0)), (-1, (0, -1, 1, 0, -1))]), (5, [(-6, (0, -1, -1, 0, 1)), (-5, (0, -1, 0, -1, 0)), (-180, (0, -1, 0, 0, 0)), (-5, (0, -1, 0, 1, 0)), (-6, (0, -1, 1, 0, -1))]), (6, [(-9, (0, -1, -1, 0, 1)), (-1, (0, -1, -1, 1, 1)), (-7, (0, -1, 0, -1, 0)), (-72, (0, -1, 0, 0, 0)), (-7, (0, -1, 0, 1, 0)), (-1, (0, -1, 1, -1, -1)), (-9, (0, -1, 1, 0, -1))]), (7, [(-2, (0, -1, -1, 0, 1)), (-2, (0, -1, -1, 1, 1)), (-2, (0, -1, 0, -1, 0)), (-6, (0, -1, 0, 0, 0)), (-2, (0, -1, 0, 1, 0)), (-2, (0, -1, 1, -1, -1)), (-2, (0, -1, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case3DetS3_2356789 : detFuel 7 Case3M [2, 3, 5, 6, 7, 8, 9] 3 = Case3DetS3_2356789Val := by
  all_goals rfl

def Case3DetS3_2456789Val : UPoly := [(2, [(-1, (-1, -1, 0, 0, 0))]), (3, [(-11, (-1, -1, 0, 0, 0)), (1, (0, -1, -1, 0, 0))]), (4, [(-41, (-1, -1, 0, 0, 0)), (6, (0, -1, -1, 0, 0))]), (5, [(-1, (-1, -1, -1, 0, 1)), (-1, (-1, -1, 0, -1, 0)), (-61, (-1, -1, 0, 0, 0)), (-1, (-1, -1, 0, 1, 0)), (-1, (-1, -1, 1, 0, -1)), (1, (0, -1, -1, -1, 0)), (10, (0, -1, -1, 0, 0)), (1, (0, -1, 0, 0, -1))]), (6, [(-3, (-1, -1, -1, 0, 1)), (-3, (-1, -1, 0, -1, 0)), (-31, (-1, -1, 0, 0, 0)), (-3, (-1, -1, 0, 1, 0)), (-3, (-1, -1, 1, 0, -1)), (2, (0, -1, -1, -1, 0)), (4, (0, -1, -1, 0, 0)), (-1, (0, -1, 0, -1, -1)), (2, (0, -1, 0, 0, -1))]), (7, [(-1, (-1, -1, -1, 0, 1)), (-1, (-1, -1, -1, 1, 1)), (-1, (-1, -1, 0, -1, 0)), (-3, (-1, -1, 0, 0, 0)), (-1, (-1, -1, 0, 1, 0)), (-1, (-1, -1, 1, -1, -1)), (-1, (-1, -1, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case3DetS3_2456789 : detFuel 7 Case3M [2, 4, 5, 6, 7, 8, 9] 3 = Case3DetS3_2456789Val := by
  all_goals rfl

def Case3DetS3_3456789Val : UPoly := [(0, [(1, (0, 0, 0, 0, 0))]), (1, [(17, (0, 0, 0, 0, 0))]), (2, [(111, (0, 0, 0, 0, 0))]), (3, [(1, (-1, 0, 1, 0, 0)), (1, (0, 0, -1, 0, 1)), (1, (0, 0, 0, -1, 0)), (353, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, -1)), (1, (1, 0, -1, 0, 0))]), (4, [(6, (-1, 0, 1, 0, 0)), (8, (0, 0, -1, 0, 1)), (8, (0, 0, 0, -1, 0)), (570, (0, 0, 0, 0, 0)), (8, (0, 0, 0, 1, 0)), (8, (0, 0, 1, 0, -1)), (6, (1, 0, -1, 0, 0))]), (5, [(1, (-1, 0, 0, 0, 1)), (10, (-1, 0, 1, 0, 0)), (1, (-1, 0, 1, 1, 0)), (20, (0, 0, -1, 0, 1)), (1, (0, 0, -1, 1, 1)), (20, (0, 0, 0, -1, 0)), (440, (0, 0, 0, 0, 0)), (20, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, -1)), (20, (0, 0, 1, 0, -1)), (1, (1, 0, -1, -1, 0)), (10, (1, 0, -1, 0, 0)), (1, (1, 0, 0, 0, -1))]), (6, [(2, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 0, 1, 1)), (4, (-1, 0, 1, 0, 0)), (2, (-1, 0, 1, 1, 0)), (17, (0, 0, -1, 0, 1)), (4, (0, 0, -1, 1, 1)), (17, (0, 0, 0, -1, 0)), (133, (0, 0, 0, 0, 0)), (17, (0, 0, 0, 1, 0)), (4, (0, 0, 1, -1, -1)), (17, (0, 0, 1, 0, -1)), (2, (1, 0, -1, -1, 0)), (4, (1, 0, -1, 0, 0)), (-1, (1, 0, 0, -1, -1)), (2, (1, 0, 0, 0, -1))]), (7, [(3, (0, 0, -1, 0, 1)), (3, (0, 0, -1, 1, 1)), (3, (0, 0, 0, -1, 0)), (9, (0, 0, 0, 0, 0)), (3, (0, 0, 0, 1, 0)), (3, (0, 0, 1, -1, -1)), (3, (0, 0, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case3DetS3_3456789 : detFuel 7 Case3M [3, 4, 5, 6, 7, 8, 9] 3 = Case3DetS3_3456789Val := by
  all_goals rfl

def Case3DetS2_01256789Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(-1, (0, -1, 0, 0, 0)), (13, (0, 0, 0, 0, 0))]), (4, [(-11, (0, -1, 0, 0, 0)), (63, (0, 0, 0, 0, 0))]), (5, [(-41, (0, -1, 0, 0, 0)), (1, (0, 0, -1, 0, 1)), (1, (0, 0, 0, -1, 0)), (143, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, -1))]), (6, [(-1, (0, -1, -1, 0, 1)), (-1, (0, -1, 0, -1, 0)), (-61, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 1, 0)), (-1, (0, -1, 1, 0, -1)), (5, (0, 0, -1, 0, 1)), (5, (0, 0, 0, -1, 0)), (153, (0, 0, 0, 0, 0)), (5, (0, 0, 0, 1, 0)), (5, (0, 0, 1, 0, -1))]), (7, [(-3, (0, -1, -1, 0, 1)), (-3, (0, -1, 0, -1, 0)), (-31, (0, -1, 0, 0, 0)), (-3, (0, -1, 0, 1, 0)), (-3, (0, -1, 1, 0, -1)), (7, (0, 0, -1, 0, 1)), (1, (0, 0, -1, 1, 1)), (7, (0, 0, 0, -1, 0)), (65, (0, 0, 0, 0, 0)), (7, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, -1)), (7, (0, 0, 1, 0, -1))]), (8, [(-1, (0, -1, -1, 0, 1)), (-1, (0, -1, -1, 1, 1)), (-1, (0, -1, 0, -1, 0)), (-3, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 1, 0)), (-1, (0, -1, 1, -1, -1)), (-1, (0, -1, 1, 0, -1)), (2, (0, 0, -1, 0, 1)), (2, (0, 0, -1, 1, 1)), (2, (0, 0, 0, -1, 0)), (6, (0, 0, 0, 0, 0)), (2, (0, 0, 0, 1, 0)), (2, (0, 0, 1, -1, -1)), (2, (0, 0, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case3DetS2_01256789 : detFuel 8 Case3M [0, 1, 2, 5, 6, 7, 8, 9] 2 = Case3DetS2_01256789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case3M [0, 2, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.diag 2) (detFuel 7 Case3M [0, 1, 5, 6, 7, 8, 9] 3)) ([])) = Case3DetS2_01256789Val
  rw [Case3DetS3_0256789, Case3DetS3_0156789]
  all_goals rfl

def Case3DetS2_01456789Val : UPoly := [(2, [(-1, (0, 0, 0, 0, 0))]), (3, [(-14, (0, 0, 0, 0, 0)), (1, (0, 1, 0, 0, 0))]), (4, [(-72, (0, 0, 0, 0, 0)), (11, (0, 1, 0, 0, 0))]), (5, [(-1, (0, 0, -1, 0, 1)), (-1, (0, 0, 0, -1, 0)), (-169, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, 0, -1)), (41, (0, 1, 0, 0, 0))]), (6, [(-5, (0, 0, -1, 0, 1)), (-6, (0, 0, 0, -1, 0)), (-180, (0, 0, 0, 0, 0)), (-6, (0, 0, 0, 1, 0)), (-5, (0, 0, 1, 0, -1)), (1, (0, 1, -1, 0, 1)), (1, (0, 1, 0, -1, 0)), (61, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, 0)), (1, (0, 1, 1, 0, -1))]), (7, [(-7, (0, 0, -1, 0, 1)), (-1, (0, 0, -1, 1, 1)), (-9, (0, 0, 0, -1, 0)), (-72, (0, 0, 0, 0, 0)), (-9, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, -1, -1)), (-7, (0, 0, 1, 0, -1)), (3, (0, 1, -1, 0, 1)), (3, (0, 1, 0, -1, 0)), (31, (0, 1, 0, 0, 0)), (3, (0, 1, 0, 1, 0)), (3, (0, 1, 1, 0, -1))]), (8, [(-2, (0, 0, -1, 0, 1)), (-2, (0, 0, -1, 1, 1)), (-2, (0, 0, 0, -1, 0)), (-6, (0, 0, 0, 0, 0)), (-2, (0, 0, 0, 1, 0)), (-2, (0, 0, 1, -1, -1)), (-2, (0, 0, 1, 0, -1)), (1, (0, 1, -1, 0, 1)), (1, (0, 1, -1, 1, 1)), (1, (0, 1, 0, -1, 0)), (3, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, 0)), (1, (0, 1, 1, -1, -1)), (1, (0, 1, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case3DetS2_01456789 : detFuel 8 Case3M [0, 1, 4, 5, 6, 7, 8, 9] 2 = Case3DetS2_01456789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case3M [0, 4, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 Case3M [0, 1, 5, 6, 7, 8, 9] 3)) ([])) = Case3DetS2_01456789Val
  rw [Case3DetS3_0456789, Case3DetS3_0156789]
  all_goals rfl

def Case3DetS2_02356789Val : UPoly := [(2, [(-1, (1, 0, 0, 0, 0))]), (3, [(1, (0, 0, 1, 0, 0)), (-13, (1, 0, 0, 0, 0))]), (4, [(8, (0, 0, 1, 0, 0)), (-63, (1, 0, 0, 0, 0))]), (5, [(1, (0, 0, 0, 0, 1)), (22, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0)), (-1, (1, 0, -1, 0, 1)), (-1, (1, 0, 0, -1, 0)), (-143, (1, 0, 0, 0, 0)), (-1, (1, 0, 0, 1, 0)), (-1, (1, 0, 1, 0, -1))]), (6, [(4, (0, 0, 0, 0, 1)), (-1, (0, 0, 0, 1, 1)), (24, (0, 0, 1, 0, 0)), (4, (0, 0, 1, 1, 0)), (-5, (1, 0, -1, 0, 1)), (-5, (1, 0, 0, -1, 0)), (-153, (1, 0, 0, 0, 0)), (-5, (1, 0, 0, 1, 0)), (-5, (1, 0, 1, 0, -1))]), (7, [(4, (0, 0, 0, 0, 1)), (-2, (0, 0, 0, 1, 1)), (8, (0, 0, 1, 0, 0)), (4, (0, 0, 1, 1, 0)), (-7, (1, 0, -1, 0, 1)), (-1, (1, 0, -1, 1, 1)), (-7, (1, 0, 0, -1, 0)), (-65, (1, 0, 0, 0, 0)), (-7, (1, 0, 0, 1, 0)), (-1, (1, 0, 1, -1, -1)), (-7, (1, 0, 1, 0, -1))]), (8, [(-2, (1, 0, -1, 0, 1)), (-2, (1, 0, -1, 1, 1)), (-2, (1, 0, 0, -1, 0)), (-6, (1, 0, 0, 0, 0)), (-2, (1, 0, 0, 1, 0)), (-2, (1, 0, 1, -1, -1)), (-2, (1, 0, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case3DetS2_02356789 : detFuel 8 Case3M [0, 2, 3, 5, 6, 7, 8, 9] 2 = Case3DetS2_02356789Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 Case3M [0, 3, 5, 6, 7, 8, 9] 3))) ([]) = Case3DetS2_02356789Val
  rw [Case3DetS3_0356789]
  all_goals rfl

def Case3DetS2_02456789Val : UPoly := [(1, [(-1, (0, 0, 0, 0, 0))]), (2, [(-16, (0, 0, 0, 0, 0))]), (3, [(-99, (0, 0, 0, 0, 0))]), (4, [(-1, (0, 0, -1, 0, 1)), (-1, (0, 0, 0, -1, 0)), (-302, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, 0, -1))]), (5, [(-7, (0, 0, -1, 0, 1)), (-8, (0, 0, 0, -1, 0)), (-477, (0, 0, 0, 0, 0)), (-8, (0, 0, 0, 1, 0)), (-7, (0, 0, 1, 0, -1))]), (6, [(-16, (0, 0, -1, 0, 1)), (-1, (0, 0, -1, 1, 1)), (-20, (0, 0, 0, -1, 0)), (-371, (0, 0, 0, 0, 0)), (-20, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, -1, -1)), (-16, (0, 0, 1, 0, -1))]), (7, [(-13, (0, 0, -1, 0, 1)), (-4, (0, 0, -1, 1, 1)), (-17, (0, 0, 0, -1, 0)), (-119, (0, 0, 0, 0, 0)), (-17, (0, 0, 0, 1, 0)), (-4, (0, 0, 1, -1, -1)), (-13, (0, 0, 1, 0, -1))]), (8, [(-3, (0, 0, -1, 0, 1)), (-3, (0, 0, -1, 1, 1)), (-3, (0, 0, 0, -1, 0)), (-9, (0, 0, 0, 0, 0)), (-3, (0, 0, 0, 1, 0)), (-3, (0, 0, 1, -1, -1)), (-3, (0, 0, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case3DetS2_02456789 : detFuel 8 Case3M [0, 2, 4, 5, 6, 7, 8, 9] 2 = Case3DetS2_02456789Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 Case3M [0, 4, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 Case3M [0, 2, 5, 6, 7, 8, 9] 3)) ([])) = Case3DetS2_02456789Val
  rw [Case3DetS3_0456789, Case3DetS3_0256789]
  all_goals rfl

def Case3DetS2_03456789Val : UPoly := [(3, [(1, (1, 1, 0, 0, 0))]), (4, [(-1, (0, 1, 1, 0, 0)), (11, (1, 1, 0, 0, 0))]), (5, [(-6, (0, 1, 1, 0, 0)), (41, (1, 1, 0, 0, 0))]), (6, [(-1, (0, 1, 0, 0, 1)), (-10, (0, 1, 1, 0, 0)), (-1, (0, 1, 1, 1, 0)), (1, (1, 1, -1, 0, 1)), (1, (1, 1, 0, -1, 0)), (61, (1, 1, 0, 0, 0)), (1, (1, 1, 0, 1, 0)), (1, (1, 1, 1, 0, -1))]), (7, [(-2, (0, 1, 0, 0, 1)), (1, (0, 1, 0, 1, 1)), (-4, (0, 1, 1, 0, 0)), (-2, (0, 1, 1, 1, 0)), (3, (1, 1, -1, 0, 1)), (3, (1, 1, 0, -1, 0)), (31, (1, 1, 0, 0, 0)), (3, (1, 1, 0, 1, 0)), (3, (1, 1, 1, 0, -1))]), (8, [(1, (1, 1, -1, 0, 1)), (1, (1, 1, -1, 1, 1)), (1, (1, 1, 0, -1, 0)), (3, (1, 1, 0, 0, 0)), (1, (1, 1, 0, 1, 0)), (1, (1, 1, 1, -1, -1)), (1, (1, 1, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case3DetS2_03456789 : detFuel 8 Case3M [0, 3, 4, 5, 6, 7, 8, 9] 2 = Case3DetS2_03456789Val := by
  change addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 Case3M [0, 3, 5, 6, 7, 8, 9] 3)) ([]) = Case3DetS2_03456789Val
  rw [Case3DetS3_0356789]
  all_goals rfl

def Case3DetS2_12356789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(-1, (0, -1, 0, 0, 0)), (15, (0, 0, 0, 0, 0))]), (3, [(1, (-1, 0, 1, 0, 0)), (-14, (0, -1, 0, 0, 0)), (87, (0, 0, 0, 0, 0))]), (4, [(8, (-1, 0, 1, 0, 0)), (-72, (0, -1, 0, 0, 0)), (1, (0, 0, -1, 0, 1)), (1, (0, 0, 0, -1, 0)), (250, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, -1))]), (5, [(1, (-1, 0, 0, 0, 1)), (22, (-1, 0, 1, 0, 0)), (1, (-1, 0, 1, 1, 0)), (-1, (0, -1, -1, 0, 1)), (-1, (0, -1, 0, -1, 0)), (-169, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 1, 0)), (-1, (0, -1, 1, 0, -1)), (7, (0, 0, -1, 0, 1)), (6, (0, 0, 0, -1, 0)), (375, (0, 0, 0, 0, 0)), (6, (0, 0, 0, 1, 0)), (7, (0, 0, 1, 0, -1))]), (6, [(4, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 0, 1, 1)), (24, (-1, 0, 1, 0, 0)), (4, (-1, 0, 1, 1, 0)), (-6, (0, -1, -1, 0, 1)), (-5, (0, -1, 0, -1, 0)), (-180, (0, -1, 0, 0, 0)), (-5, (0, -1, 0, 1, 0)), (-6, (0, -1, 1, 0, -1)), (16, (0, 0, -1, 0, 1)), (1, (0, 0, -1, 1, 1)), (12, (0, 0, 0, -1, 0)), (279, (0, 0, 0, 0, 0)), (12, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, -1)), (16, (0, 0, 1, 0, -1))]), (7, [(4, (-1, 0, 0, 0, 1)), (-2, (-1, 0, 0, 1, 1)), (8, (-1, 0, 1, 0, 0)), (4, (-1, 0, 1, 1, 0)), (-9, (0, -1, -1, 0, 1)), (-1, (0, -1, -1, 1, 1)), (-7, (0, -1, 0, -1, 0)), (-72, (0, -1, 0, 0, 0)), (-7, (0, -1, 0, 1, 0)), (-1, (0, -1, 1, -1, -1)), (-9, (0, -1, 1, 0, -1)), (13, (0, 0, -1, 0, 1)), (3, (0, 0, -1, 1, 1)), (9, (0, 0, 0, -1, 0)), (85, (0, 0, 0, 0, 0)), (9, (0, 0, 0, 1, 0)), (3, (0, 0, 1, -1, -1)), (13, (0, 0, 1, 0, -1))]), (8, [(-2, (0, -1, -1, 0, 1)), (-2, (0, -1, -1, 1, 1)), (-2, (0, -1, 0, -1, 0)), (-6, (0, -1, 0, 0, 0)), (-2, (0, -1, 0, 1, 0)), (-2, (0, -1, 1, -1, -1)), (-2, (0, -1, 1, 0, -1)), (2, (0, 0, -1, 0, 1)), (2, (0, 0, -1, 1, 1)), (2, (0, 0, 0, -1, 0)), (6, (0, 0, 0, 0, 0)), (2, (0, 0, 0, 1, 0)), (2, (0, 0, 1, -1, -1)), (2, (0, 0, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case3DetS2_12356789 : detFuel 8 Case3M [1, 2, 3, 5, 6, 7, 8, 9] 2 = Case3DetS2_12356789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case3M [2, 3, 5, 6, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 Case3M [1, 3, 5, 6, 7, 8, 9] 3))) ([])) = Case3DetS2_12356789Val
  rw [Case3DetS3_2356789, Case3DetS3_1356789]
  all_goals rfl

def Case3DetS2_12456789Val : UPoly := [(1, [(-1, (-1, 0, 0, 0, 0))]), (2, [(-15, (-1, 0, 0, 0, 0))]), (3, [(-1, (-1, -1, 0, 0, 0)), (-86, (-1, 0, 0, 0, 0)), (-1, (0, 0, -1, 0, 0))]), (4, [(-11, (-1, -1, 0, 0, 0)), (-1, (-1, 0, -1, 0, 1)), (-1, (-1, 0, 0, -1, 0)), (-239, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 0, 1, 0)), (-1, (-1, 0, 1, 0, -1)), (1, (0, -1, -1, 0, 0)), (-8, (0, 0, -1, 0, 0))]), (5, [(-41, (-1, -1, 0, 0, 0)), (-6, (-1, 0, -1, 0, 1)), (-7, (-1, 0, 0, -1, 0)), (-334, (-1, 0, 0, 0, 0)), (-7, (-1, 0, 0, 1, 0)), (-6, (-1, 0, 1, 0, -1)), (6, (0, -1, -1, 0, 0)), (-1, (0, 0, -1, -1, 0)), (-22, (0, 0, -1, 0, 0)), (-1, (0, 0, 0, 0, -1))]), (6, [(-1, (-1, -1, -1, 0, 1)), (-1, (-1, -1, 0, -1, 0)), (-61, (-1, -1, 0, 0, 0)), (-1, (-1, -1, 0, 1, 0)), (-1, (-1, -1, 1, 0, -1)), (-11, (-1, 0, -1, 0, 1)), (-1, (-1, 0, -1, 1, 1)), (-15, (-1, 0, 0, -1, 0)), (-218, (-1, 0, 0, 0, 0)), (-15, (-1, 0, 0, 1, 0)), (-1, (-1, 0, 1, -1, -1)), (-11, (-1, 0, 1, 0, -1)), (1, (0, -1, -1, -1, 0)), (10, (0, -1, -1, 0, 0)), (1, (0, -1, 0, 0, -1)), (-4, (0, 0, -1, -1, 0)), (-24, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, -1)), (-4, (0, 0, 0, 0, -1))]), (7, [(-3, (-1, -1, -1, 0, 1)), (-3, (-1, -1, 0, -1, 0)), (-31, (-1, -1, 0, 0, 0)), (-3, (-1, -1, 0, 1, 0)), (-3, (-1, -1, 1, 0, -1)), (-6, (-1, 0, -1, 0, 1)), (-3, (-1, 0, -1, 1, 1)), (-10, (-1, 0, 0, -1, 0)), (-54, (-1, 0, 0, 0, 0)), (-10, (-1, 0, 0, 1, 0)), (-3, (-1, 0, 1, -1, -1)), (-6, (-1, 0, 1, 0, -1)), (2, (0, -1, -1, -1, 0)), (4, (0, -1, -1, 0, 0)), (-1, (0, -1, 0, -1, -1)), (2, (0, -1, 0, 0, -1)), (-4, (0, 0, -1, -1, 0)), (-8, (0, 0, -1, 0, 0)), (2, (0, 0, 0, -1, -1)), (-4, (0, 0, 0, 0, -1))]), (8, [(-1, (-1, -1, -1, 0, 1)), (-1, (-1, -1, -1, 1, 1)), (-1, (-1, -1, 0, -1, 0)), (-3, (-1, -1, 0, 0, 0)), (-1, (-1, -1, 0, 1, 0)), (-1, (-1, -1, 1, -1, -1)), (-1, (-1, -1, 1, 0, -1)), (-1, (-1, 0, -1, 0, 1)), (-1, (-1, 0, -1, 1, 1)), (-1, (-1, 0, 0, -1, 0)), (-3, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 0, 1, 0)), (-1, (-1, 0, 1, -1, -1)), (-1, (-1, 0, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case3DetS2_12456789 : detFuel 8 Case3M [1, 2, 4, 5, 6, 7, 8, 9] 2 = Case3DetS2_12456789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case3M [2, 4, 5, 6, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 Case3M [1, 4, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 Case3M [1, 2, 5, 6, 7, 8, 9] 3)) ([]))) = Case3DetS2_12456789Val
  rw [Case3DetS3_2456789, Case3DetS3_1456789, Case3DetS3_1256789]
  all_goals rfl

def Case3DetS2_13456789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(17, (0, 0, 0, 0, 0)), (-1, (0, 1, 0, 0, 0))]), (3, [(111, (0, 0, 0, 0, 0)), (-13, (0, 1, 0, 0, 0))]), (4, [(1, (-1, 0, 1, 0, 0)), (-1, (-1, 1, 1, 0, 0)), (1, (0, 0, -1, 0, 1)), (1, (0, 0, 0, -1, 0)), (353, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, -1)), (-61, (0, 1, 0, 0, 0)), (1, (1, 0, -1, 0, 0))]), (5, [(6, (-1, 0, 1, 0, 0)), (-6, (-1, 1, 1, 0, 0)), (8, (0, 0, -1, 0, 1)), (8, (0, 0, 0, -1, 0)), (570, (0, 0, 0, 0, 0)), (8, (0, 0, 0, 1, 0)), (8, (0, 0, 1, 0, -1)), (-1, (0, 1, -1, 0, 1)), (-1, (0, 1, 0, -1, 0)), (-128, (0, 1, 0, 0, 0)), (-1, (0, 1, 0, 1, 0)), (-1, (0, 1, 1, 0, -1)), (6, (1, 0, -1, 0, 0))]), (6, [(1, (-1, 0, 0, 0, 1)), (10, (-1, 0, 1, 0, 0)), (1, (-1, 0, 1, 1, 0)), (-1, (-1, 1, 0, 0, 1)), (-10, (-1, 1, 1, 0, 0)), (-1, (-1, 1, 1, 1, 0)), (20, (0, 0, -1, 0, 1)), (1, (0, 0, -1, 1, 1)), (20, (0, 0, 0, -1, 0)), (440, (0, 0, 0, 0, 0)), (20, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, -1)), (20, (0, 0, 1, 0, -1)), (-5, (0, 1, -1, 0, 1)), (-4, (0, 1, 0, -1, 0)), (-119, (0, 1, 0, 0, 0)), (-4, (0, 1, 0, 1, 0)), (-5, (0, 1, 1, 0, -1)), (1, (1, 0, -1, -1, 0)), (10, (1, 0, -1, 0, 0)), (1, (1, 0, 0, 0, -1))]), (7, [(2, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 0, 1, 1)), (4, (-1, 0, 1, 0, 0)), (2, (-1, 0, 1, 1, 0)), (-2, (-1, 1, 0, 0, 1)), (1, (-1, 1, 0, 1, 1)), (-4, (-1, 1, 1, 0, 0)), (-2, (-1, 1, 1, 1, 0)), (17, (0, 0, -1, 0, 1)), (4, (0, 0, -1, 1, 1)), (17, (0, 0, 0, -1, 0)), (133, (0, 0, 0, 0, 0)), (17, (0, 0, 0, 1, 0)), (4, (0, 0, 1, -1, -1)), (17, (0, 0, 1, 0, -1)), (-6, (0, 1, -1, 0, 1)), (-1, (0, 1, -1, 1, 1)), (-4, (0, 1, 0, -1, 0)), (-41, (0, 1, 0, 0, 0)), (-4, (0, 1, 0, 1, 0)), (-1, (0, 1, 1, -1, -1)), (-6, (0, 1, 1, 0, -1)), (2, (1, 0, -1, -1, 0)), (4, (1, 0, -1, 0, 0)), (-1, (1, 0, 0, -1, -1)), (2, (1, 0, 0, 0, -1))]), (8, [(3, (0, 0, -1, 0, 1)), (3, (0, 0, -1, 1, 1)), (3, (0, 0, 0, -1, 0)), (9, (0, 0, 0, 0, 0)), (3, (0, 0, 0, 1, 0)), (3, (0, 0, 1, -1, -1)), (3, (0, 0, 1, 0, -1)), (-1, (0, 1, -1, 0, 1)), (-1, (0, 1, -1, 1, 1)), (-1, (0, 1, 0, -1, 0)), (-3, (0, 1, 0, 0, 0)), (-1, (0, 1, 0, 1, 0)), (-1, (0, 1, 1, -1, -1)), (-1, (0, 1, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case3DetS2_13456789 : detFuel 8 Case3M [1, 3, 4, 5, 6, 7, 8, 9] 2 = Case3DetS2_13456789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 Case3M [3, 4, 5, 6, 7, 8, 9] 3)) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 Case3M [1, 3, 5, 6, 7, 8, 9] 3)) ([])) = Case3DetS2_13456789Val
  rw [Case3DetS3_3456789, Case3DetS3_1356789]
  all_goals rfl

def Case3DetS2_23456789Val : UPoly := [(0, [(1, (0, 0, 0, 0, 0))]), (1, [(19, (0, 0, 0, 0, 0))]), (2, [(144, (0, 0, 0, 0, 0))]), (3, [(1, (-1, 0, 1, 0, 0)), (1, (0, 0, -1, 0, 1)), (1, (0, 0, 0, -1, 0)), (561, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, -1)), (1, (1, 0, -1, 0, 0))]), (4, [(8, (-1, 0, 1, 0, 0)), (10, (0, 0, -1, 0, 1)), (10, (0, 0, 0, -1, 0)), (1204, (0, 0, 0, 0, 0)), (10, (0, 0, 0, 1, 0)), (10, (0, 0, 1, 0, -1)), (8, (1, 0, -1, 0, 0))]), (5, [(1, (-1, 0, 0, 0, 1)), (22, (-1, 0, 1, 0, 0)), (1, (-1, 0, 1, 1, 0)), (35, (0, 0, -1, 0, 1)), (1, (0, 0, -1, 1, 1)), (35, (0, 0, 0, -1, 0)), (1411, (0, 0, 0, 0, 0)), (35, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, -1)), (35, (0, 0, 1, 0, -1)), (1, (1, 0, -1, -1, 0)), (22, (1, 0, -1, 0, 0)), (1, (1, 0, 0, 0, -1))]), (6, [(4, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 0, 1, 1)), (24, (-1, 0, 1, 0, 0)), (4, (-1, 0, 1, 1, 0)), (51, (0, 0, -1, 0, 1)), (6, (0, 0, -1, 1, 1)), (52, (0, 0, 0, -1, 0)), (833, (0, 0, 0, 0, 0)), (52, (0, 0, 0, 1, 0)), (6, (0, 0, 1, -1, -1)), (51, (0, 0, 1, 0, -1)), (4, (1, 0, -1, -1, 0)), (24, (1, 0, -1, 0, 0)), (-1, (1, 0, 0, -1, -1)), (4, (1, 0, 0, 0, -1))]), (7, [(4, (-1, 0, 0, 0, 1)), (-2, (-1, 0, 0, 1, 1)), (8, (-1, 0, 1, 0, 0)), (4, (-1, 0, 1, 1, 0)), (28, (0, 0, -1, 0, 1)), (10, (0, 0, -1, 1, 1)), (30, (0, 0, 0, -1, 0)), (203, (0, 0, 0, 0, 0)), (30, (0, 0, 0, 1, 0)), (10, (0, 0, 1, -1, -1)), (28, (0, 0, 1, 0, -1)), (4, (1, 0, -1, -1, 0)), (8, (1, 0, -1, 0, 0)), (-2, (1, 0, 0, -1, -1)), (4, (1, 0, 0, 0, -1))]), (8, [(4, (0, 0, -1, 0, 1)), (4, (0, 0, -1, 1, 1)), (4, (0, 0, 0, -1, 0)), (12, (0, 0, 0, 0, 0)), (4, (0, 0, 0, 1, 0)), (4, (0, 0, 1, -1, -1)), (4, (0, 0, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case3DetS2_23456789 : detFuel 8 Case3M [2, 3, 4, 5, 6, 7, 8, 9] 2 = Case3DetS2_23456789Val := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 7 Case3M [3, 4, 5, 6, 7, 8, 9] 3)) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 Case3M [2, 3, 5, 6, 7, 8, 9] 3)) ([])) = Case3DetS2_23456789Val
  rw [Case3DetS3_3456789, Case3DetS3_2356789]
  all_goals rfl

def Case3DetS1_012456789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(-1, (-1, 0, 0, 0, 0)), (19, (0, 0, 0, 0, 0))]), (3, [(-15, (-1, 0, 0, 0, 0)), (145, (0, 0, 0, 0, 0))]), (4, [(-1, (-1, -1, 0, 0, 0)), (-86, (-1, 0, 0, 0, 0)), (1, (0, -1, 0, 0, 0)), (-1, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 0, 1)), (1, (0, 0, 0, -1, 0)), (572, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, -1)), (1, (0, 1, 0, 0, 0))]), (5, [(-11, (-1, -1, 0, 0, 0)), (-1, (-1, 0, -1, 0, 1)), (-1, (-1, 0, 0, -1, 0)), (-239, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 0, 1, 0)), (-1, (-1, 0, 1, 0, -1)), (1, (0, -1, -1, 0, 0)), (11, (0, -1, 0, 0, 0)), (-8, (0, 0, -1, 0, 0)), (10, (0, 0, -1, 0, 1)), (11, (0, 0, 0, -1, 0)), (1248, (0, 0, 0, 0, 0)), (11, (0, 0, 0, 1, 0)), (10, (0, 0, 1, 0, -1)), (11, (0, 1, 0, 0, 0))]), (6, [(-41, (-1, -1, 0, 0, 0)), (-6, (-1, 0, -1, 0, 1)), (-7, (-1, 0, 0, -1, 0)), (-334, (-1, 0, 0, 0, 0)), (-7, (-1, 0, 0, 1, 0)), (-6, (-1, 0, 1, 0, -1)), (6, (0, -1, -1, 0, 0)), (41, (0, -1, 0, 0, 0)), (-1, (0, 0, -1, -1, 0)), (-22, (0, 0, -1, 0, 0)), (35, (0, 0, -1, 0, 1)), (1, (0, 0, -1, 1, 1)), (42, (0, 0, 0, -1, 0)), (-1, (0, 0, 0, 0, -1)), (1490, (0, 0, 0, 0, 0)), (42, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, -1)), (35, (0, 0, 1, 0, -1)), (41, (0, 1, 0, 0, 0))]), (7, [(-1, (-1, -1, -1, 0, 1)), (-1, (-1, -1, 0, -1, 0)), (-61, (-1, -1, 0, 0, 0)), (-1, (-1, -1, 0, 1, 0)), (-1, (-1, -1, 1, 0, -1)), (-11, (-1, 0, -1, 0, 1)), (-1, (-1, 0, -1, 1, 1)), (-15, (-1, 0, 0, -1, 0)), (-218, (-1, 0, 0, 0, 0)), (-15, (-1, 0, 0, 1, 0)), (-1, (-1, 0, 1, -1, -1)), (-11, (-1, 0, 1, 0, -1)), (1, (0, -1, -1, -1, 0)), (10, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 0, 1)), (1, (0, -1, 0, -1, 0)), (1, (0, -1, 0, 0, -1)), (61, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, 0)), (1, (0, -1, 1, 0, -1)), (-4, (0, 0, -1, -1, 0)), (-24, (0, 0, -1, 0, 0)), (51, (0, 0, -1, 0, 1)), (7, (0, 0, -1, 1, 1)), (1, (0, 0, 0, -1, -1)), (66, (0, 0, 0, -1, 0)), (-4, (0, 0, 0, 0, -1)), (899, (0, 0, 0, 0, 0)), (66, (0, 0, 0, 1, 0)), (7, (0, 0, 1, -1, -1)), (51, (0, 0, 1, 0, -1)), (1, (0, 1, -1, 0, 1)), (1, (0, 1, 0, -1, 0)), (61, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, 0)), (1, (0, 1, 1, 0, -1))]), (8, [(-3, (-1, -1, -1, 0, 1)), (-3, (-1, -1, 0, -1, 0)), (-31, (-1, -1, 0, 0, 0)), (-3, (-1, -1, 0, 1, 0)), (-3, (-1, -1, 1, 0, -1)), (-6, (-1, 0, -1, 0, 1)), (-3, (-1, 0, -1, 1, 1)), (-10, (-1, 0, 0, -1, 0)), (-54, (-1, 0, 0, 0, 0)), (-10, (-1, 0, 0, 1, 0)), (-3, (-1, 0, 1, -1, -1)), (-6, (-1, 0, 1, 0, -1)), (2, (0, -1, -1, -1, 0)), (4, (0, -1, -1, 0, 0)), (3, (0, -1, -1, 0, 1)), (-1, (0, -1, 0, -1, -1)), (3, (0, -1, 0, -1, 0)), (2, (0, -1, 0, 0, -1)), (31, (0, -1, 0, 0, 0)), (3, (0, -1, 0, 1, 0)), (3, (0, -1, 1, 0, -1)), (-4, (0, 0, -1, -1, 0)), (-8, (0, 0, -1, 0, 0)), (28, (0, 0, -1, 0, 1)), (13, (0, 0, -1, 1, 1)), (2, (0, 0, 0, -1, -1)), (38, (0, 0, 0, -1, 0)), (-4, (0, 0, 0, 0, -1)), (229, (0, 0, 0, 0, 0)), (38, (0, 0, 0, 1, 0)), (13, (0, 0, 1, -1, -1)), (28, (0, 0, 1, 0, -1)), (3, (0, 1, -1, 0, 1)), (3, (0, 1, 0, -1, 0)), (31, (0, 1, 0, 0, 0)), (3, (0, 1, 0, 1, 0)), (3, (0, 1, 1, 0, -1))]), (9, [(-1, (-1, -1, -1, 0, 1)), (-1, (-1, -1, -1, 1, 1)), (-1, (-1, -1, 0, -1, 0)), (-3, (-1, -1, 0, 0, 0)), (-1, (-1, -1, 0, 1, 0)), (-1, (-1, -1, 1, -1, -1)), (-1, (-1, -1, 1, 0, -1)), (-1, (-1, 0, -1, 0, 1)), (-1, (-1, 0, -1, 1, 1)), (-1, (-1, 0, 0, -1, 0)), (-3, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 0, 1, 0)), (-1, (-1, 0, 1, -1, -1)), (-1, (-1, 0, 1, 0, -1)), (1, (0, -1, -1, 0, 1)), (1, (0, -1, -1, 1, 1)), (1, (0, -1, 0, -1, 0)), (3, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, 0)), (1, (0, -1, 1, -1, -1)), (1, (0, -1, 1, 0, -1)), (5, (0, 0, -1, 0, 1)), (5, (0, 0, -1, 1, 1)), (5, (0, 0, 0, -1, 0)), (15, (0, 0, 0, 0, 0)), (5, (0, 0, 0, 1, 0)), (5, (0, 0, 1, -1, -1)), (5, (0, 0, 1, 0, -1)), (1, (0, 1, -1, 0, 1)), (1, (0, 1, -1, 1, 1)), (1, (0, 1, 0, -1, 0)), (3, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, 0)), (1, (0, 1, 1, -1, -1)), (1, (0, 1, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case3DetS1_012456789 : detFuel 9 Case3M [0, 1, 2, 4, 5, 6, 7, 8, 9] 1 = Case3DetS1_012456789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case3M [1, 2, 4, 5, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 8 Case3M [0, 2, 4, 5, 6, 7, 8, 9] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case3M [0, 1, 4, 5, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case3M [0, 1, 2, 5, 6, 7, 8, 9] 2))) ([])))) = Case3DetS1_012456789Val
  rw [Case3DetS2_12456789, Case3DetS2_02456789, Case3DetS2_01456789, Case3DetS2_01256789]
  all_goals rfl

def Case3DetS1_023456789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(19, (0, 0, 0, 0, 0)), (-1, (1, 0, 0, 0, 0))]), (3, [(144, (0, 0, 0, 0, 0)), (-15, (1, 0, 0, 0, 0))]), (4, [(1, (-1, 0, 1, 0, 0)), (1, (0, 0, -1, 0, 1)), (1, (0, 0, 0, -1, 0)), (561, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, -1)), (-1, (0, 0, 1, 0, 0)), (1, (1, 0, -1, 0, 0)), (-86, (1, 0, 0, 0, 0)), (-1, (1, 1, 0, 0, 0))]), (5, [(8, (-1, 0, 1, 0, 0)), (10, (0, 0, -1, 0, 1)), (10, (0, 0, 0, -1, 0)), (1204, (0, 0, 0, 0, 0)), (10, (0, 0, 0, 1, 0)), (10, (0, 0, 1, 0, -1)), (-8, (0, 0, 1, 0, 0)), (1, (0, 1, 1, 0, 0)), (8, (1, 0, -1, 0, 0)), (-1, (1, 0, -1, 0, 1)), (-1, (1, 0, 0, -1, 0)), (-239, (1, 0, 0, 0, 0)), (-1, (1, 0, 0, 1, 0)), (-1, (1, 0, 1, 0, -1)), (-11, (1, 1, 0, 0, 0))]), (6, [(1, (-1, 0, 0, 0, 1)), (22, (-1, 0, 1, 0, 0)), (1, (-1, 0, 1, 1, 0)), (35, (0, 0, -1, 0, 1)), (1, (0, 0, -1, 1, 1)), (35, (0, 0, 0, -1, 0)), (1411, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 0, 1)), (35, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, -1)), (35, (0, 0, 1, 0, -1)), (-22, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 1, 0)), (6, (0, 1, 1, 0, 0)), (1, (1, 0, -1, -1, 0)), (22, (1, 0, -1, 0, 0)), (-6, (1, 0, -1, 0, 1)), (-7, (1, 0, 0, -1, 0)), (1, (1, 0, 0, 0, -1)), (-334, (1, 0, 0, 0, 0)), (-7, (1, 0, 0, 1, 0)), (-6, (1, 0, 1, 0, -1)), (-41, (1, 1, 0, 0, 0))]), (7, [(4, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 0, 1, 1)), (24, (-1, 0, 1, 0, 0)), (4, (-1, 0, 1, 1, 0)), (51, (0, 0, -1, 0, 1)), (6, (0, 0, -1, 1, 1)), (52, (0, 0, 0, -1, 0)), (833, (0, 0, 0, 0, 0)), (-4, (0, 0, 0, 0, 1)), (52, (0, 0, 0, 1, 0)), (1, (0, 0, 0, 1, 1)), (6, (0, 0, 1, -1, -1)), (51, (0, 0, 1, 0, -1)), (-24, (0, 0, 1, 0, 0)), (-4, (0, 0, 1, 1, 0)), (1, (0, 1, 0, 0, 1)), (10, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 1, 0)), (4, (1, 0, -1, -1, 0)), (24, (1, 0, -1, 0, 0)), (-11, (1, 0, -1, 0, 1)), (-1, (1, 0, -1, 1, 1)), (-1, (1, 0, 0, -1, -1)), (-15, (1, 0, 0, -1, 0)), (4, (1, 0, 0, 0, -1)), (-218, (1, 0, 0, 0, 0)), (-15, (1, 0, 0, 1, 0)), (-1, (1, 0, 1, -1, -1)), (-11, (1, 0, 1, 0, -1)), (-1, (1, 1, -1, 0, 1)), (-1, (1, 1, 0, -1, 0)), (-61, (1, 1, 0, 0, 0)), (-1, (1, 1, 0, 1, 0)), (-1, (1, 1, 1, 0, -1))]), (8, [(4, (-1, 0, 0, 0, 1)), (-2, (-1, 0, 0, 1, 1)), (8, (-1, 0, 1, 0, 0)), (4, (-1, 0, 1, 1, 0)), (28, (0, 0, -1, 0, 1)), (10, (0, 0, -1, 1, 1)), (30, (0, 0, 0, -1, 0)), (203, (0, 0, 0, 0, 0)), (-4, (0, 0, 0, 0, 1)), (30, (0, 0, 0, 1, 0)), (2, (0, 0, 0, 1, 1)), (10, (0, 0, 1, -1, -1)), (28, (0, 0, 1, 0, -1)), (-8, (0, 0, 1, 0, 0)), (-4, (0, 0, 1, 1, 0)), (2, (0, 1, 0, 0, 1)), (-1, (0, 1, 0, 1, 1)), (4, (0, 1, 1, 0, 0)), (2, (0, 1, 1, 1, 0)), (4, (1, 0, -1, -1, 0)), (8, (1, 0, -1, 0, 0)), (-6, (1, 0, -1, 0, 1)), (-3, (1, 0, -1, 1, 1)), (-2, (1, 0, 0, -1, -1)), (-10, (1, 0, 0, -1, 0)), (4, (1, 0, 0, 0, -1)), (-54, (1, 0, 0, 0, 0)), (-10, (1, 0, 0, 1, 0)), (-3, (1, 0, 1, -1, -1)), (-6, (1, 0, 1, 0, -1)), (-3, (1, 1, -1, 0, 1)), (-3, (1, 1, 0, -1, 0)), (-31, (1, 1, 0, 0, 0)), (-3, (1, 1, 0, 1, 0)), (-3, (1, 1, 1, 0, -1))]), (9, [(4, (0, 0, -1, 0, 1)), (4, (0, 0, -1, 1, 1)), (4, (0, 0, 0, -1, 0)), (12, (0, 0, 0, 0, 0)), (4, (0, 0, 0, 1, 0)), (4, (0, 0, 1, -1, -1)), (4, (0, 0, 1, 0, -1)), (-1, (1, 0, -1, 0, 1)), (-1, (1, 0, -1, 1, 1)), (-1, (1, 0, 0, -1, 0)), (-3, (1, 0, 0, 0, 0)), (-1, (1, 0, 0, 1, 0)), (-1, (1, 0, 1, -1, -1)), (-1, (1, 0, 1, 0, -1)), (-1, (1, 1, -1, 0, 1)), (-1, (1, 1, -1, 1, 1)), (-1, (1, 1, 0, -1, 0)), (-3, (1, 1, 0, 0, 0)), (-1, (1, 1, 0, 1, 0)), (-1, (1, 1, 1, -1, -1)), (-1, (1, 1, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case3DetS1_023456789 : detFuel 9 Case3M [0, 2, 3, 4, 5, 6, 7, 8, 9] 1 = Case3DetS1_023456789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case3M [2, 3, 4, 5, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case3M [0, 3, 4, 5, 6, 7, 8, 9] 2))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0)) (detFuel 8 Case3M [0, 2, 4, 5, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case3M [0, 2, 3, 5, 6, 7, 8, 9] 2))) ([])))) = Case3DetS1_023456789Val
  rw [Case3DetS2_23456789, Case3DetS2_03456789, Case3DetS2_02456789, Case3DetS2_02356789]
  all_goals rfl

def Case3DetS1_123456789Val : UPoly := [(0, [(1, (0, 0, 0, 0, 0))]), (1, [(22, (0, 0, 0, 0, 0))]), (2, [(198, (0, 0, 0, 0, 0))]), (3, [(1, (-1, 0, 1, 0, 0)), (1, (0, -1, 0, 0, 0)), (1, (0, 0, -1, 0, 1)), (1, (0, 0, 0, -1, 0)), (946, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, -1)), (1, (0, 1, 0, 0, 0)), (1, (1, 0, -1, 0, 0))]), (4, [(10, (-1, 0, 1, 0, 0)), (13, (0, -1, 0, 0, 0)), (13, (0, 0, -1, 0, 1)), (13, (0, 0, 0, -1, 0)), (2603, (0, 0, 0, 0, 0)), (13, (0, 0, 0, 1, 0)), (13, (0, 0, 1, 0, -1)), (13, (0, 1, 0, 0, 0)), (10, (1, 0, -1, 0, 0))]), (5, [(1, (-1, 0, 0, 0, 1)), (37, (-1, 0, 1, 0, 0)), (1, (-1, 0, 1, 1, 0)), (1, (-1, 1, 1, 0, 0)), (61, (0, -1, 0, 0, 0)), (62, (0, 0, -1, 0, 1)), (1, (0, 0, -1, 1, 1)), (62, (0, 0, 0, -1, 0)), (4181, (0, 0, 0, 0, 0)), (62, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, -1)), (62, (0, 0, 1, 0, -1)), (61, (0, 1, 0, 0, 0)), (1, (1, -1, -1, 0, 0)), (1, (1, 0, -1, -1, 0)), (37, (1, 0, -1, 0, 0)), (1, (1, 0, 0, 0, -1))]), (6, [(6, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 0, 1, 1)), (62, (-1, 0, 1, 0, 0)), (6, (-1, 0, 1, 1, 0)), (6, (-1, 1, 1, 0, 0)), (1, (0, -1, -1, 0, 1)), (1, (0, -1, 0, -1, 0)), (128, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, 0)), (1, (0, -1, 1, 0, -1)), (135, (0, 0, -1, 0, 1)), (9, (0, 0, -1, 1, 1)), (136, (0, 0, 0, -1, 0)), (3787, (0, 0, 0, 0, 0)), (136, (0, 0, 0, 1, 0)), (9, (0, 0, 1, -1, -1)), (135, (0, 0, 1, 0, -1)), (1, (0, 1, -1, 0, 1)), (1, (0, 1, 0, -1, 0)), (128, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, 0)), (1, (0, 1, 1, 0, -1)), (6, (1, -1, -1, 0, 0)), (6, (1, 0, -1, -1, 0)), (62, (1, 0, -1, 0, 0)), (-1, (1, 0, 0, -1, -1)), (6, (1, 0, 0, 0, -1))]), (7, [(11, (-1, 0, 0, 0, 1)), (-4, (-1, 0, 0, 1, 1)), (46, (-1, 0, 1, 0, 0)), (11, (-1, 0, 1, 1, 0)), (1, (-1, 1, 0, 0, 1)), (10, (-1, 1, 1, 0, 0)), (1, (-1, 1, 1, 1, 0)), (5, (0, -1, -1, 0, 1)), (4, (0, -1, 0, -1, 0)), (119, (0, -1, 0, 0, 0)), (4, (0, -1, 0, 1, 0)), (5, (0, -1, 1, 0, -1)), (134, (0, 0, -1, 0, 1)), (25, (0, 0, -1, 1, 1)), (139, (0, 0, 0, -1, 0)), (1765, (0, 0, 0, 0, 0)), (139, (0, 0, 0, 1, 0)), (25, (0, 0, 1, -1, -1)), (134, (0, 0, 1, 0, -1)), (5, (0, 1, -1, 0, 1)), (4, (0, 1, 0, -1, 0)), (119, (0, 1, 0, 0, 0)), (4, (0, 1, 0, 1, 0)), (5, (0, 1, 1, 0, -1)), (1, (1, -1, -1, -1, 0)), (10, (1, -1, -1, 0, 0)), (1, (1, -1, 0, 0, -1)), (11, (1, 0, -1, -1, 0)), (46, (1, 0, -1, 0, 0)), (-4, (1, 0, 0, -1, -1)), (11, (1, 0, 0, 0, -1))]), (8, [(6, (-1, 0, 0, 0, 1)), (-3, (-1, 0, 0, 1, 1)), (12, (-1, 0, 1, 0, 0)), (6, (-1, 0, 1, 1, 0)), (2, (-1, 1, 0, 0, 1)), (-1, (-1, 1, 0, 1, 1)), (4, (-1, 1, 1, 0, 0)), (2, (-1, 1, 1, 1, 0)), (6, (0, -1, -1, 0, 1)), (1, (0, -1, -1, 1, 1)), (4, (0, -1, 0, -1, 0)), (41, (0, -1, 0, 0, 0)), (4, (0, -1, 0, 1, 0)), (1, (0, -1, 1, -1, -1)), (6, (0, -1, 1, 0, -1)), (52, (0, 0, -1, 0, 1)), (24, (0, 0, -1, 1, 1)), (58, (0, 0, 0, -1, 0)), (349, (0, 0, 0, 0, 0)), (58, (0, 0, 0, 1, 0)), (24, (0, 0, 1, -1, -1)), (52, (0, 0, 1, 0, -1)), (6, (0, 1, -1, 0, 1)), (1, (0, 1, -1, 1, 1)), (4, (0, 1, 0, -1, 0)), (41, (0, 1, 0, 0, 0)), (4, (0, 1, 0, 1, 0)), (1, (0, 1, 1, -1, -1)), (6, (0, 1, 1, 0, -1)), (2, (1, -1, -1, -1, 0)), (4, (1, -1, -1, 0, 0)), (-1, (1, -1, 0, -1, -1)), (2, (1, -1, 0, 0, -1)), (6, (1, 0, -1, -1, 0)), (12, (1, 0, -1, 0, 0)), (-3, (1, 0, 0, -1, -1)), (6, (1, 0, 0, 0, -1))]), (9, [(1, (0, -1, -1, 0, 1)), (1, (0, -1, -1, 1, 1)), (1, (0, -1, 0, -1, 0)), (3, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, 0)), (1, (0, -1, 1, -1, -1)), (1, (0, -1, 1, 0, -1)), (6, (0, 0, -1, 0, 1)), (6, (0, 0, -1, 1, 1)), (6, (0, 0, 0, -1, 0)), (18, (0, 0, 0, 0, 0)), (6, (0, 0, 0, 1, 0)), (6, (0, 0, 1, -1, -1)), (6, (0, 0, 1, 0, -1)), (1, (0, 1, -1, 0, 1)), (1, (0, 1, -1, 1, 1)), (1, (0, 1, 0, -1, 0)), (3, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, 0)), (1, (0, 1, 1, -1, -1)), (1, (0, 1, 1, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case3DetS1_123456789 : detFuel 9 Case3M [1, 2, 3, 4, 5, 6, 7, 8, 9] 1 = Case3DetS1_123456789Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 8 Case3M [2, 3, 4, 5, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case3M [1, 3, 4, 5, 6, 7, 8, 9] 2))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0)) (detFuel 8 Case3M [1, 2, 4, 5, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 Case3M [1, 2, 3, 5, 6, 7, 8, 9] 2))) ([])))) = Case3DetS1_123456789Val
  rw [Case3DetS2_23456789, Case3DetS2_13456789, Case3DetS2_12456789, Case3DetS2_12356789]
  all_goals rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Case3DetS0_0123456789 : detFuel 10 Case3M [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] 0 = Case3UP := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 9 Case3M [1, 2, 3, 4, 5, 6, 7, 8, 9] 1)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 9 Case3M [0, 2, 3, 4, 5, 6, 7, 8, 9] 1))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 9 Case3M [0, 1, 2, 4, 5, 6, 7, 8, 9] 1))) ([]))) = Case3UP
  rw [Case3DetS1_123456789, Case3DetS1_023456789, Case3DetS1_012456789]
  all_goals rfl

lemma Case3DetEq : detFuel 10 Case3M (List.finRange 10) 0 = Case3UP :=
  Case3DetS0_0123456789

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped BigOperators Matrix ComplexConjugate

local instance instDecEdgeCompact0 (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Decidable (IsEdge H u v) := by
  unfold IsEdge; infer_instance

def Compact0H : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0)}

def Compact0L : Fin 10 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, -1, false)
  | ⟨1, _⟩ => (-1, 0, false)
  | ⟨2, _⟩ => (-1, 1, false)
  | ⟨3, _⟩ => (-1, 2, false)
  | ⟨4, _⟩ => (0, -2, false)
  | ⟨5, _⟩ => (0, -1, false)
  | ⟨6, _⟩ => (0, 0, false)
  | ⟨7, _⟩ => (0, 1, false)
  | ⟨8, _⟩ => (1, -2, false)
  | ⟨9, _⟩ => (1, -1, false)
def Compact0R : Fin 10 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, 0, true)
  | ⟨1, _⟩ => (-1, 1, true)
  | ⟨2, _⟩ => (-1, 2, true)
  | ⟨3, _⟩ => (0, -1, true)
  | ⟨4, _⟩ => (0, 0, true)
  | ⟨5, _⟩ => (0, 1, true)
  | ⟨6, _⟩ => (0, 2, true)
  | ⟨7, _⟩ => (1, -2, true)
  | ⟨8, _⟩ => (1, -1, true)
  | ⟨9, _⟩ => (1, 0, true)
def Compact0V : Fin 10 ⊕ Fin 10 → ℤ × ℤ × Bool
  | Sum.inl i => Compact0L i
  | Sum.inr j => Compact0R j

def Compact0Code (v : ℤ × ℤ × Bool) : Fin 10 ⊕ Fin 10 :=
  if v = (-1, -1, false) then Sum.inl 0 else
  if v = (-1, 0, false) then Sum.inl 1 else
  if v = (-1, 1, false) then Sum.inl 2 else
  if v = (-1, 2, false) then Sum.inl 3 else
  if v = (0, -2, false) then Sum.inl 4 else
  if v = (0, -1, false) then Sum.inl 5 else
  if v = (0, 0, false) then Sum.inl 6 else
  if v = (0, 1, false) then Sum.inl 7 else
  if v = (1, -2, false) then Sum.inl 8 else
  if v = (1, -1, false) then Sum.inl 9 else
  if v = (-1, 0, true) then Sum.inr 0 else
  if v = (-1, 1, true) then Sum.inr 1 else
  if v = (-1, 2, true) then Sum.inr 2 else
  if v = (0, -1, true) then Sum.inr 3 else
  if v = (0, 0, true) then Sum.inr 4 else
  if v = (0, 1, true) then Sum.inr 5 else
  if v = (0, 2, true) then Sum.inr 6 else
  if v = (1, -2, true) then Sum.inr 7 else
  if v = (1, -1, true) then Sum.inr 8 else
  if v = (1, 0, true) then Sum.inr 9 else
  Sum.inl 0
def Compact0Adj (i : Fin 10) (j : Fin 10) : Bool :=
  match i.val, j.val with
  | 0, 0 => true
  | 0, 3 => true
  | 1, 0 => true
  | 1, 1 => true
  | 1, 4 => true
  | 2, 1 => true
  | 2, 2 => true
  | 2, 5 => true
  | 3, 2 => true
  | 3, 6 => true
  | 4, 3 => true
  | 4, 7 => true
  | 5, 3 => true
  | 5, 4 => true
  | 5, 8 => true
  | 6, 4 => true
  | 6, 5 => true
  | 6, 9 => true
  | 7, 5 => true
  | 7, 6 => true
  | 8, 7 => true
  | 8, 8 => true
  | 9, 8 => true
  | 9, 9 => true
  | _, _ => false
def Compact0Vec (i : Fin 10) (j : Fin 10) : Exp5 :=
  match i.val, j.val with
  | 5, 4 => (1, 0, 0, 0, 0)
  | 6, 5 => (0, 1, 0, 0, 0)
  | 7, 6 => (0, 0, 1, 0, 0)
  | 8, 8 => (0, 0, 0, 1, 0)
  | 9, 9 => (0, 0, 0, 0, 1)
  | _, _ => zeroVec
def Compact0M (i k : Fin 10) : Entry :=
  match i.val, k.val with
  | 0, 0 => Entry.diag 2
  | 0, 1 => Entry.off (0, 0, 0, 0, 0)
  | 0, 4 => Entry.off (0, 0, 0, 0, 0)
  | 0, 5 => Entry.off (0, 0, 0, 0, 0)
  | 1, 0 => Entry.off (0, 0, 0, 0, 0)
  | 1, 1 => Entry.diag 3
  | 1, 2 => Entry.off (0, 0, 0, 0, 0)
  | 1, 5 => Entry.off (-1, 0, 0, 0, 0)
  | 1, 6 => Entry.off (0, 0, 0, 0, 0)
  | 2, 1 => Entry.off (0, 0, 0, 0, 0)
  | 2, 2 => Entry.diag 3
  | 2, 3 => Entry.off (0, 0, 0, 0, 0)
  | 2, 6 => Entry.off (0, -1, 0, 0, 0)
  | 2, 7 => Entry.off (0, 0, 0, 0, 0)
  | 3, 2 => Entry.off (0, 0, 0, 0, 0)
  | 3, 3 => Entry.diag 2
  | 3, 7 => Entry.off (0, 0, -1, 0, 0)
  | 4, 0 => Entry.off (0, 0, 0, 0, 0)
  | 4, 4 => Entry.diag 2
  | 4, 5 => Entry.off (0, 0, 0, 0, 0)
  | 4, 8 => Entry.off (0, 0, 0, 0, 0)
  | 5, 0 => Entry.off (0, 0, 0, 0, 0)
  | 5, 1 => Entry.off (1, 0, 0, 0, 0)
  | 5, 4 => Entry.off (0, 0, 0, 0, 0)
  | 5, 5 => Entry.diag 3
  | 5, 6 => Entry.off (1, 0, 0, 0, 0)
  | 5, 8 => Entry.off (0, 0, 0, -1, 0)
  | 5, 9 => Entry.off (0, 0, 0, 0, 0)
  | 6, 1 => Entry.off (0, 0, 0, 0, 0)
  | 6, 2 => Entry.off (0, 1, 0, 0, 0)
  | 6, 5 => Entry.off (-1, 0, 0, 0, 0)
  | 6, 6 => Entry.diag 3
  | 6, 7 => Entry.off (0, 1, 0, 0, 0)
  | 6, 9 => Entry.off (0, 0, 0, 0, -1)
  | 7, 2 => Entry.off (0, 0, 0, 0, 0)
  | 7, 3 => Entry.off (0, 0, 1, 0, 0)
  | 7, 6 => Entry.off (0, -1, 0, 0, 0)
  | 7, 7 => Entry.diag 2
  | 8, 4 => Entry.off (0, 0, 0, 0, 0)
  | 8, 5 => Entry.off (0, 0, 0, 1, 0)
  | 8, 8 => Entry.diag 2
  | 8, 9 => Entry.off (0, 0, 0, 1, 0)
  | 9, 5 => Entry.off (0, 0, 0, 0, 0)
  | 9, 6 => Entry.off (0, 0, 0, 0, 1)
  | 9, 8 => Entry.off (0, 0, 0, -1, 0)
  | 9, 9 => Entry.diag 2
  | _, _ => Entry.zero
def Compact0Gauge (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : ℤ × ℤ × Bool → ℝ := fun v =>
  if v = (-1, -1, false) then 0 else
  if v = (-1, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) else
  if v = (-1, 1, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) else
  if v = (-1, 2, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) + (-θ (-1, 2, false) (-1, 2, true)) else
  if v = (0, -2, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) else
  if v = (0, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) else
  if v = (0, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) else
  if v = (0, 1, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) + (-θ (0, 1, false) (0, 1, true)) else
  if v = (1, -2, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) + (-θ (1, -2, false) (1, -2, true)) else
  if v = (1, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -1, false) (1, -1, true)) else
  if v = (-1, 0, true) then θ (-1, -1, false) (-1, 0, true) else
  if v = (-1, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) else
  if v = (-1, 2, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) else
  if v = (0, -1, true) then θ (-1, -1, false) (0, -1, true) else
  if v = (0, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) else
  if v = (0, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) else
  if v = (0, 2, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) + (-θ (-1, 2, false) (-1, 2, true)) + θ (-1, 2, false) (0, 2, true) else
  if v = (1, -2, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) else
  if v = (1, -1, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) else
  if v = (1, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) + θ (0, 0, false) (1, 0, true) else
  0
def Compact0Flux (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => θ (0, -1, false) (0, 0, true) + Compact0Gauge θ (0, -1, false) - Compact0Gauge θ (0, 0, true)
  | ⟨1, _⟩ => θ (0, 0, false) (0, 1, true) + Compact0Gauge θ (0, 0, false) - Compact0Gauge θ (0, 1, true)
  | ⟨2, _⟩ => θ (0, 1, false) (0, 2, true) + Compact0Gauge θ (0, 1, false) - Compact0Gauge θ (0, 2, true)
  | ⟨3, _⟩ => θ (1, -2, false) (1, -1, true) + Compact0Gauge θ (1, -2, false) - Compact0Gauge θ (1, -1, true)
  | ⟨4, _⟩ => θ (1, -1, false) (1, 0, true) + Compact0Gauge θ (1, -1, false) - Compact0Gauge θ (1, 0, true)
lemma Compact0Code_left : Function.LeftInverse Compact0Code Compact0V := by
  have h : ∀ x : Fin 10 ⊕ Fin 10, Compact0Code (Compact0V x) = x := by decide
  exact h

lemma Compact0V_mem (x : Fin 10 ⊕ Fin 10) : Compact0V x ∈ verts Compact0H := by
  have h : ∀ x : Fin 10 ⊕ Fin 10, Compact0V x ∈ verts Compact0H := by decide
  exact h x

lemma Compact0V_card : Fintype.card (Fin 10 ⊕ Fin 10) = (verts Compact0H).card := by decide

noncomputable def Compact0Equiv : Fin 10 ⊕ Fin 10 ≃ verts Compact0H :=
  Equiv.ofBijective (fun x => ⟨Compact0V x, Compact0V_mem x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => Compact0Code_left.injective (congrArg Subtype.val h), by rw [Fintype.card_coe]; exact Compact0V_card⟩)

lemma Compact0Edge_LL (i j : Fin 10) : ¬ IsEdge Compact0H (Compact0L i) (Compact0L j) := by
  have h : ∀ i j : Fin 10, ¬ IsEdge Compact0H (Compact0L i) (Compact0L j) := by decide
  exact h i j
lemma Compact0Edge_RR (i j : Fin 10) : ¬ IsEdge Compact0H (Compact0R i) (Compact0R j) := by
  have h : ∀ i j : Fin 10, ¬ IsEdge Compact0H (Compact0R i) (Compact0R j) := by decide
  exact h i j
lemma Compact0Edge_LR (i : Fin 10) (j : Fin 10) : IsEdge Compact0H (Compact0L i) (Compact0R j) ↔ Compact0Adj i j=true := by
  have h : ∀ (i : Fin 10) (j : Fin 10), IsEdge Compact0H (Compact0L i) (Compact0R j) ↔ Compact0Adj i j=true := by decide
  exact h i j
lemma Compact0Edge_RL (j : Fin 10) (i : Fin 10) : IsEdge Compact0H (Compact0R j) (Compact0L i) ↔ Compact0Adj i j=true := by
  have h : ∀ (i : Fin 10) (j : Fin 10), IsEdge Compact0H (Compact0R j) (Compact0L i) ↔ Compact0Adj i j=true := by decide
  exact h i j

lemma Compact0EdgeCases : ∀ (i : Fin 10) (j : Fin 10), Compact0Adj i j=true →
    (i = 0 ∧ j = 0) ∨
    (i = 0 ∧ j = 3) ∨
    (i = 1 ∧ j = 0) ∨
    (i = 1 ∧ j = 1) ∨
    (i = 1 ∧ j = 4) ∨
    (i = 2 ∧ j = 1) ∨
    (i = 2 ∧ j = 2) ∨
    (i = 2 ∧ j = 5) ∨
    (i = 3 ∧ j = 2) ∨
    (i = 3 ∧ j = 6) ∨
    (i = 4 ∧ j = 3) ∨
    (i = 4 ∧ j = 7) ∨
    (i = 5 ∧ j = 3) ∨
    (i = 5 ∧ j = 4) ∨
    (i = 5 ∧ j = 8) ∨
    (i = 6 ∧ j = 4) ∨
    (i = 6 ∧ j = 5) ∨
    (i = 6 ∧ j = 9) ∨
    (i = 7 ∧ j = 5) ∨
    (i = 7 ∧ j = 6) ∨
    (i = 8 ∧ j = 7) ∨
    (i = 8 ∧ j = 8) ∨
    (i = 9 ∧ j = 8) ∨
    (i = 9 ∧ j = 9) := by decide

lemma Compact0Edge_phase (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (i : Fin 10) (j : Fin 10) (h : Compact0Adj i j=true) :
    θ (Compact0L i) (Compact0R j) + Compact0Gauge θ (Compact0L i) - Compact0Gauge θ (Compact0R j) =
      dotVec (Compact0Vec i j) (Compact0Flux θ) := by
  rcases Compact0EdgeCases i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [Compact0L,Compact0R,Compact0Gauge,Compact0Vec,Compact0Flux,dotVec,zeroVec] <;> try ring

lemma Compact0Diag : ∀ i, Compact0M i i = Entry.diag ((common Compact0Adj i i).card : ℤ) := by decide

lemma Compact0Off : ∀ i k, i≠k →
    (common Compact0Adj i k=∅ ∧ Compact0M i k=Entry.zero) ∨
    ∃ j : Fin 10, common Compact0Adj i k={j} ∧ Compact0M i k=Entry.off (addVec (Compact0Vec i j) (negVec (Compact0Vec k j))) := by decide

lemma Compact0NoDiag (i k : Fin 10) (d : ℤ) (h : Compact0M i k=Entry.diag d) : i=k := by
  by_contra hn
  rcases Compact0Off i k hn with ⟨_, hz⟩ | ⟨j,_,ho⟩
  · rw [hz] at h; contradiction
  · rw [ho] at h; contradiction

theorem Compact0BoundFromPolys
    (up : UPoly) (cert : List CertRow)
    (detEq : detFuel 10 Compact0M (List.finRange 10) 0 = up)
    (compEq : normUP up = normCert cert)
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian Compact0H θ) ≤ traceAbs (hamiltonian Compact0H fun _ _ => 0) := by
  rw [← OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1.traceAbs_gauge Compact0H θ (Compact0Gauge θ)]
  let B := codedB Compact0Adj Compact0Vec
  have hrew : ∀ φ : Fin 5 → ℝ, ∀ θ' : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ' v u = -θ' u v) →
      (∀ i j, Compact0Adj i j = true → θ' (Compact0L i) (Compact0R j) = dotVec (Compact0Vec i j) φ) →
      traceAbs (hamiltonian Compact0H θ') = traceAbs (Matrix.fromBlocks (0 : Matrix (Fin 10) (Fin 10) ℂ) (B φ) (B φ)ᴴ (0 : Matrix (Fin 10) (Fin 10) ℂ)) := by
    intro φ θ' hsk' hph'
    apply traceAbs_reindex_eq Compact0Equiv
    ext x y
    rcases x with i | j <;> rcases y with k | l
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, Compact0Equiv, Compact0V, hamiltonian, Compact0Edge_LL]
    · change hamiltonian Compact0H θ' ⟨Compact0L i, Compact0V_mem (Sum.inl i)⟩ ⟨Compact0R l, Compact0V_mem (Sum.inr l)⟩ = B φ i l
      simp only [hamiltonian, Compact0Edge_LR, B,codedB,phaseEntry]
      split_ifs with h
      · rw [hph' i l h]
      · rfl
    · change hamiltonian Compact0H θ' ⟨Compact0R j, Compact0V_mem (Sum.inr j)⟩ ⟨Compact0L k, Compact0V_mem (Sum.inl k)⟩ = star (B φ k j)
      simp only [hamiltonian, Compact0Edge_RL, B,codedB,phaseEntry]
      split_ifs with h
      · rw [hsk' (Compact0L k) (Compact0R j), hph' k j h, Complex.star_def, ← Complex.exp_conj]; congr 1; simp
      · simp
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, Compact0Equiv, Compact0V, hamiltonian, Compact0Edge_RR]
  rw [hrew (Compact0Flux θ) (fun u v => θ u v + Compact0Gauge θ u - Compact0Gauge θ v) (fun u v => by rw [hskew v u]; ring) (fun i j h => Compact0Edge_phase θ i j h)]
  rw [hrew (fun _ => 0) (fun _ _ => 0) (fun _ _ => by ring) (fun i j _ => by simp [dotVec])]
  apply traceAbs_bipartite_le_of_det_le
  intro t ht
  have hd : ∀ φ : Fin 5 → ℝ, (Matrix.det ((1 : Matrix (Fin 10) (Fin 10) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B φ * (B φ)ᴴ))).re = evalUPR φ up (t ^ 2) := by
    intro φ
    have H := detFuel_eq_det (M := Compact0M) (φ := φ) (u := ((t ^ 2 : ℝ) : ℂ)) (A := B φ * (B φ)ᴴ)
      (fun i => ⟨_, Compact0Diag i⟩) Compact0NoDiag
      (fun i k => BBH_eq Compact0Adj Compact0Vec Compact0M Compact0Diag Compact0Off φ i k)
    rw [← H, detEq,evalUP_re]
  rw [hd (Compact0Flux θ), hd (fun _ => 0)]
  exact evalUPR_le_cert (Compact0Flux θ) up cert (t^2) (sq_nonneg t) compEq

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped BigOperators Matrix ComplexConjugate

local instance instDecEdgeCompact1 (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Decidable (IsEdge H u v) := by
  unfold IsEdge; infer_instance

def Compact1H : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)}

def Compact1L : Fin 9 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, -1, false)
  | ⟨1, _⟩ => (-1, 0, false)
  | ⟨2, _⟩ => (-1, 1, false)
  | ⟨3, _⟩ => (-1, 2, false)
  | ⟨4, _⟩ => (0, -1, false)
  | ⟨5, _⟩ => (0, 0, false)
  | ⟨6, _⟩ => (0, 1, false)
  | ⟨7, _⟩ => (1, -1, false)
  | ⟨8, _⟩ => (1, 0, false)
def Compact1R : Fin 10 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, 0, true)
  | ⟨1, _⟩ => (-1, 1, true)
  | ⟨2, _⟩ => (-1, 2, true)
  | ⟨3, _⟩ => (0, -1, true)
  | ⟨4, _⟩ => (0, 0, true)
  | ⟨5, _⟩ => (0, 1, true)
  | ⟨6, _⟩ => (0, 2, true)
  | ⟨7, _⟩ => (1, -1, true)
  | ⟨8, _⟩ => (1, 0, true)
  | ⟨9, _⟩ => (1, 1, true)
def Compact1V : Fin 9 ⊕ Fin 10 → ℤ × ℤ × Bool
  | Sum.inl i => Compact1L i
  | Sum.inr j => Compact1R j

def Compact1Code (v : ℤ × ℤ × Bool) : Fin 9 ⊕ Fin 10 :=
  if v = (-1, -1, false) then Sum.inl 0 else
  if v = (-1, 0, false) then Sum.inl 1 else
  if v = (-1, 1, false) then Sum.inl 2 else
  if v = (-1, 2, false) then Sum.inl 3 else
  if v = (0, -1, false) then Sum.inl 4 else
  if v = (0, 0, false) then Sum.inl 5 else
  if v = (0, 1, false) then Sum.inl 6 else
  if v = (1, -1, false) then Sum.inl 7 else
  if v = (1, 0, false) then Sum.inl 8 else
  if v = (-1, 0, true) then Sum.inr 0 else
  if v = (-1, 1, true) then Sum.inr 1 else
  if v = (-1, 2, true) then Sum.inr 2 else
  if v = (0, -1, true) then Sum.inr 3 else
  if v = (0, 0, true) then Sum.inr 4 else
  if v = (0, 1, true) then Sum.inr 5 else
  if v = (0, 2, true) then Sum.inr 6 else
  if v = (1, -1, true) then Sum.inr 7 else
  if v = (1, 0, true) then Sum.inr 8 else
  if v = (1, 1, true) then Sum.inr 9 else
  Sum.inl 0
def Compact1Adj (i : Fin 9) (j : Fin 10) : Bool :=
  match i.val, j.val with
  | 0, 0 => true
  | 0, 3 => true
  | 1, 0 => true
  | 1, 1 => true
  | 1, 4 => true
  | 2, 1 => true
  | 2, 2 => true
  | 2, 5 => true
  | 3, 2 => true
  | 3, 6 => true
  | 4, 3 => true
  | 4, 4 => true
  | 4, 7 => true
  | 5, 4 => true
  | 5, 5 => true
  | 5, 8 => true
  | 6, 5 => true
  | 6, 6 => true
  | 6, 9 => true
  | 7, 7 => true
  | 7, 8 => true
  | 8, 8 => true
  | 8, 9 => true
  | _, _ => false
def Compact1Vec (i : Fin 9) (j : Fin 10) : Exp5 :=
  match i.val, j.val with
  | 4, 4 => (1, 0, 0, 0, 0)
  | 5, 5 => (0, 1, 0, 0, 0)
  | 6, 6 => (0, 0, 1, 0, 0)
  | 7, 8 => (0, 0, 0, 1, 0)
  | 8, 9 => (0, 0, 0, 0, 1)
  | _, _ => zeroVec
def Compact1M (i k : Fin 9) : Entry :=
  match i.val, k.val with
  | 0, 0 => Entry.diag 2
  | 0, 1 => Entry.off (0, 0, 0, 0, 0)
  | 0, 4 => Entry.off (0, 0, 0, 0, 0)
  | 1, 0 => Entry.off (0, 0, 0, 0, 0)
  | 1, 1 => Entry.diag 3
  | 1, 2 => Entry.off (0, 0, 0, 0, 0)
  | 1, 4 => Entry.off (-1, 0, 0, 0, 0)
  | 1, 5 => Entry.off (0, 0, 0, 0, 0)
  | 2, 1 => Entry.off (0, 0, 0, 0, 0)
  | 2, 2 => Entry.diag 3
  | 2, 3 => Entry.off (0, 0, 0, 0, 0)
  | 2, 5 => Entry.off (0, -1, 0, 0, 0)
  | 2, 6 => Entry.off (0, 0, 0, 0, 0)
  | 3, 2 => Entry.off (0, 0, 0, 0, 0)
  | 3, 3 => Entry.diag 2
  | 3, 6 => Entry.off (0, 0, -1, 0, 0)
  | 4, 0 => Entry.off (0, 0, 0, 0, 0)
  | 4, 1 => Entry.off (1, 0, 0, 0, 0)
  | 4, 4 => Entry.diag 3
  | 4, 5 => Entry.off (1, 0, 0, 0, 0)
  | 4, 7 => Entry.off (0, 0, 0, 0, 0)
  | 5, 1 => Entry.off (0, 0, 0, 0, 0)
  | 5, 2 => Entry.off (0, 1, 0, 0, 0)
  | 5, 4 => Entry.off (-1, 0, 0, 0, 0)
  | 5, 5 => Entry.diag 3
  | 5, 6 => Entry.off (0, 1, 0, 0, 0)
  | 5, 7 => Entry.off (0, 0, 0, -1, 0)
  | 5, 8 => Entry.off (0, 0, 0, 0, 0)
  | 6, 2 => Entry.off (0, 0, 0, 0, 0)
  | 6, 3 => Entry.off (0, 0, 1, 0, 0)
  | 6, 5 => Entry.off (0, -1, 0, 0, 0)
  | 6, 6 => Entry.diag 3
  | 6, 8 => Entry.off (0, 0, 0, 0, -1)
  | 7, 4 => Entry.off (0, 0, 0, 0, 0)
  | 7, 5 => Entry.off (0, 0, 0, 1, 0)
  | 7, 7 => Entry.diag 2
  | 7, 8 => Entry.off (0, 0, 0, 1, 0)
  | 8, 5 => Entry.off (0, 0, 0, 0, 0)
  | 8, 6 => Entry.off (0, 0, 0, 0, 1)
  | 8, 7 => Entry.off (0, 0, 0, -1, 0)
  | 8, 8 => Entry.diag 2
  | _, _ => Entry.zero
def Compact1Gauge (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : ℤ × ℤ × Bool → ℝ := fun v =>
  if v = (-1, -1, false) then 0 else
  if v = (-1, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) else
  if v = (-1, 1, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) else
  if v = (-1, 2, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) + (-θ (-1, 2, false) (-1, 2, true)) else
  if v = (0, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) else
  if v = (0, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) else
  if v = (0, 1, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) + (-θ (0, 1, false) (0, 1, true)) else
  if v = (1, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -1, false) (1, -1, true)) else
  if v = (1, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) + θ (0, 0, false) (1, 0, true) + (-θ (1, 0, false) (1, 0, true)) else
  if v = (-1, 0, true) then θ (-1, -1, false) (-1, 0, true) else
  if v = (-1, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) else
  if v = (-1, 2, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) else
  if v = (0, -1, true) then θ (-1, -1, false) (0, -1, true) else
  if v = (0, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) else
  if v = (0, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) else
  if v = (0, 2, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) + (-θ (-1, 2, false) (-1, 2, true)) + θ (-1, 2, false) (0, 2, true) else
  if v = (1, -1, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) else
  if v = (1, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) + θ (0, 0, false) (1, 0, true) else
  if v = (1, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) + (-θ (0, 1, false) (0, 1, true)) + θ (0, 1, false) (1, 1, true) else
  0
def Compact1Flux (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => θ (0, -1, false) (0, 0, true) + Compact1Gauge θ (0, -1, false) - Compact1Gauge θ (0, 0, true)
  | ⟨1, _⟩ => θ (0, 0, false) (0, 1, true) + Compact1Gauge θ (0, 0, false) - Compact1Gauge θ (0, 1, true)
  | ⟨2, _⟩ => θ (0, 1, false) (0, 2, true) + Compact1Gauge θ (0, 1, false) - Compact1Gauge θ (0, 2, true)
  | ⟨3, _⟩ => θ (1, -1, false) (1, 0, true) + Compact1Gauge θ (1, -1, false) - Compact1Gauge θ (1, 0, true)
  | ⟨4, _⟩ => θ (1, 0, false) (1, 1, true) + Compact1Gauge θ (1, 0, false) - Compact1Gauge θ (1, 1, true)
lemma Compact1Code_left : Function.LeftInverse Compact1Code Compact1V := by
  have h : ∀ x : Fin 9 ⊕ Fin 10, Compact1Code (Compact1V x) = x := by decide
  exact h

lemma Compact1V_mem (x : Fin 9 ⊕ Fin 10) : Compact1V x ∈ verts Compact1H := by
  have h : ∀ x : Fin 9 ⊕ Fin 10, Compact1V x ∈ verts Compact1H := by decide
  exact h x

lemma Compact1V_card : Fintype.card (Fin 9 ⊕ Fin 10) = (verts Compact1H).card := by decide

noncomputable def Compact1Equiv : Fin 9 ⊕ Fin 10 ≃ verts Compact1H :=
  Equiv.ofBijective (fun x => ⟨Compact1V x, Compact1V_mem x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => Compact1Code_left.injective (congrArg Subtype.val h), by rw [Fintype.card_coe]; exact Compact1V_card⟩)

lemma Compact1Edge_LL (i j : Fin 9) : ¬ IsEdge Compact1H (Compact1L i) (Compact1L j) := by
  have h : ∀ i j : Fin 9, ¬ IsEdge Compact1H (Compact1L i) (Compact1L j) := by decide
  exact h i j
lemma Compact1Edge_RR (i j : Fin 10) : ¬ IsEdge Compact1H (Compact1R i) (Compact1R j) := by
  have h : ∀ i j : Fin 10, ¬ IsEdge Compact1H (Compact1R i) (Compact1R j) := by decide
  exact h i j
lemma Compact1Edge_LR (i : Fin 9) (j : Fin 10) : IsEdge Compact1H (Compact1L i) (Compact1R j) ↔ Compact1Adj i j=true := by
  have h : ∀ (i : Fin 9) (j : Fin 10), IsEdge Compact1H (Compact1L i) (Compact1R j) ↔ Compact1Adj i j=true := by decide
  exact h i j
lemma Compact1Edge_RL (j : Fin 10) (i : Fin 9) : IsEdge Compact1H (Compact1R j) (Compact1L i) ↔ Compact1Adj i j=true := by
  have h : ∀ (i : Fin 9) (j : Fin 10), IsEdge Compact1H (Compact1R j) (Compact1L i) ↔ Compact1Adj i j=true := by decide
  exact h i j

lemma Compact1EdgeCases : ∀ (i : Fin 9) (j : Fin 10), Compact1Adj i j=true →
    (i = 0 ∧ j = 0) ∨
    (i = 0 ∧ j = 3) ∨
    (i = 1 ∧ j = 0) ∨
    (i = 1 ∧ j = 1) ∨
    (i = 1 ∧ j = 4) ∨
    (i = 2 ∧ j = 1) ∨
    (i = 2 ∧ j = 2) ∨
    (i = 2 ∧ j = 5) ∨
    (i = 3 ∧ j = 2) ∨
    (i = 3 ∧ j = 6) ∨
    (i = 4 ∧ j = 3) ∨
    (i = 4 ∧ j = 4) ∨
    (i = 4 ∧ j = 7) ∨
    (i = 5 ∧ j = 4) ∨
    (i = 5 ∧ j = 5) ∨
    (i = 5 ∧ j = 8) ∨
    (i = 6 ∧ j = 5) ∨
    (i = 6 ∧ j = 6) ∨
    (i = 6 ∧ j = 9) ∨
    (i = 7 ∧ j = 7) ∨
    (i = 7 ∧ j = 8) ∨
    (i = 8 ∧ j = 8) ∨
    (i = 8 ∧ j = 9) := by decide

lemma Compact1Edge_phase (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (i : Fin 9) (j : Fin 10) (h : Compact1Adj i j=true) :
    θ (Compact1L i) (Compact1R j) + Compact1Gauge θ (Compact1L i) - Compact1Gauge θ (Compact1R j) =
      dotVec (Compact1Vec i j) (Compact1Flux θ) := by
  rcases Compact1EdgeCases i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [Compact1L,Compact1R,Compact1Gauge,Compact1Vec,Compact1Flux,dotVec,zeroVec] <;> try ring

lemma Compact1Diag : ∀ i, Compact1M i i = Entry.diag ((common Compact1Adj i i).card : ℤ) := by decide

lemma Compact1Off : ∀ i k, i≠k →
    (common Compact1Adj i k=∅ ∧ Compact1M i k=Entry.zero) ∨
    ∃ j : Fin 10, common Compact1Adj i k={j} ∧ Compact1M i k=Entry.off (addVec (Compact1Vec i j) (negVec (Compact1Vec k j))) := by decide

lemma Compact1NoDiag (i k : Fin 9) (d : ℤ) (h : Compact1M i k=Entry.diag d) : i=k := by
  by_contra hn
  rcases Compact1Off i k hn with ⟨_, hz⟩ | ⟨j,_,ho⟩
  · rw [hz] at h; contradiction
  · rw [ho] at h; contradiction

theorem Compact1BoundFromPolys
    (up : UPoly) (cert : List CertRow)
    (detEq : detFuel 9 Compact1M (List.finRange 9) 0 = up)
    (compEq : normUP up = normCert cert)
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian Compact1H θ) ≤ traceAbs (hamiltonian Compact1H fun _ _ => 0) := by
  rw [← OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1.traceAbs_gauge Compact1H θ (Compact1Gauge θ)]
  let B := codedB Compact1Adj Compact1Vec
  have hrew : ∀ φ : Fin 5 → ℝ, ∀ θ' : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ' v u = -θ' u v) →
      (∀ i j, Compact1Adj i j = true → θ' (Compact1L i) (Compact1R j) = dotVec (Compact1Vec i j) φ) →
      traceAbs (hamiltonian Compact1H θ') = traceAbs (Matrix.fromBlocks (0 : Matrix (Fin 9) (Fin 9) ℂ) (B φ) (B φ)ᴴ (0 : Matrix (Fin 10) (Fin 10) ℂ)) := by
    intro φ θ' hsk' hph'
    apply traceAbs_reindex_eq Compact1Equiv
    ext x y
    rcases x with i | j <;> rcases y with k | l
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, Compact1Equiv, Compact1V, hamiltonian, Compact1Edge_LL]
    · change hamiltonian Compact1H θ' ⟨Compact1L i, Compact1V_mem (Sum.inl i)⟩ ⟨Compact1R l, Compact1V_mem (Sum.inr l)⟩ = B φ i l
      simp only [hamiltonian, Compact1Edge_LR, B,codedB,phaseEntry]
      split_ifs with h
      · rw [hph' i l h]
      · rfl
    · change hamiltonian Compact1H θ' ⟨Compact1R j, Compact1V_mem (Sum.inr j)⟩ ⟨Compact1L k, Compact1V_mem (Sum.inl k)⟩ = star (B φ k j)
      simp only [hamiltonian, Compact1Edge_RL, B,codedB,phaseEntry]
      split_ifs with h
      · rw [hsk' (Compact1L k) (Compact1R j), hph' k j h, Complex.star_def, ← Complex.exp_conj]; congr 1; simp
      · simp
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, Compact1Equiv, Compact1V, hamiltonian, Compact1Edge_RR]
  rw [hrew (Compact1Flux θ) (fun u v => θ u v + Compact1Gauge θ u - Compact1Gauge θ v) (fun u v => by rw [hskew v u]; ring) (fun i j h => Compact1Edge_phase θ i j h)]
  rw [hrew (fun _ => 0) (fun _ _ => 0) (fun _ _ => by ring) (fun i j _ => by simp [dotVec])]
  apply traceAbs_bipartite_le_of_det_le
  intro t ht
  have hd : ∀ φ : Fin 5 → ℝ, (Matrix.det ((1 : Matrix (Fin 9) (Fin 9) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B φ * (B φ)ᴴ))).re = evalUPR φ up (t ^ 2) := by
    intro φ
    have H := detFuel_eq_det (M := Compact1M) (φ := φ) (u := ((t ^ 2 : ℝ) : ℂ)) (A := B φ * (B φ)ᴴ)
      (fun i => ⟨_, Compact1Diag i⟩) Compact1NoDiag
      (fun i k => BBH_eq Compact1Adj Compact1Vec Compact1M Compact1Diag Compact1Off φ i k)
    rw [← H, detEq,evalUP_re]
  rw [hd (Compact1Flux θ), hd (fun _ => 0)]
  exact evalUPR_le_cert (Compact1Flux θ) up cert (t^2) (sq_nonneg t) compEq

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped BigOperators Matrix ComplexConjugate

local instance instDecEdgeCompact2 (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Decidable (IsEdge H u v) := by
  unfold IsEdge; infer_instance

def Compact2H : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0)}

def Compact2L : Fin 10 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, -1, false)
  | ⟨1, _⟩ => (-1, 0, false)
  | ⟨2, _⟩ => (-1, 1, false)
  | ⟨3, _⟩ => (0, -2, false)
  | ⟨4, _⟩ => (0, -1, false)
  | ⟨5, _⟩ => (0, 0, false)
  | ⟨6, _⟩ => (1, -2, false)
  | ⟨7, _⟩ => (1, -1, false)
  | ⟨8, _⟩ => (1, 0, false)
  | ⟨9, _⟩ => (2, -1, false)
def Compact2R : Fin 10 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, 0, true)
  | ⟨1, _⟩ => (-1, 1, true)
  | ⟨2, _⟩ => (0, -1, true)
  | ⟨3, _⟩ => (0, 0, true)
  | ⟨4, _⟩ => (0, 1, true)
  | ⟨5, _⟩ => (1, -2, true)
  | ⟨6, _⟩ => (1, -1, true)
  | ⟨7, _⟩ => (1, 0, true)
  | ⟨8, _⟩ => (2, -1, true)
  | ⟨9, _⟩ => (2, 0, true)
def Compact2V : Fin 10 ⊕ Fin 10 → ℤ × ℤ × Bool
  | Sum.inl i => Compact2L i
  | Sum.inr j => Compact2R j

def Compact2Code (v : ℤ × ℤ × Bool) : Fin 10 ⊕ Fin 10 :=
  if v = (-1, -1, false) then Sum.inl 0 else
  if v = (-1, 0, false) then Sum.inl 1 else
  if v = (-1, 1, false) then Sum.inl 2 else
  if v = (0, -2, false) then Sum.inl 3 else
  if v = (0, -1, false) then Sum.inl 4 else
  if v = (0, 0, false) then Sum.inl 5 else
  if v = (1, -2, false) then Sum.inl 6 else
  if v = (1, -1, false) then Sum.inl 7 else
  if v = (1, 0, false) then Sum.inl 8 else
  if v = (2, -1, false) then Sum.inl 9 else
  if v = (-1, 0, true) then Sum.inr 0 else
  if v = (-1, 1, true) then Sum.inr 1 else
  if v = (0, -1, true) then Sum.inr 2 else
  if v = (0, 0, true) then Sum.inr 3 else
  if v = (0, 1, true) then Sum.inr 4 else
  if v = (1, -2, true) then Sum.inr 5 else
  if v = (1, -1, true) then Sum.inr 6 else
  if v = (1, 0, true) then Sum.inr 7 else
  if v = (2, -1, true) then Sum.inr 8 else
  if v = (2, 0, true) then Sum.inr 9 else
  Sum.inl 0
def Compact2Adj (i : Fin 10) (j : Fin 10) : Bool :=
  match i.val, j.val with
  | 0, 0 => true
  | 0, 2 => true
  | 1, 0 => true
  | 1, 1 => true
  | 1, 3 => true
  | 2, 1 => true
  | 2, 4 => true
  | 3, 2 => true
  | 3, 5 => true
  | 4, 2 => true
  | 4, 3 => true
  | 4, 6 => true
  | 5, 3 => true
  | 5, 4 => true
  | 5, 7 => true
  | 6, 5 => true
  | 6, 6 => true
  | 7, 6 => true
  | 7, 7 => true
  | 7, 8 => true
  | 8, 7 => true
  | 8, 9 => true
  | 9, 8 => true
  | 9, 9 => true
  | _, _ => false
def Compact2Vec (i : Fin 10) (j : Fin 10) : Exp5 :=
  match i.val, j.val with
  | 4, 3 => (1, 0, 0, 0, 0)
  | 5, 4 => (0, 1, 0, 0, 0)
  | 6, 6 => (0, 0, 1, 0, 0)
  | 7, 7 => (0, 0, 0, 1, 0)
  | 9, 9 => (0, 0, 0, 0, 1)
  | _, _ => zeroVec
def Compact2M (i k : Fin 10) : Entry :=
  match i.val, k.val with
  | 0, 0 => Entry.diag 2
  | 0, 1 => Entry.off (0, 0, 0, 0, 0)
  | 0, 3 => Entry.off (0, 0, 0, 0, 0)
  | 0, 4 => Entry.off (0, 0, 0, 0, 0)
  | 1, 0 => Entry.off (0, 0, 0, 0, 0)
  | 1, 1 => Entry.diag 3
  | 1, 2 => Entry.off (0, 0, 0, 0, 0)
  | 1, 4 => Entry.off (-1, 0, 0, 0, 0)
  | 1, 5 => Entry.off (0, 0, 0, 0, 0)
  | 2, 1 => Entry.off (0, 0, 0, 0, 0)
  | 2, 2 => Entry.diag 2
  | 2, 5 => Entry.off (0, -1, 0, 0, 0)
  | 3, 0 => Entry.off (0, 0, 0, 0, 0)
  | 3, 3 => Entry.diag 2
  | 3, 4 => Entry.off (0, 0, 0, 0, 0)
  | 3, 6 => Entry.off (0, 0, 0, 0, 0)
  | 4, 0 => Entry.off (0, 0, 0, 0, 0)
  | 4, 1 => Entry.off (1, 0, 0, 0, 0)
  | 4, 3 => Entry.off (0, 0, 0, 0, 0)
  | 4, 4 => Entry.diag 3
  | 4, 5 => Entry.off (1, 0, 0, 0, 0)
  | 4, 6 => Entry.off (0, 0, -1, 0, 0)
  | 4, 7 => Entry.off (0, 0, 0, 0, 0)
  | 5, 1 => Entry.off (0, 0, 0, 0, 0)
  | 5, 2 => Entry.off (0, 1, 0, 0, 0)
  | 5, 4 => Entry.off (-1, 0, 0, 0, 0)
  | 5, 5 => Entry.diag 3
  | 5, 7 => Entry.off (0, 0, 0, -1, 0)
  | 5, 8 => Entry.off (0, 0, 0, 0, 0)
  | 6, 3 => Entry.off (0, 0, 0, 0, 0)
  | 6, 4 => Entry.off (0, 0, 1, 0, 0)
  | 6, 6 => Entry.diag 2
  | 6, 7 => Entry.off (0, 0, 1, 0, 0)
  | 7, 4 => Entry.off (0, 0, 0, 0, 0)
  | 7, 5 => Entry.off (0, 0, 0, 1, 0)
  | 7, 6 => Entry.off (0, 0, -1, 0, 0)
  | 7, 7 => Entry.diag 3
  | 7, 8 => Entry.off (0, 0, 0, 1, 0)
  | 7, 9 => Entry.off (0, 0, 0, 0, 0)
  | 8, 5 => Entry.off (0, 0, 0, 0, 0)
  | 8, 7 => Entry.off (0, 0, 0, -1, 0)
  | 8, 8 => Entry.diag 2
  | 8, 9 => Entry.off (0, 0, 0, 0, -1)
  | 9, 7 => Entry.off (0, 0, 0, 0, 0)
  | 9, 8 => Entry.off (0, 0, 0, 0, 1)
  | 9, 9 => Entry.diag 2
  | _, _ => Entry.zero
def Compact2Gauge (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : ℤ × ℤ × Bool → ℝ := fun v =>
  if v = (-1, -1, false) then 0 else
  if v = (-1, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) else
  if v = (-1, 1, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) else
  if v = (0, -2, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) else
  if v = (0, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) else
  if v = (0, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) else
  if v = (1, -2, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) + (-θ (1, -2, false) (1, -2, true)) else
  if v = (1, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -1, false) (1, -1, true)) else
  if v = (1, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) + θ (0, 0, false) (1, 0, true) + (-θ (1, 0, false) (1, 0, true)) else
  if v = (2, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -1, false) (1, -1, true)) + θ (1, -1, false) (2, -1, true) + (-θ (2, -1, false) (2, -1, true)) else
  if v = (-1, 0, true) then θ (-1, -1, false) (-1, 0, true) else
  if v = (-1, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) else
  if v = (0, -1, true) then θ (-1, -1, false) (0, -1, true) else
  if v = (0, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) else
  if v = (0, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) else
  if v = (1, -2, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) else
  if v = (1, -1, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) else
  if v = (1, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) + θ (0, 0, false) (1, 0, true) else
  if v = (2, -1, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -1, false) (1, -1, true)) + θ (1, -1, false) (2, -1, true) else
  if v = (2, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) + θ (0, 0, false) (1, 0, true) + (-θ (1, 0, false) (1, 0, true)) + θ (1, 0, false) (2, 0, true) else
  0
def Compact2Flux (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => θ (0, -1, false) (0, 0, true) + Compact2Gauge θ (0, -1, false) - Compact2Gauge θ (0, 0, true)
  | ⟨1, _⟩ => θ (0, 0, false) (0, 1, true) + Compact2Gauge θ (0, 0, false) - Compact2Gauge θ (0, 1, true)
  | ⟨2, _⟩ => θ (1, -2, false) (1, -1, true) + Compact2Gauge θ (1, -2, false) - Compact2Gauge θ (1, -1, true)
  | ⟨3, _⟩ => θ (1, -1, false) (1, 0, true) + Compact2Gauge θ (1, -1, false) - Compact2Gauge θ (1, 0, true)
  | ⟨4, _⟩ => θ (2, -1, false) (2, 0, true) + Compact2Gauge θ (2, -1, false) - Compact2Gauge θ (2, 0, true)
lemma Compact2Code_left : Function.LeftInverse Compact2Code Compact2V := by
  have h : ∀ x : Fin 10 ⊕ Fin 10, Compact2Code (Compact2V x) = x := by decide
  exact h

lemma Compact2V_mem (x : Fin 10 ⊕ Fin 10) : Compact2V x ∈ verts Compact2H := by
  have h : ∀ x : Fin 10 ⊕ Fin 10, Compact2V x ∈ verts Compact2H := by decide
  exact h x

lemma Compact2V_card : Fintype.card (Fin 10 ⊕ Fin 10) = (verts Compact2H).card := by decide

noncomputable def Compact2Equiv : Fin 10 ⊕ Fin 10 ≃ verts Compact2H :=
  Equiv.ofBijective (fun x => ⟨Compact2V x, Compact2V_mem x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => Compact2Code_left.injective (congrArg Subtype.val h), by rw [Fintype.card_coe]; exact Compact2V_card⟩)

lemma Compact2Edge_LL (i j : Fin 10) : ¬ IsEdge Compact2H (Compact2L i) (Compact2L j) := by
  have h : ∀ i j : Fin 10, ¬ IsEdge Compact2H (Compact2L i) (Compact2L j) := by decide
  exact h i j
lemma Compact2Edge_RR (i j : Fin 10) : ¬ IsEdge Compact2H (Compact2R i) (Compact2R j) := by
  have h : ∀ i j : Fin 10, ¬ IsEdge Compact2H (Compact2R i) (Compact2R j) := by decide
  exact h i j
lemma Compact2Edge_LR (i : Fin 10) (j : Fin 10) : IsEdge Compact2H (Compact2L i) (Compact2R j) ↔ Compact2Adj i j=true := by
  have h : ∀ (i : Fin 10) (j : Fin 10), IsEdge Compact2H (Compact2L i) (Compact2R j) ↔ Compact2Adj i j=true := by decide
  exact h i j
lemma Compact2Edge_RL (j : Fin 10) (i : Fin 10) : IsEdge Compact2H (Compact2R j) (Compact2L i) ↔ Compact2Adj i j=true := by
  have h : ∀ (i : Fin 10) (j : Fin 10), IsEdge Compact2H (Compact2R j) (Compact2L i) ↔ Compact2Adj i j=true := by decide
  exact h i j

lemma Compact2EdgeCases : ∀ (i : Fin 10) (j : Fin 10), Compact2Adj i j=true →
    (i = 0 ∧ j = 0) ∨
    (i = 0 ∧ j = 2) ∨
    (i = 1 ∧ j = 0) ∨
    (i = 1 ∧ j = 1) ∨
    (i = 1 ∧ j = 3) ∨
    (i = 2 ∧ j = 1) ∨
    (i = 2 ∧ j = 4) ∨
    (i = 3 ∧ j = 2) ∨
    (i = 3 ∧ j = 5) ∨
    (i = 4 ∧ j = 2) ∨
    (i = 4 ∧ j = 3) ∨
    (i = 4 ∧ j = 6) ∨
    (i = 5 ∧ j = 3) ∨
    (i = 5 ∧ j = 4) ∨
    (i = 5 ∧ j = 7) ∨
    (i = 6 ∧ j = 5) ∨
    (i = 6 ∧ j = 6) ∨
    (i = 7 ∧ j = 6) ∨
    (i = 7 ∧ j = 7) ∨
    (i = 7 ∧ j = 8) ∨
    (i = 8 ∧ j = 7) ∨
    (i = 8 ∧ j = 9) ∨
    (i = 9 ∧ j = 8) ∨
    (i = 9 ∧ j = 9) := by decide

lemma Compact2Edge_phase (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (i : Fin 10) (j : Fin 10) (h : Compact2Adj i j=true) :
    θ (Compact2L i) (Compact2R j) + Compact2Gauge θ (Compact2L i) - Compact2Gauge θ (Compact2R j) =
      dotVec (Compact2Vec i j) (Compact2Flux θ) := by
  rcases Compact2EdgeCases i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [Compact2L,Compact2R,Compact2Gauge,Compact2Vec,Compact2Flux,dotVec,zeroVec] <;> try ring

lemma Compact2Diag : ∀ i, Compact2M i i = Entry.diag ((common Compact2Adj i i).card : ℤ) := by decide

lemma Compact2Off : ∀ i k, i≠k →
    (common Compact2Adj i k=∅ ∧ Compact2M i k=Entry.zero) ∨
    ∃ j : Fin 10, common Compact2Adj i k={j} ∧ Compact2M i k=Entry.off (addVec (Compact2Vec i j) (negVec (Compact2Vec k j))) := by decide

lemma Compact2NoDiag (i k : Fin 10) (d : ℤ) (h : Compact2M i k=Entry.diag d) : i=k := by
  by_contra hn
  rcases Compact2Off i k hn with ⟨_, hz⟩ | ⟨j,_,ho⟩
  · rw [hz] at h; contradiction
  · rw [ho] at h; contradiction

theorem Compact2BoundFromPolys
    (up : UPoly) (cert : List CertRow)
    (detEq : detFuel 10 Compact2M (List.finRange 10) 0 = up)
    (compEq : normUP up = normCert cert)
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian Compact2H θ) ≤ traceAbs (hamiltonian Compact2H fun _ _ => 0) := by
  rw [← OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1.traceAbs_gauge Compact2H θ (Compact2Gauge θ)]
  let B := codedB Compact2Adj Compact2Vec
  have hrew : ∀ φ : Fin 5 → ℝ, ∀ θ' : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ' v u = -θ' u v) →
      (∀ i j, Compact2Adj i j = true → θ' (Compact2L i) (Compact2R j) = dotVec (Compact2Vec i j) φ) →
      traceAbs (hamiltonian Compact2H θ') = traceAbs (Matrix.fromBlocks (0 : Matrix (Fin 10) (Fin 10) ℂ) (B φ) (B φ)ᴴ (0 : Matrix (Fin 10) (Fin 10) ℂ)) := by
    intro φ θ' hsk' hph'
    apply traceAbs_reindex_eq Compact2Equiv
    ext x y
    rcases x with i | j <;> rcases y with k | l
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, Compact2Equiv, Compact2V, hamiltonian, Compact2Edge_LL]
    · change hamiltonian Compact2H θ' ⟨Compact2L i, Compact2V_mem (Sum.inl i)⟩ ⟨Compact2R l, Compact2V_mem (Sum.inr l)⟩ = B φ i l
      simp only [hamiltonian, Compact2Edge_LR, B,codedB,phaseEntry]
      split_ifs with h
      · rw [hph' i l h]
      · rfl
    · change hamiltonian Compact2H θ' ⟨Compact2R j, Compact2V_mem (Sum.inr j)⟩ ⟨Compact2L k, Compact2V_mem (Sum.inl k)⟩ = star (B φ k j)
      simp only [hamiltonian, Compact2Edge_RL, B,codedB,phaseEntry]
      split_ifs with h
      · rw [hsk' (Compact2L k) (Compact2R j), hph' k j h, Complex.star_def, ← Complex.exp_conj]; congr 1; simp
      · simp
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, Compact2Equiv, Compact2V, hamiltonian, Compact2Edge_RR]
  rw [hrew (Compact2Flux θ) (fun u v => θ u v + Compact2Gauge θ u - Compact2Gauge θ v) (fun u v => by rw [hskew v u]; ring) (fun i j h => Compact2Edge_phase θ i j h)]
  rw [hrew (fun _ => 0) (fun _ _ => 0) (fun _ _ => by ring) (fun i j _ => by simp [dotVec])]
  apply traceAbs_bipartite_le_of_det_le
  intro t ht
  have hd : ∀ φ : Fin 5 → ℝ, (Matrix.det ((1 : Matrix (Fin 10) (Fin 10) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B φ * (B φ)ᴴ))).re = evalUPR φ up (t ^ 2) := by
    intro φ
    have H := detFuel_eq_det (M := Compact2M) (φ := φ) (u := ((t ^ 2 : ℝ) : ℂ)) (A := B φ * (B φ)ᴴ)
      (fun i => ⟨_, Compact2Diag i⟩) Compact2NoDiag
      (fun i k => BBH_eq Compact2Adj Compact2Vec Compact2M Compact2Diag Compact2Off φ i k)
    rw [← H, detEq,evalUP_re]
  rw [hd (Compact2Flux θ), hd (fun _ => 0)]
  exact evalUPR_le_cert (Compact2Flux θ) up cert (t^2) (sq_nonneg t) compEq

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped BigOperators Matrix ComplexConjugate

local instance instDecEdgeCompact3 (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Decidable (IsEdge H u v) := by
  unfold IsEdge; infer_instance

def Compact3H : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (1, 0), (2, -1), (2, 0)}

def Compact3L : Fin 10 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, -1, false)
  | ⟨1, _⟩ => (-1, 0, false)
  | ⟨2, _⟩ => (-1, 1, false)
  | ⟨3, _⟩ => (0, -1, false)
  | ⟨4, _⟩ => (0, 0, false)
  | ⟨5, _⟩ => (1, -2, false)
  | ⟨6, _⟩ => (1, -1, false)
  | ⟨7, _⟩ => (1, 0, false)
  | ⟨8, _⟩ => (2, -2, false)
  | ⟨9, _⟩ => (2, -1, false)
def Compact3R : Fin 10 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, 0, true)
  | ⟨1, _⟩ => (-1, 1, true)
  | ⟨2, _⟩ => (0, -1, true)
  | ⟨3, _⟩ => (0, 0, true)
  | ⟨4, _⟩ => (0, 1, true)
  | ⟨5, _⟩ => (1, -1, true)
  | ⟨6, _⟩ => (1, 0, true)
  | ⟨7, _⟩ => (2, -2, true)
  | ⟨8, _⟩ => (2, -1, true)
  | ⟨9, _⟩ => (2, 0, true)
def Compact3V : Fin 10 ⊕ Fin 10 → ℤ × ℤ × Bool
  | Sum.inl i => Compact3L i
  | Sum.inr j => Compact3R j

def Compact3Code (v : ℤ × ℤ × Bool) : Fin 10 ⊕ Fin 10 :=
  if v = (-1, -1, false) then Sum.inl 0 else
  if v = (-1, 0, false) then Sum.inl 1 else
  if v = (-1, 1, false) then Sum.inl 2 else
  if v = (0, -1, false) then Sum.inl 3 else
  if v = (0, 0, false) then Sum.inl 4 else
  if v = (1, -2, false) then Sum.inl 5 else
  if v = (1, -1, false) then Sum.inl 6 else
  if v = (1, 0, false) then Sum.inl 7 else
  if v = (2, -2, false) then Sum.inl 8 else
  if v = (2, -1, false) then Sum.inl 9 else
  if v = (-1, 0, true) then Sum.inr 0 else
  if v = (-1, 1, true) then Sum.inr 1 else
  if v = (0, -1, true) then Sum.inr 2 else
  if v = (0, 0, true) then Sum.inr 3 else
  if v = (0, 1, true) then Sum.inr 4 else
  if v = (1, -1, true) then Sum.inr 5 else
  if v = (1, 0, true) then Sum.inr 6 else
  if v = (2, -2, true) then Sum.inr 7 else
  if v = (2, -1, true) then Sum.inr 8 else
  if v = (2, 0, true) then Sum.inr 9 else
  Sum.inl 0
def Compact3Adj (i : Fin 10) (j : Fin 10) : Bool :=
  match i.val, j.val with
  | 0, 0 => true
  | 0, 2 => true
  | 1, 0 => true
  | 1, 1 => true
  | 1, 3 => true
  | 2, 1 => true
  | 2, 4 => true
  | 3, 2 => true
  | 3, 3 => true
  | 3, 5 => true
  | 4, 3 => true
  | 4, 4 => true
  | 4, 6 => true
  | 5, 5 => true
  | 5, 7 => true
  | 6, 5 => true
  | 6, 6 => true
  | 6, 8 => true
  | 7, 6 => true
  | 7, 9 => true
  | 8, 7 => true
  | 8, 8 => true
  | 9, 8 => true
  | 9, 9 => true
  | _, _ => false
def Compact3Vec (i : Fin 10) (j : Fin 10) : Exp5 :=
  match i.val, j.val with
  | 3, 3 => (1, 0, 0, 0, 0)
  | 4, 4 => (0, 1, 0, 0, 0)
  | 6, 6 => (0, 0, 1, 0, 0)
  | 8, 8 => (0, 0, 0, 1, 0)
  | 9, 9 => (0, 0, 0, 0, 1)
  | _, _ => zeroVec
def Compact3M (i k : Fin 10) : Entry :=
  match i.val, k.val with
  | 0, 0 => Entry.diag 2
  | 0, 1 => Entry.off (0, 0, 0, 0, 0)
  | 0, 3 => Entry.off (0, 0, 0, 0, 0)
  | 1, 0 => Entry.off (0, 0, 0, 0, 0)
  | 1, 1 => Entry.diag 3
  | 1, 2 => Entry.off (0, 0, 0, 0, 0)
  | 1, 3 => Entry.off (-1, 0, 0, 0, 0)
  | 1, 4 => Entry.off (0, 0, 0, 0, 0)
  | 2, 1 => Entry.off (0, 0, 0, 0, 0)
  | 2, 2 => Entry.diag 2
  | 2, 4 => Entry.off (0, -1, 0, 0, 0)
  | 3, 0 => Entry.off (0, 0, 0, 0, 0)
  | 3, 1 => Entry.off (1, 0, 0, 0, 0)
  | 3, 3 => Entry.diag 3
  | 3, 4 => Entry.off (1, 0, 0, 0, 0)
  | 3, 5 => Entry.off (0, 0, 0, 0, 0)
  | 3, 6 => Entry.off (0, 0, 0, 0, 0)
  | 4, 1 => Entry.off (0, 0, 0, 0, 0)
  | 4, 2 => Entry.off (0, 1, 0, 0, 0)
  | 4, 3 => Entry.off (-1, 0, 0, 0, 0)
  | 4, 4 => Entry.diag 3
  | 4, 6 => Entry.off (0, 0, -1, 0, 0)
  | 4, 7 => Entry.off (0, 0, 0, 0, 0)
  | 5, 3 => Entry.off (0, 0, 0, 0, 0)
  | 5, 5 => Entry.diag 2
  | 5, 6 => Entry.off (0, 0, 0, 0, 0)
  | 5, 8 => Entry.off (0, 0, 0, 0, 0)
  | 6, 3 => Entry.off (0, 0, 0, 0, 0)
  | 6, 4 => Entry.off (0, 0, 1, 0, 0)
  | 6, 5 => Entry.off (0, 0, 0, 0, 0)
  | 6, 6 => Entry.diag 3
  | 6, 7 => Entry.off (0, 0, 1, 0, 0)
  | 6, 8 => Entry.off (0, 0, 0, -1, 0)
  | 6, 9 => Entry.off (0, 0, 0, 0, 0)
  | 7, 4 => Entry.off (0, 0, 0, 0, 0)
  | 7, 6 => Entry.off (0, 0, -1, 0, 0)
  | 7, 7 => Entry.diag 2
  | 7, 9 => Entry.off (0, 0, 0, 0, -1)
  | 8, 5 => Entry.off (0, 0, 0, 0, 0)
  | 8, 6 => Entry.off (0, 0, 0, 1, 0)
  | 8, 8 => Entry.diag 2
  | 8, 9 => Entry.off (0, 0, 0, 1, 0)
  | 9, 6 => Entry.off (0, 0, 0, 0, 0)
  | 9, 7 => Entry.off (0, 0, 0, 0, 1)
  | 9, 8 => Entry.off (0, 0, 0, -1, 0)
  | 9, 9 => Entry.diag 2
  | _, _ => Entry.zero
def Compact3Gauge (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : ℤ × ℤ × Bool → ℝ := fun v =>
  if v = (-1, -1, false) then 0 else
  if v = (-1, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) else
  if v = (-1, 1, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) else
  if v = (0, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) else
  if v = (0, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) else
  if v = (1, -2, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -2, false) (1, -1, true)) else
  if v = (1, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -1, false) (1, -1, true)) else
  if v = (1, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) + θ (0, 0, false) (1, 0, true) + (-θ (1, 0, false) (1, 0, true)) else
  if v = (2, -2, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -2, false) (1, -1, true)) + θ (1, -2, false) (2, -2, true) + (-θ (2, -2, false) (2, -2, true)) else
  if v = (2, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -1, false) (1, -1, true)) + θ (1, -1, false) (2, -1, true) + (-θ (2, -1, false) (2, -1, true)) else
  if v = (-1, 0, true) then θ (-1, -1, false) (-1, 0, true) else
  if v = (-1, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) else
  if v = (0, -1, true) then θ (-1, -1, false) (0, -1, true) else
  if v = (0, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) else
  if v = (0, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) else
  if v = (1, -1, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) else
  if v = (1, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) + θ (0, 0, false) (1, 0, true) else
  if v = (2, -2, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -2, false) (1, -1, true)) + θ (1, -2, false) (2, -2, true) else
  if v = (2, -1, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -1, false) (1, -1, true)) + θ (1, -1, false) (2, -1, true) else
  if v = (2, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) + θ (0, 0, false) (1, 0, true) + (-θ (1, 0, false) (1, 0, true)) + θ (1, 0, false) (2, 0, true) else
  0
def Compact3Flux (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => θ (0, -1, false) (0, 0, true) + Compact3Gauge θ (0, -1, false) - Compact3Gauge θ (0, 0, true)
  | ⟨1, _⟩ => θ (0, 0, false) (0, 1, true) + Compact3Gauge θ (0, 0, false) - Compact3Gauge θ (0, 1, true)
  | ⟨2, _⟩ => θ (1, -1, false) (1, 0, true) + Compact3Gauge θ (1, -1, false) - Compact3Gauge θ (1, 0, true)
  | ⟨3, _⟩ => θ (2, -2, false) (2, -1, true) + Compact3Gauge θ (2, -2, false) - Compact3Gauge θ (2, -1, true)
  | ⟨4, _⟩ => θ (2, -1, false) (2, 0, true) + Compact3Gauge θ (2, -1, false) - Compact3Gauge θ (2, 0, true)
lemma Compact3Code_left : Function.LeftInverse Compact3Code Compact3V := by
  have h : ∀ x : Fin 10 ⊕ Fin 10, Compact3Code (Compact3V x) = x := by decide
  exact h

lemma Compact3V_mem (x : Fin 10 ⊕ Fin 10) : Compact3V x ∈ verts Compact3H := by
  have h : ∀ x : Fin 10 ⊕ Fin 10, Compact3V x ∈ verts Compact3H := by decide
  exact h x

lemma Compact3V_card : Fintype.card (Fin 10 ⊕ Fin 10) = (verts Compact3H).card := by decide

noncomputable def Compact3Equiv : Fin 10 ⊕ Fin 10 ≃ verts Compact3H :=
  Equiv.ofBijective (fun x => ⟨Compact3V x, Compact3V_mem x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => Compact3Code_left.injective (congrArg Subtype.val h), by rw [Fintype.card_coe]; exact Compact3V_card⟩)

lemma Compact3Edge_LL (i j : Fin 10) : ¬ IsEdge Compact3H (Compact3L i) (Compact3L j) := by
  have h : ∀ i j : Fin 10, ¬ IsEdge Compact3H (Compact3L i) (Compact3L j) := by decide
  exact h i j
lemma Compact3Edge_RR (i j : Fin 10) : ¬ IsEdge Compact3H (Compact3R i) (Compact3R j) := by
  have h : ∀ i j : Fin 10, ¬ IsEdge Compact3H (Compact3R i) (Compact3R j) := by decide
  exact h i j
lemma Compact3Edge_LR (i : Fin 10) (j : Fin 10) : IsEdge Compact3H (Compact3L i) (Compact3R j) ↔ Compact3Adj i j=true := by
  have h : ∀ (i : Fin 10) (j : Fin 10), IsEdge Compact3H (Compact3L i) (Compact3R j) ↔ Compact3Adj i j=true := by decide
  exact h i j
lemma Compact3Edge_RL (j : Fin 10) (i : Fin 10) : IsEdge Compact3H (Compact3R j) (Compact3L i) ↔ Compact3Adj i j=true := by
  have h : ∀ (i : Fin 10) (j : Fin 10), IsEdge Compact3H (Compact3R j) (Compact3L i) ↔ Compact3Adj i j=true := by decide
  exact h i j

lemma Compact3EdgeCases : ∀ (i : Fin 10) (j : Fin 10), Compact3Adj i j=true →
    (i = 0 ∧ j = 0) ∨
    (i = 0 ∧ j = 2) ∨
    (i = 1 ∧ j = 0) ∨
    (i = 1 ∧ j = 1) ∨
    (i = 1 ∧ j = 3) ∨
    (i = 2 ∧ j = 1) ∨
    (i = 2 ∧ j = 4) ∨
    (i = 3 ∧ j = 2) ∨
    (i = 3 ∧ j = 3) ∨
    (i = 3 ∧ j = 5) ∨
    (i = 4 ∧ j = 3) ∨
    (i = 4 ∧ j = 4) ∨
    (i = 4 ∧ j = 6) ∨
    (i = 5 ∧ j = 5) ∨
    (i = 5 ∧ j = 7) ∨
    (i = 6 ∧ j = 5) ∨
    (i = 6 ∧ j = 6) ∨
    (i = 6 ∧ j = 8) ∨
    (i = 7 ∧ j = 6) ∨
    (i = 7 ∧ j = 9) ∨
    (i = 8 ∧ j = 7) ∨
    (i = 8 ∧ j = 8) ∨
    (i = 9 ∧ j = 8) ∨
    (i = 9 ∧ j = 9) := by decide

lemma Compact3Edge_phase (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (i : Fin 10) (j : Fin 10) (h : Compact3Adj i j=true) :
    θ (Compact3L i) (Compact3R j) + Compact3Gauge θ (Compact3L i) - Compact3Gauge θ (Compact3R j) =
      dotVec (Compact3Vec i j) (Compact3Flux θ) := by
  rcases Compact3EdgeCases i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [Compact3L,Compact3R,Compact3Gauge,Compact3Vec,Compact3Flux,dotVec,zeroVec] <;> try ring

lemma Compact3Diag : ∀ i, Compact3M i i = Entry.diag ((common Compact3Adj i i).card : ℤ) := by decide

lemma Compact3Off : ∀ i k, i≠k →
    (common Compact3Adj i k=∅ ∧ Compact3M i k=Entry.zero) ∨
    ∃ j : Fin 10, common Compact3Adj i k={j} ∧ Compact3M i k=Entry.off (addVec (Compact3Vec i j) (negVec (Compact3Vec k j))) := by decide

lemma Compact3NoDiag (i k : Fin 10) (d : ℤ) (h : Compact3M i k=Entry.diag d) : i=k := by
  by_contra hn
  rcases Compact3Off i k hn with ⟨_, hz⟩ | ⟨j,_,ho⟩
  · rw [hz] at h; contradiction
  · rw [ho] at h; contradiction

theorem Compact3BoundFromPolys
    (up : UPoly) (cert : List CertRow)
    (detEq : detFuel 10 Compact3M (List.finRange 10) 0 = up)
    (compEq : normUP up = normCert cert)
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian Compact3H θ) ≤ traceAbs (hamiltonian Compact3H fun _ _ => 0) := by
  rw [← OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1.traceAbs_gauge Compact3H θ (Compact3Gauge θ)]
  let B := codedB Compact3Adj Compact3Vec
  have hrew : ∀ φ : Fin 5 → ℝ, ∀ θ' : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ' v u = -θ' u v) →
      (∀ i j, Compact3Adj i j = true → θ' (Compact3L i) (Compact3R j) = dotVec (Compact3Vec i j) φ) →
      traceAbs (hamiltonian Compact3H θ') = traceAbs (Matrix.fromBlocks (0 : Matrix (Fin 10) (Fin 10) ℂ) (B φ) (B φ)ᴴ (0 : Matrix (Fin 10) (Fin 10) ℂ)) := by
    intro φ θ' hsk' hph'
    apply traceAbs_reindex_eq Compact3Equiv
    ext x y
    rcases x with i | j <;> rcases y with k | l
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, Compact3Equiv, Compact3V, hamiltonian, Compact3Edge_LL]
    · change hamiltonian Compact3H θ' ⟨Compact3L i, Compact3V_mem (Sum.inl i)⟩ ⟨Compact3R l, Compact3V_mem (Sum.inr l)⟩ = B φ i l
      simp only [hamiltonian, Compact3Edge_LR, B,codedB,phaseEntry]
      split_ifs with h
      · rw [hph' i l h]
      · rfl
    · change hamiltonian Compact3H θ' ⟨Compact3R j, Compact3V_mem (Sum.inr j)⟩ ⟨Compact3L k, Compact3V_mem (Sum.inl k)⟩ = star (B φ k j)
      simp only [hamiltonian, Compact3Edge_RL, B,codedB,phaseEntry]
      split_ifs with h
      · rw [hsk' (Compact3L k) (Compact3R j), hph' k j h, Complex.star_def, ← Complex.exp_conj]; congr 1; simp
      · simp
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, Compact3Equiv, Compact3V, hamiltonian, Compact3Edge_RR]
  rw [hrew (Compact3Flux θ) (fun u v => θ u v + Compact3Gauge θ u - Compact3Gauge θ v) (fun u v => by rw [hskew v u]; ring) (fun i j h => Compact3Edge_phase θ i j h)]
  rw [hrew (fun _ => 0) (fun _ _ => 0) (fun _ _ => by ring) (fun i j _ => by simp [dotVec])]
  apply traceAbs_bipartite_le_of_det_le
  intro t ht
  have hd : ∀ φ : Fin 5 → ℝ, (Matrix.det ((1 : Matrix (Fin 10) (Fin 10) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B φ * (B φ)ᴴ))).re = evalUPR φ up (t ^ 2) := by
    intro φ
    have H := detFuel_eq_det (M := Compact3M) (φ := φ) (u := ((t ^ 2 : ℝ) : ℂ)) (A := B φ * (B φ)ᴴ)
      (fun i => ⟨_, Compact3Diag i⟩) Compact3NoDiag
      (fun i k => BBH_eq Compact3Adj Compact3Vec Compact3M Compact3Diag Compact3Off φ i k)
    rw [← H, detEq,evalUP_re]
  rw [hd (Compact3Flux θ), hd (fun _ => 0)]
  exact evalUPR_le_cert (Compact3Flux θ) up cert (t^2) (sq_nonneg t) compEq

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped BigOperators

def classShape0 : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0)}
def classShape1 : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)}
def classShape2 : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0)}
def classShape3 : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (1, 0), (2, -1), (2, 0)}

def triad : Finset (ℤ × ℤ) := {(0,0),(1,0),(0,1)}

def dirs : Finset (ℤ × ℤ) := {(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)}

def neighbors (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (S.biUnion fun c => dirs.image fun d => c+d) \ S

lemma mem_neighbors (S : Finset (ℤ × ℤ)) {a c : ℤ × ℤ}
    (ha : a∈S) (hc : c∉S) (h : cellAdj a c) : c∈neighbors S := by
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_biUnion.mpr ⟨a,ha,?_⟩,hc⟩
  apply Finset.mem_image.mpr
  have H : c-a∈dirs := by simpa [dirs,cellAdj] using h
  exact ⟨c-a,H,by abel⟩

lemma cellAdj_symm {c d : ℤ × ℤ} (h : cellAdj d c) : cellAdj c d := by
  rcases c with ⟨a,b⟩;rcases d with ⟨x,y⟩
  simp only [cellAdj,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk_sub_mk,Prod.mk.injEq] at h ⊢
  omega

lemma connected_boundary (H S : Finset (ℤ × ℤ))
    (hconn : (cellGraph.induce (H : Set (ℤ × ℤ))).Connected)
    (hSH : S⊆H) (hn : S.Nonempty) (hrest : (H\S).Nonempty) :
    ∃ c∈H\S, c∈neighbors S := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨b,hb⟩ := hrest
  have HB := Finset.mem_sdiff.mp hb
  have hr : (cellGraph.induce (H : Set (ℤ × ℤ))).Reachable ⟨a,hSH ha⟩ ⟨b,HB.1⟩ :=
    hconn.preconnected _ _
  obtain ⟨w⟩ := hr
  have go : ∀ {u v : (H : Set (ℤ × ℤ))}, (cellGraph.induce (H : Set (ℤ × ℤ))).Walk u v →
      u.1∈S → v.1∉S → ∃ x∈S, ∃ y∈H\S, cellAdj x y := by
    intro u v q hu hv
    induction q with
    | nil => exact (hv hu).elim
    | @cons u v z huv q ih =>
      by_cases h : v.1∈S
      · exact ih h hv
      · have A : cellAdj u.1 v.1 ∨ cellAdj v.1 u.1 := by
          change cellGraph.Adj u.1 v.1 at huv
          rw [cellGraph,SimpleGraph.fromRel_adj] at huv
          exact huv.2
        exact ⟨u.1,hu,v.1,Finset.mem_sdiff.mpr ⟨v.2,h⟩,A.elim id cellAdj_symm⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := go w ha HB.2
  exact ⟨y,hy,mem_neighbors S hx (Finset.mem_sdiff.mp hy).2 hxy⟩

def rawPairs : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (neighbors triad).biUnion fun c => (neighbors (insert c triad)).image fun d => (c,d)

def pairH (p : (ℤ × ℤ) × (ℤ × ℤ)) : Finset (ℤ × ℤ) := insert p.2 (insert p.1 triad)

def compactSets : Finset (Finset (ℤ × ℤ)) :=
  ((rawPairs.filter fun p => (verts (pairH p)).card ≤ 20).image pairH)

def compactLiteral : Finset (Finset (ℤ × ℤ)) := {
  {(-2, 1), (-1, 1), (0, 0), (0, 1), (1, 0)},
  {(-2, 2), (-1, 1), (0, 0), (0, 1), (1, 0)},
  {(-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)},
  {(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)},
  {(-1, 0), (0, 0), (0, 1), (1, -1), (1, 0)},
  {(-1, 0), (0, 0), (0, 1), (1, 0), (1, 1)},
  {(-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0)},
  {(-1, 1), (0, -1), (0, 0), (0, 1), (1, 0)},
  {(-1, 1), (0, 0), (0, 1), (0, 2), (1, 0)},
  {(-1, 1), (0, 0), (0, 1), (1, -1), (1, 0)},
  {(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1)},
  {(-1, 1), (0, 0), (0, 1), (1, 0), (2, -1)},
  {(-1, 1), (0, 0), (0, 1), (1, 0), (2, 0)},
  {(-1, 2), (0, 0), (0, 1), (0, 2), (1, 0)},
  {(-1, 2), (0, 0), (0, 1), (1, -1), (1, 0)},
  {(-1, 2), (0, 0), (0, 1), (1, 0), (1, 1)},
  {(0, -1), (0, 0), (0, 1), (1, -1), (1, 0)},
  {(0, -1), (0, 0), (0, 1), (1, 0), (1, 1)},
  {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0)},
  {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)},
  {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0)},
  {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1)},
  {(0, 0), (0, 1), (1, -1), (1, 0), (2, -2)},
  {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1)},
  {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0)},
  {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2)},
  {(0, 0), (0, 1), (1, 0), (1, 1), (2, -1)},
  {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)},
  {(0, 0), (0, 1), (1, 0), (1, 1), (2, 1)},
  {(0, 0), (0, 1), (1, 0), (2, -1), (2, 0)}
}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma compactSets_eq : compactSets=compactLiteral := by decide +kernel

lemma connected_five_mem_compact (H : Finset (ℤ × ℤ))
    (hconn : (cellGraph.induce (H : Set (ℤ × ℤ))).Connected)
    (hcard : H.card=5) (hv : (verts H).card≤20) (hs : triad⊆H) :
    H∈compactLiteral := by
  have ht : triad.card=3 := by decide
  have hrest : (H \ triad).Nonempty := by
    have Hc : (H \ triad).card=2 := by rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hs,hcard,ht]
    exact Finset.card_pos.mp (by omega)
  obtain ⟨c,hc,hcn⟩ := connected_boundary H triad hconn hs (by decide) hrest
  have hcH := (Finset.mem_sdiff.mp hc).1
  have hcN := (Finset.mem_sdiff.mp hc).2
  let S := insert c triad
  have hSH : S⊆H := Finset.insert_subset hcH hs
  have hS : S.card=4 := by dsimp [S];rw [Finset.card_insert_of_notMem hcN,ht]
  have hrest' : (H\S).Nonempty := by
    have Hc : (H\S).card=1 := by rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hSH,hcard,hS]
    exact Finset.card_pos.mp (by omega)
  obtain ⟨d,hd,hdn⟩ := connected_boundary H S hconn hSH (by dsimp [S];simp) hrest'
  have hdH := (Finset.mem_sdiff.mp hd).1
  have hdN := (Finset.mem_sdiff.mp hd).2
  have hT : insert d S⊆H := Finset.insert_subset hdH hSH
  have hTc : (insert d S).card=5 := by rw [Finset.card_insert_of_notMem hdN,hS]
  have E : insert d S=H := Finset.eq_of_subset_of_card_le hT (by omega)
  rw [← compactSets_eq]
  apply Finset.mem_image.mpr
  refine ⟨(c,d),Finset.mem_filter.mpr ⟨?_,?_⟩,?_⟩
  · apply Finset.mem_biUnion.mpr
    exact ⟨c,hcn,Finset.mem_image.mpr ⟨d,hdn,rfl⟩⟩
  · change (verts (insert d S)).card≤20
    rwa [E]
  · exact E

lemma verts_perm_card (fC : Equiv.Perm (ℤ × ℤ)) (fV : Equiv.Perm (ℤ × ℤ × Bool))
    (hcells : ∀ u, cellsOf (fV u)=(cellsOf u).image fC)
    (H : Finset (ℤ × ℤ)) :
    (verts (H.image fC)).card=(verts H).card := by
  have hmem : ∀ u, u∈verts H ↔ fV u∈verts (H.image fC) := by
    intro u
    simp only [verts,Finset.mem_biUnion,Finset.mem_image,mem_corners_iff]
    constructor
    · rintro ⟨c,hc,hcu⟩
      exact ⟨fC c,⟨c,hc,rfl⟩,by rw [hcells u];exact Finset.mem_image_of_mem fC hcu⟩
    · rintro ⟨_,⟨c,hc,rfl⟩,hcu⟩
      rw [hcells u] at hcu
      rcases Finset.mem_image.mp hcu with ⟨c',hc',heq⟩
      exact ⟨c,hc,by rwa [fC.injective heq] at hc'⟩
  have E : verts (H.image fC)=(verts H).image fV := by
    ext x
    obtain ⟨u,rfl⟩ := fV.surjective x
    rw [← hmem u]
    constructor
    · exact Finset.mem_image_of_mem fV
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨v,hv,heq⟩
      exact (fV.injective heq) ▸ hv
  rw [E,Finset.card_image_of_injective _ fV.injective]

set_option maxHeartbeats 4000000 in
lemma compactLiteral_bound
    (h0 : ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ, (∀ u v, θ v u = -θ u v) → traceAbs (hamiltonian classShape0 θ) ≤ traceAbs (hamiltonian classShape0 fun _ _ => 0))
    (h1 : ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ, (∀ u v, θ v u = -θ u v) → traceAbs (hamiltonian classShape1 θ) ≤ traceAbs (hamiltonian classShape1 fun _ _ => 0))
    (h2 : ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ, (∀ u v, θ v u = -θ u v) → traceAbs (hamiltonian classShape2 θ) ≤ traceAbs (hamiltonian classShape2 fun _ _ => 0))
    (h3 : ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ, (∀ u v, θ v u = -θ u v) → traceAbs (hamiltonian classShape3 θ) ≤ traceAbs (hamiltonian classShape3 fun _ _ => 0))
    (H : Finset (ℤ × ℤ)) (h : H∈compactLiteral)
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0) := by
  simp only [compactLiteral,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply bound_of_perm ((((Equiv.refl _).trans swapCell).trans flipCell).trans (transCell (0) (-1))) ((((Equiv.refl _).trans swapVert).trans flipVert).trans (transVert (0) (-1)))
      (fun u => by simp [cellsOf_flip, cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(-2, 1), (-1, 1), (0, 0), (0, 1), (1, 0)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans swapCell).trans flipCell).trans (transCell (0) (-1))) = classShape0 := by decide
    rw [E]
    exact h0
  · apply bound_of_perm (((((Equiv.refl _).trans swapCell).trans shearCell).trans flipCell).trans (transCell (0) (-1))) (((((Equiv.refl _).trans swapVert).trans shearVert).trans flipVert).trans (transVert (0) (-1)))
      (fun u => by simp [cellsOf_flip, cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(-2, 2), (-1, 1), (0, 0), (0, 1), (1, 0)} : Finset (ℤ × ℤ)).image (((((Equiv.refl _).trans swapCell).trans shearCell).trans flipCell).trans (transCell (0) (-1))) = classShape0 := by decide
    rw [E]
    exact h0
  · apply bound_of_perm (((Equiv.refl _).trans swapCell).trans (transCell (0) (1))) (((Equiv.refl _).trans swapVert).trans (transVert (0) (1)))
      (fun u => by simp [cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans swapCell).trans (transCell (0) (1))) = classShape1 := by decide
    rw [E]
    exact h1
  · apply bound_of_perm (((Equiv.refl _).trans shearCell).trans (transCell (0) (0))) (((Equiv.refl _).trans shearVert).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_shear, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans shearCell).trans (transCell (0) (0))) = classShape3 := by decide
    rw [E]
    exact h3
  · apply bound_of_perm (((Equiv.refl _).trans shearCell).trans (transCell (0) (0))) (((Equiv.refl _).trans shearVert).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_shear, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(-1, 0), (0, 0), (0, 1), (1, -1), (1, 0)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans shearCell).trans (transCell (0) (0))) = classShape2 := by decide
    rw [E]
    exact h2
  · apply bound_of_perm ((((Equiv.refl _).trans shearCell).trans swapCell).trans (transCell (0) (0))) ((((Equiv.refl _).trans shearVert).trans swapVert).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(-1, 0), (0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans shearCell).trans swapCell).trans (transCell (0) (0))) = classShape0 := by decide
    rw [E]
    exact h0
  · apply bound_of_perm (((Equiv.refl _).trans shearCell).trans (transCell (0) (0))) (((Equiv.refl _).trans shearVert).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_shear, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(-1, 1), (-1, 2), (0, 0), (0, 1), (1, 0)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans shearCell).trans (transCell (0) (0))) = classShape1 := by decide
    rw [E]
    exact h1
  · apply bound_of_perm ((((Equiv.refl _).trans swapCell).trans shearCell).trans (transCell (0) (0))) ((((Equiv.refl _).trans swapVert).trans shearVert).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(-1, 1), (0, -1), (0, 0), (0, 1), (1, 0)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans swapCell).trans shearCell).trans (transCell (0) (0))) = classShape2 := by decide
    rw [E]
    exact h2
  · apply bound_of_perm (((Equiv.refl _).trans swapCell).trans (transCell (0) (0))) (((Equiv.refl _).trans swapVert).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(-1, 1), (0, 0), (0, 1), (0, 2), (1, 0)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans swapCell).trans (transCell (0) (0))) = classShape2 := by decide
    rw [E]
    exact h2
  · apply bound_of_perm ((((Equiv.refl _).trans shearCell).trans flipCell).trans (transCell (0) (0))) ((((Equiv.refl _).trans shearVert).trans flipVert).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_flip, cellsOf_shear, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(-1, 1), (0, 0), (0, 1), (1, -1), (1, 0)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans shearCell).trans flipCell).trans (transCell (0) (0))) = classShape1 := by decide
    rw [E]
    exact h1
  · apply bound_of_perm ((((Equiv.refl _).trans swapCell).trans flipCell).trans (transCell (0) (0))) ((((Equiv.refl _).trans swapVert).trans flipVert).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_flip, cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(-1, 1), (0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans swapCell).trans flipCell).trans (transCell (0) (0))) = classShape1 := by decide
    rw [E]
    exact h1
  · apply bound_of_perm ((((Equiv.refl _).trans swapCell).trans shearCell).trans (transCell (0) (0))) ((((Equiv.refl _).trans swapVert).trans shearVert).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(-1, 1), (0, 0), (0, 1), (1, 0), (2, -1)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans swapCell).trans shearCell).trans (transCell (0) (0))) = classShape0 := by decide
    rw [E]
    exact h0
  · apply bound_of_perm (((Equiv.refl _).trans swapCell).trans (transCell (0) (0))) (((Equiv.refl _).trans swapVert).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(-1, 1), (0, 0), (0, 1), (1, 0), (2, 0)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans swapCell).trans (transCell (0) (0))) = classShape0 := by decide
    rw [E]
    exact h0
  · apply bound_of_perm (((Equiv.refl _).trans swapCell).trans (transCell (0) (0))) (((Equiv.refl _).trans swapVert).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(-1, 2), (0, 0), (0, 1), (0, 2), (1, 0)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans swapCell).trans (transCell (0) (0))) = classShape3 := by decide
    rw [E]
    exact h3
  · apply bound_of_perm (((Equiv.refl _).trans shearCell).trans (transCell (0) (0))) (((Equiv.refl _).trans shearVert).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_shear, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(-1, 2), (0, 0), (0, 1), (1, -1), (1, 0)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans shearCell).trans (transCell (0) (0))) = classShape0 := by decide
    rw [E]
    exact h0
  · apply bound_of_perm ((((Equiv.refl _).trans shearCell).trans swapCell).trans (transCell (0) (0))) ((((Equiv.refl _).trans shearVert).trans swapVert).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(-1, 2), (0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans shearCell).trans swapCell).trans (transCell (0) (0))) = classShape2 := by decide
    rw [E]
    exact h2
  · apply bound_of_perm ((Equiv.refl _).trans (transCell (0) (1))) ((Equiv.refl _).trans (transVert (0) (1)))
      (fun u => by simp [cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(0, -1), (0, 0), (0, 1), (1, -1), (1, 0)} : Finset (ℤ × ℤ)).image ((Equiv.refl _).trans (transCell (0) (1))) = classShape1 := by decide
    rw [E]
    exact h1
  · apply bound_of_perm (((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans (transCell (0) (0))) (((((Equiv.refl _).trans swapVert).trans shearVert).trans swapVert).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(0, -1), (0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)).image (((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans (transCell (0) (0))) = classShape0 := by decide
    rw [E]
    exact h0
  · apply bound_of_perm ((Equiv.refl _).trans (transCell (0) (0))) ((Equiv.refl _).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(0, 0), (0, 1), (0, 2), (1, -1), (1, 0)} : Finset (ℤ × ℤ)).image ((Equiv.refl _).trans (transCell (0) (0))) = classShape0 := by decide
    rw [E]
    exact h0
  · apply bound_of_perm ((Equiv.refl _).trans (transCell (0) (0))) ((Equiv.refl _).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)} : Finset (ℤ × ℤ)).image ((Equiv.refl _).trans (transCell (0) (0))) = classShape1 := by decide
    rw [E]
    exact h1
  · apply bound_of_perm (((Equiv.refl _).trans flipCell).trans (transCell (0) (-1))) (((Equiv.refl _).trans flipVert).trans (transVert (0) (-1)))
      (fun u => by simp [cellsOf_flip, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(0, 0), (0, 1), (1, -2), (1, -1), (1, 0)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans flipCell).trans (transCell (0) (-1))) = classShape0 := by decide
    rw [E]
    exact h0
  · apply bound_of_perm (((Equiv.refl _).trans flipCell).trans (transCell (0) (0))) (((Equiv.refl _).trans flipVert).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_flip, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans flipCell).trans (transCell (0) (0))) = classShape1 := by decide
    rw [E]
    exact h1
  · apply bound_of_perm ((((Equiv.refl _).trans shearCell).trans flipCell).trans (transCell (0) (-1))) ((((Equiv.refl _).trans shearVert).trans flipVert).trans (transVert (0) (-1)))
      (fun u => by simp [cellsOf_flip, cellsOf_shear, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -2)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans shearCell).trans flipCell).trans (transCell (0) (-1))) = classShape0 := by decide
    rw [E]
    exact h0
  · apply bound_of_perm (((Equiv.refl _).trans shearCell).trans (transCell (0) (1))) (((Equiv.refl _).trans shearVert).trans (transVert (0) (1)))
      (fun u => by simp [cellsOf_shear, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -1)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans shearCell).trans (transCell (0) (1))) = classShape1 := by decide
    rw [E]
    exact h1
  · apply bound_of_perm ((Equiv.refl _).trans (transCell (0) (0))) ((Equiv.refl _).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(0, 0), (0, 1), (1, -1), (1, 0), (2, 0)} : Finset (ℤ × ℤ)).image ((Equiv.refl _).trans (transCell (0) (0))) = classShape2 := by decide
    rw [E]
    exact h2
  · apply bound_of_perm ((((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans flipCell).trans (transCell (0) (-1))) ((((((Equiv.refl _).trans swapVert).trans shearVert).trans swapVert).trans flipVert).trans (transVert (0) (-1)))
      (fun u => by simp [cellsOf_flip, cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2)} : Finset (ℤ × ℤ)).image ((((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans flipCell).trans (transCell (0) (-1))) = classShape0 := by decide
    rw [E]
    exact h0
  · apply bound_of_perm (((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans (transCell (0) (0))) (((((Equiv.refl _).trans swapVert).trans shearVert).trans swapVert).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(0, 0), (0, 1), (1, 0), (1, 1), (2, -1)} : Finset (ℤ × ℤ)).image (((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans (transCell (0) (0))) = classShape2 := by decide
    rw [E]
    exact h2
  · apply bound_of_perm (((Equiv.refl _).trans swapCell).trans (transCell (0) (0))) (((Equiv.refl _).trans swapVert).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans swapCell).trans (transCell (0) (0))) = classShape1 := by decide
    rw [E]
    exact h1
  · apply bound_of_perm (((((Equiv.refl _).trans shearCell).trans swapCell).trans flipCell).trans (transCell (0) (-1))) (((((Equiv.refl _).trans shearVert).trans swapVert).trans flipVert).trans (transVert (0) (-1)))
      (fun u => by simp [cellsOf_flip, cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 1)} : Finset (ℤ × ℤ)).image (((((Equiv.refl _).trans shearCell).trans swapCell).trans flipCell).trans (transCell (0) (-1))) = classShape0 := by decide
    rw [E]
    exact h0
  · apply bound_of_perm ((Equiv.refl _).trans (transCell (0) (0))) ((Equiv.refl _).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(0, 0), (0, 1), (1, 0), (2, -1), (2, 0)} : Finset (ℤ × ℤ)).image ((Equiv.refl _).trans (transCell (0) (0))) = classShape3 := by decide
    rw [E]
    exact h3

end Astra2.BenzenoidFive

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy Astra2.BenzenoidFive in
theorem benzenoidFiveCompactFromShapes
    (h0 : ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ, (∀ u v, θ v u = -θ u v) → traceAbs (hamiltonian classShape0 θ) ≤ traceAbs (hamiltonian classShape0 fun _ _ => 0))
    (h1 : ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ, (∀ u v, θ v u = -θ u v) → traceAbs (hamiltonian classShape1 θ) ≤ traceAbs (hamiltonian classShape1 fun _ _ => 0))
    (h2 : ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ, (∀ u v, θ v u = -θ u v) → traceAbs (hamiltonian classShape2 θ) ≤ traceAbs (hamiltonian classShape2 fun _ _ => 0))
    (h3 : ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ, (∀ u v, θ v u = -θ u v) → traceAbs (hamiltonian classShape3 θ) ≤ traceAbs (hamiltonian classShape3 fun _ _ => 0)) : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1.H1 := by
  intro H hB hcard hvcard ⟨v, _, hthree⟩ θ hskew _
  have hsub_v : cellsOf v ⊆ H := by
    have hcv : (cellsOf v).card = 3 := by
      rcases v with ⟨a, b, s⟩; cases s <;>
        simp [cellsOf, Finset.card_insert_of_notMem]
    have hle : (cellsOf v).card ≤ (cellsOf v ∩ H).card := by omega
    exact Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle ▸ Finset.inter_subset_right
  have htrans := bound_of_perm (transCell (-v.1) (-v.2.1)) (transVert (-v.1) (-v.2.1)) (cellsOf_trans (-v.1) (-v.2.1)) H
  apply htrans _ θ hskew
  intro θ₁ hsk₁
  set H₁ := H.image (transCell (-v.1) (-v.2.1))
  have hc₁ : (cellGraph.induce (H₁ : Set (ℤ × ℤ))).Connected := cellAdj_of_perm _ (cellAdj_trans _ _) H hB.2.1
  have hcard₁ : H₁.card = 5 := by rw [Finset.card_image_of_injective _ (transCell _ _).injective]; exact hcard
  have hv₁ : (verts H₁).card≤20 := by
    have E := verts_perm_card (transCell (-v.1) (-v.2.1)) (transVert (-v.1) (-v.2.1)) (cellsOf_trans _ _) H
    exact E.symm ▸ hvcard
  have hsub₁ : cellsOf (0, 0, v.2.2) ⊆ H₁ := by
    have hv0 : transVert (-v.1) (-v.2.1) v = (0, 0, v.2.2) := by rcases v with ⟨a,b,s⟩;simp [transVert]
    rw [← hv0,cellsOf_trans]
    exact Finset.image_subset_image hsub_v
  cases hs : v.2.2
  · rw [hs] at hsub₁
    apply bound_of_perm flipCell flipVert cellsOf_flip H₁ _ θ₁ hsk₁
    intro θ₂ hsk₂
    apply compactLiteral_bound h0 h1 h2 h3 _ _ θ₂ hsk₂
    apply connected_five_mem_compact _ (cellAdj_of_perm _ cellAdj_flip H₁ hc₁)
    · rw [Finset.card_image_of_injective _ flipCell.injective]; exact hcard₁
    · rw [verts_perm_card flipCell flipVert cellsOf_flip];exact hv₁
    · have E : triad = (cellsOf (0,0,false)).image flipCell := by decide
      rw [E];exact Finset.image_subset_image hsub₁
  · rw [hs] at hsub₁
    have E : triad = cellsOf (0,0,true) := by decide
    exact compactLiteral_bound h0 h1 h2 h3 H₁ (connected_five_mem_compact H₁ hc₁ hcard₁ hv₁ (E ▸ hsub₁)) θ₁ hsk₁


namespace Astra2.BenzenoidFive

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy

theorem Compact0ActualBound
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian Compact0H θ) ≤ traceAbs (hamiltonian Compact0H fun _ _ => 0) := by
  apply Compact0BoundFromPolys GapCase0UP GapCase0Cert _ GapCase0CompEq θ hskew
  have hm : Compact0M = Case0M := rfl
  have hu : Case0UP = GapCase0UP := rfl
  rw [hm, ← hu]
  exact Case0DetEq

theorem Compact1ActualBound
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian Compact1H θ) ≤ traceAbs (hamiltonian Compact1H fun _ _ => 0) := by
  apply Compact1BoundFromPolys GapCase1UP GapCase1Cert _ GapCase1CompEq θ hskew
  have hm : Compact1M = Case1M := rfl
  have hu : Case1UP = GapCase1UP := rfl
  rw [hm, ← hu]
  exact Case1DetEq

theorem Compact2ActualBound
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian Compact2H θ) ≤ traceAbs (hamiltonian Compact2H fun _ _ => 0) := by
  apply Compact2BoundFromPolys GapCase2UP GapCase2Cert _ GapCase2CompEq θ hskew
  have hm : Compact2M = Case2M := rfl
  have hu : Case2UP = GapCase2UP := rfl
  rw [hm, ← hu]
  exact Case2DetEq

theorem Compact3ActualBound
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian Compact3H θ) ≤ traceAbs (hamiltonian Compact3H fun _ _ => 0) := by
  apply Compact3BoundFromPolys GapCase3UP GapCase3Cert _ GapCase3CompEq θ hskew
  have hm : Compact3M = Case3M := rfl
  have hu : Case3UP = GapCase3UP := rfl
  rw [hm, ← hu]
  exact Case3DetEq

end Astra2.BenzenoidFive

open Astra2.BenzenoidFive in
theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1.H1 := by
  exact benzenoidFiveCompactFromShapes Compact0ActualBound Compact1ActualBound
    Compact2ActualBound Compact3ActualBound
