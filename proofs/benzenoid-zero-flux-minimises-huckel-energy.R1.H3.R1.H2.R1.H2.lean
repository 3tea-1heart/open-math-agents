import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1
import Mathlib

/-!
# Outer pericondensed benzenoids of five cells, registered case H2

Credit: @nlhoahiep (problem), @yhay81 (four-cell analytic, lattice, and sparse
determinant method, adapted from the merged proof fd23e019309a3c76add4d9cdb9d6c917a3dc7569),
@damred (this five-cell proof).

Two adjacent cells extend a normalized triply incident lattice vertex to every
connected five-cell set. Vertex-cardinality and leaf-cell count are preserved
by lattice symmetry. The applicable outer placements map to three graph types.
Spanning-tree gauge leaves five independent chord phases. Actual Gram determinants
are certified by sparse kernel-checked Laplace DAGs and explicit raw integer
Laurent polynomial compensation using the two-angle cosine gap inequality.
Coulson's integral then compares the actual trace absolute energies.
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

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy

def outerDirs : Finset (ℤ × ℤ) := {(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)}

def leafNeighbors (H : Finset (ℤ × ℤ)) (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  H ∩ ({(c.1+1,c.2),(c.1,c.2+1),(c.1-1,c.2+1),(c.1-1,c.2),(c.1,c.2-1),(c.1+1,c.2-1)} : Finset (ℤ × ℤ))

def leafCount (H : Finset (ℤ × ℤ)) : ℕ :=
  (H.filter fun c => (leafNeighbors H c).card = 1).card

lemma leafNeighbors_eq_filter (H : Finset (ℤ × ℤ)) (c : ℤ × ℤ) :
    leafNeighbors H c = H.filter (fun d => d-c ∈ outerDirs) := by
  ext d
  simp only [leafNeighbors,Finset.mem_inter,Finset.mem_filter]
  constructor
  · rintro ⟨hd,h⟩
    refine ⟨hd,?_⟩
    rcases c with ⟨a,b⟩; rcases d with ⟨x,y⟩
    simp only [outerDirs,Finset.mem_insert,Finset.mem_singleton,Prod.mk_sub_mk,Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨hd,h⟩
    refine ⟨hd,?_⟩
    rcases c with ⟨a,b⟩; rcases d with ⟨x,y⟩
    simp only [outerDirs,Finset.mem_insert,Finset.mem_singleton,Prod.mk_sub_mk,Prod.mk.injEq] at h ⊢
    omega

lemma leafNeighbors_perm (f : Equiv.Perm (ℤ × ℤ))
    (hf : ∀ c d, cellAdj (f c) (f d) ↔ cellAdj c d)
    (H : Finset (ℤ × ℤ)) (c : ℤ × ℤ) :
    leafNeighbors (H.image f) (f c) = (leafNeighbors H c).image f := by
  have E : ∀ c d, f d-f c ∈ outerDirs ↔ d-c ∈ outerDirs := by
    intro c d
    simpa [outerDirs,cellAdj] using hf c d
  rw [leafNeighbors_eq_filter,leafNeighbors_eq_filter]
  ext z
  obtain ⟨d,rfl⟩ := f.surjective z
  simp [Finset.mem_image,E,f.injective.eq_iff]

lemma leafCount_perm (f : Equiv.Perm (ℤ × ℤ))
    (hf : ∀ c d, cellAdj (f c) (f d) ↔ cellAdj c d)
    (H : Finset (ℤ × ℤ)) : leafCount (H.image f) = leafCount H := by
  have E : ∀ c, (leafNeighbors (H.image f) (f c)).card = (leafNeighbors H c).card := by
    intro c
    rw [leafNeighbors_perm f hf, Finset.card_image_of_injective _ f.injective]
  have F : (H.image f).filter (fun c => (leafNeighbors (H.image f) c).card = 1) =
      (H.filter (fun c => (leafNeighbors H c).card = 1)).image f := by
    ext z
    obtain ⟨d,rfl⟩ := f.surjective z
    simp [Finset.mem_image,E,f.injective.eq_iff]
  unfold leafCount
  rw [F,Finset.card_image_of_injective _ f.injective]

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

def OuterGap0Row0 : LPoly := [(1, (0, 0, 0, 0, 0))]
def OuterGap0CertRow0 : CertRow := ([], [])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap0CompRow0 :
    normGapLP OuterGap0Row0 = normGapLP (compLP OuterGap0CertRow0.1 OuterGap0CertRow0.2) := by decide +kernel

def OuterGap0Row1 : LPoly := [(25, (0, 0, 0, 0, 0))]
def OuterGap0CertRow1 : CertRow := ([], [])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap0CompRow1 :
    normGapLP OuterGap0Row1 = normGapLP (compLP OuterGap0CertRow1.1 OuterGap0CertRow1.2) := by decide +kernel

def OuterGap0Row2 : LPoly := [(263, (0, 0, 0, 0, 0))]
def OuterGap0CertRow2 : CertRow := ([], [])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap0CompRow2 :
    normGapLP OuterGap0Row2 = normGapLP (compLP OuterGap0CertRow2.1 OuterGap0CertRow2.2) := by decide +kernel

def OuterGap0Row3 : LPoly := [(1, (-1, 0, 0, 0, 0)), (1, (-1, 0, 0, 0, 1)), (1, (0, -1, 0, 0, 0)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (1520, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0)), (1, (0, 1, 0, 0, 0)), (1, (1, 0, 0, 0, -1)), (1, (1, 0, 0, 0, 0))]
def OuterGap0CertRow3 : CertRow := ([], [(2, (1, 0, 0, 0, -1)), (2, (0, 0, 0, -1, 0)), (2, (0, 0, -1, 0, 0)), (2, (0, -1, 0, 0, 0)), (2, (-1, 0, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap0CompRow3 :
    normGapLP OuterGap0Row3 = normGapLP (compLP OuterGap0CertRow3.1 OuterGap0CertRow3.2) := by decide +kernel

def OuterGap0Row4 : LPoly := [(16, (-1, 0, 0, 0, 0)), (16, (-1, 0, 0, 0, 1)), (14, (0, -1, 0, 0, 0)), (15, (0, 0, -1, 0, 0)), (17, (0, 0, 0, -1, 0)), (5285, (0, 0, 0, 0, 0)), (17, (0, 0, 0, 1, 0)), (15, (0, 0, 1, 0, 0)), (14, (0, 1, 0, 0, 0)), (16, (1, 0, 0, 0, -1)), (16, (1, 0, 0, 0, 0))]
def OuterGap0CertRow4 : CertRow := ([], [(32, (1, 0, 0, 0, -1)), (34, (0, 0, 0, -1, 0)), (30, (0, 0, -1, 0, 0)), (28, (0, -1, 0, 0, 0)), (32, (-1, 0, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap0CompRow4 :
    normGapLP OuterGap0Row4 = normGapLP (compLP OuterGap0CertRow4.1 OuterGap0CertRow4.2) := by decide +kernel

def OuterGap0Row5 : LPoly := [(1, (-1, -1, 0, 0, 0)), (99, (-1, 0, 0, 0, 0)), (100, (-1, 0, 0, 0, 1)), (1, (-1, 1, 0, 0, 1)), (1, (0, -1, -1, 0, 0)), (76, (0, -1, 0, 0, 0)), (1, (0, 0, -1, -1, 0)), (87, (0, 0, -1, 0, 0)), (111, (0, 0, 0, -1, 0)), (1, (0, 0, 0, 0, -1)), (11378, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 1)), (111, (0, 0, 0, 1, 0)), (87, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0)), (76, (0, 1, 0, 0, 0)), (1, (0, 1, 1, 0, 0)), (1, (1, -1, 0, 0, -1)), (100, (1, 0, 0, 0, -1)), (99, (1, 0, 0, 0, 0)), (1, (1, 1, 0, 0, 0))]
def OuterGap0CertRow5 : CertRow := ([], [(200, (1, 0, 0, 0, -1)), (222, (0, 0, 0, -1, 0)), (174, (0, 0, -1, 0, 0)), (2, (0, 0, -1, -1, 0)), (152, (0, -1, 0, 0, 0)), (2, (1, -1, 0, 0, -1)), (2, (0, -1, -1, 0, 0)), (198, (-1, 0, 0, 0, 0)), (2, (0, 0, 0, 0, -1)), (2, (-1, -1, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap0CompRow5 :
    normGapLP OuterGap0Row5 = normGapLP (compLP OuterGap0CertRow5.1 OuterGap0CertRow5.2) := by decide +kernel

def OuterGap0Row6 : LPoly := [(10, (-1, -1, 0, 0, 0)), (1, (-1, 0, -1, 0, 0)), (1, (-1, 0, -1, 0, 1)), (1, (-1, 0, 0, -1, 0)), (1, (-1, 0, 0, -1, 1)), (301, (-1, 0, 0, 0, 0)), (311, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 0)), (1, (-1, 0, 0, 1, 1)), (1, (-1, 0, 1, 0, 0)), (1, (-1, 0, 1, 0, 1)), (10, (-1, 1, 0, 0, 1)), (9, (0, -1, -1, 0, 0)), (1, (0, -1, 0, -1, 0)), (-1, (0, -1, 0, 0, -1)), (203, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, 0)), (12, (0, 0, -1, -1, 0)), (249, (0, 0, -1, 0, 0)), (353, (0, 0, 0, -1, 0)), (12, (0, 0, 0, 0, -1)), (15041, (0, 0, 0, 0, 0)), (12, (0, 0, 0, 0, 1)), (353, (0, 0, 0, 1, 0)), (249, (0, 0, 1, 0, 0)), (12, (0, 0, 1, 1, 0)), (1, (0, 1, 0, -1, 0)), (203, (0, 1, 0, 0, 0)), (-1, (0, 1, 0, 0, 1)), (1, (0, 1, 0, 1, 0)), (9, (0, 1, 1, 0, 0)), (10, (1, -1, 0, 0, -1)), (1, (1, 0, -1, 0, -1)), (1, (1, 0, -1, 0, 0)), (1, (1, 0, 0, -1, -1)), (1, (1, 0, 0, -1, 0)), (311, (1, 0, 0, 0, -1)), (301, (1, 0, 0, 0, 0)), (1, (1, 0, 0, 1, -1)), (1, (1, 0, 0, 1, 0)), (1, (1, 0, 1, 0, -1)), (1, (1, 0, 1, 0, 0)), (10, (1, 1, 0, 0, 0))]
def OuterGap0CertRow6 : CertRow := ([(2, (1, 0, 0, 0, -1), (-1, -1, 0, 0, 0))], [(618, (1, 0, 0, 0, -1)), (2, (-1, 0, 0, -1, 1)), (706, (0, 0, 0, -1, 0)), (2, (1, 0, 0, -1, -1)), (2, (-1, 0, -1, 0, 1)), (498, (0, 0, -1, 0, 0)), (2, (1, 0, -1, 0, -1)), (24, (0, 0, -1, -1, 0)), (2, (0, -1, 0, 1, 0)), (406, (0, -1, 0, 0, 0)), (20, (1, -1, 0, 0, -1)), (2, (0, -1, 0, -1, 0)), (18, (0, -1, -1, 0, 0)), (2, (-1, 0, 1, 0, 0)), (2, (-1, 0, 0, 1, 0)), (602, (-1, 0, 0, 0, 0)), (24, (0, 0, 0, 0, -1)), (2, (-1, 0, 0, -1, 0)), (2, (-1, 0, -1, 0, 0)), (16, (-1, -1, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap0CompRow6 :
    normGapLP OuterGap0Row6 = normGapLP (compLP OuterGap0CertRow6.1 OuterGap0CertRow6.2) := by decide +kernel

def OuterGap0Row7 : LPoly := [(1, (-1, -1, -1, 0, 0)), (34, (-1, -1, 0, 0, 0)), (6, (-1, 0, -1, 0, 0)), (7, (-1, 0, -1, 0, 1)), (8, (-1, 0, 0, -1, 0)), (8, (-1, 0, 0, -1, 1)), (471, (-1, 0, 0, 0, 0)), (506, (-1, 0, 0, 0, 1)), (8, (-1, 0, 0, 1, 0)), (8, (-1, 0, 0, 1, 1)), (6, (-1, 0, 1, 0, 0)), (7, (-1, 0, 1, 0, 1)), (34, (-1, 1, 0, 0, 1)), (1, (-1, 1, 1, 0, 1)), (1, (0, -1, -1, -1, 0)), (29, (0, -1, -1, 0, 0)), (6, (0, -1, 0, -1, 0)), (-8, (0, -1, 0, 0, -1)), (279, (0, -1, 0, 0, 0)), (6, (0, -1, 0, 1, 0)), (50, (0, 0, -1, -1, 0)), (369, (0, 0, -1, 0, 0)), (571, (0, 0, 0, -1, 0)), (50, (0, 0, 0, 0, -1)), (11701, (0, 0, 0, 0, 0)), (50, (0, 0, 0, 0, 1)), (571, (0, 0, 0, 1, 0)), (369, (0, 0, 1, 0, 0)), (50, (0, 0, 1, 1, 0)), (6, (0, 1, 0, -1, 0)), (279, (0, 1, 0, 0, 0)), (-8, (0, 1, 0, 0, 1)), (6, (0, 1, 0, 1, 0)), (29, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 1, 0)), (1, (1, -1, -1, 0, -1)), (34, (1, -1, 0, 0, -1)), (7, (1, 0, -1, 0, -1)), (6, (1, 0, -1, 0, 0)), (8, (1, 0, 0, -1, -1)), (8, (1, 0, 0, -1, 0)), (506, (1, 0, 0, 0, -1)), (471, (1, 0, 0, 0, 0)), (8, (1, 0, 0, 1, -1)), (8, (1, 0, 0, 1, 0)), (7, (1, 0, 1, 0, -1)), (6, (1, 0, 1, 0, 0)), (34, (1, 1, 0, 0, 0)), (1, (1, 1, 1, 0, 0))]
def OuterGap0CertRow7 : CertRow := ([(16, (1, 0, 0, 0, -1), (-1, -1, 0, 0, 0))], [(980, (1, 0, 0, 0, -1)), (16, (-1, 0, 0, -1, 1)), (1142, (0, 0, 0, -1, 0)), (16, (1, 0, 0, -1, -1)), (14, (-1, 0, -1, 0, 1)), (738, (0, 0, -1, 0, 0)), (14, (1, 0, -1, 0, -1)), (100, (0, 0, -1, -1, 0)), (12, (0, -1, 0, 1, 0)), (558, (0, -1, 0, 0, 0)), (68, (1, -1, 0, 0, -1)), (12, (0, -1, 0, -1, 0)), (58, (0, -1, -1, 0, 0)), (2, (1, -1, -1, 0, -1)), (2, (0, -1, -1, -1, 0)), (12, (-1, 0, 1, 0, 0)), (16, (-1, 0, 0, 1, 0)), (942, (-1, 0, 0, 0, 0)), (100, (0, 0, 0, 0, -1)), (16, (-1, 0, 0, -1, 0)), (12, (-1, 0, -1, 0, 0)), (36, (-1, -1, 0, 0, 0)), (2, (-1, -1, -1, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap0CompRow7 :
    normGapLP OuterGap0Row7 = normGapLP (compLP OuterGap0CertRow7.1 OuterGap0CertRow7.2) := by decide +kernel

def OuterGap0Row8 : LPoly := [(5, (-1, -1, -1, 0, 0)), (1, (-1, -1, 0, -1, 0)), (47, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 1, 0)), (1, (-1, 0, -1, -1, 0)), (1, (-1, 0, -1, -1, 1)), (11, (-1, 0, -1, 0, 0)), (16, (-1, 0, -1, 0, 1)), (19, (-1, 0, 0, -1, 0)), (20, (-1, 0, 0, -1, 1)), (361, (-1, 0, 0, 0, 0)), (413, (-1, 0, 0, 0, 1)), (19, (-1, 0, 0, 1, 0)), (20, (-1, 0, 0, 1, 1)), (11, (-1, 0, 1, 0, 0)), (16, (-1, 0, 1, 0, 1)), (1, (-1, 0, 1, 1, 0)), (1, (-1, 0, 1, 1, 1)), (1, (-1, 1, 0, -1, 1)), (47, (-1, 1, 0, 0, 1)), (1, (-1, 1, 0, 1, 1)), (5, (-1, 1, 1, 0, 1)), (6, (0, -1, -1, -1, 0)), (-1, (0, -1, -1, 0, -1)), (40, (0, -1, -1, 0, 0)), (10, (0, -1, 0, -1, 0)), (-18, (0, -1, 0, 0, -1)), (188, (0, -1, 0, 0, 0)), (10, (0, -1, 0, 1, 0)), (87, (0, 0, -1, -1, 0)), (1, (0, 0, -1, 0, -1)), (271, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 0, 1)), (1, (0, 0, 0, -1, -1)), (446, (0, 0, 0, -1, 0)), (1, (0, 0, 0, -1, 1)), (86, (0, 0, 0, 0, -1)), (4909, (0, 0, 0, 0, 0)), (86, (0, 0, 0, 0, 1)), (1, (0, 0, 0, 1, -1)), (446, (0, 0, 0, 1, 0)), (1, (0, 0, 0, 1, 1)), (1, (0, 0, 1, 0, -1)), (271, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 0, 1)), (87, (0, 0, 1, 1, 0)), (10, (0, 1, 0, -1, 0)), (188, (0, 1, 0, 0, 0)), (-18, (0, 1, 0, 0, 1)), (10, (0, 1, 0, 1, 0)), (40, (0, 1, 1, 0, 0)), (-1, (0, 1, 1, 0, 1)), (6, (0, 1, 1, 1, 0)), (5, (1, -1, -1, 0, -1)), (1, (1, -1, 0, -1, -1)), (47, (1, -1, 0, 0, -1)), (1, (1, -1, 0, 1, -1)), (1, (1, 0, -1, -1, -1)), (1, (1, 0, -1, -1, 0)), (16, (1, 0, -1, 0, -1)), (11, (1, 0, -1, 0, 0)), (20, (1, 0, 0, -1, -1)), (19, (1, 0, 0, -1, 0)), (413, (1, 0, 0, 0, -1)), (361, (1, 0, 0, 0, 0)), (20, (1, 0, 0, 1, -1)), (19, (1, 0, 0, 1, 0)), (16, (1, 0, 1, 0, -1)), (11, (1, 0, 1, 0, 0)), (1, (1, 0, 1, 1, -1)), (1, (1, 0, 1, 1, 0)), (1, (1, 1, 0, -1, 0)), (47, (1, 1, 0, 0, 0)), (1, (1, 1, 0, 1, 0)), (5, (1, 1, 1, 0, 0))]
def OuterGap0CertRow8 : CertRow := ([(36, (1, 0, 0, 0, -1), (-1, -1, 0, 0, 0)), (2, (1, 0, -1, 0, -1), (-1, -1, 0, 0, 0))], [(754, (1, 0, 0, 0, -1)), (40, (-1, 0, 0, -1, 1)), (892, (0, 0, 0, -1, 0)), (40, (1, 0, 0, -1, -1)), (32, (-1, 0, -1, 0, 1)), (542, (0, 0, -1, 0, 0)), (28, (1, 0, -1, 0, -1)), (2, (-1, 0, -1, -1, 1)), (174, (0, 0, -1, -1, 0)), (2, (1, 0, -1, -1, -1)), (20, (0, -1, 0, 1, 0)), (2, (1, -1, 0, 1, -1)), (376, (0, -1, 0, 0, 0)), (94, (1, -1, 0, 0, -1)), (20, (0, -1, 0, -1, 0)), (2, (1, -1, 0, -1, -1)), (80, (0, -1, -1, 0, 0)), (10, (1, -1, -1, 0, -1)), (12, (0, -1, -1, -1, 0)), (2, (-1, 0, 1, 1, 0)), (22, (-1, 0, 1, 0, 0)), (2, (0, 0, 1, 0, -1)), (38, (-1, 0, 0, 1, 0)), (2, (0, 0, 0, 1, -1)), (722, (-1, 0, 0, 0, 0)), (172, (0, 0, 0, 0, -1)), (38, (-1, 0, 0, -1, 0)), (2, (0, 0, 0, -1, -1)), (22, (-1, 0, -1, 0, 0)), (2, (0, 0, -1, 0, -1)), (2, (-1, 0, -1, -1, 0)), (2, (-1, -1, 0, 1, 0)), (18, (-1, -1, 0, 0, 0)), (2, (-1, -1, 0, -1, 0)), (10, (-1, -1, -1, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap0CompRow8 :
    normGapLP OuterGap0Row8 = normGapLP (compLP OuterGap0CertRow8.1 OuterGap0CertRow8.2) := by decide +kernel

def OuterGap0Row9 : LPoly := [(1, (-1, -1, -1, -1, 0)), (7, (-1, -1, -1, 0, 0)), (2, (-1, -1, 0, -1, 0)), (23, (-1, -1, 0, 0, 0)), (2, (-1, -1, 0, 1, 0)), (3, (-1, 0, -1, -1, 0)), (4, (-1, 0, -1, -1, 1)), (6, (-1, 0, -1, 0, 0)), (13, (-1, 0, -1, 0, 1)), (14, (-1, 0, 0, -1, 0)), (17, (-1, 0, 0, -1, 1)), (117, (-1, 0, 0, 0, 0)), (147, (-1, 0, 0, 0, 1)), (14, (-1, 0, 0, 1, 0)), (17, (-1, 0, 0, 1, 1)), (6, (-1, 0, 1, 0, 0)), (13, (-1, 0, 1, 0, 1)), (3, (-1, 0, 1, 1, 0)), (4, (-1, 0, 1, 1, 1)), (2, (-1, 1, 0, -1, 1)), (23, (-1, 1, 0, 0, 1)), (2, (-1, 1, 0, 1, 1)), (7, (-1, 1, 1, 0, 1)), (1, (-1, 1, 1, 1, 1)), (10, (0, -1, -1, -1, 0)), (-3, (0, -1, -1, 0, -1)), (22, (0, -1, -1, 0, 0)), (-1, (0, -1, 0, -1, -1)), (4, (0, -1, 0, -1, 0)), (-11, (0, -1, 0, 0, -1)), (54, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 1, -1)), (4, (0, -1, 0, 1, 0)), (58, (0, 0, -1, -1, 0)), (3, (0, 0, -1, 0, -1)), (88, (0, 0, -1, 0, 0)), (3, (0, 0, -1, 0, 1)), (4, (0, 0, 0, -1, -1)), (144, (0, 0, 0, -1, 0)), (4, (0, 0, 0, -1, 1)), (55, (0, 0, 0, 0, -1)), (936, (0, 0, 0, 0, 0)), (55, (0, 0, 0, 0, 1)), (4, (0, 0, 0, 1, -1)), (144, (0, 0, 0, 1, 0)), (4, (0, 0, 0, 1, 1)), (3, (0, 0, 1, 0, -1)), (88, (0, 0, 1, 0, 0)), (3, (0, 0, 1, 0, 1)), (58, (0, 0, 1, 1, 0)), (4, (0, 1, 0, -1, 0)), (-1, (0, 1, 0, -1, 1)), (54, (0, 1, 0, 0, 0)), (-11, (0, 1, 0, 0, 1)), (4, (0, 1, 0, 1, 0)), (-1, (0, 1, 0, 1, 1)), (22, (0, 1, 1, 0, 0)), (-3, (0, 1, 1, 0, 1)), (10, (0, 1, 1, 1, 0)), (1, (1, -1, -1, -1, -1)), (7, (1, -1, -1, 0, -1)), (2, (1, -1, 0, -1, -1)), (23, (1, -1, 0, 0, -1)), (2, (1, -1, 0, 1, -1)), (4, (1, 0, -1, -1, -1)), (3, (1, 0, -1, -1, 0)), (13, (1, 0, -1, 0, -1)), (6, (1, 0, -1, 0, 0)), (17, (1, 0, 0, -1, -1)), (14, (1, 0, 0, -1, 0)), (147, (1, 0, 0, 0, -1)), (117, (1, 0, 0, 0, 0)), (17, (1, 0, 0, 1, -1)), (14, (1, 0, 0, 1, 0)), (13, (1, 0, 1, 0, -1)), (6, (1, 0, 1, 0, 0)), (4, (1, 0, 1, 1, -1)), (3, (1, 0, 1, 1, 0)), (2, (1, 1, 0, -1, 0)), (23, (1, 1, 0, 0, 0)), (2, (1, 1, 0, 1, 0)), (7, (1, 1, 1, 0, 0)), (1, (1, 1, 1, 1, 0))]
def OuterGap0CertRow9 : CertRow := ([(2, (1, -1, 0, 0, -1), (-1, 0, 0, 1, 0)), (20, (1, 0, 0, 0, -1), (-1, -1, 0, 0, 0)), (2, (1, -1, 0, -1, -1), (-1, 0, 0, 1, 0)), (2, (0, -1, -1, -1, 0), (0, 0, 1, 0, -1)), (6, (0, -1, -1, 0, 0), (0, 0, 0, 0, -1))], [(254, (1, 0, 0, 0, -1)), (34, (-1, 0, 0, -1, 1)), (288, (0, 0, 0, -1, 0)), (34, (1, 0, 0, -1, -1)), (26, (-1, 0, -1, 0, 1)), (176, (0, 0, -1, 0, 0)), (26, (1, 0, -1, 0, -1)), (8, (-1, 0, -1, -1, 1)), (116, (0, 0, -1, -1, 0)), (8, (1, 0, -1, -1, -1)), (8, (0, -1, 0, 1, 0)), (4, (1, -1, 0, 1, -1)), (108, (0, -1, 0, 0, 0)), (42, (1, -1, 0, 0, -1)), (8, (0, -1, 0, -1, 0)), (32, (0, -1, -1, 0, 0)), (14, (1, -1, -1, 0, -1)), (16, (0, -1, -1, -1, 0)), (2, (1, -1, -1, -1, -1)), (6, (-1, 0, 1, 1, 0)), (12, (-1, 0, 1, 0, 0)), (2, (0, 0, 1, 0, -1)), (20, (-1, 0, 0, 1, 0)), (8, (0, 0, 0, 1, -1)), (234, (-1, 0, 0, 0, 0)), (98, (0, 0, 0, 0, -1)), (28, (-1, 0, 0, -1, 0)), (8, (0, 0, 0, -1, -1)), (12, (-1, 0, -1, 0, 0)), (6, (0, 0, -1, 0, -1)), (6, (-1, 0, -1, -1, 0)), (4, (-1, -1, 0, 1, 0)), (6, (-1, -1, 0, 0, 0)), (4, (-1, -1, 0, -1, 0)), (14, (-1, -1, -1, 0, 0)), (2, (-1, -1, -1, -1, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap0CompRow9 :
    normGapLP OuterGap0Row9 = normGapLP (compLP OuterGap0CertRow9.1 OuterGap0CertRow9.2) := by decide +kernel

def OuterGap0Row10 : LPoly := [(2, (-1, -1, -1, -1, 0)), (2, (-1, -1, -1, 0, 0)), (2, (-1, -1, 0, 0, 0)), (1, (-1, 0, -1, -1, 0)), (3, (-1, 0, -1, -1, 1)), (1, (-1, 0, -1, 0, 0)), (3, (-1, 0, -1, 0, 1)), (2, (-1, 0, 0, -1, 0)), (4, (-1, 0, 0, -1, 1)), (11, (-1, 0, 0, 0, 0)), (15, (-1, 0, 0, 0, 1)), (2, (-1, 0, 0, 1, 0)), (4, (-1, 0, 0, 1, 1)), (1, (-1, 0, 1, 0, 0)), (3, (-1, 0, 1, 0, 1)), (1, (-1, 0, 1, 1, 0)), (3, (-1, 0, 1, 1, 1)), (2, (-1, 1, 0, 0, 1)), (2, (-1, 1, 1, 0, 1)), (2, (-1, 1, 1, 1, 1)), (-1, (0, -1, -1, -1, -1)), (4, (0, -1, -1, -1, 0)), (-1, (0, -1, -1, 0, -1)), (4, (0, -1, -1, 0, 0)), (-1, (0, -1, 0, 0, -1)), (4, (0, -1, 0, 0, 0)), (1, (0, 0, -1, -1, -1)), (10, (0, 0, -1, -1, 0)), (1, (0, 0, -1, -1, 1)), (1, (0, 0, -1, 0, -1)), (10, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 0, 1)), (2, (0, 0, 0, -1, -1)), (13, (0, 0, 0, -1, 0)), (2, (0, 0, 0, -1, 1)), (9, (0, 0, 0, 0, -1)), (55, (0, 0, 0, 0, 0)), (9, (0, 0, 0, 0, 1)), (2, (0, 0, 0, 1, -1)), (13, (0, 0, 0, 1, 0)), (2, (0, 0, 0, 1, 1)), (1, (0, 0, 1, 0, -1)), (10, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 0, 1)), (1, (0, 0, 1, 1, -1)), (10, (0, 0, 1, 1, 0)), (1, (0, 0, 1, 1, 1)), (4, (0, 1, 0, 0, 0)), (-1, (0, 1, 0, 0, 1)), (4, (0, 1, 1, 0, 0)), (-1, (0, 1, 1, 0, 1)), (4, (0, 1, 1, 1, 0)), (-1, (0, 1, 1, 1, 1)), (2, (1, -1, -1, -1, -1)), (2, (1, -1, -1, 0, -1)), (2, (1, -1, 0, 0, -1)), (3, (1, 0, -1, -1, -1)), (1, (1, 0, -1, -1, 0)), (3, (1, 0, -1, 0, -1)), (1, (1, 0, -1, 0, 0)), (4, (1, 0, 0, -1, -1)), (2, (1, 0, 0, -1, 0)), (15, (1, 0, 0, 0, -1)), (11, (1, 0, 0, 0, 0)), (4, (1, 0, 0, 1, -1)), (2, (1, 0, 0, 1, 0)), (3, (1, 0, 1, 0, -1)), (1, (1, 0, 1, 0, 0)), (3, (1, 0, 1, 1, -1)), (1, (1, 0, 1, 1, 0)), (2, (1, 1, 0, 0, 0)), (2, (1, 1, 1, 0, 0)), (2, (1, 1, 1, 1, 0))]
def OuterGap0CertRow10 : CertRow := ([(2, (1, 0, 1, 0, -1), (-1, -1, -1, 0, 0)), (2, (0, -1, -1, 0, 0), (0, 0, 0, 0, -1)), (2, (1, -1, -1, 0, -1), (-1, 0, 0, -1, 0))], [(30, (1, 0, 0, 0, -1)), (8, (-1, 0, 0, -1, 1)), (26, (0, 0, 0, -1, 0)), (8, (1, 0, 0, -1, -1)), (2, (-1, 0, -1, 0, 1)), (20, (0, 0, -1, 0, 0)), (6, (1, 0, -1, 0, -1)), (6, (-1, 0, -1, -1, 1)), (20, (0, 0, -1, -1, 0)), (6, (1, 0, -1, -1, -1)), (8, (0, -1, 0, 0, 0)), (4, (1, -1, 0, 0, -1)), (4, (0, -1, -1, 0, 0)), (8, (0, -1, -1, -1, 0)), (4, (1, -1, -1, -1, -1)), (2, (-1, 0, 1, 1, 0)), (2, (0, 0, 1, 1, -1)), (2, (-1, 0, 1, 0, 0)), (2, (0, 0, 1, 0, -1)), (4, (-1, 0, 0, 1, 0)), (4, (0, 0, 0, 1, -1)), (22, (-1, 0, 0, 0, 0)), (14, (0, 0, 0, 0, -1)), (4, (0, 0, 0, -1, -1)), (2, (-1, 0, -1, 0, 0)), (2, (0, 0, -1, 0, -1)), (2, (-1, 0, -1, -1, 0)), (2, (0, 0, -1, -1, -1)), (4, (-1, -1, 0, 0, 0)), (4, (-1, -1, -1, -1, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap0CompRow10 :
    normGapLP OuterGap0Row10 = normGapLP (compLP OuterGap0CertRow10.1 OuterGap0CertRow10.2) := by decide +kernel

def OuterGap0UP : UPoly := [(0, OuterGap0Row0), (1, OuterGap0Row1), (2, OuterGap0Row2), (3, OuterGap0Row3), (4, OuterGap0Row4), (5, OuterGap0Row5), (6, OuterGap0Row6), (7, OuterGap0Row7), (8, OuterGap0Row8), (9, OuterGap0Row9), (10, OuterGap0Row10)]
def OuterGap0Cert : List CertRow := [OuterGap0CertRow0, OuterGap0CertRow1, OuterGap0CertRow2, OuterGap0CertRow3, OuterGap0CertRow4, OuterGap0CertRow5, OuterGap0CertRow6, OuterGap0CertRow7, OuterGap0CertRow8, OuterGap0CertRow9, OuterGap0CertRow10]

lemma OuterGap0CompEq : normUP OuterGap0UP = normCert OuterGap0Cert := by
  change [normGapLP OuterGap0Row0, normGapLP OuterGap0Row1, normGapLP OuterGap0Row2, normGapLP OuterGap0Row3, normGapLP OuterGap0Row4, normGapLP OuterGap0Row5, normGapLP OuterGap0Row6, normGapLP OuterGap0Row7, normGapLP OuterGap0Row8, normGapLP OuterGap0Row9, normGapLP OuterGap0Row10] =
    [normGapLP (compLP OuterGap0CertRow0.1 OuterGap0CertRow0.2), normGapLP (compLP OuterGap0CertRow1.1 OuterGap0CertRow1.2), normGapLP (compLP OuterGap0CertRow2.1 OuterGap0CertRow2.2), normGapLP (compLP OuterGap0CertRow3.1 OuterGap0CertRow3.2), normGapLP (compLP OuterGap0CertRow4.1 OuterGap0CertRow4.2), normGapLP (compLP OuterGap0CertRow5.1 OuterGap0CertRow5.2), normGapLP (compLP OuterGap0CertRow6.1 OuterGap0CertRow6.2), normGapLP (compLP OuterGap0CertRow7.1 OuterGap0CertRow7.2), normGapLP (compLP OuterGap0CertRow8.1 OuterGap0CertRow8.2), normGapLP (compLP OuterGap0CertRow9.1 OuterGap0CertRow9.2), normGapLP (compLP OuterGap0CertRow10.1 OuterGap0CertRow10.2)]
  rw [OuterGap0CompRow0, OuterGap0CompRow1, OuterGap0CompRow2, OuterGap0CompRow3, OuterGap0CompRow4, OuterGap0CompRow5, OuterGap0CompRow6, OuterGap0CompRow7, OuterGap0CompRow8, OuterGap0CompRow9, OuterGap0CompRow10]

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

def OuterGap2Row0 : LPoly := [(1, (0, 0, 0, 0, 0))]
def OuterGap2CertRow0 : CertRow := ([], [])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap2CompRow0 :
    normGapLP OuterGap2Row0 = normGapLP (compLP OuterGap2CertRow0.1 OuterGap2CertRow0.2) := by decide +kernel

def OuterGap2Row1 : LPoly := [(25, (0, 0, 0, 0, 0))]
def OuterGap2CertRow1 : CertRow := ([], [])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap2CompRow1 :
    normGapLP OuterGap2Row1 = normGapLP (compLP OuterGap2CertRow1.1 OuterGap2CertRow1.2) := by decide +kernel

def OuterGap2Row2 : LPoly := [(263, (0, 0, 0, 0, 0))]
def OuterGap2CertRow2 : CertRow := ([], [])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap2CompRow2 :
    normGapLP OuterGap2Row2 = normGapLP (compLP OuterGap2CertRow2.1 OuterGap2CertRow2.2) := by decide +kernel

def OuterGap2Row3 : LPoly := [(1, (-1, 0, 0, 0, 0)), (1, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 0, 1)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (1521, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0)), (1, (0, 1, 0, 0, -1)), (1, (0, 1, 0, 0, 0)), (1, (1, 0, 0, 0, 0))]
def OuterGap2CertRow3 : CertRow := ([], [(2, (0, 1, 0, 0, -1)), (2, (0, 0, 0, -1, 0)), (2, (0, 0, -1, 0, 0)), (2, (0, -1, 0, 0, 0)), (2, (-1, 0, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap2CompRow3 :
    normGapLP OuterGap2Row3 = normGapLP (compLP OuterGap2CertRow3.1 OuterGap2CertRow3.2) := by decide +kernel

def OuterGap2Row4 : LPoly := [(15, (-1, 0, 0, 0, 0)), (14, (0, -1, 0, 0, 0)), (16, (0, -1, 0, 0, 1)), (16, (0, 0, -1, 0, 0)), (17, (0, 0, 0, -1, 0)), (5299, (0, 0, 0, 0, 0)), (17, (0, 0, 0, 1, 0)), (16, (0, 0, 1, 0, 0)), (16, (0, 1, 0, 0, -1)), (14, (0, 1, 0, 0, 0)), (15, (1, 0, 0, 0, 0))]
def OuterGap2CertRow4 : CertRow := ([], [(32, (0, 1, 0, 0, -1)), (34, (0, 0, 0, -1, 0)), (32, (0, 0, -1, 0, 0)), (28, (0, -1, 0, 0, 0)), (30, (-1, 0, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap2CompRow4 :
    normGapLP OuterGap2Row4 = normGapLP (compLP OuterGap2CertRow4.1 OuterGap2CertRow4.2) := by decide +kernel

def OuterGap2Row5 : LPoly := [(1, (-1, -1, 0, 0, 0)), (1, (-1, 0, 0, -1, 0)), (87, (-1, 0, 0, 0, 0)), (1, (0, -1, -1, 0, 0)), (77, (0, -1, 0, 0, 0)), (100, (0, -1, 0, 0, 1)), (1, (0, -1, 1, 0, 1)), (99, (0, 0, -1, 0, 0)), (112, (0, 0, 0, -1, 0)), (1, (0, 0, 0, 0, -1)), (11454, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 1)), (112, (0, 0, 0, 1, 0)), (99, (0, 0, 1, 0, 0)), (1, (0, 1, -1, 0, -1)), (100, (0, 1, 0, 0, -1)), (77, (0, 1, 0, 0, 0)), (1, (0, 1, 1, 0, 0)), (87, (1, 0, 0, 0, 0)), (1, (1, 0, 0, 1, 0)), (1, (1, 1, 0, 0, 0))]
def OuterGap2CertRow5 : CertRow := ([], [(200, (0, 1, 0, 0, -1)), (224, (0, 0, 0, -1, 0)), (198, (0, 0, -1, 0, 0)), (2, (0, 1, -1, 0, -1)), (154, (0, -1, 0, 0, 0)), (2, (0, 0, 0, 0, -1)), (2, (0, -1, -1, 0, 0)), (174, (-1, 0, 0, 0, 0)), (2, (-1, 0, 0, -1, 0)), (2, (-1, -1, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap2CompRow5 :
    normGapLP OuterGap2Row5 = normGapLP (compLP OuterGap2CertRow5.1 OuterGap2CertRow5.2) := by decide +kernel

def OuterGap2Row6 : LPoly := [(9, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 0, 1)), (1, (-1, 0, -1, 0, 0)), (12, (-1, 0, 0, -1, 0)), (249, (-1, 0, 0, 0, 0)), (1, (-1, 0, 1, 0, 0)), (1, (-1, 1, 0, 0, -1)), (10, (0, -1, -1, 0, 0)), (1, (0, -1, 0, -1, 0)), (1, (0, -1, 0, -1, 1)), (212, (0, -1, 0, 0, 0)), (311, (0, -1, 0, 0, 1)), (1, (0, -1, 0, 1, 0)), (1, (0, -1, 0, 1, 1)), (12, (0, -1, 1, 0, 1)), (1, (0, 0, -1, -1, 0)), (-1, (0, 0, -1, 0, -1)), (302, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, 0)), (364, (0, 0, 0, -1, 0)), (10, (0, 0, 0, 0, -1)), (15245, (0, 0, 0, 0, 0)), (10, (0, 0, 0, 0, 1)), (364, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, 0)), (302, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 0, 1)), (1, (0, 0, 1, 1, 0)), (12, (0, 1, -1, 0, -1)), (1, (0, 1, 0, -1, -1)), (1, (0, 1, 0, -1, 0)), (311, (0, 1, 0, 0, -1)), (212, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, -1)), (1, (0, 1, 0, 1, 0)), (10, (0, 1, 1, 0, 0)), (1, (1, -1, 0, 0, 1)), (1, (1, 0, -1, 0, 0)), (249, (1, 0, 0, 0, 0)), (12, (1, 0, 0, 1, 0)), (1, (1, 0, 1, 0, 0)), (1, (1, 1, 0, 0, -1)), (9, (1, 1, 0, 0, 0))]
def OuterGap2CertRow6 : CertRow := ([(2, (0, 1, 0, 0, -1), (0, -1, -1, 0, 0))], [(618, (0, 1, 0, 0, -1)), (2, (0, -1, 0, -1, 1)), (728, (0, 0, 0, -1, 0)), (2, (0, 1, 0, -1, -1)), (2, (0, 0, -1, 1, 0)), (604, (0, 0, -1, 0, 0)), (24, (0, 1, -1, 0, -1)), (2, (0, 0, -1, -1, 0)), (2, (0, -1, 0, 1, 0)), (424, (0, -1, 0, 0, 0)), (20, (0, 0, 0, 0, -1)), (2, (0, -1, 0, -1, 0)), (16, (0, -1, -1, 0, 0)), (2, (-1, 0, 1, 0, 0)), (2, (-1, -1, 0, 0, 1)), (498, (-1, 0, 0, 0, 0)), (2, (-1, 1, 0, 0, -1)), (24, (-1, 0, 0, -1, 0)), (2, (-1, 0, -1, 0, 0)), (18, (-1, -1, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap2CompRow6 :
    normGapLP OuterGap2Row6 = normGapLP (compLP OuterGap2CertRow6.1 OuterGap2CertRow6.2) := by decide +kernel

def OuterGap2Row7 : LPoly := [(1, (-1, -1, -1, 0, 0)), (1, (-1, -1, 0, -1, 0)), (29, (-1, -1, 0, 0, 0)), (7, (-1, -1, 0, 0, 1)), (6, (-1, 0, -1, 0, 0)), (50, (-1, 0, 0, -1, 0)), (1, (-1, 0, 0, 0, -1)), (369, (-1, 0, 0, 0, 0)), (6, (-1, 0, 1, 0, 0)), (7, (-1, 1, 0, 0, -1)), (35, (0, -1, -1, 0, 0)), (7, (0, -1, 0, -1, 0)), (8, (0, -1, 0, -1, 1)), (308, (0, -1, 0, 0, 0)), (506, (0, -1, 0, 0, 1)), (7, (0, -1, 0, 1, 0)), (8, (0, -1, 0, 1, 1)), (50, (0, -1, 1, 0, 1)), (8, (0, 0, -1, -1, 0)), (-8, (0, 0, -1, 0, -1)), (477, (0, 0, -1, 0, 0)), (8, (0, 0, -1, 1, 0)), (613, (0, 0, 0, -1, 0)), (35, (0, 0, 0, 0, -1)), (11986, (0, 0, 0, 0, 0)), (35, (0, 0, 0, 0, 1)), (613, (0, 0, 0, 1, 0)), (8, (0, 0, 1, -1, 0)), (477, (0, 0, 1, 0, 0)), (-8, (0, 0, 1, 0, 1)), (8, (0, 0, 1, 1, 0)), (50, (0, 1, -1, 0, -1)), (8, (0, 1, 0, -1, -1)), (7, (0, 1, 0, -1, 0)), (506, (0, 1, 0, 0, -1)), (308, (0, 1, 0, 0, 0)), (8, (0, 1, 0, 1, -1)), (7, (0, 1, 0, 1, 0)), (35, (0, 1, 1, 0, 0)), (7, (1, -1, 0, 0, 1)), (6, (1, 0, -1, 0, 0)), (369, (1, 0, 0, 0, 0)), (1, (1, 0, 0, 0, 1)), (50, (1, 0, 0, 1, 0)), (6, (1, 0, 1, 0, 0)), (7, (1, 1, 0, 0, -1)), (29, (1, 1, 0, 0, 0)), (1, (1, 1, 0, 1, 0)), (1, (1, 1, 1, 0, 0))]
def OuterGap2CertRow7 : CertRow := ([(16, (0, 1, 0, 0, -1), (0, -1, -1, 0, 0))], [(980, (0, 1, 0, 0, -1)), (16, (0, -1, 0, -1, 1)), (1226, (0, 0, 0, -1, 0)), (16, (0, 1, 0, -1, -1)), (16, (0, 0, -1, 1, 0)), (954, (0, 0, -1, 0, 0)), (100, (0, 1, -1, 0, -1)), (16, (0, 0, -1, -1, 0)), (14, (0, -1, 0, 1, 0)), (616, (0, -1, 0, 0, 0)), (70, (0, 0, 0, 0, -1)), (14, (0, -1, 0, -1, 0)), (38, (0, -1, -1, 0, 0)), (12, (-1, 0, 1, 0, 0)), (14, (-1, -1, 0, 0, 1)), (738, (-1, 0, 0, 0, 0)), (14, (-1, 1, 0, 0, -1)), (100, (-1, 0, 0, -1, 0)), (12, (-1, 0, -1, 0, 0)), (58, (-1, -1, 0, 0, 0)), (2, (-1, 0, 0, 0, -1)), (2, (-1, -1, 0, -1, 0)), (2, (-1, -1, -1, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap2CompRow7 :
    normGapLP OuterGap2Row7 = normGapLP (compLP OuterGap2CertRow7.1 OuterGap2CertRow7.2) := by decide +kernel

def OuterGap2Row8 : LPoly := [(5, (-1, -1, -1, 0, 0)), (6, (-1, -1, 0, -1, 0)), (1, (-1, -1, 0, -1, 1)), (40, (-1, -1, 0, 0, 0)), (16, (-1, -1, 0, 0, 1)), (1, (-1, -1, 1, 0, 1)), (1, (-1, 0, -1, -1, 0)), (-1, (-1, 0, -1, 0, -1)), (11, (-1, 0, -1, 0, 0)), (87, (-1, 0, 0, -1, 0)), (5, (-1, 0, 0, 0, -1)), (271, (-1, 0, 0, 0, 0)), (1, (-1, 0, 1, -1, 0)), (11, (-1, 0, 1, 0, 0)), (1, (-1, 1, -1, 0, -1)), (1, (-1, 1, 0, -1, -1)), (16, (-1, 1, 0, 0, -1)), (1, (0, -1, -1, -1, 0)), (52, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 1, 0)), (16, (0, -1, 0, -1, 0)), (20, (0, -1, 0, -1, 1)), (228, (0, -1, 0, 0, 0)), (413, (0, -1, 0, 0, 1)), (16, (0, -1, 0, 1, 0)), (20, (0, -1, 0, 1, 1)), (1, (0, -1, 1, -1, 1)), (86, (0, -1, 1, 0, 1)), (1, (0, -1, 1, 1, 1)), (20, (0, 0, -1, -1, 0)), (-19, (0, 0, -1, 0, -1)), (373, (0, 0, -1, 0, 0)), (20, (0, 0, -1, 1, 0)), (1, (0, 0, 0, -1, -1)), (513, (0, 0, 0, -1, 0)), (1, (0, 0, 0, -1, 1)), (52, (0, 0, 0, 0, -1)), (5109, (0, 0, 0, 0, 0)), (52, (0, 0, 0, 0, 1)), (1, (0, 0, 0, 1, -1)), (513, (0, 0, 0, 1, 0)), (1, (0, 0, 0, 1, 1)), (20, (0, 0, 1, -1, 0)), (373, (0, 0, 1, 0, 0)), (-19, (0, 0, 1, 0, 1)), (20, (0, 0, 1, 1, 0)), (1, (0, 1, -1, -1, -1)), (86, (0, 1, -1, 0, -1)), (1, (0, 1, -1, 1, -1)), (20, (0, 1, 0, -1, -1)), (16, (0, 1, 0, -1, 0)), (413, (0, 1, 0, 0, -1)), (228, (0, 1, 0, 0, 0)), (20, (0, 1, 0, 1, -1)), (16, (0, 1, 0, 1, 0)), (1, (0, 1, 1, -1, 0)), (52, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 1, 0)), (16, (1, -1, 0, 0, 1)), (1, (1, -1, 0, 1, 1)), (1, (1, -1, 1, 0, 1)), (11, (1, 0, -1, 0, 0)), (1, (1, 0, -1, 1, 0)), (271, (1, 0, 0, 0, 0)), (5, (1, 0, 0, 0, 1)), (87, (1, 0, 0, 1, 0)), (11, (1, 0, 1, 0, 0)), (-1, (1, 0, 1, 0, 1)), (1, (1, 0, 1, 1, 0)), (1, (1, 1, -1, 0, -1)), (16, (1, 1, 0, 0, -1)), (40, (1, 1, 0, 0, 0)), (1, (1, 1, 0, 1, -1)), (6, (1, 1, 0, 1, 0)), (5, (1, 1, 1, 0, 0))]
def OuterGap2CertRow8 : CertRow := ([(38, (0, 1, 0, 0, -1), (0, -1, -1, 0, 0)), (2, (0, 1, -1, 0, -1), (-1, -1, 0, 0, 0))], [(750, (0, 1, 0, 0, -1)), (40, (0, -1, 0, -1, 1)), (1026, (0, 0, 0, -1, 0)), (40, (0, 1, 0, -1, -1)), (40, (0, 0, -1, 1, 0)), (2, (0, 1, -1, 1, -1)), (746, (0, 0, -1, 0, 0)), (168, (0, 1, -1, 0, -1)), (40, (0, 0, -1, -1, 0)), (2, (0, 1, -1, -1, -1)), (32, (0, -1, 0, 1, 0)), (2, (0, 0, 0, 1, -1)), (456, (0, -1, 0, 0, 0)), (104, (0, 0, 0, 0, -1)), (32, (0, -1, 0, -1, 0)), (2, (0, 0, 0, -1, -1)), (2, (0, -1, -1, 1, 0)), (28, (0, -1, -1, 0, 0)), (2, (0, -1, -1, -1, 0)), (2, (-1, -1, 1, 0, 1)), (22, (-1, 0, 1, 0, 0)), (2, (-1, 0, 1, -1, 0)), (32, (-1, -1, 0, 0, 1)), (542, (-1, 0, 0, 0, 0)), (32, (-1, 1, 0, 0, -1)), (2, (-1, -1, 0, -1, 1)), (174, (-1, 0, 0, -1, 0)), (2, (-1, 1, 0, -1, -1)), (22, (-1, 0, -1, 0, 0)), (2, (-1, 1, -1, 0, -1)), (2, (-1, 0, -1, -1, 0)), (76, (-1, -1, 0, 0, 0)), (10, (-1, 0, 0, 0, -1)), (12, (-1, -1, 0, -1, 0)), (10, (-1, -1, -1, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap2CompRow8 :
    normGapLP OuterGap2Row8 = normGapLP (compLP OuterGap2CertRow8.1 OuterGap2CertRow8.2) := by decide +kernel

def OuterGap2Row9 : LPoly := [(1, (-1, -1, -1, -1, 0)), (7, (-1, -1, -1, 0, 0)), (10, (-1, -1, 0, -1, 0)), (4, (-1, -1, 0, -1, 1)), (22, (-1, -1, 0, 0, 0)), (13, (-1, -1, 0, 0, 1)), (3, (-1, -1, 1, 0, 1)), (3, (-1, 0, -1, -1, 0)), (-3, (-1, 0, -1, 0, -1)), (6, (-1, 0, -1, 0, 0)), (1, (-1, 0, 0, -1, -1)), (58, (-1, 0, 0, -1, 0)), (7, (-1, 0, 0, 0, -1)), (88, (-1, 0, 0, 0, 0)), (3, (-1, 0, 1, -1, 0)), (6, (-1, 0, 1, 0, 0)), (3, (-1, 1, -1, 0, -1)), (4, (-1, 1, 0, -1, -1)), (13, (-1, 1, 0, 0, -1)), (3, (0, -1, -1, -1, 0)), (30, (0, -1, -1, 0, 0)), (3, (0, -1, -1, 1, 0)), (14, (0, -1, 0, -1, 0)), (17, (0, -1, 0, -1, 1)), (76, (0, -1, 0, 0, 0)), (147, (0, -1, 0, 0, 1)), (14, (0, -1, 0, 1, 0)), (17, (0, -1, 0, 1, 1)), (4, (0, -1, 1, -1, 1)), (55, (0, -1, 1, 0, 1)), (4, (0, -1, 1, 1, 1)), (-1, (0, 0, -1, -1, -1)), (17, (0, 0, -1, -1, 0)), (-14, (0, 0, -1, 0, -1)), (126, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 1, -1)), (17, (0, 0, -1, 1, 0)), (3, (0, 0, 0, -1, -1)), (186, (0, 0, 0, -1, 0)), (3, (0, 0, 0, -1, 1)), (30, (0, 0, 0, 0, -1)), (999, (0, 0, 0, 0, 0)), (30, (0, 0, 0, 0, 1)), (3, (0, 0, 0, 1, -1)), (186, (0, 0, 0, 1, 0)), (3, (0, 0, 0, 1, 1)), (17, (0, 0, 1, -1, 0)), (-1, (0, 0, 1, -1, 1)), (126, (0, 0, 1, 0, 0)), (-14, (0, 0, 1, 0, 1)), (17, (0, 0, 1, 1, 0)), (-1, (0, 0, 1, 1, 1)), (4, (0, 1, -1, -1, -1)), (55, (0, 1, -1, 0, -1)), (4, (0, 1, -1, 1, -1)), (17, (0, 1, 0, -1, -1)), (14, (0, 1, 0, -1, 0)), (147, (0, 1, 0, 0, -1)), (76, (0, 1, 0, 0, 0)), (17, (0, 1, 0, 1, -1)), (14, (0, 1, 0, 1, 0)), (3, (0, 1, 1, -1, 0)), (30, (0, 1, 1, 0, 0)), (3, (0, 1, 1, 1, 0)), (13, (1, -1, 0, 0, 1)), (4, (1, -1, 0, 1, 1)), (3, (1, -1, 1, 0, 1)), (6, (1, 0, -1, 0, 0)), (3, (1, 0, -1, 1, 0)), (88, (1, 0, 0, 0, 0)), (7, (1, 0, 0, 0, 1)), (58, (1, 0, 0, 1, 0)), (1, (1, 0, 0, 1, 1)), (6, (1, 0, 1, 0, 0)), (-3, (1, 0, 1, 0, 1)), (3, (1, 0, 1, 1, 0)), (3, (1, 1, -1, 0, -1)), (13, (1, 1, 0, 0, -1)), (22, (1, 1, 0, 0, 0)), (4, (1, 1, 0, 1, -1)), (10, (1, 1, 0, 1, 0)), (7, (1, 1, 1, 0, 0)), (1, (1, 1, 1, 1, 0))]
def OuterGap2CertRow9 : CertRow := ([(2, (1, 0, -1, 1, 0), (-1, 0, 0, 0, -1)), (28, (0, 1, 0, 0, -1), (0, -1, -1, 0, 0)), (2, (0, 0, -1, 0, 0), (0, 0, 0, -1, -1)), (6, (0, 0, 0, 0, -1), (-1, 0, -1, 0, 0))], [(238, (0, 1, 0, 0, -1)), (34, (0, -1, 0, -1, 1)), (372, (0, 0, 0, -1, 0)), (34, (0, 1, 0, -1, -1)), (34, (0, 0, -1, 1, 0)), (8, (0, 1, -1, 1, -1)), (248, (0, 0, -1, 0, 0)), (110, (0, 1, -1, 0, -1)), (34, (0, 0, -1, -1, 0)), (8, (0, 1, -1, -1, -1)), (28, (0, -1, 0, 1, 0)), (6, (0, 0, 0, 1, -1)), (152, (0, -1, 0, 0, 0)), (48, (0, 0, 0, 0, -1)), (28, (0, -1, 0, -1, 0)), (2, (0, 0, 0, -1, -1)), (6, (0, -1, -1, 1, 0)), (4, (0, -1, -1, 0, 0)), (6, (0, -1, -1, -1, 0)), (6, (-1, -1, 1, 0, 1)), (12, (-1, 0, 1, 0, 0)), (2, (-1, 0, 1, -1, 0)), (26, (-1, -1, 0, 0, 1)), (176, (-1, 0, 0, 0, 0)), (26, (-1, 1, 0, 0, -1)), (8, (-1, -1, 0, -1, 1)), (116, (-1, 0, 0, -1, 0)), (8, (-1, 1, 0, -1, -1)), (6, (-1, 1, -1, 0, -1)), (6, (-1, 0, -1, -1, 0)), (44, (-1, -1, 0, 0, 0)), (10, (-1, 0, 0, 0, -1)), (20, (-1, -1, 0, -1, 0)), (2, (-1, 0, 0, -1, -1)), (14, (-1, -1, -1, 0, 0)), (2, (-1, -1, -1, -1, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap2CompRow9 :
    normGapLP OuterGap2Row9 = normGapLP (compLP OuterGap2CertRow9.1 OuterGap2CertRow9.2) := by decide +kernel

def OuterGap2Row10 : LPoly := [(2, (-1, -1, -1, -1, 0)), (2, (-1, -1, -1, 0, 0)), (4, (-1, -1, 0, -1, 0)), (3, (-1, -1, 0, -1, 1)), (4, (-1, -1, 0, 0, 0)), (3, (-1, -1, 0, 0, 1)), (1, (-1, -1, 1, -1, 1)), (1, (-1, -1, 1, 0, 1)), (-1, (-1, 0, -1, -1, -1)), (1, (-1, 0, -1, -1, 0)), (-1, (-1, 0, -1, 0, -1)), (1, (-1, 0, -1, 0, 0)), (2, (-1, 0, 0, -1, -1)), (10, (-1, 0, 0, -1, 0)), (2, (-1, 0, 0, 0, -1)), (10, (-1, 0, 0, 0, 0)), (1, (-1, 0, 1, -1, 0)), (1, (-1, 0, 1, 0, 0)), (1, (-1, 1, -1, -1, -1)), (1, (-1, 1, -1, 0, -1)), (3, (-1, 1, 0, -1, -1)), (3, (-1, 1, 0, 0, -1)), (2, (0, -1, -1, -1, 0)), (4, (0, -1, -1, 0, 0)), (2, (0, -1, -1, 1, 0)), (4, (0, -1, 0, -1, 0)), (4, (0, -1, 0, -1, 1)), (8, (0, -1, 0, 0, 0)), (15, (0, -1, 0, 0, 1)), (4, (0, -1, 0, 1, 0)), (4, (0, -1, 0, 1, 1)), (2, (0, -1, 1, -1, 1)), (9, (0, -1, 1, 0, 1)), (2, (0, -1, 1, 1, 1)), (-1, (0, 0, -1, -1, -1)), (4, (0, 0, -1, -1, 0)), (-2, (0, 0, -1, 0, -1)), (13, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 1, -1)), (4, (0, 0, -1, 1, 0)), (2, (0, 0, 0, -1, -1)), (20, (0, 0, 0, -1, 0)), (2, (0, 0, 0, -1, 1)), (4, (0, 0, 0, 0, -1)), (62, (0, 0, 0, 0, 0)), (4, (0, 0, 0, 0, 1)), (2, (0, 0, 0, 1, -1)), (20, (0, 0, 0, 1, 0)), (2, (0, 0, 0, 1, 1)), (4, (0, 0, 1, -1, 0)), (-1, (0, 0, 1, -1, 1)), (13, (0, 0, 1, 0, 0)), (-2, (0, 0, 1, 0, 1)), (4, (0, 0, 1, 1, 0)), (-1, (0, 0, 1, 1, 1)), (2, (0, 1, -1, -1, -1)), (9, (0, 1, -1, 0, -1)), (2, (0, 1, -1, 1, -1)), (4, (0, 1, 0, -1, -1)), (4, (0, 1, 0, -1, 0)), (15, (0, 1, 0, 0, -1)), (8, (0, 1, 0, 0, 0)), (4, (0, 1, 0, 1, -1)), (4, (0, 1, 0, 1, 0)), (2, (0, 1, 1, -1, 0)), (4, (0, 1, 1, 0, 0)), (2, (0, 1, 1, 1, 0)), (3, (1, -1, 0, 0, 1)), (3, (1, -1, 0, 1, 1)), (1, (1, -1, 1, 0, 1)), (1, (1, -1, 1, 1, 1)), (1, (1, 0, -1, 0, 0)), (1, (1, 0, -1, 1, 0)), (10, (1, 0, 0, 0, 0)), (2, (1, 0, 0, 0, 1)), (10, (1, 0, 0, 1, 0)), (2, (1, 0, 0, 1, 1)), (1, (1, 0, 1, 0, 0)), (-1, (1, 0, 1, 0, 1)), (1, (1, 0, 1, 1, 0)), (-1, (1, 0, 1, 1, 1)), (1, (1, 1, -1, 0, -1)), (1, (1, 1, -1, 1, -1)), (3, (1, 1, 0, 0, -1)), (4, (1, 1, 0, 0, 0)), (3, (1, 1, 0, 1, -1)), (4, (1, 1, 0, 1, 0)), (2, (1, 1, 1, 0, 0)), (2, (1, 1, 1, 1, 0))]
def OuterGap2CertRow10 : CertRow := ([(2, (0, 1, -1, 0, -1), (0, -1, 0, 1, 0)), (2, (1, 1, 0, 1, -1), (-1, -1, -1, -1, 0)), (2, (0, 1, 0, -1, -1), (0, -1, -1, 1, 0)), (2, (0, 1, -1, -1, -1), (0, -1, 0, 0, 0)), (2, (0, 0, -1, 0, 0), (-1, 0, 0, 0, -1)), (2, (0, -1, -1, -1, 0), (-1, 1, 0, 0, -1))], [(30, (0, 1, 0, 0, -1)), (8, (0, -1, 0, -1, 1)), (40, (0, 0, 0, -1, 0)), (4, (0, 1, 0, -1, -1)), (8, (0, 0, -1, 1, 0)), (4, (0, 1, -1, 1, -1)), (22, (0, 0, -1, 0, 0)), (14, (0, 1, -1, 0, -1)), (8, (0, 0, -1, -1, 0)), (4, (0, -1, 0, 1, 0)), (4, (0, 0, 0, 1, -1)), (12, (0, -1, 0, 0, 0)), (8, (0, 0, 0, 0, -1)), (8, (0, -1, 0, -1, 0)), (4, (0, 0, 0, -1, -1)), (8, (0, -1, -1, 0, 0)), (2, (-1, -1, 1, 0, 1)), (2, (-1, 0, 1, 0, 0)), (2, (-1, -1, 1, -1, 1)), (2, (-1, 0, 1, -1, 0)), (6, (-1, -1, 0, 0, 1)), (20, (-1, 0, 0, 0, 0)), (2, (-1, 1, 0, 0, -1)), (2, (-1, -1, 0, -1, 1)), (20, (-1, 0, 0, -1, 0)), (6, (-1, 1, 0, -1, -1)), (2, (-1, 0, -1, 0, 0)), (2, (-1, 1, -1, 0, -1)), (2, (-1, 0, -1, -1, 0)), (2, (-1, 1, -1, -1, -1)), (8, (-1, -1, 0, 0, 0)), (8, (-1, -1, 0, -1, 0)), (4, (-1, 0, 0, -1, -1)), (4, (-1, -1, -1, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap2CompRow10 :
    normGapLP OuterGap2Row10 = normGapLP (compLP OuterGap2CertRow10.1 OuterGap2CertRow10.2) := by decide +kernel

def OuterGap2UP : UPoly := [(0, OuterGap2Row0), (1, OuterGap2Row1), (2, OuterGap2Row2), (3, OuterGap2Row3), (4, OuterGap2Row4), (5, OuterGap2Row5), (6, OuterGap2Row6), (7, OuterGap2Row7), (8, OuterGap2Row8), (9, OuterGap2Row9), (10, OuterGap2Row10)]
def OuterGap2Cert : List CertRow := [OuterGap2CertRow0, OuterGap2CertRow1, OuterGap2CertRow2, OuterGap2CertRow3, OuterGap2CertRow4, OuterGap2CertRow5, OuterGap2CertRow6, OuterGap2CertRow7, OuterGap2CertRow8, OuterGap2CertRow9, OuterGap2CertRow10]

lemma OuterGap2CompEq : normUP OuterGap2UP = normCert OuterGap2Cert := by
  change [normGapLP OuterGap2Row0, normGapLP OuterGap2Row1, normGapLP OuterGap2Row2, normGapLP OuterGap2Row3, normGapLP OuterGap2Row4, normGapLP OuterGap2Row5, normGapLP OuterGap2Row6, normGapLP OuterGap2Row7, normGapLP OuterGap2Row8, normGapLP OuterGap2Row9, normGapLP OuterGap2Row10] =
    [normGapLP (compLP OuterGap2CertRow0.1 OuterGap2CertRow0.2), normGapLP (compLP OuterGap2CertRow1.1 OuterGap2CertRow1.2), normGapLP (compLP OuterGap2CertRow2.1 OuterGap2CertRow2.2), normGapLP (compLP OuterGap2CertRow3.1 OuterGap2CertRow3.2), normGapLP (compLP OuterGap2CertRow4.1 OuterGap2CertRow4.2), normGapLP (compLP OuterGap2CertRow5.1 OuterGap2CertRow5.2), normGapLP (compLP OuterGap2CertRow6.1 OuterGap2CertRow6.2), normGapLP (compLP OuterGap2CertRow7.1 OuterGap2CertRow7.2), normGapLP (compLP OuterGap2CertRow8.1 OuterGap2CertRow8.2), normGapLP (compLP OuterGap2CertRow9.1 OuterGap2CertRow9.2), normGapLP (compLP OuterGap2CertRow10.1 OuterGap2CertRow10.2)]
  rw [OuterGap2CompRow0, OuterGap2CompRow1, OuterGap2CompRow2, OuterGap2CompRow3, OuterGap2CompRow4, OuterGap2CompRow5, OuterGap2CompRow6, OuterGap2CompRow7, OuterGap2CompRow8, OuterGap2CompRow9, OuterGap2CompRow10]

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

def OuterGap5Row0 : LPoly := [(1, (0, 0, 0, 0, 0))]
def OuterGap5CertRow0 : CertRow := ([], [])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap5CompRow0 :
    normGapLP OuterGap5Row0 = normGapLP (compLP OuterGap5CertRow0.1 OuterGap5CertRow0.2) := by decide +kernel

def OuterGap5Row1 : LPoly := [(25, (0, 0, 0, 0, 0))]
def OuterGap5CertRow1 : CertRow := ([], [])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap5CompRow1 :
    normGapLP OuterGap5Row1 = normGapLP (compLP OuterGap5CertRow1.1 OuterGap5CertRow1.2) := by decide +kernel

def OuterGap5Row2 : LPoly := [(263, (0, 0, 0, 0, 0))]
def OuterGap5CertRow2 : CertRow := ([], [])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap5CompRow2 :
    normGapLP OuterGap5Row2 = normGapLP (compLP OuterGap5CertRow2.1 OuterGap5CertRow2.2) := by decide +kernel

def OuterGap5Row3 : LPoly := [(1, (-1, 0, 0, 0, 0)), (1, (0, -1, 0, 0, 0)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (1, (0, 0, 0, 0, -1)), (1521, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 1)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0)), (1, (0, 1, 0, 0, 0)), (1, (1, 0, 0, 0, 0))]
def OuterGap5CertRow3 : CertRow := ([], [(2, (0, 0, 0, 0, -1)), (2, (0, 0, 0, -1, 0)), (2, (0, 0, 1, 0, 0)), (2, (0, -1, 0, 0, 0)), (2, (-1, 0, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap5CompRow3 :
    normGapLP OuterGap5Row3 = normGapLP (compLP OuterGap5CertRow3.1 OuterGap5CertRow3.2) := by decide +kernel

def OuterGap5Row4 : LPoly := [(15, (-1, 0, 0, 0, 0)), (17, (0, -1, 0, 0, 0)), (16, (0, 0, -1, 0, 0)), (14, (0, 0, 0, -1, 0)), (16, (0, 0, 0, 0, -1)), (5300, (0, 0, 0, 0, 0)), (16, (0, 0, 0, 0, 1)), (14, (0, 0, 0, 1, 0)), (16, (0, 0, 1, 0, 0)), (17, (0, 1, 0, 0, 0)), (15, (1, 0, 0, 0, 0))]
def OuterGap5CertRow4 : CertRow := ([], [(32, (0, 0, 0, 0, -1)), (28, (0, 0, 0, -1, 0)), (32, (0, 0, 1, 0, 0)), (34, (0, -1, 0, 0, 0)), (30, (-1, 0, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap5CompRow4 :
    normGapLP OuterGap5Row4 = normGapLP (compLP OuterGap5CertRow4.1 OuterGap5CertRow4.2) := by decide +kernel

def OuterGap5Row5 : LPoly := [(1, (-1, -1, 0, 0, 0)), (1, (-1, 0, 0, -1, 0)), (87, (-1, 0, 0, 0, 0)), (112, (0, -1, 0, 0, 0)), (100, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 0, 1)), (1, (0, 0, -1, 1, 0)), (1, (0, 0, 0, -1, -1)), (77, (0, 0, 0, -1, 0)), (99, (0, 0, 0, 0, -1)), (11465, (0, 0, 0, 0, 0)), (99, (0, 0, 0, 0, 1)), (77, (0, 0, 0, 1, 0)), (1, (0, 0, 0, 1, 1)), (1, (0, 0, 1, -1, 0)), (1, (0, 0, 1, 0, -1)), (100, (0, 0, 1, 0, 0)), (112, (0, 1, 0, 0, 0)), (87, (1, 0, 0, 0, 0)), (1, (1, 0, 0, 1, 0)), (1, (1, 1, 0, 0, 0))]
def OuterGap5CertRow5 : CertRow := ([], [(198, (0, 0, 0, 0, -1)), (154, (0, 0, 0, -1, 0)), (2, (0, 0, 0, -1, -1)), (200, (0, 0, 1, 0, 0)), (2, (0, 0, 1, 0, -1)), (2, (0, 0, 1, -1, 0)), (224, (0, -1, 0, 0, 0)), (174, (-1, 0, 0, 0, 0)), (2, (-1, 0, 0, -1, 0)), (2, (-1, -1, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap5CompRow5 :
    normGapLP OuterGap5Row5 = normGapLP (compLP OuterGap5CertRow5.1 OuterGap5CertRow5.2) := by decide +kernel

def OuterGap5Row6 : LPoly := [(12, (-1, -1, 0, 0, 0)), (1, (-1, 0, -1, 0, 0)), (9, (-1, 0, 0, -1, 0)), (1, (-1, 0, 0, 0, -1)), (249, (-1, 0, 0, 0, 0)), (1, (-1, 0, 0, 0, 1)), (1, (-1, 0, 1, 0, 0)), (1, (0, -1, -1, 0, 0)), (1, (0, -1, 0, -1, 0)), (1, (0, -1, 0, 0, -1)), (365, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 0, 1)), (1, (0, -1, 0, 1, 0)), (1, (0, -1, 1, 0, 0)), (312, (0, 0, -1, 0, 0)), (12, (0, 0, -1, 0, 1)), (10, (0, 0, -1, 1, 0)), (-1, (0, 0, -1, 1, 1)), (10, (0, 0, 0, -1, -1)), (212, (0, 0, 0, -1, 0)), (302, (0, 0, 0, 0, -1)), (15290, (0, 0, 0, 0, 0)), (302, (0, 0, 0, 0, 1)), (212, (0, 0, 0, 1, 0)), (10, (0, 0, 0, 1, 1)), (-1, (0, 0, 1, -1, -1)), (10, (0, 0, 1, -1, 0)), (12, (0, 0, 1, 0, -1)), (312, (0, 0, 1, 0, 0)), (1, (0, 1, -1, 0, 0)), (1, (0, 1, 0, -1, 0)), (1, (0, 1, 0, 0, -1)), (365, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 0, 1)), (1, (0, 1, 0, 1, 0)), (1, (0, 1, 1, 0, 0)), (1, (1, 0, -1, 0, 0)), (1, (1, 0, 0, 0, -1)), (249, (1, 0, 0, 0, 0)), (1, (1, 0, 0, 0, 1)), (9, (1, 0, 0, 1, 0)), (1, (1, 0, 1, 0, 0)), (12, (1, 1, 0, 0, 0))]
def OuterGap5CertRow6 : CertRow := ([(2, (0, 0, 0, 0, -1), (0, 0, 1, -1, 0))], [(600, (0, 0, 0, 0, -1)), (424, (0, 0, 0, -1, 0)), (20, (0, 0, 0, -1, -1)), (624, (0, 0, 1, 0, 0)), (24, (0, 0, 1, 0, -1)), (16, (0, 0, 1, -1, 0)), (2, (0, -1, -1, 0, 0)), (2, (0, -1, 0, 1, 0)), (2, (0, -1, 0, 0, 1)), (730, (0, -1, 0, 0, 0)), (2, (0, -1, 0, 0, -1)), (2, (0, -1, 0, -1, 0)), (2, (0, -1, 1, 0, 0)), (2, (-1, 0, -1, 0, 0)), (2, (-1, 0, 0, 0, 1)), (498, (-1, 0, 0, 0, 0)), (2, (-1, 0, 0, 0, -1)), (18, (-1, 0, 0, -1, 0)), (2, (-1, 0, 1, 0, 0)), (24, (-1, -1, 0, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap5CompRow6 :
    normGapLP OuterGap5Row6 = normGapLP (compLP OuterGap5CertRow6.1 OuterGap5CertRow6.2) := by decide +kernel

def OuterGap5Row7 : LPoly := [(1, (-1, -1, 0, -1, 0)), (50, (-1, -1, 0, 0, 0)), (7, (-1, 0, -1, 0, 0)), (1, (-1, 0, 0, -1, -1)), (29, (-1, 0, 0, -1, 0)), (6, (-1, 0, 0, 0, -1)), (369, (-1, 0, 0, 0, 0)), (6, (-1, 0, 0, 0, 1)), (1, (-1, 0, 1, -1, 0)), (7, (-1, 0, 1, 0, 0)), (8, (0, -1, -1, 0, 0)), (7, (0, -1, 0, -1, 0)), (8, (0, -1, 0, 0, -1)), (621, (0, -1, 0, 0, 0)), (8, (0, -1, 0, 0, 1)), (7, (0, -1, 0, 1, 0)), (8, (0, -1, 1, 0, 0)), (512, (0, 0, -1, 0, 0)), (50, (0, 0, -1, 0, 1)), (35, (0, 0, -1, 1, 0)), (-8, (0, 0, -1, 1, 1)), (35, (0, 0, 0, -1, -1)), (308, (0, 0, 0, -1, 0)), (478, (0, 0, 0, 0, -1)), (12070, (0, 0, 0, 0, 0)), (478, (0, 0, 0, 0, 1)), (308, (0, 0, 0, 1, 0)), (35, (0, 0, 0, 1, 1)), (-8, (0, 0, 1, -1, -1)), (35, (0, 0, 1, -1, 0)), (50, (0, 0, 1, 0, -1)), (512, (0, 0, 1, 0, 0)), (8, (0, 1, -1, 0, 0)), (7, (0, 1, 0, -1, 0)), (8, (0, 1, 0, 0, -1)), (621, (0, 1, 0, 0, 0)), (8, (0, 1, 0, 0, 1)), (7, (0, 1, 0, 1, 0)), (8, (0, 1, 1, 0, 0)), (7, (1, 0, -1, 0, 0)), (1, (1, 0, -1, 1, 0)), (6, (1, 0, 0, 0, -1)), (369, (1, 0, 0, 0, 0)), (6, (1, 0, 0, 0, 1)), (29, (1, 0, 0, 1, 0)), (1, (1, 0, 0, 1, 1)), (7, (1, 0, 1, 0, 0)), (50, (1, 1, 0, 0, 0)), (1, (1, 1, 0, 1, 0))]
def OuterGap5CertRow7 : CertRow := ([(16, (0, 0, 0, 0, -1), (0, 0, 1, -1, 0))], [(924, (0, 0, 0, 0, -1)), (616, (0, 0, 0, -1, 0)), (70, (0, 0, 0, -1, -1)), (1024, (0, 0, 1, 0, 0)), (100, (0, 0, 1, 0, -1)), (38, (0, 0, 1, -1, 0)), (16, (0, -1, -1, 0, 0)), (14, (0, -1, 0, 1, 0)), (16, (0, -1, 0, 0, 1)), (1242, (0, -1, 0, 0, 0)), (16, (0, -1, 0, 0, -1)), (14, (0, -1, 0, -1, 0)), (16, (0, -1, 1, 0, 0)), (14, (-1, 0, -1, 0, 0)), (12, (-1, 0, 0, 0, 1)), (738, (-1, 0, 0, 0, 0)), (12, (-1, 0, 0, 0, -1)), (58, (-1, 0, 0, -1, 0)), (2, (-1, 0, 0, -1, -1)), (14, (-1, 0, 1, 0, 0)), (2, (-1, 0, 1, -1, 0)), (100, (-1, -1, 0, 0, 0)), (2, (-1, -1, 0, -1, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap5CompRow7 :
    normGapLP OuterGap5Row7 = normGapLP (compLP OuterGap5CertRow7.1 OuterGap5CertRow7.2) := by decide +kernel

def OuterGap5Row8 : LPoly := [(1, (-1, -1, -1, 0, 0)), (6, (-1, -1, 0, -1, 0)), (1, (-1, -1, 0, 0, -1)), (87, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 0, 1)), (1, (-1, -1, 1, 0, 0)), (16, (-1, 0, -1, 0, 0)), (1, (-1, 0, -1, 0, 1)), (5, (-1, 0, 0, -1, -1)), (40, (-1, 0, 0, -1, 0)), (11, (-1, 0, 0, 0, -1)), (271, (-1, 0, 0, 0, 0)), (11, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 1, -1, -1)), (5, (-1, 0, 1, -1, 0)), (1, (-1, 0, 1, 0, -1)), (16, (-1, 0, 1, 0, 0)), (21, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 0, 1)), (1, (0, -1, -1, 1, 0)), (1, (0, -1, 0, -1, -1)), (16, (0, -1, 0, -1, 0)), (20, (0, -1, 0, 0, -1)), (533, (0, -1, 0, 0, 0)), (20, (0, -1, 0, 0, 1)), (16, (0, -1, 0, 1, 0)), (1, (0, -1, 0, 1, 1)), (1, (0, -1, 1, -1, 0)), (1, (0, -1, 1, 0, -1)), (21, (0, -1, 1, 0, 0)), (424, (0, 0, -1, 0, 0)), (87, (0, 0, -1, 0, 1)), (52, (0, 0, -1, 1, 0)), (-19, (0, 0, -1, 1, 1)), (52, (0, 0, 0, -1, -1)), (228, (0, 0, 0, -1, 0)), (377, (0, 0, 0, 0, -1)), (5180, (0, 0, 0, 0, 0)), (377, (0, 0, 0, 0, 1)), (228, (0, 0, 0, 1, 0)), (52, (0, 0, 0, 1, 1)), (-19, (0, 0, 1, -1, -1)), (52, (0, 0, 1, -1, 0)), (87, (0, 0, 1, 0, -1)), (424, (0, 0, 1, 0, 0)), (21, (0, 1, -1, 0, 0)), (1, (0, 1, -1, 0, 1)), (1, (0, 1, -1, 1, 0)), (1, (0, 1, 0, -1, -1)), (16, (0, 1, 0, -1, 0)), (20, (0, 1, 0, 0, -1)), (533, (0, 1, 0, 0, 0)), (20, (0, 1, 0, 0, 1)), (16, (0, 1, 0, 1, 0)), (1, (0, 1, 0, 1, 1)), (1, (0, 1, 1, -1, 0)), (1, (0, 1, 1, 0, -1)), (21, (0, 1, 1, 0, 0)), (16, (1, 0, -1, 0, 0)), (1, (1, 0, -1, 0, 1)), (5, (1, 0, -1, 1, 0)), (-1, (1, 0, -1, 1, 1)), (11, (1, 0, 0, 0, -1)), (271, (1, 0, 0, 0, 0)), (11, (1, 0, 0, 0, 1)), (40, (1, 0, 0, 1, 0)), (5, (1, 0, 0, 1, 1)), (1, (1, 0, 1, 0, -1)), (16, (1, 0, 1, 0, 0)), (1, (1, 1, -1, 0, 0)), (1, (1, 1, 0, 0, -1)), (87, (1, 1, 0, 0, 0)), (1, (1, 1, 0, 0, 1)), (6, (1, 1, 0, 1, 0)), (1, (1, 1, 1, 0, 0))]
def OuterGap5CertRow8 : CertRow := ([(38, (0, 0, 0, 0, -1), (0, 0, 1, -1, 0)), (2, (0, 0, 0, -1, -1), (-1, 0, 1, 0, 0))], [(678, (0, 0, 0, 0, -1)), (456, (0, 0, 0, -1, 0)), (100, (0, 0, 0, -1, -1)), (848, (0, 0, 1, 0, 0)), (174, (0, 0, 1, 0, -1)), (28, (0, 0, 1, -1, 0)), (2, (0, -1, -1, 1, 0)), (2, (0, -1, -1, 0, 1)), (42, (0, -1, -1, 0, 0)), (2, (0, -1, 0, 1, 1)), (32, (0, -1, 0, 1, 0)), (40, (0, -1, 0, 0, 1)), (1066, (0, -1, 0, 0, 0)), (40, (0, -1, 0, 0, -1)), (32, (0, -1, 0, -1, 0)), (2, (0, -1, 0, -1, -1)), (42, (0, -1, 1, 0, 0)), (2, (0, -1, 1, 0, -1)), (2, (0, -1, 1, -1, 0)), (2, (-1, 0, -1, 0, 1)), (32, (-1, 0, -1, 0, 0)), (22, (-1, 0, 0, 0, 1)), (542, (-1, 0, 0, 0, 0)), (22, (-1, 0, 0, 0, -1)), (80, (-1, 0, 0, -1, 0)), (10, (-1, 0, 0, -1, -1)), (28, (-1, 0, 1, 0, 0)), (2, (-1, 0, 1, 0, -1)), (10, (-1, 0, 1, -1, 0)), (2, (-1, -1, -1, 0, 0)), (2, (-1, -1, 0, 0, 1)), (174, (-1, -1, 0, 0, 0)), (2, (-1, -1, 0, 0, -1)), (12, (-1, -1, 0, -1, 0)), (2, (-1, -1, 1, 0, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap5CompRow8 :
    normGapLP OuterGap5Row8 = normGapLP (compLP OuterGap5CertRow8.1 OuterGap5CertRow8.2) := by decide +kernel

def OuterGap5Row9 : LPoly := [(4, (-1, -1, -1, 0, 0)), (1, (-1, -1, 0, -1, -1)), (10, (-1, -1, 0, -1, 0)), (3, (-1, -1, 0, 0, -1)), (58, (-1, -1, 0, 0, 0)), (3, (-1, -1, 0, 0, 1)), (1, (-1, -1, 1, -1, 0)), (4, (-1, -1, 1, 0, 0)), (13, (-1, 0, -1, 0, 0)), (3, (-1, 0, -1, 0, 1)), (7, (-1, 0, 0, -1, -1)), (22, (-1, 0, 0, -1, 0)), (6, (-1, 0, 0, 0, -1)), (88, (-1, 0, 0, 0, 0)), (6, (-1, 0, 0, 0, 1)), (-3, (-1, 0, 1, -1, -1)), (7, (-1, 0, 1, -1, 0)), (3, (-1, 0, 1, 0, -1)), (13, (-1, 0, 1, 0, 0)), (20, (0, -1, -1, 0, 0)), (4, (0, -1, -1, 0, 1)), (3, (0, -1, -1, 1, 0)), (-1, (0, -1, -1, 1, 1)), (3, (0, -1, 0, -1, -1)), (14, (0, -1, 0, -1, 0)), (18, (0, -1, 0, 0, -1)), (202, (0, -1, 0, 0, 0)), (18, (0, -1, 0, 0, 1)), (14, (0, -1, 0, 1, 0)), (3, (0, -1, 0, 1, 1)), (-1, (0, -1, 1, -1, -1)), (3, (0, -1, 1, -1, 0)), (4, (0, -1, 1, 0, -1)), (20, (0, -1, 1, 0, 0)), (153, (0, 0, -1, 0, 0)), (58, (0, 0, -1, 0, 1)), (30, (0, 0, -1, 1, 0)), (-14, (0, 0, -1, 1, 1)), (30, (0, 0, 0, -1, -1)), (76, (0, 0, 0, -1, 0)), (130, (0, 0, 0, 0, -1)), (1024, (0, 0, 0, 0, 0)), (130, (0, 0, 0, 0, 1)), (76, (0, 0, 0, 1, 0)), (30, (0, 0, 0, 1, 1)), (-14, (0, 0, 1, -1, -1)), (30, (0, 0, 1, -1, 0)), (58, (0, 0, 1, 0, -1)), (153, (0, 0, 1, 0, 0)), (20, (0, 1, -1, 0, 0)), (4, (0, 1, -1, 0, 1)), (3, (0, 1, -1, 1, 0)), (-1, (0, 1, -1, 1, 1)), (3, (0, 1, 0, -1, -1)), (14, (0, 1, 0, -1, 0)), (18, (0, 1, 0, 0, -1)), (202, (0, 1, 0, 0, 0)), (18, (0, 1, 0, 0, 1)), (14, (0, 1, 0, 1, 0)), (3, (0, 1, 0, 1, 1)), (-1, (0, 1, 1, -1, -1)), (3, (0, 1, 1, -1, 0)), (4, (0, 1, 1, 0, -1)), (20, (0, 1, 1, 0, 0)), (13, (1, 0, -1, 0, 0)), (3, (1, 0, -1, 0, 1)), (7, (1, 0, -1, 1, 0)), (-3, (1, 0, -1, 1, 1)), (6, (1, 0, 0, 0, -1)), (88, (1, 0, 0, 0, 0)), (6, (1, 0, 0, 0, 1)), (22, (1, 0, 0, 1, 0)), (7, (1, 0, 0, 1, 1)), (3, (1, 0, 1, 0, -1)), (13, (1, 0, 1, 0, 0)), (4, (1, 1, -1, 0, 0)), (1, (1, 1, -1, 1, 0)), (3, (1, 1, 0, 0, -1)), (58, (1, 1, 0, 0, 0)), (3, (1, 1, 0, 0, 1)), (10, (1, 1, 0, 1, 0)), (1, (1, 1, 0, 1, 1)), (4, (1, 1, 1, 0, 0))]
def OuterGap5CertRow9 : CertRow := ([(2, (1, 0, 1, 0, 0), (-1, 0, 0, -1, -1)), (2, (0, 1, 1, 0, 0), (0, -1, 0, -1, -1)), (4, (0, 1, 1, 0, -1), (0, -1, 0, -1, 0)), (2, (0, 1, 1, -1, 0), (0, -1, 0, 0, -1)), (18, (0, 0, 0, -1, -1), (0, 0, 1, 0, 0)), (2, (1, 0, -1, 1, 0), (-1, -1, 0, 0, 1)), (2, (0, 0, 0, -1, -1), (0, -1, 1, 0, 0)), (2, (0, 1, 0, -1, -1), (-1, -1, 1, 0, 0)), (4, (0, 0, 1, 0, 0), (-1, 0, 0, -1, -1))], [(260, (0, 0, 0, 0, -1)), (152, (0, 0, 0, -1, 0)), (20, (0, 0, 0, -1, -1)), (262, (0, 0, 1, 0, 0)), (116, (0, 0, 1, 0, -1)), (60, (0, 0, 1, -1, 0)), (2, (0, -1, -1, 1, 0)), (36, (0, -1, -1, 0, 0)), (2, (0, -1, 0, 1, 1)), (28, (0, -1, 0, 1, 0)), (36, (0, -1, 0, 0, 1)), (404, (0, -1, 0, 0, 0)), (32, (0, -1, 0, 0, -1)), (20, (0, -1, 0, -1, 0)), (2, (0, -1, 0, -1, -1)), (36, (0, -1, 1, 0, 0)), (8, (0, -1, 1, 0, -1)), (6, (0, -1, 1, -1, 0)), (6, (-1, 0, -1, 0, 1)), (22, (-1, 0, -1, 0, 0)), (12, (-1, 0, 0, 0, 1)), (176, (-1, 0, 0, 0, 0)), (12, (-1, 0, 0, 0, -1)), (44, (-1, 0, 0, -1, 0)), (2, (-1, 0, 0, -1, -1)), (26, (-1, 0, 1, 0, 0)), (6, (-1, 0, 1, 0, -1)), (10, (-1, 0, 1, -1, 0)), (8, (-1, -1, -1, 0, 0)), (2, (-1, -1, 0, 0, 1)), (116, (-1, -1, 0, 0, 0)), (6, (-1, -1, 0, 0, -1)), (20, (-1, -1, 0, -1, 0)), (2, (-1, -1, 0, -1, -1)), (4, (-1, -1, 1, 0, 0)), (2, (-1, -1, 1, -1, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap5CompRow9 :
    normGapLP OuterGap5Row9 = normGapLP (compLP OuterGap5CertRow9.1 OuterGap5CertRow9.2) := by decide +kernel

def OuterGap5Row10 : LPoly := [(3, (-1, -1, -1, 0, 0)), (1, (-1, -1, -1, 0, 1)), (2, (-1, -1, 0, -1, -1)), (4, (-1, -1, 0, -1, 0)), (1, (-1, -1, 0, 0, -1)), (10, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 0, 1)), (-1, (-1, -1, 1, -1, -1)), (2, (-1, -1, 1, -1, 0)), (1, (-1, -1, 1, 0, -1)), (3, (-1, -1, 1, 0, 0)), (3, (-1, 0, -1, 0, 0)), (1, (-1, 0, -1, 0, 1)), (2, (-1, 0, 0, -1, -1)), (4, (-1, 0, 0, -1, 0)), (1, (-1, 0, 0, 0, -1)), (10, (-1, 0, 0, 0, 0)), (1, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 1, -1, -1)), (2, (-1, 0, 1, -1, 0)), (1, (-1, 0, 1, 0, -1)), (3, (-1, 0, 1, 0, 0)), (5, (0, -1, -1, 0, 0)), (3, (0, -1, -1, 0, 1)), (2, (0, -1, -1, 1, 0)), (-1, (0, -1, -1, 1, 1)), (2, (0, -1, 0, -1, -1)), (4, (0, -1, 0, -1, 0)), (5, (0, -1, 0, 0, -1)), (23, (0, -1, 0, 0, 0)), (5, (0, -1, 0, 0, 1)), (4, (0, -1, 0, 1, 0)), (2, (0, -1, 0, 1, 1)), (-1, (0, -1, 1, -1, -1)), (2, (0, -1, 1, -1, 0)), (3, (0, -1, 1, 0, -1)), (5, (0, -1, 1, 0, 0)), (16, (0, 0, -1, 0, 0)), (10, (0, 0, -1, 0, 1)), (4, (0, 0, -1, 1, 0)), (-2, (0, 0, -1, 1, 1)), (4, (0, 0, 0, -1, -1)), (8, (0, 0, 0, -1, 0)), (14, (0, 0, 0, 0, -1)), (65, (0, 0, 0, 0, 0)), (14, (0, 0, 0, 0, 1)), (8, (0, 0, 0, 1, 0)), (4, (0, 0, 0, 1, 1)), (-2, (0, 0, 1, -1, -1)), (4, (0, 0, 1, -1, 0)), (10, (0, 0, 1, 0, -1)), (16, (0, 0, 1, 0, 0)), (5, (0, 1, -1, 0, 0)), (3, (0, 1, -1, 0, 1)), (2, (0, 1, -1, 1, 0)), (-1, (0, 1, -1, 1, 1)), (2, (0, 1, 0, -1, -1)), (4, (0, 1, 0, -1, 0)), (5, (0, 1, 0, 0, -1)), (23, (0, 1, 0, 0, 0)), (5, (0, 1, 0, 0, 1)), (4, (0, 1, 0, 1, 0)), (2, (0, 1, 0, 1, 1)), (-1, (0, 1, 1, -1, -1)), (2, (0, 1, 1, -1, 0)), (3, (0, 1, 1, 0, -1)), (5, (0, 1, 1, 0, 0)), (3, (1, 0, -1, 0, 0)), (1, (1, 0, -1, 0, 1)), (2, (1, 0, -1, 1, 0)), (-1, (1, 0, -1, 1, 1)), (1, (1, 0, 0, 0, -1)), (10, (1, 0, 0, 0, 0)), (1, (1, 0, 0, 0, 1)), (4, (1, 0, 0, 1, 0)), (2, (1, 0, 0, 1, 1)), (1, (1, 0, 1, 0, -1)), (3, (1, 0, 1, 0, 0)), (3, (1, 1, -1, 0, 0)), (1, (1, 1, -1, 0, 1)), (2, (1, 1, -1, 1, 0)), (-1, (1, 1, -1, 1, 1)), (1, (1, 1, 0, 0, -1)), (10, (1, 1, 0, 0, 0)), (1, (1, 1, 0, 0, 1)), (4, (1, 1, 0, 1, 0)), (2, (1, 1, 0, 1, 1)), (1, (1, 1, 1, 0, -1)), (3, (1, 1, 1, 0, 0))]
def OuterGap5CertRow10 : CertRow := ([(2, (0, 1, 1, -1, 0), (0, -1, 0, 0, -1)), (2, (0, 0, 0, 0, -1), (0, 0, 1, -1, 0)), (2, (1, 0, 0, 1, 1), (-1, -1, -1, 0, 0)), (2, (0, 0, 1, -1, 0), (0, -1, 0, 0, -1)), (2, (0, 0, 0, 0, -1), (-1, 0, 1, -1, 0)), (2, (0, -1, 1, 0, -1), (-1, 0, 0, -1, 0))], [(20, (0, 0, 0, 0, -1)), (16, (0, 0, 0, -1, 0)), (8, (0, 0, 0, -1, -1)), (32, (0, 0, 1, 0, 0)), (20, (0, 0, 1, 0, -1)), (6, (0, -1, -1, 0, 1)), (10, (0, -1, -1, 0, 0)), (4, (0, -1, 0, 1, 1)), (8, (0, -1, 0, 1, 0)), (10, (0, -1, 0, 0, 1)), (46, (0, -1, 0, 0, 0)), (2, (0, -1, 0, 0, -1)), (8, (0, -1, 0, -1, 0)), (4, (0, -1, 0, -1, -1)), (10, (0, -1, 1, 0, 0)), (2, (0, -1, 1, 0, -1)), (4, (0, -1, 1, -1, 0)), (2, (-1, 0, -1, 0, 1)), (6, (-1, 0, -1, 0, 0)), (2, (-1, 0, 0, 0, 1)), (20, (-1, 0, 0, 0, 0)), (2, (-1, 0, 0, 0, -1)), (4, (-1, 0, 0, -1, 0)), (6, (-1, 0, 1, 0, 0)), (2, (-1, 0, 1, 0, -1)), (2, (-1, -1, -1, 0, 1)), (2, (-1, -1, -1, 0, 0)), (2, (-1, -1, 0, 0, 1)), (20, (-1, -1, 0, 0, 0)), (2, (-1, -1, 0, 0, -1)), (8, (-1, -1, 0, -1, 0)), (4, (-1, -1, 0, -1, -1)), (6, (-1, -1, 1, 0, 0)), (2, (-1, -1, 1, 0, -1)), (4, (-1, -1, 1, -1, 0))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma OuterGap5CompRow10 :
    normGapLP OuterGap5Row10 = normGapLP (compLP OuterGap5CertRow10.1 OuterGap5CertRow10.2) := by decide +kernel

def OuterGap5UP : UPoly := [(0, OuterGap5Row0), (1, OuterGap5Row1), (2, OuterGap5Row2), (3, OuterGap5Row3), (4, OuterGap5Row4), (5, OuterGap5Row5), (6, OuterGap5Row6), (7, OuterGap5Row7), (8, OuterGap5Row8), (9, OuterGap5Row9), (10, OuterGap5Row10)]
def OuterGap5Cert : List CertRow := [OuterGap5CertRow0, OuterGap5CertRow1, OuterGap5CertRow2, OuterGap5CertRow3, OuterGap5CertRow4, OuterGap5CertRow5, OuterGap5CertRow6, OuterGap5CertRow7, OuterGap5CertRow8, OuterGap5CertRow9, OuterGap5CertRow10]

lemma OuterGap5CompEq : normUP OuterGap5UP = normCert OuterGap5Cert := by
  change [normGapLP OuterGap5Row0, normGapLP OuterGap5Row1, normGapLP OuterGap5Row2, normGapLP OuterGap5Row3, normGapLP OuterGap5Row4, normGapLP OuterGap5Row5, normGapLP OuterGap5Row6, normGapLP OuterGap5Row7, normGapLP OuterGap5Row8, normGapLP OuterGap5Row9, normGapLP OuterGap5Row10] =
    [normGapLP (compLP OuterGap5CertRow0.1 OuterGap5CertRow0.2), normGapLP (compLP OuterGap5CertRow1.1 OuterGap5CertRow1.2), normGapLP (compLP OuterGap5CertRow2.1 OuterGap5CertRow2.2), normGapLP (compLP OuterGap5CertRow3.1 OuterGap5CertRow3.2), normGapLP (compLP OuterGap5CertRow4.1 OuterGap5CertRow4.2), normGapLP (compLP OuterGap5CertRow5.1 OuterGap5CertRow5.2), normGapLP (compLP OuterGap5CertRow6.1 OuterGap5CertRow6.2), normGapLP (compLP OuterGap5CertRow7.1 OuterGap5CertRow7.2), normGapLP (compLP OuterGap5CertRow8.1 OuterGap5CertRow8.2), normGapLP (compLP OuterGap5CertRow9.1 OuterGap5CertRow9.2), normGapLP (compLP OuterGap5CertRow10.1 OuterGap5CertRow10.2)]
  rw [OuterGap5CompRow0, OuterGap5CompRow1, OuterGap5CompRow2, OuterGap5CompRow3, OuterGap5CompRow4, OuterGap5CompRow5, OuterGap5CompRow6, OuterGap5CompRow7, OuterGap5CompRow8, OuterGap5CompRow9, OuterGap5CompRow10]

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

def OuterDet0M (i k : Fin 10) : Entry :=
  match i.val, k.val with
  | 0, 0 => Entry.diag 2
  | 0, 1 => Entry.off (0, 0, 0, 0, 0)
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
  | 3, 3 => Entry.diag 3
  | 3, 4 => Entry.off (0, 0, 0, 0, 0)
  | 3, 7 => Entry.off (0, 0, -1, 0, 0)
  | 3, 8 => Entry.off (0, 0, 0, 0, 0)
  | 4, 3 => Entry.off (0, 0, 0, 0, 0)
  | 4, 4 => Entry.diag 2
  | 4, 8 => Entry.off (0, 0, 0, -1, 0)
  | 5, 0 => Entry.off (0, 0, 0, 0, 0)
  | 5, 1 => Entry.off (1, 0, 0, 0, 0)
  | 5, 5 => Entry.diag 3
  | 5, 6 => Entry.off (1, 0, 0, 0, 0)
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
  | 7, 8 => Entry.off (0, 0, 1, 0, 0)
  | 8, 3 => Entry.off (0, 0, 0, 0, 0)
  | 8, 4 => Entry.off (0, 0, 0, 1, 0)
  | 8, 7 => Entry.off (0, 0, -1, 0, 0)
  | 8, 8 => Entry.diag 2
  | 9, 5 => Entry.off (0, 0, 0, 0, 0)
  | 9, 6 => Entry.off (0, 0, 0, 0, 1)
  | 9, 9 => Entry.diag 2
  | _, _ => Entry.zero
def OuterDet0UP : UPoly := OuterGap0UP
def OuterDet0S3_0123489Val : UPoly := [(3, [(1, (0, 0, 0, 0, 0))]), (4, [(-1, (0, 0, -1, 0, 0)), (9, (0, 0, 0, 0, 0))]), (5, [(-5, (0, 0, -1, 0, 0)), (27, (0, 0, 0, 0, 0))]), (6, [(-1, (0, 0, -1, -1, 0)), (-7, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (31, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0))]), (7, [(-2, (0, 0, -1, -1, 0)), (-2, (0, 0, -1, 0, 0)), (2, (0, 0, 0, -1, 0)), (10, (0, 0, 0, 0, 0)), (2, (0, 0, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_0123489 : detFuel 7 OuterDet0M [0, 1, 2, 3, 4, 8, 9] 3 = OuterDet0S3_0123489Val := by
  all_goals rfl

def OuterDet0S3_0124789Val : UPoly := [(3, [(1, (0, 0, 0, 0, 0))]), (4, [(8, (0, 0, 0, 0, 0)), (-1, (0, 0, 1, 0, 0))]), (5, [(22, (0, 0, 0, 0, 0)), (-5, (0, 0, 1, 0, 0))]), (6, [(24, (0, 0, 0, 0, 0)), (-7, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 1, 0))]), (7, [(8, (0, 0, 0, 0, 0)), (-2, (0, 0, 1, 0, 0)), (-2, (0, 0, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_0124789 : detFuel 7 OuterDet0M [0, 1, 2, 4, 7, 8, 9] 3 = OuterDet0S3_0124789Val := by
  all_goals rfl

def OuterDet0S3_0134689Val : UPoly := [(3, [(1, (0, 1, 0, 0, 0))]), (4, [(9, (0, 1, 0, 0, 0))]), (5, [(27, (0, 1, 0, 0, 0))]), (6, [(1, (0, 1, 0, -1, 0)), (31, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, 0))]), (7, [(2, (0, 1, 0, -1, 0)), (10, (0, 1, 0, 0, 0)), (2, (0, 1, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_0134689 : detFuel 7 OuterDet0M [0, 1, 3, 4, 6, 8, 9] 3 = OuterDet0S3_0134689Val := by
  all_goals rfl

def OuterDet0S3_0134789Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(11, (0, 0, 0, 0, 0))]), (4, [(43, (0, 0, 0, 0, 0))]), (5, [(1, (0, 0, 0, -1, 0)), (74, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0))]), (6, [(3, (0, 0, 0, -1, 0)), (54, (0, 0, 0, 0, 0)), (3, (0, 0, 0, 1, 0))]), (7, [(2, (0, 0, 0, -1, 0)), (12, (0, 0, 0, 0, 0)), (2, (0, 0, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_0134789 : detFuel 7 OuterDet0M [0, 1, 3, 4, 7, 8, 9] 3 = OuterDet0S3_0134789Val := by
  all_goals rfl

def OuterDet0S3_0146789Val : UPoly := [(4, [(1, (0, 1, 1, 0, 0))]), (5, [(5, (0, 1, 1, 0, 0))]), (6, [(7, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 1, 0))]), (7, [(2, (0, 1, 1, 0, 0)), (2, (0, 1, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_0146789 : detFuel 7 OuterDet0M [0, 1, 4, 6, 7, 8, 9] 3 = OuterDet0S3_0146789Val := by
  all_goals rfl

def OuterDet0S3_0234589Val : UPoly := [(3, [(-1, (1, 0, 0, 0, 0))]), (4, [(1, (0, 0, 0, 0, 1)), (1, (1, 0, -1, 0, 0)), (-9, (1, 0, 0, 0, 0))]), (5, [(-1, (0, 0, -1, 0, 1)), (7, (0, 0, 0, 0, 1)), (5, (1, 0, -1, 0, 0)), (-27, (1, 0, 0, 0, 0))]), (6, [(-3, (0, 0, -1, 0, 1)), (13, (0, 0, 0, 0, 1)), (1, (1, 0, -1, -1, 0)), (7, (1, 0, -1, 0, 0)), (-1, (1, 0, 0, -1, 0)), (-31, (1, 0, 0, 0, 0)), (-1, (1, 0, 0, 1, 0))]), (7, [(-1, (0, 0, -1, -1, 1)), (-1, (0, 0, -1, 0, 1)), (1, (0, 0, 0, -1, 1)), (5, (0, 0, 0, 0, 1)), (1, (0, 0, 0, 1, 1)), (2, (1, 0, -1, -1, 0)), (2, (1, 0, -1, 0, 0)), (-2, (1, 0, 0, -1, 0)), (-10, (1, 0, 0, 0, 0)), (-2, (1, 0, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_0234589 : detFuel 7 OuterDet0M [0, 2, 3, 4, 5, 8, 9] 3 = OuterDet0S3_0234589Val := by
  all_goals rfl

def OuterDet0S3_0234689Val : UPoly := [(2, [(-1, (0, 0, 0, 0, 0))]), (3, [(1, (0, 0, -1, 0, 0)), (-11, (0, 0, 0, 0, 0))]), (4, [(8, (0, 0, -1, 0, 0)), (-44, (0, 0, 0, 0, 0))]), (5, [(1, (0, 0, -1, -1, 0)), (21, (0, 0, -1, 0, 0)), (-1, (0, 0, 0, -1, 0)), (-78, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, 0))]), (6, [(5, (0, 0, -1, -1, 0)), (20, (0, 0, -1, 0, 0)), (-4, (0, 0, 0, -1, 0)), (-59, (0, 0, 0, 0, 0)), (-4, (0, 0, 0, 1, 0))]), (7, [(5, (0, 0, -1, -1, 0)), (5, (0, 0, -1, 0, 0)), (-3, (0, 0, 0, -1, 0)), (-15, (0, 0, 0, 0, 0)), (-3, (0, 0, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_0234689 : detFuel 7 OuterDet0M [0, 2, 3, 4, 6, 8, 9] 3 = OuterDet0S3_0234689Val := by
  all_goals rfl

def OuterDet0S3_0234789Val : UPoly := [(2, [(1, (0, -1, 0, 0, 0))]), (3, [(10, (0, -1, 0, 0, 0))]), (4, [(1, (0, -1, -1, 0, 0)), (34, (0, -1, 0, 0, 0))]), (5, [(5, (0, -1, -1, 0, 0)), (1, (0, -1, 0, -1, 0)), (47, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, 0))]), (6, [(1, (0, -1, -1, -1, 0)), (7, (0, -1, -1, 0, 0)), (2, (0, -1, 0, -1, 0)), (23, (0, -1, 0, 0, 0)), (2, (0, -1, 0, 1, 0))]), (7, [(2, (0, -1, -1, -1, 0)), (2, (0, -1, -1, 0, 0)), (2, (0, -1, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_0234789 : detFuel 7 OuterDet0M [0, 2, 3, 4, 7, 8, 9] 3 = OuterDet0S3_0234789Val := by
  all_goals rfl

def OuterDet0S3_0245789Val : UPoly := [(3, [(1, (1, 0, 0, 0, 0))]), (4, [(-1, (0, 0, 0, 0, 1)), (8, (1, 0, 0, 0, 0)), (-1, (1, 0, 1, 0, 0))]), (5, [(-6, (0, 0, 0, 0, 1)), (1, (0, 0, 1, 0, 1)), (22, (1, 0, 0, 0, 0)), (-5, (1, 0, 1, 0, 0))]), (6, [(-10, (0, 0, 0, 0, 1)), (3, (0, 0, 1, 0, 1)), (24, (1, 0, 0, 0, 0)), (-7, (1, 0, 1, 0, 0)), (-1, (1, 0, 1, 1, 0))]), (7, [(-4, (0, 0, 0, 0, 1)), (1, (0, 0, 1, 0, 1)), (1, (0, 0, 1, 1, 1)), (8, (1, 0, 0, 0, 0)), (-2, (1, 0, 1, 0, 0)), (-2, (1, 0, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_0245789 : detFuel 7 OuterDet0M [0, 2, 4, 5, 7, 8, 9] 3 = OuterDet0S3_0245789Val := by
  all_goals rfl

def OuterDet0S3_0246789Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(11, (0, 0, 0, 0, 0)), (-1, (0, 0, 1, 0, 0))]), (4, [(44, (0, 0, 0, 0, 0)), (-7, (0, 0, 1, 0, 0))]), (5, [(78, (0, 0, 0, 0, 0)), (-16, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 1, 0))]), (6, [(59, (0, 0, 0, 0, 0)), (-13, (0, 0, 1, 0, 0)), (-4, (0, 0, 1, 1, 0))]), (7, [(14, (0, 0, 0, 0, 0)), (-3, (0, 0, 1, 0, 0)), (-3, (0, 0, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_0246789 : detFuel 7 OuterDet0M [0, 2, 4, 6, 7, 8, 9] 3 = OuterDet0S3_0246789Val := by
  all_goals rfl

def OuterDet0S3_0345689Val : UPoly := [(3, [(1, (1, 1, 0, 0, 0))]), (4, [(-1, (0, 1, 0, 0, 1)), (9, (1, 1, 0, 0, 0))]), (5, [(-7, (0, 1, 0, 0, 1)), (27, (1, 1, 0, 0, 0))]), (6, [(-13, (0, 1, 0, 0, 1)), (1, (1, 1, 0, -1, 0)), (31, (1, 1, 0, 0, 0)), (1, (1, 1, 0, 1, 0))]), (7, [(-1, (0, 1, 0, -1, 1)), (-5, (0, 1, 0, 0, 1)), (-1, (0, 1, 0, 1, 1)), (2, (1, 1, 0, -1, 0)), (10, (1, 1, 0, 0, 0)), (2, (1, 1, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_0345689 : detFuel 7 OuterDet0M [0, 3, 4, 5, 6, 8, 9] 3 = OuterDet0S3_0345689Val := by
  all_goals rfl

def OuterDet0S3_0345789Val : UPoly := [(2, [(1, (1, 0, 0, 0, 0))]), (3, [(-1, (0, 0, 0, 0, 1)), (11, (1, 0, 0, 0, 0))]), (4, [(-9, (0, 0, 0, 0, 1)), (43, (1, 0, 0, 0, 0))]), (5, [(-25, (0, 0, 0, 0, 1)), (1, (1, 0, 0, -1, 0)), (74, (1, 0, 0, 0, 0)), (1, (1, 0, 0, 1, 0))]), (6, [(-1, (0, 0, 0, -1, 1)), (-24, (0, 0, 0, 0, 1)), (-1, (0, 0, 0, 1, 1)), (3, (1, 0, 0, -1, 0)), (54, (1, 0, 0, 0, 0)), (3, (1, 0, 0, 1, 0))]), (7, [(-1, (0, 0, 0, -1, 1)), (-6, (0, 0, 0, 0, 1)), (-1, (0, 0, 0, 1, 1)), (2, (1, 0, 0, -1, 0)), (12, (1, 0, 0, 0, 0)), (2, (1, 0, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_0345789 : detFuel 7 OuterDet0M [0, 3, 4, 5, 7, 8, 9] 3 = OuterDet0S3_0345789Val := by
  all_goals rfl

def OuterDet0S3_0346789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(14, (0, 0, 0, 0, 0))]), (3, [(74, (0, 0, 0, 0, 0))]), (4, [(1, (0, 0, 0, -1, 0)), (185, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0))]), (5, [(6, (0, 0, 0, -1, 0)), (224, (0, 0, 0, 0, 0)), (6, (0, 0, 0, 1, 0))]), (6, [(9, (0, 0, 0, -1, 0)), (119, (0, 0, 0, 0, 0)), (9, (0, 0, 0, 1, 0))]), (7, [(3, (0, 0, 0, -1, 0)), (20, (0, 0, 0, 0, 0)), (3, (0, 0, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_0346789 : detFuel 7 OuterDet0M [0, 3, 4, 6, 7, 8, 9] 3 = OuterDet0S3_0346789Val := by
  all_goals rfl

def OuterDet0S3_0456789Val : UPoly := [(4, [(-1, (1, 1, 1, 0, 0))]), (5, [(1, (0, 1, 1, 0, 1)), (-5, (1, 1, 1, 0, 0))]), (6, [(3, (0, 1, 1, 0, 1)), (-7, (1, 1, 1, 0, 0)), (-1, (1, 1, 1, 1, 0))]), (7, [(1, (0, 1, 1, 0, 1)), (1, (0, 1, 1, 1, 1)), (-2, (1, 1, 1, 0, 0)), (-2, (1, 1, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_0456789 : detFuel 7 OuterDet0M [0, 4, 5, 6, 7, 8, 9] 3 = OuterDet0S3_0456789Val := by
  all_goals rfl

def OuterDet0S3_1234589Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(-1, (0, 0, -1, 0, 0)), (11, (0, 0, 0, 0, 0))]), (4, [(1, (-1, 0, 0, 0, 1)), (-7, (0, 0, -1, 0, 0)), (44, (0, 0, 0, 0, 0))]), (5, [(-1, (-1, 0, -1, 0, 1)), (7, (-1, 0, 0, 0, 1)), (-1, (0, 0, -1, -1, 0)), (-16, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (78, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0))]), (6, [(-3, (-1, 0, -1, 0, 1)), (13, (-1, 0, 0, 0, 1)), (-4, (0, 0, -1, -1, 0)), (-13, (0, 0, -1, 0, 0)), (4, (0, 0, 0, -1, 0)), (59, (0, 0, 0, 0, 0)), (4, (0, 0, 0, 1, 0))]), (7, [(-1, (-1, 0, -1, -1, 1)), (-1, (-1, 0, -1, 0, 1)), (1, (-1, 0, 0, -1, 1)), (5, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 1)), (-3, (0, 0, -1, -1, 0)), (-3, (0, 0, -1, 0, 0)), (3, (0, 0, 0, -1, 0)), (15, (0, 0, 0, 0, 0)), (3, (0, 0, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_1234589 : detFuel 7 OuterDet0M [1, 2, 3, 4, 5, 8, 9] 3 = OuterDet0S3_1234589Val := by
  all_goals rfl

def OuterDet0S3_1234689Val : UPoly := [(2, [(-1, (-1, 0, 0, 0, 0))]), (3, [(1, (-1, 0, -1, 0, 0)), (-10, (-1, 0, 0, 0, 0))]), (4, [(7, (-1, 0, -1, 0, 0)), (-35, (-1, 0, 0, 0, 0)), (-1, (0, 0, 0, 0, -1))]), (5, [(1, (-1, 0, -1, -1, 0)), (16, (-1, 0, -1, 0, 0)), (-1, (-1, 0, 0, -1, 0)), (-51, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 0, 1, 0)), (1, (0, 0, -1, 0, -1)), (-7, (0, 0, 0, 0, -1))]), (6, [(4, (-1, 0, -1, -1, 0)), (13, (-1, 0, -1, 0, 0)), (-3, (-1, 0, 0, -1, 0)), (-28, (-1, 0, 0, 0, 0)), (-3, (-1, 0, 0, 1, 0)), (3, (0, 0, -1, 0, -1)), (-13, (0, 0, 0, 0, -1))]), (7, [(3, (-1, 0, -1, -1, 0)), (3, (-1, 0, -1, 0, 0)), (-1, (-1, 0, 0, -1, 0)), (-5, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 0, 1, 0)), (1, (0, 0, -1, -1, -1)), (1, (0, 0, -1, 0, -1)), (-1, (0, 0, 0, -1, -1)), (-5, (0, 0, 0, 0, -1)), (-1, (0, 0, 0, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_1234689 : detFuel 7 OuterDet0M [1, 2, 3, 4, 6, 8, 9] 3 = OuterDet0S3_1234689Val := by
  all_goals rfl

def OuterDet0S3_1234789Val : UPoly := [(2, [(1, (-1, -1, 0, 0, 0))]), (3, [(10, (-1, -1, 0, 0, 0))]), (4, [(1, (-1, -1, -1, 0, 0)), (34, (-1, -1, 0, 0, 0))]), (5, [(5, (-1, -1, -1, 0, 0)), (1, (-1, -1, 0, -1, 0)), (47, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 1, 0))]), (6, [(1, (-1, -1, -1, -1, 0)), (7, (-1, -1, -1, 0, 0)), (2, (-1, -1, 0, -1, 0)), (23, (-1, -1, 0, 0, 0)), (2, (-1, -1, 0, 1, 0))]), (7, [(2, (-1, -1, -1, -1, 0)), (2, (-1, -1, -1, 0, 0)), (2, (-1, -1, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_1234789 : detFuel 7 OuterDet0M [1, 2, 3, 4, 7, 8, 9] 3 = OuterDet0S3_1234789Val := by
  all_goals rfl

def OuterDet0S3_1245789Val : UPoly := [(2, [(-1, (0, 0, 0, 0, 0))]), (3, [(-10, (0, 0, 0, 0, 0)), (1, (0, 0, 1, 0, 0))]), (4, [(-1, (-1, 0, 0, 0, 1)), (-37, (0, 0, 0, 0, 0)), (7, (0, 0, 1, 0, 0))]), (5, [(-6, (-1, 0, 0, 0, 1)), (1, (-1, 0, 1, 0, 1)), (-62, (0, 0, 0, 0, 0)), (16, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0))]), (6, [(-10, (-1, 0, 0, 0, 1)), (3, (-1, 0, 1, 0, 1)), (-46, (0, 0, 0, 0, 0)), (13, (0, 0, 1, 0, 0)), (4, (0, 0, 1, 1, 0))]), (7, [(-4, (-1, 0, 0, 0, 1)), (1, (-1, 0, 1, 0, 1)), (1, (-1, 0, 1, 1, 1)), (-12, (0, 0, 0, 0, 0)), (3, (0, 0, 1, 0, 0)), (3, (0, 0, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_1245789 : detFuel 7 OuterDet0M [1, 2, 4, 5, 7, 8, 9] 3 = OuterDet0S3_1245789Val := by
  all_goals rfl

def OuterDet0S3_1246789Val : UPoly := [(2, [(1, (-1, 0, 0, 0, 0))]), (3, [(10, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 1, 0, 0))]), (4, [(36, (-1, 0, 0, 0, 0)), (-6, (-1, 0, 1, 0, 0)), (1, (0, 0, 0, 0, -1))]), (5, [(56, (-1, 0, 0, 0, 0)), (-11, (-1, 0, 1, 0, 0)), (-1, (-1, 0, 1, 1, 0)), (6, (0, 0, 0, 0, -1)), (-1, (0, 0, 1, 0, -1))]), (6, [(35, (-1, 0, 0, 0, 0)), (-6, (-1, 0, 1, 0, 0)), (-3, (-1, 0, 1, 1, 0)), (10, (0, 0, 0, 0, -1)), (-3, (0, 0, 1, 0, -1))]), (7, [(6, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 1, 0, 0)), (-1, (-1, 0, 1, 1, 0)), (4, (0, 0, 0, 0, -1)), (-1, (0, 0, 1, 0, -1)), (-1, (0, 0, 1, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_1246789 : detFuel 7 OuterDet0M [1, 2, 4, 6, 7, 8, 9] 3 = OuterDet0S3_1246789Val := by
  all_goals rfl

def OuterDet0S3_1345689Val : UPoly := [(2, [(-1, (0, 1, 0, 0, 0))]), (3, [(-11, (0, 1, 0, 0, 0))]), (4, [(-1, (-1, 1, 0, 0, 1)), (-44, (0, 1, 0, 0, 0))]), (5, [(-7, (-1, 1, 0, 0, 1)), (-1, (0, 1, 0, -1, 0)), (-78, (0, 1, 0, 0, 0)), (-1, (0, 1, 0, 1, 0))]), (6, [(-13, (-1, 1, 0, 0, 1)), (-4, (0, 1, 0, -1, 0)), (-59, (0, 1, 0, 0, 0)), (-4, (0, 1, 0, 1, 0))]), (7, [(-1, (-1, 1, 0, -1, 1)), (-5, (-1, 1, 0, 0, 1)), (-1, (-1, 1, 0, 1, 1)), (-3, (0, 1, 0, -1, 0)), (-15, (0, 1, 0, 0, 0)), (-3, (0, 1, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_1345689 : detFuel 7 OuterDet0M [1, 3, 4, 5, 6, 8, 9] 3 = OuterDet0S3_1345689Val := by
  all_goals rfl

def OuterDet0S3_1345789Val : UPoly := [(1, [(-1, (0, 0, 0, 0, 0))]), (2, [(-13, (0, 0, 0, 0, 0))]), (3, [(-1, (-1, 0, 0, 0, 1)), (-64, (0, 0, 0, 0, 0))]), (4, [(-9, (-1, 0, 0, 0, 1)), (-1, (0, 0, 0, -1, 0)), (-151, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, 0))]), (5, [(-25, (-1, 0, 0, 0, 1)), (-5, (0, 0, 0, -1, 0)), (-177, (0, 0, 0, 0, 0)), (-5, (0, 0, 0, 1, 0))]), (6, [(-1, (-1, 0, 0, -1, 1)), (-24, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 0, 1, 1)), (-7, (0, 0, 0, -1, 0)), (-96, (0, 0, 0, 0, 0)), (-7, (0, 0, 0, 1, 0))]), (7, [(-1, (-1, 0, 0, -1, 1)), (-6, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 0, 1, 1)), (-3, (0, 0, 0, -1, 0)), (-18, (0, 0, 0, 0, 0)), (-3, (0, 0, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_1345789 : detFuel 7 OuterDet0M [1, 3, 4, 5, 7, 8, 9] 3 = OuterDet0S3_1345789Val := by
  all_goals rfl

def OuterDet0S3_1346789Val : UPoly := [(1, [(1, (-1, 0, 0, 0, 0))]), (2, [(13, (-1, 0, 0, 0, 0))]), (3, [(63, (-1, 0, 0, 0, 0)), (1, (0, 0, 0, 0, -1))]), (4, [(1, (-1, 0, 0, -1, 0)), (142, (-1, 0, 0, 0, 0)), (1, (-1, 0, 0, 1, 0)), (9, (0, 0, 0, 0, -1))]), (5, [(5, (-1, 0, 0, -1, 0)), (150, (-1, 0, 0, 0, 0)), (5, (-1, 0, 0, 1, 0)), (25, (0, 0, 0, 0, -1))]), (6, [(6, (-1, 0, 0, -1, 0)), (65, (-1, 0, 0, 0, 0)), (6, (-1, 0, 0, 1, 0)), (1, (0, 0, 0, -1, -1)), (24, (0, 0, 0, 0, -1)), (1, (0, 0, 0, 1, -1))]), (7, [(1, (-1, 0, 0, -1, 0)), (8, (-1, 0, 0, 0, 0)), (1, (-1, 0, 0, 1, 0)), (1, (0, 0, 0, -1, -1)), (6, (0, 0, 0, 0, -1)), (1, (0, 0, 0, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_1346789 : detFuel 7 OuterDet0M [1, 3, 4, 6, 7, 8, 9] 3 = OuterDet0S3_1346789Val := by
  all_goals rfl

def OuterDet0S3_1456789Val : UPoly := [(3, [(1, (0, 1, 1, 0, 0))]), (4, [(7, (0, 1, 1, 0, 0))]), (5, [(1, (-1, 1, 1, 0, 1)), (16, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 1, 0))]), (6, [(3, (-1, 1, 1, 0, 1)), (13, (0, 1, 1, 0, 0)), (4, (0, 1, 1, 1, 0))]), (7, [(1, (-1, 1, 1, 0, 1)), (1, (-1, 1, 1, 1, 1)), (3, (0, 1, 1, 0, 0)), (3, (0, 1, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_1456789 : detFuel 7 OuterDet0M [1, 4, 5, 6, 7, 8, 9] 3 = OuterDet0S3_1456789Val := by
  all_goals rfl

def OuterDet0S3_2345689Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(-1, (0, 0, -1, 0, 0)), (14, (0, 0, 0, 0, 0))]), (3, [(-11, (0, 0, -1, 0, 0)), (75, (0, 0, 0, 0, 0))]), (4, [(1, (-1, 0, 0, 0, 1)), (-1, (0, 0, -1, -1, 0)), (-43, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (192, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (1, 0, 0, 0, -1))]), (5, [(-1, (-1, 0, -1, 0, 1)), (7, (-1, 0, 0, 0, 1)), (-8, (0, 0, -1, -1, 0)), (-72, (0, 0, -1, 0, 0)), (7, (0, 0, 0, -1, 0)), (239, (0, 0, 0, 0, 0)), (7, (0, 0, 0, 1, 0)), (-1, (1, 0, -1, 0, -1)), (7, (1, 0, 0, 0, -1))]), (6, [(-3, (-1, 0, -1, 0, 1)), (13, (-1, 0, 0, 0, 1)), (-18, (0, 0, -1, -1, 0)), (-48, (0, 0, -1, 0, 0)), (13, (0, 0, 0, -1, 0)), (130, (0, 0, 0, 0, 0)), (13, (0, 0, 0, 1, 0)), (-3, (1, 0, -1, 0, -1)), (13, (1, 0, 0, 0, -1))]), (7, [(-1, (-1, 0, -1, -1, 1)), (-1, (-1, 0, -1, 0, 1)), (1, (-1, 0, 0, -1, 1)), (5, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 1)), (-10, (0, 0, -1, -1, 0)), (-10, (0, 0, -1, 0, 0)), (5, (0, 0, 0, -1, 0)), (25, (0, 0, 0, 0, 0)), (5, (0, 0, 0, 1, 0)), (-1, (1, 0, -1, -1, -1)), (-1, (1, 0, -1, 0, -1)), (1, (1, 0, 0, -1, -1)), (5, (1, 0, 0, 0, -1)), (1, (1, 0, 0, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_2345689 : detFuel 7 OuterDet0M [2, 3, 4, 5, 6, 8, 9] 3 = OuterDet0S3_2345689Val := by
  all_goals rfl

def OuterDet0S3_2345789Val : UPoly := [(1, [(-1, (0, -1, 0, 0, 0))]), (2, [(-13, (0, -1, 0, 0, 0))]), (3, [(-1, (0, -1, -1, 0, 0)), (-63, (0, -1, 0, 0, 0))]), (4, [(-8, (0, -1, -1, 0, 0)), (-1, (0, -1, 0, -1, 0)), (-141, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 1, 0))]), (5, [(-1, (0, -1, -1, -1, 0)), (-21, (0, -1, -1, 0, 0)), (-5, (0, -1, 0, -1, 0)), (-146, (0, -1, 0, 0, 0)), (-5, (0, -1, 0, 1, 0))]), (6, [(-5, (0, -1, -1, -1, 0)), (-20, (0, -1, -1, 0, 0)), (-5, (0, -1, 0, -1, 0)), (-60, (0, -1, 0, 0, 0)), (-5, (0, -1, 0, 1, 0))]), (7, [(-5, (0, -1, -1, -1, 0)), (-5, (0, -1, -1, 0, 0)), (-5, (0, -1, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_2345789 : detFuel 7 OuterDet0M [2, 3, 4, 5, 7, 8, 9] 3 = OuterDet0S3_2345789Val := by
  all_goals rfl

def OuterDet0S3_2346789Val : UPoly := [(2, [(-1, (-1, -1, 0, 0, 0))]), (3, [(-10, (-1, -1, 0, 0, 0)), (1, (0, -1, 0, 0, -1))]), (4, [(-1, (-1, -1, -1, 0, 0)), (-34, (-1, -1, 0, 0, 0)), (8, (0, -1, 0, 0, -1))]), (5, [(-5, (-1, -1, -1, 0, 0)), (-1, (-1, -1, 0, -1, 0)), (-47, (-1, -1, 0, 0, 0)), (-1, (-1, -1, 0, 1, 0)), (1, (0, -1, -1, 0, -1)), (18, (0, -1, 0, 0, -1))]), (6, [(-1, (-1, -1, -1, -1, 0)), (-7, (-1, -1, -1, 0, 0)), (-2, (-1, -1, 0, -1, 0)), (-23, (-1, -1, 0, 0, 0)), (-2, (-1, -1, 0, 1, 0)), (3, (0, -1, -1, 0, -1)), (1, (0, -1, 0, -1, -1)), (11, (0, -1, 0, 0, -1)), (1, (0, -1, 0, 1, -1))]), (7, [(-2, (-1, -1, -1, -1, 0)), (-2, (-1, -1, -1, 0, 0)), (-2, (-1, -1, 0, 0, 0)), (1, (0, -1, -1, -1, -1)), (1, (0, -1, -1, 0, -1)), (1, (0, -1, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_2346789 : detFuel 7 OuterDet0M [2, 3, 4, 6, 7, 8, 9] 3 = OuterDet0S3_2346789Val := by
  all_goals rfl

def OuterDet0S3_2456789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(14, (0, 0, 0, 0, 0)), (-1, (0, 0, 1, 0, 0))]), (3, [(75, (0, 0, 0, 0, 0)), (-10, (0, 0, 1, 0, 0))]), (4, [(1, (-1, 0, 0, 0, 1)), (193, (0, 0, 0, 0, 0)), (-35, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 1, 0)), (1, (1, 0, 0, 0, -1))]), (5, [(6, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 1, 0, 1)), (244, (0, 0, 0, 0, 0)), (-51, (0, 0, 1, 0, 0)), (-7, (0, 0, 1, 1, 0)), (6, (1, 0, 0, 0, -1)), (-1, (1, 0, 1, 0, -1))]), (6, [(10, (-1, 0, 0, 0, 1)), (-3, (-1, 0, 1, 0, 1)), (137, (0, 0, 0, 0, 0)), (-28, (0, 0, 1, 0, 0)), (-13, (0, 0, 1, 1, 0)), (10, (1, 0, 0, 0, -1)), (-3, (1, 0, 1, 0, -1))]), (7, [(4, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 1, 0, 1)), (-1, (-1, 0, 1, 1, 1)), (25, (0, 0, 0, 0, 0)), (-5, (0, 0, 1, 0, 0)), (-5, (0, 0, 1, 1, 0)), (4, (1, 0, 0, 0, -1)), (-1, (1, 0, 1, 0, -1)), (-1, (1, 0, 1, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_2456789 : detFuel 7 OuterDet0M [2, 4, 5, 6, 7, 8, 9] 3 = OuterDet0S3_2456789Val := by
  all_goals rfl

def OuterDet0S3_3456789Val : UPoly := [(0, [(1, (0, 0, 0, 0, 0))]), (1, [(17, (0, 0, 0, 0, 0))]), (2, [(114, (0, 0, 0, 0, 0))]), (3, [(1, (-1, 0, 0, 0, 1)), (1, (0, 0, 0, -1, 0)), (384, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (1, 0, 0, 0, -1))]), (4, [(9, (-1, 0, 0, 0, 1)), (9, (0, 0, 0, -1, 0)), (685, (0, 0, 0, 0, 0)), (9, (0, 0, 0, 1, 0)), (9, (1, 0, 0, 0, -1))]), (5, [(25, (-1, 0, 0, 0, 1)), (25, (0, 0, 0, -1, 0)), (625, (0, 0, 0, 0, 0)), (25, (0, 0, 0, 1, 0)), (25, (1, 0, 0, 0, -1))]), (6, [(1, (-1, 0, 0, -1, 1)), (24, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 1)), (23, (0, 0, 0, -1, 0)), (258, (0, 0, 0, 0, 0)), (23, (0, 0, 0, 1, 0)), (1, (1, 0, 0, -1, -1)), (24, (1, 0, 0, 0, -1)), (1, (1, 0, 0, 1, -1))]), (7, [(1, (-1, 0, 0, -1, 1)), (6, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 1)), (5, (0, 0, 0, -1, 0)), (35, (0, 0, 0, 0, 0)), (5, (0, 0, 0, 1, 0)), (1, (1, 0, 0, -1, -1)), (6, (1, 0, 0, 0, -1)), (1, (1, 0, 0, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S3_3456789 : detFuel 7 OuterDet0M [3, 4, 5, 6, 7, 8, 9] 3 = OuterDet0S3_3456789Val := by
  all_goals rfl

def OuterDet0S2_01234789Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(-1, (0, -1, 0, 0, 0)), (14, (0, 0, 0, 0, 0))]), (4, [(-10, (0, -1, 0, 0, 0)), (74, (0, 0, 0, 0, 0))]), (5, [(-1, (0, -1, -1, 0, 0)), (-34, (0, -1, 0, 0, 0)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (186, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0))]), (6, [(-5, (0, -1, -1, 0, 0)), (-1, (0, -1, 0, -1, 0)), (-47, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 1, 0)), (5, (0, 0, -1, 0, 0)), (6, (0, 0, 0, -1, 0)), (227, (0, 0, 0, 0, 0)), (6, (0, 0, 0, 1, 0)), (5, (0, 0, 1, 0, 0))]), (7, [(-1, (0, -1, -1, -1, 0)), (-7, (0, -1, -1, 0, 0)), (-2, (0, -1, 0, -1, 0)), (-23, (0, -1, 0, 0, 0)), (-2, (0, -1, 0, 1, 0)), (1, (0, 0, -1, -1, 0)), (7, (0, 0, -1, 0, 0)), (10, (0, 0, 0, -1, 0)), (119, (0, 0, 0, 0, 0)), (10, (0, 0, 0, 1, 0)), (7, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0))]), (8, [(-2, (0, -1, -1, -1, 0)), (-2, (0, -1, -1, 0, 0)), (-2, (0, -1, 0, 0, 0)), (2, (0, 0, -1, -1, 0)), (2, (0, 0, -1, 0, 0)), (4, (0, 0, 0, -1, 0)), (18, (0, 0, 0, 0, 0)), (4, (0, 0, 0, 1, 0)), (2, (0, 0, 1, 0, 0)), (2, (0, 0, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S2_01234789 : detFuel 8 OuterDet0M [0, 1, 2, 3, 4, 7, 8, 9] 2 = OuterDet0S2_01234789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet0M [0, 2, 3, 4, 7, 8, 9] 3))) (addUP (mulEntry (Entry.diag 3) (detFuel 7 OuterDet0M [0, 1, 3, 4, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet0M [0, 1, 2, 4, 7, 8, 9] 3))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet0M [0, 1, 2, 3, 4, 8, 9] 3))) ([])))) = OuterDet0S2_01234789Val
  rw [OuterDet0S3_0234789, OuterDet0S3_0134789, OuterDet0S3_0124789, OuterDet0S3_0123489]
  all_goals rfl

def OuterDet0S2_01346789Val : UPoly := [(2, [(-1, (0, 0, 0, 0, 0))]), (3, [(-14, (0, 0, 0, 0, 0)), (1, (0, 1, 0, 0, 0))]), (4, [(-74, (0, 0, 0, 0, 0)), (10, (0, 1, 0, 0, 0))]), (5, [(-1, (0, 0, 0, -1, 0)), (-185, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, 0)), (34, (0, 1, 0, 0, 0)), (1, (0, 1, 1, 0, 0))]), (6, [(-6, (0, 0, 0, -1, 0)), (-224, (0, 0, 0, 0, 0)), (-6, (0, 0, 0, 1, 0)), (1, (0, 1, 0, -1, 0)), (47, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, 0)), (5, (0, 1, 1, 0, 0))]), (7, [(-9, (0, 0, 0, -1, 0)), (-119, (0, 0, 0, 0, 0)), (-9, (0, 0, 0, 1, 0)), (2, (0, 1, 0, -1, 0)), (23, (0, 1, 0, 0, 0)), (2, (0, 1, 0, 1, 0)), (7, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 1, 0))]), (8, [(-3, (0, 0, 0, -1, 0)), (-20, (0, 0, 0, 0, 0)), (-3, (0, 0, 0, 1, 0)), (2, (0, 1, 0, 0, 0)), (2, (0, 1, 1, 0, 0)), (2, (0, 1, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S2_01346789 : detFuel 8 OuterDet0M [0, 1, 3, 4, 6, 7, 8, 9] 2 = OuterDet0S2_01346789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet0M [0, 3, 4, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet0M [0, 1, 4, 6, 7, 8, 9] 3)) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 OuterDet0M [0, 1, 3, 4, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet0M [0, 1, 3, 4, 6, 8, 9] 3))) ([])))) = OuterDet0S2_01346789Val
  rw [OuterDet0S3_0346789, OuterDet0S3_0146789, OuterDet0S3_0134789, OuterDet0S3_0134689]
  all_goals rfl

def OuterDet0S2_02345789Val : UPoly := [(2, [(-1, (1, 0, 0, 0, 0))]), (3, [(1, (0, 0, 0, 0, 1)), (-14, (1, 0, 0, 0, 0))]), (4, [(12, (0, 0, 0, 0, 1)), (-74, (1, 0, 0, 0, 0))]), (5, [(50, (0, 0, 0, 0, 1)), (-1, (1, 0, -1, 0, 0)), (-1, (1, 0, 0, -1, 0)), (-186, (1, 0, 0, 0, 0)), (-1, (1, 0, 0, 1, 0)), (-1, (1, 0, 1, 0, 0))]), (6, [(1, (0, 0, -1, 0, 1)), (1, (0, 0, 0, -1, 1)), (86, (0, 0, 0, 0, 1)), (1, (0, 0, 0, 1, 1)), (1, (0, 0, 1, 0, 1)), (-5, (1, 0, -1, 0, 0)), (-6, (1, 0, 0, -1, 0)), (-227, (1, 0, 0, 0, 0)), (-6, (1, 0, 0, 1, 0)), (-5, (1, 0, 1, 0, 0))]), (7, [(3, (0, 0, -1, 0, 1)), (4, (0, 0, 0, -1, 1)), (55, (0, 0, 0, 0, 1)), (4, (0, 0, 0, 1, 1)), (3, (0, 0, 1, 0, 1)), (-1, (1, 0, -1, -1, 0)), (-7, (1, 0, -1, 0, 0)), (-10, (1, 0, 0, -1, 0)), (-119, (1, 0, 0, 0, 0)), (-10, (1, 0, 0, 1, 0)), (-7, (1, 0, 1, 0, 0)), (-1, (1, 0, 1, 1, 0))]), (8, [(1, (0, 0, -1, -1, 1)), (1, (0, 0, -1, 0, 1)), (2, (0, 0, 0, -1, 1)), (9, (0, 0, 0, 0, 1)), (2, (0, 0, 0, 1, 1)), (1, (0, 0, 1, 0, 1)), (1, (0, 0, 1, 1, 1)), (-2, (1, 0, -1, -1, 0)), (-2, (1, 0, -1, 0, 0)), (-4, (1, 0, 0, -1, 0)), (-18, (1, 0, 0, 0, 0)), (-4, (1, 0, 0, 1, 0)), (-2, (1, 0, 1, 0, 0)), (-2, (1, 0, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S2_02345789 : detFuel 8 OuterDet0M [0, 2, 3, 4, 5, 7, 8, 9] 2 = OuterDet0S2_02345789Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 OuterDet0M [0, 3, 4, 5, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet0M [0, 2, 4, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet0M [0, 2, 3, 4, 5, 8, 9] 3))) ([]))) = OuterDet0S2_02345789Val
  rw [OuterDet0S3_0345789, OuterDet0S3_0245789, OuterDet0S3_0234589]
  all_goals rfl

def OuterDet0S2_02346789Val : UPoly := [(1, [(-1, (0, 0, 0, 0, 0))]), (2, [(-17, (0, 0, 0, 0, 0))]), (3, [(-113, (0, 0, 0, 0, 0))]), (4, [(-1, (0, 0, -1, 0, 0)), (-1, (0, 0, 0, -1, 0)), (-375, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, 0, 0))]), (5, [(-7, (0, 0, -1, 0, 0)), (-9, (0, 0, 0, -1, 0)), (-657, (0, 0, 0, 0, 0)), (-9, (0, 0, 0, 1, 0)), (-7, (0, 0, 1, 0, 0))]), (6, [(-1, (0, 0, -1, -1, 0)), (-16, (0, 0, -1, 0, 0)), (-25, (0, 0, 0, -1, 0)), (-588, (0, 0, 0, 0, 0)), (-25, (0, 0, 0, 1, 0)), (-16, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 1, 0))]), (7, [(-4, (0, 0, -1, -1, 0)), (-13, (0, 0, -1, 0, 0)), (-24, (0, 0, 0, -1, 0)), (-236, (0, 0, 0, 0, 0)), (-24, (0, 0, 0, 1, 0)), (-13, (0, 0, 1, 0, 0)), (-4, (0, 0, 1, 1, 0))]), (8, [(-3, (0, 0, -1, -1, 0)), (-3, (0, 0, -1, 0, 0)), (-6, (0, 0, 0, -1, 0)), (-29, (0, 0, 0, 0, 0)), (-6, (0, 0, 0, 1, 0)), (-3, (0, 0, 1, 0, 0)), (-3, (0, 0, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S2_02346789 : detFuel 8 OuterDet0M [0, 2, 3, 4, 6, 7, 8, 9] 2 = OuterDet0S2_02346789Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 OuterDet0M [0, 3, 4, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet0M [0, 2, 4, 6, 7, 8, 9] 3)) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 OuterDet0M [0, 2, 3, 4, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet0M [0, 2, 3, 4, 6, 8, 9] 3))) ([])))) = OuterDet0S2_02346789Val
  rw [OuterDet0S3_0346789, OuterDet0S3_0246789, OuterDet0S3_0234789, OuterDet0S3_0234689]
  all_goals rfl

def OuterDet0S2_03456789Val : UPoly := [(3, [(1, (1, 1, 0, 0, 0))]), (4, [(-1, (0, 1, 0, 0, 1)), (10, (1, 1, 0, 0, 0))]), (5, [(-8, (0, 1, 0, 0, 1)), (34, (1, 1, 0, 0, 0)), (1, (1, 1, 1, 0, 0))]), (6, [(-18, (0, 1, 0, 0, 1)), (-1, (0, 1, 1, 0, 1)), (1, (1, 1, 0, -1, 0)), (47, (1, 1, 0, 0, 0)), (1, (1, 1, 0, 1, 0)), (5, (1, 1, 1, 0, 0))]), (7, [(-1, (0, 1, 0, -1, 1)), (-11, (0, 1, 0, 0, 1)), (-1, (0, 1, 0, 1, 1)), (-3, (0, 1, 1, 0, 1)), (2, (1, 1, 0, -1, 0)), (23, (1, 1, 0, 0, 0)), (2, (1, 1, 0, 1, 0)), (7, (1, 1, 1, 0, 0)), (1, (1, 1, 1, 1, 0))]), (8, [(-1, (0, 1, 0, 0, 1)), (-1, (0, 1, 1, 0, 1)), (-1, (0, 1, 1, 1, 1)), (2, (1, 1, 0, 0, 0)), (2, (1, 1, 1, 0, 0)), (2, (1, 1, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S2_03456789 : detFuel 8 OuterDet0M [0, 3, 4, 5, 6, 7, 8, 9] 2 = OuterDet0S2_03456789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet0M [0, 4, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 OuterDet0M [0, 3, 4, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet0M [0, 3, 4, 5, 6, 8, 9] 3))) ([]))) = OuterDet0S2_03456789Val
  rw [OuterDet0S3_0456789, OuterDet0S3_0345789, OuterDet0S3_0345689]
  all_goals rfl

def OuterDet0S2_12345789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(-1, (0, -1, 0, 0, 0)), (16, (0, 0, 0, 0, 0))]), (3, [(1, (-1, 0, 0, 0, 1)), (-13, (0, -1, 0, 0, 0)), (101, (0, 0, 0, 0, 0))]), (4, [(12, (-1, 0, 0, 0, 1)), (-1, (0, -1, -1, 0, 0)), (-63, (0, -1, 0, 0, 0)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (322, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0))]), (5, [(50, (-1, 0, 0, 0, 1)), (-8, (0, -1, -1, 0, 0)), (-1, (0, -1, 0, -1, 0)), (-141, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 1, 0)), (7, (0, 0, -1, 0, 0)), (8, (0, 0, 0, -1, 0)), (549, (0, 0, 0, 0, 0)), (8, (0, 0, 0, 1, 0)), (7, (0, 0, 1, 0, 0))]), (6, [(1, (-1, 0, -1, 0, 1)), (1, (-1, 0, 0, -1, 1)), (86, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 1)), (1, (-1, 0, 1, 0, 1)), (-1, (0, -1, -1, -1, 0)), (-21, (0, -1, -1, 0, 0)), (-5, (0, -1, 0, -1, 0)), (-146, (0, -1, 0, 0, 0)), (-5, (0, -1, 0, 1, 0)), (1, (0, 0, -1, -1, 0)), (16, (0, 0, -1, 0, 0)), (21, (0, 0, 0, -1, 0)), (487, (0, 0, 0, 0, 0)), (21, (0, 0, 0, 1, 0)), (16, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0))]), (7, [(3, (-1, 0, -1, 0, 1)), (4, (-1, 0, 0, -1, 1)), (55, (-1, 0, 0, 0, 1)), (4, (-1, 0, 0, 1, 1)), (3, (-1, 0, 1, 0, 1)), (-5, (0, -1, -1, -1, 0)), (-20, (0, -1, -1, 0, 0)), (-5, (0, -1, 0, -1, 0)), (-60, (0, -1, 0, 0, 0)), (-5, (0, -1, 0, 1, 0)), (4, (0, 0, -1, -1, 0)), (13, (0, 0, -1, 0, 0)), (20, (0, 0, 0, -1, 0)), (201, (0, 0, 0, 0, 0)), (20, (0, 0, 0, 1, 0)), (13, (0, 0, 1, 0, 0)), (4, (0, 0, 1, 1, 0))]), (8, [(1, (-1, 0, -1, -1, 1)), (1, (-1, 0, -1, 0, 1)), (2, (-1, 0, 0, -1, 1)), (9, (-1, 0, 0, 0, 1)), (2, (-1, 0, 0, 1, 1)), (1, (-1, 0, 1, 0, 1)), (1, (-1, 0, 1, 1, 1)), (-5, (0, -1, -1, -1, 0)), (-5, (0, -1, -1, 0, 0)), (-5, (0, -1, 0, 0, 0)), (3, (0, 0, -1, -1, 0)), (3, (0, 0, -1, 0, 0)), (6, (0, 0, 0, -1, 0)), (27, (0, 0, 0, 0, 0)), (6, (0, 0, 0, 1, 0)), (3, (0, 0, 1, 0, 0)), (3, (0, 0, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S2_12345789 : detFuel 8 OuterDet0M [1, 2, 3, 4, 5, 7, 8, 9] 2 = OuterDet0S2_12345789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet0M [2, 3, 4, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 OuterDet0M [1, 3, 4, 5, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet0M [1, 2, 4, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet0M [1, 2, 3, 4, 5, 8, 9] 3))) ([])))) = OuterDet0S2_12345789Val
  rw [OuterDet0S3_2345789, OuterDet0S3_1345789, OuterDet0S3_1245789, OuterDet0S3_1234589]
  all_goals rfl

def OuterDet0S2_12346789Val : UPoly := [(1, [(-1, (-1, 0, 0, 0, 0))]), (2, [(-16, (-1, 0, 0, 0, 0))]), (3, [(-1, (-1, -1, 0, 0, 0)), (-99, (-1, 0, 0, 0, 0)), (-1, (0, 0, 0, 0, -1))]), (4, [(-10, (-1, -1, 0, 0, 0)), (-1, (-1, 0, -1, 0, 0)), (-1, (-1, 0, 0, -1, 0)), (-301, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 0, 1, 0)), (-1, (-1, 0, 1, 0, 0)), (1, (0, -1, 0, 0, -1)), (-12, (0, 0, 0, 0, -1))]), (5, [(-1, (-1, -1, -1, 0, 0)), (-34, (-1, -1, 0, 0, 0)), (-6, (-1, 0, -1, 0, 0)), (-8, (-1, 0, 0, -1, 0)), (-471, (-1, 0, 0, 0, 0)), (-8, (-1, 0, 0, 1, 0)), (-6, (-1, 0, 1, 0, 0)), (8, (0, -1, 0, 0, -1)), (-50, (0, 0, 0, 0, -1))]), (6, [(-5, (-1, -1, -1, 0, 0)), (-1, (-1, -1, 0, -1, 0)), (-47, (-1, -1, 0, 0, 0)), (-1, (-1, -1, 0, 1, 0)), (-1, (-1, 0, -1, -1, 0)), (-11, (-1, 0, -1, 0, 0)), (-19, (-1, 0, 0, -1, 0)), (-361, (-1, 0, 0, 0, 0)), (-19, (-1, 0, 0, 1, 0)), (-11, (-1, 0, 1, 0, 0)), (-1, (-1, 0, 1, 1, 0)), (1, (0, -1, -1, 0, -1)), (18, (0, -1, 0, 0, -1)), (-1, (0, 0, -1, 0, -1)), (-1, (0, 0, 0, -1, -1)), (-86, (0, 0, 0, 0, -1)), (-1, (0, 0, 0, 1, -1)), (-1, (0, 0, 1, 0, -1))]), (7, [(-1, (-1, -1, -1, -1, 0)), (-7, (-1, -1, -1, 0, 0)), (-2, (-1, -1, 0, -1, 0)), (-23, (-1, -1, 0, 0, 0)), (-2, (-1, -1, 0, 1, 0)), (-3, (-1, 0, -1, -1, 0)), (-6, (-1, 0, -1, 0, 0)), (-14, (-1, 0, 0, -1, 0)), (-117, (-1, 0, 0, 0, 0)), (-14, (-1, 0, 0, 1, 0)), (-6, (-1, 0, 1, 0, 0)), (-3, (-1, 0, 1, 1, 0)), (3, (0, -1, -1, 0, -1)), (1, (0, -1, 0, -1, -1)), (11, (0, -1, 0, 0, -1)), (1, (0, -1, 0, 1, -1)), (-3, (0, 0, -1, 0, -1)), (-4, (0, 0, 0, -1, -1)), (-55, (0, 0, 0, 0, -1)), (-4, (0, 0, 0, 1, -1)), (-3, (0, 0, 1, 0, -1))]), (8, [(-2, (-1, -1, -1, -1, 0)), (-2, (-1, -1, -1, 0, 0)), (-2, (-1, -1, 0, 0, 0)), (-1, (-1, 0, -1, -1, 0)), (-1, (-1, 0, -1, 0, 0)), (-2, (-1, 0, 0, -1, 0)), (-11, (-1, 0, 0, 0, 0)), (-2, (-1, 0, 0, 1, 0)), (-1, (-1, 0, 1, 0, 0)), (-1, (-1, 0, 1, 1, 0)), (1, (0, -1, -1, -1, -1)), (1, (0, -1, -1, 0, -1)), (1, (0, -1, 0, 0, -1)), (-1, (0, 0, -1, -1, -1)), (-1, (0, 0, -1, 0, -1)), (-2, (0, 0, 0, -1, -1)), (-9, (0, 0, 0, 0, -1)), (-2, (0, 0, 0, 1, -1)), (-1, (0, 0, 1, 0, -1)), (-1, (0, 0, 1, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S2_12346789 : detFuel 8 OuterDet0M [1, 2, 3, 4, 6, 7, 8, 9] 2 = OuterDet0S2_12346789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet0M [2, 3, 4, 6, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 OuterDet0M [1, 3, 4, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet0M [1, 2, 4, 6, 7, 8, 9] 3)) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 OuterDet0M [1, 2, 3, 4, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet0M [1, 2, 3, 4, 6, 8, 9] 3))) ([]))))) = OuterDet0S2_12346789Val
  rw [OuterDet0S3_2346789, OuterDet0S3_1346789, OuterDet0S3_1246789, OuterDet0S3_1234789, OuterDet0S3_1234689]
  all_goals rfl

def OuterDet0S2_13456789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(17, (0, 0, 0, 0, 0)), (-1, (0, 1, 0, 0, 0))]), (3, [(114, (0, 0, 0, 0, 0)), (-12, (0, 1, 0, 0, 0))]), (4, [(1, (-1, 0, 0, 0, 1)), (-1, (-1, 1, 0, 0, 1)), (1, (0, 0, 0, -1, 0)), (384, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (-53, (0, 1, 0, 0, 0)), (-1, (0, 1, 1, 0, 0)), (1, (1, 0, 0, 0, -1))]), (5, [(9, (-1, 0, 0, 0, 1)), (-8, (-1, 1, 0, 0, 1)), (9, (0, 0, 0, -1, 0)), (685, (0, 0, 0, 0, 0)), (9, (0, 0, 0, 1, 0)), (-1, (0, 1, 0, -1, 0)), (-107, (0, 1, 0, 0, 0)), (-1, (0, 1, 0, 1, 0)), (-7, (0, 1, 1, 0, 0)), (9, (1, 0, 0, 0, -1))]), (6, [(25, (-1, 0, 0, 0, 1)), (-18, (-1, 1, 0, 0, 1)), (-1, (-1, 1, 1, 0, 1)), (25, (0, 0, 0, -1, 0)), (625, (0, 0, 0, 0, 0)), (25, (0, 0, 0, 1, 0)), (-4, (0, 1, 0, -1, 0)), (-99, (0, 1, 0, 0, 0)), (-4, (0, 1, 0, 1, 0)), (-16, (0, 1, 1, 0, 0)), (-1, (0, 1, 1, 1, 0)), (25, (1, 0, 0, 0, -1))]), (7, [(1, (-1, 0, 0, -1, 1)), (24, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 1)), (-1, (-1, 1, 0, -1, 1)), (-11, (-1, 1, 0, 0, 1)), (-1, (-1, 1, 0, 1, 1)), (-3, (-1, 1, 1, 0, 1)), (23, (0, 0, 0, -1, 0)), (258, (0, 0, 0, 0, 0)), (23, (0, 0, 0, 1, 0)), (-3, (0, 1, 0, -1, 0)), (-37, (0, 1, 0, 0, 0)), (-3, (0, 1, 0, 1, 0)), (-13, (0, 1, 1, 0, 0)), (-4, (0, 1, 1, 1, 0)), (1, (1, 0, 0, -1, -1)), (24, (1, 0, 0, 0, -1)), (1, (1, 0, 0, 1, -1))]), (8, [(1, (-1, 0, 0, -1, 1)), (6, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 1)), (-1, (-1, 1, 0, 0, 1)), (-1, (-1, 1, 1, 0, 1)), (-1, (-1, 1, 1, 1, 1)), (5, (0, 0, 0, -1, 0)), (35, (0, 0, 0, 0, 0)), (5, (0, 0, 0, 1, 0)), (-3, (0, 1, 0, 0, 0)), (-3, (0, 1, 1, 0, 0)), (-3, (0, 1, 1, 1, 0)), (1, (1, 0, 0, -1, -1)), (6, (1, 0, 0, 0, -1)), (1, (1, 0, 0, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S2_13456789 : detFuel 8 OuterDet0M [1, 3, 4, 5, 6, 7, 8, 9] 2 = OuterDet0S2_13456789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet0M [3, 4, 5, 6, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet0M [1, 4, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 OuterDet0M [1, 3, 4, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet0M [1, 3, 4, 5, 6, 8, 9] 3))) ([])))) = OuterDet0S2_13456789Val
  rw [OuterDet0S3_3456789, OuterDet0S3_1456789, OuterDet0S3_1345789, OuterDet0S3_1345689]
  all_goals rfl

def OuterDet0S2_23456789Val : UPoly := [(0, [(1, (0, 0, 0, 0, 0))]), (1, [(20, (0, 0, 0, 0, 0))]), (2, [(162, (0, 0, 0, 0, 0))]), (3, [(1, (-1, 0, 0, 0, 1)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (685, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0)), (1, (1, 0, 0, 0, -1))]), (4, [(12, (-1, 0, 0, 0, 1)), (10, (0, 0, -1, 0, 0)), (12, (0, 0, 0, -1, 0)), (1624, (0, 0, 0, 0, 0)), (12, (0, 0, 0, 1, 0)), (10, (0, 0, 1, 0, 0)), (12, (1, 0, 0, 0, -1))]), (5, [(50, (-1, 0, 0, 0, 1)), (1, (0, 0, -1, -1, 0)), (35, (0, 0, -1, 0, 0)), (50, (0, 0, 0, -1, 0)), (2154, (0, 0, 0, 0, 0)), (50, (0, 0, 0, 1, 0)), (35, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0)), (50, (1, 0, 0, 0, -1))]), (6, [(1, (-1, 0, -1, 0, 1)), (1, (-1, 0, 0, -1, 1)), (86, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 1)), (1, (-1, 0, 1, 0, 1)), (7, (0, 0, -1, -1, 0)), (51, (0, 0, -1, 0, 0)), (86, (0, 0, 0, -1, 0)), (1504, (0, 0, 0, 0, 0)), (86, (0, 0, 0, 1, 0)), (51, (0, 0, 1, 0, 0)), (7, (0, 0, 1, 1, 0)), (1, (1, 0, -1, 0, -1)), (1, (1, 0, 0, -1, -1)), (86, (1, 0, 0, 0, -1)), (1, (1, 0, 0, 1, -1)), (1, (1, 0, 1, 0, -1))]), (7, [(3, (-1, 0, -1, 0, 1)), (4, (-1, 0, 0, -1, 1)), (55, (-1, 0, 0, 0, 1)), (4, (-1, 0, 0, 1, 1)), (3, (-1, 0, 1, 0, 1)), (13, (0, 0, -1, -1, 0)), (28, (0, 0, -1, 0, 0)), (56, (0, 0, 0, -1, 0)), (482, (0, 0, 0, 0, 0)), (56, (0, 0, 0, 1, 0)), (28, (0, 0, 1, 0, 0)), (13, (0, 0, 1, 1, 0)), (3, (1, 0, -1, 0, -1)), (4, (1, 0, 0, -1, -1)), (55, (1, 0, 0, 0, -1)), (4, (1, 0, 0, 1, -1)), (3, (1, 0, 1, 0, -1))]), (8, [(1, (-1, 0, -1, -1, 1)), (1, (-1, 0, -1, 0, 1)), (2, (-1, 0, 0, -1, 1)), (9, (-1, 0, 0, 0, 1)), (2, (-1, 0, 0, 1, 1)), (1, (-1, 0, 1, 0, 1)), (1, (-1, 0, 1, 1, 1)), (5, (0, 0, -1, -1, 0)), (5, (0, 0, -1, 0, 0)), (10, (0, 0, 0, -1, 0)), (50, (0, 0, 0, 0, 0)), (10, (0, 0, 0, 1, 0)), (5, (0, 0, 1, 0, 0)), (5, (0, 0, 1, 1, 0)), (1, (1, 0, -1, -1, -1)), (1, (1, 0, -1, 0, -1)), (2, (1, 0, 0, -1, -1)), (9, (1, 0, 0, 0, -1)), (2, (1, 0, 0, 1, -1)), (1, (1, 0, 1, 0, -1)), (1, (1, 0, 1, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S2_23456789 : detFuel 8 OuterDet0M [2, 3, 4, 5, 6, 7, 8, 9] 2 = OuterDet0S2_23456789Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 7 OuterDet0M [3, 4, 5, 6, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet0M [2, 4, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 OuterDet0M [2, 3, 4, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet0M [2, 3, 4, 5, 6, 8, 9] 3))) ([])))) = OuterDet0S2_23456789Val
  rw [OuterDet0S3_3456789, OuterDet0S3_2456789, OuterDet0S3_2345789, OuterDet0S3_2345689]
  all_goals rfl

def OuterDet0S1_012346789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(-1, (-1, 0, 0, 0, 0)), (20, (0, 0, 0, 0, 0))]), (3, [(-16, (-1, 0, 0, 0, 0)), (162, (0, 0, 0, 0, 0))]), (4, [(-1, (-1, -1, 0, 0, 0)), (-99, (-1, 0, 0, 0, 0)), (1, (0, -1, 0, 0, 0)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (-1, (0, 0, 0, 0, -1)), (686, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0)), (1, (0, 1, 0, 0, 0))]), (5, [(-10, (-1, -1, 0, 0, 0)), (-1, (-1, 0, -1, 0, 0)), (-1, (-1, 0, 0, -1, 0)), (-301, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 0, 1, 0)), (-1, (-1, 0, 1, 0, 0)), (1, (0, -1, 0, 0, -1)), (10, (0, -1, 0, 0, 0)), (10, (0, 0, -1, 0, 0)), (12, (0, 0, 0, -1, 0)), (-12, (0, 0, 0, 0, -1)), (1634, (0, 0, 0, 0, 0)), (12, (0, 0, 0, 1, 0)), (10, (0, 0, 1, 0, 0)), (10, (0, 1, 0, 0, 0))]), (6, [(-1, (-1, -1, -1, 0, 0)), (-34, (-1, -1, 0, 0, 0)), (-6, (-1, 0, -1, 0, 0)), (-8, (-1, 0, 0, -1, 0)), (-471, (-1, 0, 0, 0, 0)), (-8, (-1, 0, 0, 1, 0)), (-6, (-1, 0, 1, 0, 0)), (1, (0, -1, -1, 0, 0)), (8, (0, -1, 0, 0, -1)), (34, (0, -1, 0, 0, 0)), (1, (0, 0, -1, -1, 0)), (36, (0, 0, -1, 0, 0)), (50, (0, 0, 0, -1, 0)), (-50, (0, 0, 0, 0, -1)), (2188, (0, 0, 0, 0, 0)), (50, (0, 0, 0, 1, 0)), (36, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0)), (34, (0, 1, 0, 0, 0)), (1, (0, 1, 1, 0, 0))]), (7, [(-5, (-1, -1, -1, 0, 0)), (-1, (-1, -1, 0, -1, 0)), (-47, (-1, -1, 0, 0, 0)), (-1, (-1, -1, 0, 1, 0)), (-1, (-1, 0, -1, -1, 0)), (-11, (-1, 0, -1, 0, 0)), (-19, (-1, 0, 0, -1, 0)), (-361, (-1, 0, 0, 0, 0)), (-19, (-1, 0, 0, 1, 0)), (-11, (-1, 0, 1, 0, 0)), (-1, (-1, 0, 1, 1, 0)), (1, (0, -1, -1, 0, -1)), (5, (0, -1, -1, 0, 0)), (1, (0, -1, 0, -1, 0)), (18, (0, -1, 0, 0, -1)), (47, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, 0)), (7, (0, 0, -1, -1, 0)), (-1, (0, 0, -1, 0, -1)), (56, (0, 0, -1, 0, 0)), (-1, (0, 0, 0, -1, -1)), (87, (0, 0, 0, -1, 0)), (-86, (0, 0, 0, 0, -1)), (1549, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, -1)), (87, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, 0, -1)), (56, (0, 0, 1, 0, 0)), (7, (0, 0, 1, 1, 0)), (1, (0, 1, 0, -1, 0)), (47, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, 0)), (5, (0, 1, 1, 0, 0))]), (8, [(-1, (-1, -1, -1, -1, 0)), (-7, (-1, -1, -1, 0, 0)), (-2, (-1, -1, 0, -1, 0)), (-23, (-1, -1, 0, 0, 0)), (-2, (-1, -1, 0, 1, 0)), (-3, (-1, 0, -1, -1, 0)), (-6, (-1, 0, -1, 0, 0)), (-14, (-1, 0, 0, -1, 0)), (-117, (-1, 0, 0, 0, 0)), (-14, (-1, 0, 0, 1, 0)), (-6, (-1, 0, 1, 0, 0)), (-3, (-1, 0, 1, 1, 0)), (1, (0, -1, -1, -1, 0)), (3, (0, -1, -1, 0, -1)), (7, (0, -1, -1, 0, 0)), (1, (0, -1, 0, -1, -1)), (2, (0, -1, 0, -1, 0)), (11, (0, -1, 0, 0, -1)), (23, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, -1)), (2, (0, -1, 0, 1, 0)), (14, (0, 0, -1, -1, 0)), (-3, (0, 0, -1, 0, -1)), (35, (0, 0, -1, 0, 0)), (-4, (0, 0, 0, -1, -1)), (59, (0, 0, 0, -1, 0)), (-55, (0, 0, 0, 0, -1)), (499, (0, 0, 0, 0, 0)), (-4, (0, 0, 0, 1, -1)), (59, (0, 0, 0, 1, 0)), (-3, (0, 0, 1, 0, -1)), (35, (0, 0, 1, 0, 0)), (14, (0, 0, 1, 1, 0)), (2, (0, 1, 0, -1, 0)), (23, (0, 1, 0, 0, 0)), (2, (0, 1, 0, 1, 0)), (7, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 1, 0))]), (9, [(-2, (-1, -1, -1, -1, 0)), (-2, (-1, -1, -1, 0, 0)), (-2, (-1, -1, 0, 0, 0)), (-1, (-1, 0, -1, -1, 0)), (-1, (-1, 0, -1, 0, 0)), (-2, (-1, 0, 0, -1, 0)), (-11, (-1, 0, 0, 0, 0)), (-2, (-1, 0, 0, 1, 0)), (-1, (-1, 0, 1, 0, 0)), (-1, (-1, 0, 1, 1, 0)), (1, (0, -1, -1, -1, -1)), (2, (0, -1, -1, -1, 0)), (1, (0, -1, -1, 0, -1)), (2, (0, -1, -1, 0, 0)), (1, (0, -1, 0, 0, -1)), (2, (0, -1, 0, 0, 0)), (-1, (0, 0, -1, -1, -1)), (7, (0, 0, -1, -1, 0)), (-1, (0, 0, -1, 0, -1)), (7, (0, 0, -1, 0, 0)), (-2, (0, 0, 0, -1, -1)), (11, (0, 0, 0, -1, 0)), (-9, (0, 0, 0, 0, -1)), (49, (0, 0, 0, 0, 0)), (-2, (0, 0, 0, 1, -1)), (11, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, 0, -1)), (7, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 1, -1)), (7, (0, 0, 1, 1, 0)), (2, (0, 1, 0, 0, 0)), (2, (0, 1, 1, 0, 0)), (2, (0, 1, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S1_012346789 : detFuel 9 OuterDet0M [0, 1, 2, 3, 4, 6, 7, 8, 9] 1 = OuterDet0S1_012346789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet0M [1, 2, 3, 4, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 8 OuterDet0M [0, 2, 3, 4, 6, 7, 8, 9] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet0M [0, 1, 3, 4, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet0M [0, 1, 2, 3, 4, 7, 8, 9] 2))) ([])))) = OuterDet0S1_012346789Val
  rw [OuterDet0S2_12346789, OuterDet0S2_02346789, OuterDet0S2_01346789, OuterDet0S2_01234789]
  all_goals rfl

def OuterDet0S1_023456789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(20, (0, 0, 0, 0, 0)), (-1, (1, 0, 0, 0, 0))]), (3, [(162, (0, 0, 0, 0, 0)), (-16, (1, 0, 0, 0, 0))]), (4, [(1, (-1, 0, 0, 0, 1)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (685, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 0, 1)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0)), (1, (1, 0, 0, 0, -1)), (-99, (1, 0, 0, 0, 0)), (-1, (1, 1, 0, 0, 0))]), (5, [(12, (-1, 0, 0, 0, 1)), (10, (0, 0, -1, 0, 0)), (12, (0, 0, 0, -1, 0)), (1624, (0, 0, 0, 0, 0)), (-12, (0, 0, 0, 0, 1)), (12, (0, 0, 0, 1, 0)), (10, (0, 0, 1, 0, 0)), (1, (0, 1, 0, 0, 1)), (-1, (1, 0, -1, 0, 0)), (-1, (1, 0, 0, -1, 0)), (12, (1, 0, 0, 0, -1)), (-301, (1, 0, 0, 0, 0)), (-1, (1, 0, 0, 1, 0)), (-1, (1, 0, 1, 0, 0)), (-10, (1, 1, 0, 0, 0))]), (6, [(50, (-1, 0, 0, 0, 1)), (1, (0, 0, -1, -1, 0)), (35, (0, 0, -1, 0, 0)), (50, (0, 0, 0, -1, 0)), (2154, (0, 0, 0, 0, 0)), (-50, (0, 0, 0, 0, 1)), (50, (0, 0, 0, 1, 0)), (35, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0)), (8, (0, 1, 0, 0, 1)), (-6, (1, 0, -1, 0, 0)), (-8, (1, 0, 0, -1, 0)), (50, (1, 0, 0, 0, -1)), (-471, (1, 0, 0, 0, 0)), (-8, (1, 0, 0, 1, 0)), (-6, (1, 0, 1, 0, 0)), (-34, (1, 1, 0, 0, 0)), (-1, (1, 1, 1, 0, 0))]), (7, [(1, (-1, 0, -1, 0, 1)), (1, (-1, 0, 0, -1, 1)), (86, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 1)), (1, (-1, 0, 1, 0, 1)), (7, (0, 0, -1, -1, 0)), (51, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 0, 1)), (86, (0, 0, 0, -1, 0)), (-1, (0, 0, 0, -1, 1)), (1504, (0, 0, 0, 0, 0)), (-86, (0, 0, 0, 0, 1)), (86, (0, 0, 0, 1, 0)), (-1, (0, 0, 0, 1, 1)), (51, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 0, 1)), (7, (0, 0, 1, 1, 0)), (18, (0, 1, 0, 0, 1)), (1, (0, 1, 1, 0, 1)), (-1, (1, 0, -1, -1, 0)), (1, (1, 0, -1, 0, -1)), (-11, (1, 0, -1, 0, 0)), (1, (1, 0, 0, -1, -1)), (-19, (1, 0, 0, -1, 0)), (86, (1, 0, 0, 0, -1)), (-361, (1, 0, 0, 0, 0)), (1, (1, 0, 0, 1, -1)), (-19, (1, 0, 0, 1, 0)), (1, (1, 0, 1, 0, -1)), (-11, (1, 0, 1, 0, 0)), (-1, (1, 0, 1, 1, 0)), (-1, (1, 1, 0, -1, 0)), (-47, (1, 1, 0, 0, 0)), (-1, (1, 1, 0, 1, 0)), (-5, (1, 1, 1, 0, 0))]), (8, [(3, (-1, 0, -1, 0, 1)), (4, (-1, 0, 0, -1, 1)), (55, (-1, 0, 0, 0, 1)), (4, (-1, 0, 0, 1, 1)), (3, (-1, 0, 1, 0, 1)), (13, (0, 0, -1, -1, 0)), (28, (0, 0, -1, 0, 0)), (-3, (0, 0, -1, 0, 1)), (56, (0, 0, 0, -1, 0)), (-4, (0, 0, 0, -1, 1)), (482, (0, 0, 0, 0, 0)), (-55, (0, 0, 0, 0, 1)), (56, (0, 0, 0, 1, 0)), (-4, (0, 0, 0, 1, 1)), (28, (0, 0, 1, 0, 0)), (-3, (0, 0, 1, 0, 1)), (13, (0, 0, 1, 1, 0)), (1, (0, 1, 0, -1, 1)), (11, (0, 1, 0, 0, 1)), (1, (0, 1, 0, 1, 1)), (3, (0, 1, 1, 0, 1)), (-3, (1, 0, -1, -1, 0)), (3, (1, 0, -1, 0, -1)), (-6, (1, 0, -1, 0, 0)), (4, (1, 0, 0, -1, -1)), (-14, (1, 0, 0, -1, 0)), (55, (1, 0, 0, 0, -1)), (-117, (1, 0, 0, 0, 0)), (4, (1, 0, 0, 1, -1)), (-14, (1, 0, 0, 1, 0)), (3, (1, 0, 1, 0, -1)), (-6, (1, 0, 1, 0, 0)), (-3, (1, 0, 1, 1, 0)), (-2, (1, 1, 0, -1, 0)), (-23, (1, 1, 0, 0, 0)), (-2, (1, 1, 0, 1, 0)), (-7, (1, 1, 1, 0, 0)), (-1, (1, 1, 1, 1, 0))]), (9, [(1, (-1, 0, -1, -1, 1)), (1, (-1, 0, -1, 0, 1)), (2, (-1, 0, 0, -1, 1)), (9, (-1, 0, 0, 0, 1)), (2, (-1, 0, 0, 1, 1)), (1, (-1, 0, 1, 0, 1)), (1, (-1, 0, 1, 1, 1)), (5, (0, 0, -1, -1, 0)), (-1, (0, 0, -1, -1, 1)), (5, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 0, 1)), (10, (0, 0, 0, -1, 0)), (-2, (0, 0, 0, -1, 1)), (50, (0, 0, 0, 0, 0)), (-9, (0, 0, 0, 0, 1)), (10, (0, 0, 0, 1, 0)), (-2, (0, 0, 0, 1, 1)), (5, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 0, 1)), (5, (0, 0, 1, 1, 0)), (-1, (0, 0, 1, 1, 1)), (1, (0, 1, 0, 0, 1)), (1, (0, 1, 1, 0, 1)), (1, (0, 1, 1, 1, 1)), (1, (1, 0, -1, -1, -1)), (-1, (1, 0, -1, -1, 0)), (1, (1, 0, -1, 0, -1)), (-1, (1, 0, -1, 0, 0)), (2, (1, 0, 0, -1, -1)), (-2, (1, 0, 0, -1, 0)), (9, (1, 0, 0, 0, -1)), (-11, (1, 0, 0, 0, 0)), (2, (1, 0, 0, 1, -1)), (-2, (1, 0, 0, 1, 0)), (1, (1, 0, 1, 0, -1)), (-1, (1, 0, 1, 0, 0)), (1, (1, 0, 1, 1, -1)), (-1, (1, 0, 1, 1, 0)), (-2, (1, 1, 0, 0, 0)), (-2, (1, 1, 1, 0, 0)), (-2, (1, 1, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S1_023456789 : detFuel 9 OuterDet0M [0, 2, 3, 4, 5, 6, 7, 8, 9] 1 = OuterDet0S1_023456789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet0M [2, 3, 4, 5, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet0M [0, 3, 4, 5, 6, 7, 8, 9] 2))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0)) (detFuel 8 OuterDet0M [0, 2, 3, 4, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet0M [0, 2, 3, 4, 5, 7, 8, 9] 2))) ([])))) = OuterDet0S1_023456789Val
  rw [OuterDet0S2_23456789, OuterDet0S2_03456789, OuterDet0S2_02346789, OuterDet0S2_02345789]
  all_goals rfl

def OuterDet0S1_123456789Val : UPoly := [(0, [(1, (0, 0, 0, 0, 0))]), (1, [(23, (0, 0, 0, 0, 0))]), (2, [(219, (0, 0, 0, 0, 0))]), (3, [(1, (-1, 0, 0, 0, 1)), (1, (0, -1, 0, 0, 0)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (1122, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0)), (1, (0, 1, 0, 0, 0)), (1, (1, 0, 0, 0, -1))]), (4, [(14, (-1, 0, 0, 0, 1)), (12, (0, -1, 0, 0, 0)), (13, (0, 0, -1, 0, 0)), (15, (0, 0, 0, -1, 0)), (3365, (0, 0, 0, 0, 0)), (15, (0, 0, 0, 1, 0)), (13, (0, 0, 1, 0, 0)), (12, (0, 1, 0, 0, 0)), (14, (1, 0, 0, 0, -1))]), (5, [(73, (-1, 0, 0, 0, 1)), (1, (-1, 1, 0, 0, 1)), (1, (0, -1, -1, 0, 0)), (53, (0, -1, 0, 0, 0)), (1, (0, 0, -1, -1, 0)), (63, (0, 0, -1, 0, 0)), (83, (0, 0, 0, -1, 0)), (6019, (0, 0, 0, 0, 0)), (83, (0, 0, 0, 1, 0)), (63, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0)), (53, (0, 1, 0, 0, 0)), (1, (0, 1, 1, 0, 0)), (1, (1, -1, 0, 0, -1)), (73, (1, 0, 0, 0, -1))]), (6, [(1, (-1, 0, -1, 0, 1)), (1, (-1, 0, 0, -1, 1)), (177, (-1, 0, 0, 0, 1)), (1, (-1, 0, 0, 1, 1)), (1, (-1, 0, 1, 0, 1)), (8, (-1, 1, 0, 0, 1)), (7, (0, -1, -1, 0, 0)), (1, (0, -1, 0, -1, 0)), (107, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, 0)), (10, (0, 0, -1, -1, 0)), (143, (0, 0, -1, 0, 0)), (211, (0, 0, 0, -1, 0)), (6261, (0, 0, 0, 0, 0)), (211, (0, 0, 0, 1, 0)), (143, (0, 0, 1, 0, 0)), (10, (0, 0, 1, 1, 0)), (1, (0, 1, 0, -1, 0)), (107, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, 0)), (7, (0, 1, 1, 0, 0)), (8, (1, -1, 0, 0, -1)), (1, (1, 0, -1, 0, -1)), (1, (1, 0, 0, -1, -1)), (177, (1, 0, 0, 0, -1)), (1, (1, 0, 0, 1, -1)), (1, (1, 0, 1, 0, -1))]), (7, [(5, (-1, 0, -1, 0, 1)), (6, (-1, 0, 0, -1, 1)), (202, (-1, 0, 0, 0, 1)), (6, (-1, 0, 0, 1, 1)), (5, (-1, 0, 1, 0, 1)), (18, (-1, 1, 0, 0, 1)), (1, (-1, 1, 1, 0, 1)), (1, (0, -1, -1, -1, 0)), (16, (0, -1, -1, 0, 0)), (4, (0, -1, 0, -1, 0)), (99, (0, -1, 0, 0, 0)), (4, (0, -1, 0, 1, 0)), (32, (0, 0, -1, -1, 0)), (154, (0, 0, -1, 0, 0)), (249, (0, 0, 0, -1, 0)), (3521, (0, 0, 0, 0, 0)), (249, (0, 0, 0, 1, 0)), (154, (0, 0, 1, 0, 0)), (32, (0, 0, 1, 1, 0)), (4, (0, 1, 0, -1, 0)), (99, (0, 1, 0, 0, 0)), (4, (0, 1, 0, 1, 0)), (16, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 1, 0)), (1, (1, -1, -1, 0, -1)), (18, (1, -1, 0, 0, -1)), (5, (1, 0, -1, 0, -1)), (6, (1, 0, 0, -1, -1)), (202, (1, 0, 0, 0, -1)), (6, (1, 0, 0, 1, -1)), (5, (1, 0, 1, 0, -1))]), (8, [(1, (-1, 0, -1, -1, 1)), (7, (-1, 0, -1, 0, 1)), (9, (-1, 0, 0, -1, 1)), (95, (-1, 0, 0, 0, 1)), (9, (-1, 0, 0, 1, 1)), (7, (-1, 0, 1, 0, 1)), (1, (-1, 0, 1, 1, 1)), (1, (-1, 1, 0, -1, 1)), (11, (-1, 1, 0, 0, 1)), (1, (-1, 1, 0, 1, 1)), (3, (-1, 1, 1, 0, 1)), (4, (0, -1, -1, -1, 0)), (13, (0, -1, -1, 0, 0)), (3, (0, -1, 0, -1, 0)), (37, (0, -1, 0, 0, 0)), (3, (0, -1, 0, 1, 0)), (37, (0, 0, -1, -1, 0)), (70, (0, 0, -1, 0, 0)), (121, (0, 0, 0, -1, 0)), (920, (0, 0, 0, 0, 0)), (121, (0, 0, 0, 1, 0)), (70, (0, 0, 1, 0, 0)), (37, (0, 0, 1, 1, 0)), (3, (0, 1, 0, -1, 0)), (37, (0, 1, 0, 0, 0)), (3, (0, 1, 0, 1, 0)), (13, (0, 1, 1, 0, 0)), (4, (0, 1, 1, 1, 0)), (3, (1, -1, -1, 0, -1)), (1, (1, -1, 0, -1, -1)), (11, (1, -1, 0, 0, -1)), (1, (1, -1, 0, 1, -1)), (1, (1, 0, -1, -1, -1)), (7, (1, 0, -1, 0, -1)), (9, (1, 0, 0, -1, -1)), (95, (1, 0, 0, 0, -1)), (9, (1, 0, 0, 1, -1)), (7, (1, 0, 1, 0, -1)), (1, (1, 0, 1, 1, -1))]), (9, [(2, (-1, 0, -1, -1, 1)), (2, (-1, 0, -1, 0, 1)), (3, (-1, 0, 0, -1, 1)), (12, (-1, 0, 0, 0, 1)), (3, (-1, 0, 0, 1, 1)), (2, (-1, 0, 1, 0, 1)), (2, (-1, 0, 1, 1, 1)), (1, (-1, 1, 0, 0, 1)), (1, (-1, 1, 1, 0, 1)), (1, (-1, 1, 1, 1, 1)), (3, (0, -1, -1, -1, 0)), (3, (0, -1, -1, 0, 0)), (3, (0, -1, 0, 0, 0)), (11, (0, 0, -1, -1, 0)), (11, (0, 0, -1, 0, 0)), (17, (0, 0, 0, -1, 0)), (77, (0, 0, 0, 0, 0)), (17, (0, 0, 0, 1, 0)), (11, (0, 0, 1, 0, 0)), (11, (0, 0, 1, 1, 0)), (3, (0, 1, 0, 0, 0)), (3, (0, 1, 1, 0, 0)), (3, (0, 1, 1, 1, 0)), (1, (1, -1, -1, -1, -1)), (1, (1, -1, -1, 0, -1)), (1, (1, -1, 0, 0, -1)), (2, (1, 0, -1, -1, -1)), (2, (1, 0, -1, 0, -1)), (3, (1, 0, 0, -1, -1)), (12, (1, 0, 0, 0, -1)), (3, (1, 0, 0, 1, -1)), (2, (1, 0, 1, 0, -1)), (2, (1, 0, 1, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S1_123456789 : detFuel 9 OuterDet0M [1, 2, 3, 4, 5, 6, 7, 8, 9] 1 = OuterDet0S1_123456789Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 8 OuterDet0M [2, 3, 4, 5, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet0M [1, 3, 4, 5, 6, 7, 8, 9] 2))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0)) (detFuel 8 OuterDet0M [1, 2, 3, 4, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet0M [1, 2, 3, 4, 5, 7, 8, 9] 2))) ([])))) = OuterDet0S1_123456789Val
  rw [OuterDet0S2_23456789, OuterDet0S2_13456789, OuterDet0S2_12346789, OuterDet0S2_12345789]
  all_goals rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet0S0_0123456789 : detFuel 10 OuterDet0M [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] 0 = OuterDet0UP := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 9 OuterDet0M [1, 2, 3, 4, 5, 6, 7, 8, 9] 1)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 9 OuterDet0M [0, 2, 3, 4, 5, 6, 7, 8, 9] 1))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 9 OuterDet0M [0, 1, 2, 3, 4, 6, 7, 8, 9] 1))) ([]))) = OuterDet0UP
  rw [OuterDet0S1_123456789, OuterDet0S1_023456789, OuterDet0S1_012346789]
  all_goals rfl

lemma OuterDet0Eq : detFuel 10 OuterDet0M (List.finRange 10) 0 = OuterDet0UP :=
  OuterDet0S0_0123456789

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

def OuterDet2M (i k : Fin 10) : Entry :=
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
  | 6, 1 => Entry.off (0, 0, 0, 0, 0)
  | 6, 2 => Entry.off (0, 1, 0, 0, 0)
  | 6, 5 => Entry.off (-1, 0, 0, 0, 0)
  | 6, 6 => Entry.diag 3
  | 6, 7 => Entry.off (0, 1, 0, 0, 0)
  | 6, 9 => Entry.off (0, 0, 0, 0, 0)
  | 7, 2 => Entry.off (0, 0, 0, 0, 0)
  | 7, 3 => Entry.off (0, 0, 1, 0, 0)
  | 7, 6 => Entry.off (0, -1, 0, 0, 0)
  | 7, 7 => Entry.diag 3
  | 7, 9 => Entry.off (0, 0, 0, 0, -1)
  | 8, 4 => Entry.off (0, 0, 0, 0, 0)
  | 8, 5 => Entry.off (0, 0, 0, 1, 0)
  | 8, 8 => Entry.diag 2
  | 9, 6 => Entry.off (0, 0, 0, 0, 0)
  | 9, 7 => Entry.off (0, 0, 0, 0, 1)
  | 9, 9 => Entry.diag 2
  | _, _ => Entry.zero
def OuterDet2UP : UPoly := OuterGap2UP
def OuterDet2S3_0123489Val : UPoly := [(3, [(1, (0, 0, 0, 0, 0))]), (4, [(-1, (0, 0, -1, 0, 0)), (7, (0, 0, 0, 0, 0))]), (5, [(-5, (0, 0, -1, 0, 0)), (17, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0))]), (6, [(-7, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 1, 0)), (16, (0, 0, 0, 0, 0)), (4, (0, 0, 0, 1, 0))]), (7, [(-2, (0, 0, -1, 0, 0)), (-2, (0, 0, -1, 1, 0)), (4, (0, 0, 0, 0, 0)), (4, (0, 0, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0123489 : detFuel 7 OuterDet2M [0, 1, 2, 3, 4, 8, 9] 3 = OuterDet2S3_0123489Val := by
  all_goals rfl

def OuterDet2S3_0123589Val : UPoly := [(3, [(-1, (0, 0, 0, 0, 0))]), (4, [(1, (0, 0, -1, 0, 0)), (-7, (0, 0, 0, 0, 0))]), (5, [(5, (0, 0, -1, 0, 0)), (-1, (0, 0, 0, -1, 0)), (-17, (0, 0, 0, 0, 0))]), (6, [(1, (0, 0, -1, -1, 0)), (7, (0, 0, -1, 0, 0)), (-4, (0, 0, 0, -1, 0)), (-16, (0, 0, 0, 0, 0))]), (7, [(2, (0, 0, -1, -1, 0)), (2, (0, 0, -1, 0, 0)), (-4, (0, 0, 0, -1, 0)), (-4, (0, 0, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0123589 : detFuel 7 OuterDet2M [0, 1, 2, 3, 5, 8, 9] 3 = OuterDet2S3_0123589Val := by
  all_goals rfl

def OuterDet2S3_0123689Val : UPoly := [(3, [(1, (-1, 0, 0, 0, 0))]), (4, [(-1, (-1, 0, -1, 0, 0)), (7, (-1, 0, 0, 0, 0))]), (5, [(1, (-1, -1, 0, 0, 1)), (-6, (-1, 0, -1, 0, 0)), (17, (-1, 0, 0, 0, 0))]), (6, [(4, (-1, -1, 0, 0, 1)), (-11, (-1, 0, -1, 0, 0)), (16, (-1, 0, 0, 0, 0))]), (7, [(4, (-1, -1, 0, 0, 1)), (-6, (-1, 0, -1, 0, 0)), (4, (-1, 0, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0123689 : detFuel 7 OuterDet2M [0, 1, 2, 3, 6, 8, 9] 3 = OuterDet2S3_0123689Val := by
  all_goals rfl

def OuterDet2S3_0123789Val : UPoly := [(3, [(-1, (-1, -1, 0, 0, 0))]), (4, [(-8, (-1, -1, 0, 0, 0))]), (5, [(-1, (-1, -1, -1, 0, 0)), (-22, (-1, -1, 0, 0, 0)), (-1, (-1, 0, 0, 0, -1))]), (6, [(-4, (-1, -1, -1, 0, 0)), (-24, (-1, -1, 0, 0, 0)), (1, (-1, 0, -1, 0, -1)), (-4, (-1, 0, 0, 0, -1))]), (7, [(-4, (-1, -1, -1, 0, 0)), (-8, (-1, -1, 0, 0, 0)), (2, (-1, 0, -1, 0, -1)), (-4, (-1, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0123789 : detFuel 7 OuterDet2M [0, 1, 2, 3, 7, 8, 9] 3 = OuterDet2S3_0123789Val := by
  all_goals rfl

def OuterDet2S3_0124789Val : UPoly := [(3, [(1, (0, 0, 0, 0, 0))]), (4, [(8, (0, 0, 0, 0, 0)), (-1, (0, 0, 1, 0, 0))]), (5, [(21, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (-5, (0, 0, 1, 0, 0))]), (6, [(20, (0, 0, 0, 0, 0)), (5, (0, 0, 0, 1, 0)), (-7, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 1, 0))]), (7, [(5, (0, 0, 0, 0, 0)), (5, (0, 0, 0, 1, 0)), (-2, (0, 0, 1, 0, 0)), (-2, (0, 0, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0124789 : detFuel 7 OuterDet2M [0, 1, 2, 4, 7, 8, 9] 3 = OuterDet2S3_0124789Val := by
  all_goals rfl

def OuterDet2S3_0125789Val : UPoly := [(3, [(-1, (0, 0, 0, 0, 0))]), (4, [(-8, (0, 0, 0, 0, 0)), (1, (0, 0, 1, 0, 0))]), (5, [(-1, (0, 0, 0, -1, 0)), (-21, (0, 0, 0, 0, 0)), (5, (0, 0, 1, 0, 0))]), (6, [(-5, (0, 0, 0, -1, 0)), (-20, (0, 0, 0, 0, 0)), (1, (0, 0, 1, -1, 0)), (7, (0, 0, 1, 0, 0))]), (7, [(-5, (0, 0, 0, -1, 0)), (-5, (0, 0, 0, 0, 0)), (2, (0, 0, 1, -1, 0)), (2, (0, 0, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0125789 : detFuel 7 OuterDet2M [0, 1, 2, 5, 7, 8, 9] 3 = OuterDet2S3_0125789Val := by
  all_goals rfl

def OuterDet2S3_0126789Val : UPoly := [(3, [(1, (-1, 0, 0, 0, 0))]), (4, [(9, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 1, 0, 0))]), (5, [(27, (-1, 0, 0, 0, 0)), (-5, (-1, 0, 1, 0, 0))]), (6, [(1, (-1, -1, 0, 0, 1)), (-1, (-1, -1, 1, 0, 1)), (31, (-1, 0, 0, 0, 0)), (-7, (-1, 0, 1, 0, 0)), (1, (-1, 1, 0, 0, -1))]), (7, [(2, (-1, -1, 0, 0, 1)), (-2, (-1, -1, 1, 0, 1)), (10, (-1, 0, 0, 0, 0)), (-2, (-1, 0, 1, 0, 0)), (2, (-1, 1, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0126789 : detFuel 7 OuterDet2M [0, 1, 2, 6, 7, 8, 9] 3 = OuterDet2S3_0126789Val := by
  all_goals rfl

def OuterDet2S3_0134689Val : UPoly := [(3, [(1, (0, 1, 0, 0, 0))]), (4, [(-1, (0, 0, 0, 0, 1)), (7, (0, 1, 0, 0, 0))]), (5, [(-5, (0, 0, 0, 0, 1)), (17, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, 0))]), (6, [(-7, (0, 0, 0, 0, 1)), (-1, (0, 0, 0, 1, 1)), (16, (0, 1, 0, 0, 0)), (4, (0, 1, 0, 1, 0))]), (7, [(-2, (0, 0, 0, 0, 1)), (-2, (0, 0, 0, 1, 1)), (4, (0, 1, 0, 0, 0)), (4, (0, 1, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0134689 : detFuel 7 OuterDet2M [0, 1, 3, 4, 6, 8, 9] 3 = OuterDet2S3_0134689Val := by
  all_goals rfl

def OuterDet2S3_0134789Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(10, (0, 0, 0, 0, 0))]), (4, [(36, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0))]), (5, [(57, (0, 0, 0, 0, 0)), (7, (0, 0, 0, 1, 0))]), (6, [(38, (0, 0, 0, 0, 0)), (14, (0, 0, 0, 1, 0))]), (7, [(8, (0, 0, 0, 0, 0)), (8, (0, 0, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0134789 : detFuel 7 OuterDet2M [0, 1, 3, 4, 7, 8, 9] 3 = OuterDet2S3_0134789Val := by
  all_goals rfl

def OuterDet2S3_0135689Val : UPoly := [(3, [(-1, (0, 1, 0, 0, 0))]), (4, [(1, (0, 0, 0, 0, 1)), (-7, (0, 1, 0, 0, 0))]), (5, [(5, (0, 0, 0, 0, 1)), (-1, (0, 1, 0, -1, 0)), (-17, (0, 1, 0, 0, 0))]), (6, [(1, (0, 0, 0, -1, 1)), (7, (0, 0, 0, 0, 1)), (-4, (0, 1, 0, -1, 0)), (-16, (0, 1, 0, 0, 0))]), (7, [(2, (0, 0, 0, -1, 1)), (2, (0, 0, 0, 0, 1)), (-4, (0, 1, 0, -1, 0)), (-4, (0, 1, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0135689 : detFuel 7 OuterDet2M [0, 1, 3, 5, 6, 8, 9] 3 = OuterDet2S3_0135689Val := by
  all_goals rfl

def OuterDet2S3_0135789Val : UPoly := [(2, [(-1, (0, 0, 0, 0, 0))]), (3, [(-10, (0, 0, 0, 0, 0))]), (4, [(-1, (0, 0, 0, -1, 0)), (-36, (0, 0, 0, 0, 0))]), (5, [(-7, (0, 0, 0, -1, 0)), (-57, (0, 0, 0, 0, 0))]), (6, [(-14, (0, 0, 0, -1, 0)), (-38, (0, 0, 0, 0, 0))]), (7, [(-8, (0, 0, 0, -1, 0)), (-8, (0, 0, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0135789 : detFuel 7 OuterDet2M [0, 1, 3, 5, 7, 8, 9] 3 = OuterDet2S3_0135789Val := by
  all_goals rfl

def OuterDet2S3_0136789Val : UPoly := [(2, [(1, (-1, 0, 0, 0, 0))]), (3, [(11, (-1, 0, 0, 0, 0))]), (4, [(44, (-1, 0, 0, 0, 0))]), (5, [(1, (-1, -1, 0, 0, 1)), (79, (-1, 0, 0, 0, 0)), (1, (-1, 1, 0, 0, -1))]), (6, [(4, (-1, -1, 0, 0, 1)), (61, (-1, 0, 0, 0, 0)), (4, (-1, 1, 0, 0, -1))]), (7, [(4, (-1, -1, 0, 0, 1)), (14, (-1, 0, 0, 0, 0)), (4, (-1, 1, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0136789 : detFuel 7 OuterDet2M [0, 1, 3, 6, 7, 8, 9] 3 = OuterDet2S3_0136789Val := by
  all_goals rfl

def OuterDet2S3_0146789Val : UPoly := [(4, [(1, (0, 1, 1, 0, 0))]), (5, [(-1, (0, 0, 1, 0, 1)), (5, (0, 1, 1, 0, 0))]), (6, [(-3, (0, 0, 1, 0, 1)), (7, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 1, 0))]), (7, [(-1, (0, 0, 1, 0, 1)), (-1, (0, 0, 1, 1, 1)), (2, (0, 1, 1, 0, 0)), (2, (0, 1, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0146789 : detFuel 7 OuterDet2M [0, 1, 4, 6, 7, 8, 9] 3 = OuterDet2S3_0146789Val := by
  all_goals rfl

def OuterDet2S3_0156789Val : UPoly := [(4, [(-1, (0, 1, 1, 0, 0))]), (5, [(1, (0, 0, 1, 0, 1)), (-5, (0, 1, 1, 0, 0))]), (6, [(3, (0, 0, 1, 0, 1)), (-1, (0, 1, 1, -1, 0)), (-7, (0, 1, 1, 0, 0))]), (7, [(1, (0, 0, 1, -1, 1)), (1, (0, 0, 1, 0, 1)), (-2, (0, 1, 1, -1, 0)), (-2, (0, 1, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0156789 : detFuel 7 OuterDet2M [0, 1, 5, 6, 7, 8, 9] 3 = OuterDet2S3_0156789Val := by
  all_goals rfl

def OuterDet2S3_0234589Val : UPoly := [(3, [(-1, (1, 0, 0, 0, 0))]), (4, [(1, (1, 0, -1, 0, 0)), (-7, (1, 0, 0, 0, 0))]), (5, [(5, (1, 0, -1, 0, 0)), (-17, (1, 0, 0, 0, 0)), (-1, (1, 0, 0, 1, 0))]), (6, [(7, (1, 0, -1, 0, 0)), (1, (1, 0, -1, 1, 0)), (-16, (1, 0, 0, 0, 0)), (-4, (1, 0, 0, 1, 0))]), (7, [(2, (1, 0, -1, 0, 0)), (2, (1, 0, -1, 1, 0)), (-4, (1, 0, 0, 0, 0)), (-4, (1, 0, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0234589 : detFuel 7 OuterDet2M [0, 2, 3, 4, 5, 8, 9] 3 = OuterDet2S3_0234589Val := by
  all_goals rfl

def OuterDet2S3_0234689Val : UPoly := [(2, [(-1, (0, 0, 0, 0, 0))]), (3, [(1, (0, 0, -1, 0, 0)), (-9, (0, 0, 0, 0, 0))]), (4, [(-1, (0, -1, 0, 0, 1)), (8, (0, 0, -1, 0, 0)), (-30, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, 0))]), (5, [(-5, (0, -1, 0, 0, 1)), (21, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, 0)), (-45, (0, 0, 0, 0, 0)), (-6, (0, 0, 0, 1, 0))]), (6, [(-7, (0, -1, 0, 0, 1)), (-1, (0, -1, 0, 1, 1)), (20, (0, 0, -1, 0, 0)), (5, (0, 0, -1, 1, 0)), (-29, (0, 0, 0, 0, 0)), (-11, (0, 0, 0, 1, 0))]), (7, [(-2, (0, -1, 0, 0, 1)), (-2, (0, -1, 0, 1, 1)), (5, (0, 0, -1, 0, 0)), (5, (0, 0, -1, 1, 0)), (-6, (0, 0, 0, 0, 0)), (-6, (0, 0, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0234689 : detFuel 7 OuterDet2M [0, 2, 3, 4, 6, 8, 9] 3 = OuterDet2S3_0234689Val := by
  all_goals rfl

def OuterDet2S3_0234789Val : UPoly := [(2, [(1, (0, -1, 0, 0, 0))]), (3, [(9, (0, -1, 0, 0, 0))]), (4, [(1, (0, -1, -1, 0, 0)), (29, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, 0)), (1, (0, 0, 0, 0, -1))]), (5, [(5, (0, -1, -1, 0, 0)), (40, (0, -1, 0, 0, 0)), (6, (0, -1, 0, 1, 0)), (-1, (0, 0, -1, 0, -1)), (5, (0, 0, 0, 0, -1))]), (6, [(7, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 1, 0)), (22, (0, -1, 0, 0, 0)), (10, (0, -1, 0, 1, 0)), (-3, (0, 0, -1, 0, -1)), (7, (0, 0, 0, 0, -1)), (1, (0, 0, 0, 1, -1))]), (7, [(2, (0, -1, -1, 0, 0)), (2, (0, -1, -1, 1, 0)), (4, (0, -1, 0, 0, 0)), (4, (0, -1, 0, 1, 0)), (-1, (0, 0, -1, 0, -1)), (-1, (0, 0, -1, 1, -1)), (2, (0, 0, 0, 0, -1)), (2, (0, 0, 0, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0234789 : detFuel 7 OuterDet2M [0, 2, 3, 4, 7, 8, 9] 3 = OuterDet2S3_0234789Val := by
  all_goals rfl

def OuterDet2S3_0235689Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(-1, (0, 0, -1, 0, 0)), (10, (0, 0, 0, 0, 0))]), (4, [(1, (0, -1, 0, 0, 1)), (-9, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (37, (0, 0, 0, 0, 0))]), (5, [(6, (0, -1, 0, 0, 1)), (-1, (0, 0, -1, -1, 0)), (-27, (0, 0, -1, 0, 0)), (6, (0, 0, 0, -1, 0)), (62, (0, 0, 0, 0, 0))]), (6, [(1, (0, -1, 0, -1, 1)), (11, (0, -1, 0, 0, 1)), (-5, (0, 0, -1, -1, 0)), (-31, (0, 0, -1, 0, 0)), (11, (0, 0, 0, -1, 0)), (45, (0, 0, 0, 0, 0))]), (7, [(2, (0, -1, 0, -1, 1)), (6, (0, -1, 0, 0, 1)), (-5, (0, 0, -1, -1, 0)), (-11, (0, 0, -1, 0, 0)), (6, (0, 0, 0, -1, 0)), (10, (0, 0, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0235689 : detFuel 7 OuterDet2M [0, 2, 3, 5, 6, 8, 9] 3 = OuterDet2S3_0235689Val := by
  all_goals rfl

def OuterDet2S3_0235789Val : UPoly := [(2, [(-1, (0, -1, 0, 0, 0))]), (3, [(-10, (0, -1, 0, 0, 0))]), (4, [(-1, (0, -1, -1, 0, 0)), (-1, (0, -1, 0, -1, 0)), (-37, (0, -1, 0, 0, 0)), (-1, (0, 0, 0, 0, -1))]), (5, [(-6, (0, -1, -1, 0, 0)), (-6, (0, -1, 0, -1, 0)), (-62, (0, -1, 0, 0, 0)), (1, (0, 0, -1, 0, -1)), (-6, (0, 0, 0, 0, -1))]), (6, [(-1, (0, -1, -1, -1, 0)), (-11, (0, -1, -1, 0, 0)), (-10, (0, -1, 0, -1, 0)), (-46, (0, -1, 0, 0, 0)), (4, (0, 0, -1, 0, -1)), (-1, (0, 0, 0, -1, -1)), (-11, (0, 0, 0, 0, -1))]), (7, [(-2, (0, -1, -1, -1, 0)), (-6, (0, -1, -1, 0, 0)), (-4, (0, -1, 0, -1, 0)), (-12, (0, -1, 0, 0, 0)), (1, (0, 0, -1, -1, -1)), (3, (0, 0, -1, 0, -1)), (-2, (0, 0, 0, -1, -1)), (-6, (0, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0235789 : detFuel 7 OuterDet2M [0, 2, 3, 5, 7, 8, 9] 3 = OuterDet2S3_0235789Val := by
  all_goals rfl

def OuterDet2S3_0236789Val : UPoly := [(3, [(-1, (-1, -1, 0, 0, 0))]), (4, [(-8, (-1, -1, 0, 0, 0))]), (5, [(-1, (-1, -1, -1, 0, 0)), (-22, (-1, -1, 0, 0, 0)), (-1, (-1, 0, 0, 0, -1))]), (6, [(-4, (-1, -1, -1, 0, 0)), (-24, (-1, -1, 0, 0, 0)), (1, (-1, 0, -1, 0, -1)), (-4, (-1, 0, 0, 0, -1))]), (7, [(-4, (-1, -1, -1, 0, 0)), (-8, (-1, -1, 0, 0, 0)), (2, (-1, 0, -1, 0, -1)), (-4, (-1, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0236789 : detFuel 7 OuterDet2M [0, 2, 3, 6, 7, 8, 9] 3 = OuterDet2S3_0236789Val := by
  all_goals rfl

def OuterDet2S3_0245789Val : UPoly := [(3, [(1, (1, 0, 0, 0, 0))]), (4, [(8, (1, 0, 0, 0, 0)), (-1, (1, 0, 1, 0, 0))]), (5, [(21, (1, 0, 0, 0, 0)), (1, (1, 0, 0, 1, 0)), (-5, (1, 0, 1, 0, 0))]), (6, [(20, (1, 0, 0, 0, 0)), (5, (1, 0, 0, 1, 0)), (-7, (1, 0, 1, 0, 0)), (-1, (1, 0, 1, 1, 0))]), (7, [(5, (1, 0, 0, 0, 0)), (5, (1, 0, 0, 1, 0)), (-2, (1, 0, 1, 0, 0)), (-2, (1, 0, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0245789 : detFuel 7 OuterDet2M [0, 2, 4, 5, 7, 8, 9] 3 = OuterDet2S3_0245789Val := by
  all_goals rfl

def OuterDet2S3_0246789Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(11, (0, 0, 0, 0, 0)), (-1, (0, 0, 1, 0, 0))]), (4, [(43, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (-7, (0, 0, 1, 0, 0))]), (5, [(1, (0, -1, 0, 0, 1)), (-1, (0, -1, 1, 0, 1)), (72, (0, 0, 0, 0, 0)), (8, (0, 0, 0, 1, 0)), (-16, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 1, 0)), (1, (0, 1, 0, 0, -1))]), (6, [(3, (0, -1, 0, 0, 1)), (-3, (0, -1, 1, 0, 1)), (48, (0, 0, 0, 0, 0)), (18, (0, 0, 0, 1, 0)), (-13, (0, 0, 1, 0, 0)), (-4, (0, 0, 1, 1, 0)), (3, (0, 1, 0, 0, -1))]), (7, [(1, (0, -1, 0, 0, 1)), (1, (0, -1, 0, 1, 1)), (-1, (0, -1, 1, 0, 1)), (-1, (0, -1, 1, 1, 1)), (10, (0, 0, 0, 0, 0)), (10, (0, 0, 0, 1, 0)), (-3, (0, 0, 1, 0, 0)), (-3, (0, 0, 1, 1, 0)), (1, (0, 1, 0, 0, -1)), (1, (0, 1, 0, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0246789 : detFuel 7 OuterDet2M [0, 2, 4, 6, 7, 8, 9] 3 = OuterDet2S3_0246789Val := by
  all_goals rfl

def OuterDet2S3_0256789Val : UPoly := [(2, [(-1, (0, 0, 0, 0, 0))]), (3, [(-12, (0, 0, 0, 0, 0)), (1, (0, 0, 1, 0, 0))]), (4, [(-1, (0, 0, 0, -1, 0)), (-52, (0, 0, 0, 0, 0)), (8, (0, 0, 1, 0, 0))]), (5, [(-1, (0, -1, 0, 0, 1)), (1, (0, -1, 1, 0, 1)), (-8, (0, 0, 0, -1, 0)), (-99, (0, 0, 0, 0, 0)), (1, (0, 0, 1, -1, 0)), (21, (0, 0, 1, 0, 0)), (-1, (0, 1, 0, 0, -1))]), (6, [(-4, (0, -1, 0, 0, 1)), (4, (0, -1, 1, 0, 1)), (-18, (0, 0, 0, -1, 0)), (-79, (0, 0, 0, 0, 0)), (4, (0, 0, 1, -1, 0)), (20, (0, 0, 1, 0, 0)), (-4, (0, 1, 0, 0, -1))]), (7, [(-1, (0, -1, 0, -1, 1)), (-3, (0, -1, 0, 0, 1)), (1, (0, -1, 1, -1, 1)), (3, (0, -1, 1, 0, 1)), (-10, (0, 0, 0, -1, 0)), (-20, (0, 0, 0, 0, 0)), (3, (0, 0, 1, -1, 0)), (5, (0, 0, 1, 0, 0)), (-1, (0, 1, 0, -1, -1)), (-3, (0, 1, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0256789 : detFuel 7 OuterDet2M [0, 2, 5, 6, 7, 8, 9] 3 = OuterDet2S3_0256789Val := by
  all_goals rfl

def OuterDet2S3_0345689Val : UPoly := [(3, [(1, (1, 1, 0, 0, 0))]), (4, [(-1, (1, 0, 0, 0, 1)), (7, (1, 1, 0, 0, 0))]), (5, [(-5, (1, 0, 0, 0, 1)), (17, (1, 1, 0, 0, 0)), (1, (1, 1, 0, 1, 0))]), (6, [(-7, (1, 0, 0, 0, 1)), (-1, (1, 0, 0, 1, 1)), (16, (1, 1, 0, 0, 0)), (4, (1, 1, 0, 1, 0))]), (7, [(-2, (1, 0, 0, 0, 1)), (-2, (1, 0, 0, 1, 1)), (4, (1, 1, 0, 0, 0)), (4, (1, 1, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0345689 : detFuel 7 OuterDet2M [0, 3, 4, 5, 6, 8, 9] 3 = OuterDet2S3_0345689Val := by
  all_goals rfl

def OuterDet2S3_0345789Val : UPoly := [(2, [(1, (1, 0, 0, 0, 0))]), (3, [(10, (1, 0, 0, 0, 0))]), (4, [(36, (1, 0, 0, 0, 0)), (1, (1, 0, 0, 1, 0))]), (5, [(57, (1, 0, 0, 0, 0)), (7, (1, 0, 0, 1, 0))]), (6, [(38, (1, 0, 0, 0, 0)), (14, (1, 0, 0, 1, 0))]), (7, [(8, (1, 0, 0, 0, 0)), (8, (1, 0, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0345789 : detFuel 7 OuterDet2M [0, 3, 4, 5, 7, 8, 9] 3 = OuterDet2S3_0345789Val := by
  all_goals rfl

def OuterDet2S3_0346789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(13, (0, 0, 0, 0, 0))]), (3, [(64, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0))]), (4, [(1, (0, -1, 0, 0, 1)), (150, (0, 0, 0, 0, 0)), (10, (0, 0, 0, 1, 0)), (1, (0, 1, 0, 0, -1))]), (5, [(5, (0, -1, 0, 0, 1)), (171, (0, 0, 0, 0, 0)), (33, (0, 0, 0, 1, 0)), (5, (0, 1, 0, 0, -1))]), (6, [(7, (0, -1, 0, 0, 1)), (1, (0, -1, 0, 1, 1)), (86, (0, 0, 0, 0, 0)), (41, (0, 0, 0, 1, 0)), (7, (0, 1, 0, 0, -1)), (1, (0, 1, 0, 1, -1))]), (7, [(2, (0, -1, 0, 0, 1)), (2, (0, -1, 0, 1, 1)), (15, (0, 0, 0, 0, 0)), (15, (0, 0, 0, 1, 0)), (2, (0, 1, 0, 0, -1)), (2, (0, 1, 0, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0346789 : detFuel 7 OuterDet2M [0, 3, 4, 6, 7, 8, 9] 3 = OuterDet2S3_0346789Val := by
  all_goals rfl

def OuterDet2S3_0356789Val : UPoly := [(1, [(-1, (0, 0, 0, 0, 0))]), (2, [(-14, (0, 0, 0, 0, 0))]), (3, [(-1, (0, 0, 0, -1, 0)), (-75, (0, 0, 0, 0, 0))]), (4, [(-1, (0, -1, 0, 0, 1)), (-10, (0, 0, 0, -1, 0)), (-194, (0, 0, 0, 0, 0)), (-1, (0, 1, 0, 0, -1))]), (5, [(-6, (0, -1, 0, 0, 1)), (-33, (0, 0, 0, -1, 0)), (-250, (0, 0, 0, 0, 0)), (-6, (0, 1, 0, 0, -1))]), (6, [(-1, (0, -1, 0, -1, 1)), (-11, (0, -1, 0, 0, 1)), (-41, (0, 0, 0, -1, 0)), (-147, (0, 0, 0, 0, 0)), (-1, (0, 1, 0, -1, -1)), (-11, (0, 1, 0, 0, -1))]), (7, [(-2, (0, -1, 0, -1, 1)), (-6, (0, -1, 0, 0, 1)), (-15, (0, 0, 0, -1, 0)), (-29, (0, 0, 0, 0, 0)), (-2, (0, 1, 0, -1, -1)), (-6, (0, 1, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0356789 : detFuel 7 OuterDet2M [0, 3, 5, 6, 7, 8, 9] 3 = OuterDet2S3_0356789Val := by
  all_goals rfl

def OuterDet2S3_0456789Val : UPoly := [(4, [(-1, (1, 1, 1, 0, 0))]), (5, [(1, (1, 0, 1, 0, 1)), (-5, (1, 1, 1, 0, 0))]), (6, [(3, (1, 0, 1, 0, 1)), (-7, (1, 1, 1, 0, 0)), (-1, (1, 1, 1, 1, 0))]), (7, [(1, (1, 0, 1, 0, 1)), (1, (1, 0, 1, 1, 1)), (-2, (1, 1, 1, 0, 0)), (-2, (1, 1, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_0456789 : detFuel 7 OuterDet2M [0, 4, 5, 6, 7, 8, 9] 3 = OuterDet2S3_0456789Val := by
  all_goals rfl

def OuterDet2S3_1234589Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(-1, (0, 0, -1, 0, 0)), (10, (0, 0, 0, 0, 0))]), (4, [(-8, (0, 0, -1, 0, 0)), (37, (0, 0, 0, 0, 0))]), (5, [(-21, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (62, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0))]), (6, [(-1, (0, 0, -1, -1, 0)), (-20, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 1, 0)), (4, (0, 0, 0, -1, 0)), (44, (0, 0, 0, 0, 0)), (4, (0, 0, 0, 1, 0))]), (7, [(-2, (0, 0, -1, -1, 0)), (-4, (0, 0, -1, 0, 0)), (-2, (0, 0, -1, 1, 0)), (4, (0, 0, 0, -1, 0)), (8, (0, 0, 0, 0, 0)), (4, (0, 0, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_1234589 : detFuel 7 OuterDet2M [1, 2, 3, 4, 5, 8, 9] 3 = OuterDet2S3_1234589Val := by
  all_goals rfl

def OuterDet2S3_1234689Val : UPoly := [(2, [(-1, (-1, 0, 0, 0, 0))]), (3, [(1, (-1, 0, -1, 0, 0)), (-9, (-1, 0, 0, 0, 0))]), (4, [(-1, (-1, -1, 0, 0, 1)), (8, (-1, 0, -1, 0, 0)), (-30, (-1, 0, 0, 0, 0))]), (5, [(-6, (-1, -1, 0, 0, 1)), (22, (-1, 0, -1, 0, 0)), (-45, (-1, 0, 0, 0, 0))]), (6, [(-11, (-1, -1, 0, 0, 1)), (24, (-1, 0, -1, 0, 0)), (-29, (-1, 0, 0, 0, 0))]), (7, [(-6, (-1, -1, 0, 0, 1)), (9, (-1, 0, -1, 0, 0)), (-6, (-1, 0, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_1234689 : detFuel 7 OuterDet2M [1, 2, 3, 4, 6, 8, 9] 3 = OuterDet2S3_1234689Val := by
  all_goals rfl

def OuterDet2S3_1234789Val : UPoly := [(2, [(1, (-1, -1, 0, 0, 0))]), (3, [(10, (-1, -1, 0, 0, 0))]), (4, [(1, (-1, -1, -1, 0, 0)), (37, (-1, -1, 0, 0, 0)), (1, (-1, 0, 0, 0, -1))]), (5, [(6, (-1, -1, -1, 0, 0)), (62, (-1, -1, 0, 0, 0)), (-1, (-1, 0, -1, 0, -1)), (6, (-1, 0, 0, 0, -1))]), (6, [(11, (-1, -1, -1, 0, 0)), (46, (-1, -1, 0, 0, 0)), (-4, (-1, 0, -1, 0, -1)), (11, (-1, 0, 0, 0, -1))]), (7, [(6, (-1, -1, -1, 0, 0)), (12, (-1, -1, 0, 0, 0)), (-3, (-1, 0, -1, 0, -1)), (6, (-1, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_1234789 : detFuel 7 OuterDet2M [1, 2, 3, 4, 7, 8, 9] 3 = OuterDet2S3_1234789Val := by
  all_goals rfl

def OuterDet2S3_1235689Val : UPoly := [(3, [(-1, (-1, 0, 0, 0, 0))]), (4, [(1, (-1, 0, -1, 0, 0)), (1, (-1, 0, 0, -1, 0)), (-7, (-1, 0, 0, 0, 0))]), (5, [(-1, (-1, -1, 0, 0, 1)), (-1, (-1, 0, -1, -1, 0)), (6, (-1, 0, -1, 0, 0)), (5, (-1, 0, 0, -1, 0)), (-17, (-1, 0, 0, 0, 0))]), (6, [(1, (-1, -1, 0, -1, 1)), (-4, (-1, -1, 0, 0, 1)), (-4, (-1, 0, -1, -1, 0)), (11, (-1, 0, -1, 0, 0)), (7, (-1, 0, 0, -1, 0)), (-16, (-1, 0, 0, 0, 0))]), (7, [(2, (-1, -1, 0, -1, 1)), (-4, (-1, -1, 0, 0, 1)), (-3, (-1, 0, -1, -1, 0)), (6, (-1, 0, -1, 0, 0)), (2, (-1, 0, 0, -1, 0)), (-4, (-1, 0, 0, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_1235689 : detFuel 7 OuterDet2M [1, 2, 3, 5, 6, 8, 9] 3 = OuterDet2S3_1235689Val := by
  all_goals rfl

def OuterDet2S3_1235789Val : UPoly := [(3, [(1, (-1, -1, 0, 0, 0))]), (4, [(-1, (-1, -1, 0, -1, 0)), (8, (-1, -1, 0, 0, 0))]), (5, [(1, (-1, -1, -1, 0, 0)), (-6, (-1, -1, 0, -1, 0)), (22, (-1, -1, 0, 0, 0)), (1, (-1, 0, 0, 0, -1))]), (6, [(-1, (-1, -1, -1, -1, 0)), (4, (-1, -1, -1, 0, 0)), (-10, (-1, -1, 0, -1, 0)), (24, (-1, -1, 0, 0, 0)), (-1, (-1, 0, -1, 0, -1)), (-1, (-1, 0, 0, -1, -1)), (4, (-1, 0, 0, 0, -1))]), (7, [(-2, (-1, -1, -1, -1, 0)), (4, (-1, -1, -1, 0, 0)), (-4, (-1, -1, 0, -1, 0)), (8, (-1, -1, 0, 0, 0)), (1, (-1, 0, -1, -1, -1)), (-2, (-1, 0, -1, 0, -1)), (-2, (-1, 0, 0, -1, -1)), (4, (-1, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_1235789 : detFuel 7 OuterDet2M [1, 2, 3, 5, 7, 8, 9] 3 = OuterDet2S3_1235789Val := by
  all_goals rfl

def OuterDet2S3_1245789Val : UPoly := [(2, [(-1, (0, 0, 0, 0, 0))]), (3, [(-11, (0, 0, 0, 0, 0)), (1, (0, 0, 1, 0, 0))]), (4, [(-44, (0, 0, 0, 0, 0)), (8, (0, 0, 1, 0, 0))]), (5, [(-1, (0, 0, 0, -1, 0)), (-77, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, 0)), (21, (0, 0, 1, 0, 0))]), (6, [(-5, (0, 0, 0, -1, 0)), (-55, (0, 0, 0, 0, 0)), (-5, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, 0)), (20, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0))]), (7, [(-5, (0, 0, 0, -1, 0)), (-10, (0, 0, 0, 0, 0)), (-5, (0, 0, 0, 1, 0)), (2, (0, 0, 1, -1, 0)), (4, (0, 0, 1, 0, 0)), (2, (0, 0, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_1245789 : detFuel 7 OuterDet2M [1, 2, 4, 5, 7, 8, 9] 3 = OuterDet2S3_1245789Val := by
  all_goals rfl

def OuterDet2S3_1246789Val : UPoly := [(2, [(1, (-1, 0, 0, 0, 0))]), (3, [(11, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 1, 0, 0))]), (4, [(44, (-1, 0, 0, 0, 0)), (-7, (-1, 0, 1, 0, 0))]), (5, [(1, (-1, -1, 0, 0, 1)), (-1, (-1, -1, 1, 0, 1)), (78, (-1, 0, 0, 0, 0)), (-16, (-1, 0, 1, 0, 0)), (1, (-1, 1, 0, 0, -1))]), (6, [(4, (-1, -1, 0, 0, 1)), (-4, (-1, -1, 1, 0, 1)), (59, (-1, 0, 0, 0, 0)), (-13, (-1, 0, 1, 0, 0)), (4, (-1, 1, 0, 0, -1))]), (7, [(3, (-1, -1, 0, 0, 1)), (-3, (-1, -1, 1, 0, 1)), (15, (-1, 0, 0, 0, 0)), (-3, (-1, 0, 1, 0, 0)), (3, (-1, 1, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_1246789 : detFuel 7 OuterDet2M [1, 2, 4, 6, 7, 8, 9] 3 = OuterDet2S3_1246789Val := by
  all_goals rfl

def OuterDet2S3_1256789Val : UPoly := [(3, [(1, (-1, 0, 0, 0, 0))]), (4, [(-1, (-1, 0, 0, -1, 0)), (9, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 1, 0, 0))]), (5, [(-7, (-1, 0, 0, -1, 0)), (27, (-1, 0, 0, 0, 0)), (1, (-1, 0, 1, -1, 0)), (-5, (-1, 0, 1, 0, 0))]), (6, [(1, (-1, -1, 0, 0, 1)), (-1, (-1, -1, 1, 0, 1)), (-13, (-1, 0, 0, -1, 0)), (31, (-1, 0, 0, 0, 0)), (3, (-1, 0, 1, -1, 0)), (-7, (-1, 0, 1, 0, 0)), (1, (-1, 1, 0, 0, -1))]), (7, [(-1, (-1, -1, 0, -1, 1)), (2, (-1, -1, 0, 0, 1)), (1, (-1, -1, 1, -1, 1)), (-2, (-1, -1, 1, 0, 1)), (-5, (-1, 0, 0, -1, 0)), (10, (-1, 0, 0, 0, 0)), (1, (-1, 0, 1, -1, 0)), (-2, (-1, 0, 1, 0, 0)), (-1, (-1, 1, 0, -1, -1)), (2, (-1, 1, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_1256789 : detFuel 7 OuterDet2M [1, 2, 5, 6, 7, 8, 9] 3 = OuterDet2S3_1256789Val := by
  all_goals rfl

def OuterDet2S3_1345689Val : UPoly := [(2, [(-1, (0, 1, 0, 0, 0))]), (3, [(1, (0, 0, 0, 0, 1)), (-10, (0, 1, 0, 0, 0))]), (4, [(8, (0, 0, 0, 0, 1)), (-37, (0, 1, 0, 0, 0))]), (5, [(21, (0, 0, 0, 0, 1)), (-1, (0, 1, 0, -1, 0)), (-62, (0, 1, 0, 0, 0)), (-1, (0, 1, 0, 1, 0))]), (6, [(1, (0, 0, 0, -1, 1)), (20, (0, 0, 0, 0, 1)), (1, (0, 0, 0, 1, 1)), (-4, (0, 1, 0, -1, 0)), (-44, (0, 1, 0, 0, 0)), (-4, (0, 1, 0, 1, 0))]), (7, [(2, (0, 0, 0, -1, 1)), (4, (0, 0, 0, 0, 1)), (2, (0, 0, 0, 1, 1)), (-4, (0, 1, 0, -1, 0)), (-8, (0, 1, 0, 0, 0)), (-4, (0, 1, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_1345689 : detFuel 7 OuterDet2M [1, 3, 4, 5, 6, 8, 9] 3 = OuterDet2S3_1345689Val := by
  all_goals rfl

def OuterDet2S3_1345789Val : UPoly := [(1, [(-1, (0, 0, 0, 0, 0))]), (2, [(-13, (0, 0, 0, 0, 0))]), (3, [(-65, (0, 0, 0, 0, 0))]), (4, [(-1, (0, 0, 0, -1, 0)), (-157, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, 0))]), (5, [(-7, (0, 0, 0, -1, 0)), (-188, (0, 0, 0, 0, 0)), (-7, (0, 0, 0, 1, 0))]), (6, [(-14, (0, 0, 0, -1, 0)), (-100, (0, 0, 0, 0, 0)), (-14, (0, 0, 0, 1, 0))]), (7, [(-8, (0, 0, 0, -1, 0)), (-16, (0, 0, 0, 0, 0)), (-8, (0, 0, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_1345789 : detFuel 7 OuterDet2M [1, 3, 4, 5, 7, 8, 9] 3 = OuterDet2S3_1345789Val := by
  all_goals rfl

def OuterDet2S3_1346789Val : UPoly := [(1, [(1, (-1, 0, 0, 0, 0))]), (2, [(13, (-1, 0, 0, 0, 0))]), (3, [(65, (-1, 0, 0, 0, 0))]), (4, [(1, (-1, -1, 0, 0, 1)), (158, (-1, 0, 0, 0, 0)), (1, (-1, 1, 0, 0, -1))]), (5, [(6, (-1, -1, 0, 0, 1)), (193, (-1, 0, 0, 0, 0)), (6, (-1, 1, 0, 0, -1))]), (6, [(11, (-1, -1, 0, 0, 1)), (109, (-1, 0, 0, 0, 0)), (11, (-1, 1, 0, 0, -1))]), (7, [(6, (-1, -1, 0, 0, 1)), (21, (-1, 0, 0, 0, 0)), (6, (-1, 1, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_1346789 : detFuel 7 OuterDet2M [1, 3, 4, 6, 7, 8, 9] 3 = OuterDet2S3_1346789Val := by
  all_goals rfl

def OuterDet2S3_1356789Val : UPoly := [(2, [(1, (-1, 0, 0, 0, 0))]), (3, [(-1, (-1, 0, 0, -1, 0)), (11, (-1, 0, 0, 0, 0))]), (4, [(-9, (-1, 0, 0, -1, 0)), (44, (-1, 0, 0, 0, 0))]), (5, [(1, (-1, -1, 0, 0, 1)), (-26, (-1, 0, 0, -1, 0)), (79, (-1, 0, 0, 0, 0)), (1, (-1, 1, 0, 0, -1))]), (6, [(-1, (-1, -1, 0, -1, 1)), (4, (-1, -1, 0, 0, 1)), (-27, (-1, 0, 0, -1, 0)), (61, (-1, 0, 0, 0, 0)), (-1, (-1, 1, 0, -1, -1)), (4, (-1, 1, 0, 0, -1))]), (7, [(-2, (-1, -1, 0, -1, 1)), (4, (-1, -1, 0, 0, 1)), (-7, (-1, 0, 0, -1, 0)), (14, (-1, 0, 0, 0, 0)), (-2, (-1, 1, 0, -1, -1)), (4, (-1, 1, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_1356789 : detFuel 7 OuterDet2M [1, 3, 5, 6, 7, 8, 9] 3 = OuterDet2S3_1356789Val := by
  all_goals rfl

def OuterDet2S3_1456789Val : UPoly := [(3, [(1, (0, 1, 1, 0, 0))]), (4, [(-1, (0, 0, 1, 0, 1)), (8, (0, 1, 1, 0, 0))]), (5, [(-6, (0, 0, 1, 0, 1)), (21, (0, 1, 1, 0, 0))]), (6, [(-9, (0, 0, 1, 0, 1)), (1, (0, 1, 1, -1, 0)), (20, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 1, 0))]), (7, [(-1, (0, 0, 1, -1, 1)), (-2, (0, 0, 1, 0, 1)), (-1, (0, 0, 1, 1, 1)), (2, (0, 1, 1, -1, 0)), (4, (0, 1, 1, 0, 0)), (2, (0, 1, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_1456789 : detFuel 7 OuterDet2M [1, 4, 5, 6, 7, 8, 9] 3 = OuterDet2S3_1456789Val := by
  all_goals rfl

def OuterDet2S3_2345689Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(-1, (0, 0, -1, 0, 0)), (13, (0, 0, 0, 0, 0))]), (3, [(1, (0, -1, 0, 0, 1)), (-12, (0, 0, -1, 0, 0)), (65, (0, 0, 0, 0, 0))]), (4, [(9, (0, -1, 0, 0, 1)), (-52, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (158, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0))]), (5, [(27, (0, -1, 0, 0, 1)), (-1, (0, 0, -1, -1, 0)), (-99, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 1, 0)), (6, (0, 0, 0, -1, 0)), (192, (0, 0, 0, 0, 0)), (6, (0, 0, 0, 1, 0))]), (6, [(1, (0, -1, 0, -1, 1)), (31, (0, -1, 0, 0, 1)), (1, (0, -1, 0, 1, 1)), (-5, (0, 0, -1, -1, 0)), (-79, (0, 0, -1, 0, 0)), (-5, (0, 0, -1, 1, 0)), (11, (0, 0, 0, -1, 0)), (105, (0, 0, 0, 0, 0)), (11, (0, 0, 0, 1, 0))]), (7, [(2, (0, -1, 0, -1, 1)), (10, (0, -1, 0, 0, 1)), (2, (0, -1, 0, 1, 1)), (-5, (0, 0, -1, -1, 0)), (-19, (0, 0, -1, 0, 0)), (-5, (0, 0, -1, 1, 0)), (6, (0, 0, 0, -1, 0)), (18, (0, 0, 0, 0, 0)), (6, (0, 0, 0, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_2345689 : detFuel 7 OuterDet2M [2, 3, 4, 5, 6, 8, 9] 3 = OuterDet2S3_2345689Val := by
  all_goals rfl

def OuterDet2S3_2345789Val : UPoly := [(1, [(-1, (0, -1, 0, 0, 0))]), (2, [(-13, (0, -1, 0, 0, 0))]), (3, [(-1, (0, -1, -1, 0, 0)), (-65, (0, -1, 0, 0, 0)), (-1, (0, 0, 0, 0, -1))]), (4, [(-9, (0, -1, -1, 0, 0)), (-1, (0, -1, 0, -1, 0)), (-157, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 1, 0)), (1, (0, 0, -1, 0, -1)), (-9, (0, 0, 0, 0, -1))]), (5, [(-27, (0, -1, -1, 0, 0)), (-6, (0, -1, 0, -1, 0)), (-188, (0, -1, 0, 0, 0)), (-6, (0, -1, 0, 1, 0)), (7, (0, 0, -1, 0, -1)), (-27, (0, 0, 0, 0, -1))]), (6, [(-1, (0, -1, -1, -1, 0)), (-31, (0, -1, -1, 0, 0)), (-1, (0, -1, -1, 1, 0)), (-10, (0, -1, 0, -1, 0)), (-102, (0, -1, 0, 0, 0)), (-10, (0, -1, 0, 1, 0)), (13, (0, 0, -1, 0, -1)), (-1, (0, 0, 0, -1, -1)), (-31, (0, 0, 0, 0, -1)), (-1, (0, 0, 0, 1, -1))]), (7, [(-2, (0, -1, -1, -1, 0)), (-10, (0, -1, -1, 0, 0)), (-2, (0, -1, -1, 1, 0)), (-4, (0, -1, 0, -1, 0)), (-20, (0, -1, 0, 0, 0)), (-4, (0, -1, 0, 1, 0)), (1, (0, 0, -1, -1, -1)), (5, (0, 0, -1, 0, -1)), (1, (0, 0, -1, 1, -1)), (-2, (0, 0, 0, -1, -1)), (-10, (0, 0, 0, 0, -1)), (-2, (0, 0, 0, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_2345789 : detFuel 7 OuterDet2M [2, 3, 4, 5, 7, 8, 9] 3 = OuterDet2S3_2345789Val := by
  all_goals rfl

def OuterDet2S3_2346789Val : UPoly := [(2, [(-1, (-1, -1, 0, 0, 0))]), (3, [(-10, (-1, -1, 0, 0, 0))]), (4, [(-1, (-1, -1, -1, 0, 0)), (-37, (-1, -1, 0, 0, 0)), (-1, (-1, 0, 0, 0, -1))]), (5, [(-6, (-1, -1, -1, 0, 0)), (-62, (-1, -1, 0, 0, 0)), (1, (-1, 0, -1, 0, -1)), (-6, (-1, 0, 0, 0, -1))]), (6, [(-11, (-1, -1, -1, 0, 0)), (-46, (-1, -1, 0, 0, 0)), (4, (-1, 0, -1, 0, -1)), (-11, (-1, 0, 0, 0, -1))]), (7, [(-6, (-1, -1, -1, 0, 0)), (-12, (-1, -1, 0, 0, 0)), (3, (-1, 0, -1, 0, -1)), (-6, (-1, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_2346789 : detFuel 7 OuterDet2M [2, 3, 4, 6, 7, 8, 9] 3 = OuterDet2S3_2346789Val := by
  all_goals rfl

def OuterDet2S3_2356789Val : UPoly := [(3, [(-1, (-1, -1, 0, 0, 0))]), (4, [(1, (-1, -1, 0, -1, 0)), (-8, (-1, -1, 0, 0, 0))]), (5, [(-1, (-1, -1, -1, 0, 0)), (6, (-1, -1, 0, -1, 0)), (-22, (-1, -1, 0, 0, 0)), (-1, (-1, 0, 0, 0, -1))]), (6, [(1, (-1, -1, -1, -1, 0)), (-4, (-1, -1, -1, 0, 0)), (10, (-1, -1, 0, -1, 0)), (-24, (-1, -1, 0, 0, 0)), (1, (-1, 0, -1, 0, -1)), (1, (-1, 0, 0, -1, -1)), (-4, (-1, 0, 0, 0, -1))]), (7, [(2, (-1, -1, -1, -1, 0)), (-4, (-1, -1, -1, 0, 0)), (4, (-1, -1, 0, -1, 0)), (-8, (-1, -1, 0, 0, 0)), (-1, (-1, 0, -1, -1, -1)), (2, (-1, 0, -1, 0, -1)), (2, (-1, 0, 0, -1, -1)), (-4, (-1, 0, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_2356789 : detFuel 7 OuterDet2M [2, 3, 5, 6, 7, 8, 9] 3 = OuterDet2S3_2356789Val := by
  all_goals rfl

def OuterDet2S3_2456789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(15, (0, 0, 0, 0, 0)), (-1, (0, 0, 1, 0, 0))]), (3, [(86, (0, 0, 0, 0, 0)), (-11, (0, 0, 1, 0, 0))]), (4, [(1, (0, -1, 0, 0, 1)), (-1, (0, -1, 1, 0, 1)), (1, (0, 0, 0, -1, 0)), (236, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (-43, (0, 0, 1, 0, 0)), (1, (0, 1, 0, 0, -1))]), (5, [(7, (0, -1, 0, 0, 1)), (-7, (0, -1, 1, 0, 1)), (8, (0, 0, 0, -1, 0)), (316, (0, 0, 0, 0, 0)), (8, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, -1, 0)), (-72, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 1, 0)), (7, (0, 1, 0, 0, -1))]), (6, [(13, (0, -1, 0, 0, 1)), (-13, (0, -1, 1, 0, 1)), (18, (0, 0, 0, -1, 0)), (185, (0, 0, 0, 0, 0)), (18, (0, 0, 0, 1, 0)), (-4, (0, 0, 1, -1, 0)), (-48, (0, 0, 1, 0, 0)), (-4, (0, 0, 1, 1, 0)), (13, (0, 1, 0, 0, -1))]), (7, [(1, (0, -1, 0, -1, 1)), (5, (0, -1, 0, 0, 1)), (1, (0, -1, 0, 1, 1)), (-1, (0, -1, 1, -1, 1)), (-5, (0, -1, 1, 0, 1)), (-1, (0, -1, 1, 1, 1)), (10, (0, 0, 0, -1, 0)), (35, (0, 0, 0, 0, 0)), (10, (0, 0, 0, 1, 0)), (-3, (0, 0, 1, -1, 0)), (-9, (0, 0, 1, 0, 0)), (-3, (0, 0, 1, 1, 0)), (1, (0, 1, 0, -1, -1)), (5, (0, 1, 0, 0, -1)), (1, (0, 1, 0, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_2456789 : detFuel 7 OuterDet2M [2, 4, 5, 6, 7, 8, 9] 3 = OuterDet2S3_2456789Val := by
  all_goals rfl

def OuterDet2S3_3456789Val : UPoly := [(0, [(1, (0, 0, 0, 0, 0))]), (1, [(17, (0, 0, 0, 0, 0))]), (2, [(115, (0, 0, 0, 0, 0))]), (3, [(1, (0, -1, 0, 0, 1)), (1, (0, 0, 0, -1, 0)), (396, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 1, 0, 0, -1))]), (4, [(9, (0, -1, 0, 0, 1)), (10, (0, 0, 0, -1, 0)), (736, (0, 0, 0, 0, 0)), (10, (0, 0, 0, 1, 0)), (9, (0, 1, 0, 0, -1))]), (5, [(27, (0, -1, 0, 0, 1)), (33, (0, 0, 0, -1, 0)), (718, (0, 0, 0, 0, 0)), (33, (0, 0, 0, 1, 0)), (27, (0, 1, 0, 0, -1))]), (6, [(1, (0, -1, 0, -1, 1)), (31, (0, -1, 0, 0, 1)), (1, (0, -1, 0, 1, 1)), (41, (0, 0, 0, -1, 0)), (326, (0, 0, 0, 0, 0)), (41, (0, 0, 0, 1, 0)), (1, (0, 1, 0, -1, -1)), (31, (0, 1, 0, 0, -1)), (1, (0, 1, 0, 1, -1))]), (7, [(2, (0, -1, 0, -1, 1)), (10, (0, -1, 0, 0, 1)), (2, (0, -1, 0, 1, 1)), (15, (0, 0, 0, -1, 0)), (51, (0, 0, 0, 0, 0)), (15, (0, 0, 0, 1, 0)), (2, (0, 1, 0, -1, -1)), (10, (0, 1, 0, 0, -1)), (2, (0, 1, 0, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S3_3456789 : detFuel 7 OuterDet2M [3, 4, 5, 6, 7, 8, 9] 3 = OuterDet2S3_3456789Val := by
  all_goals rfl

def OuterDet2S2_01234789Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(-1, (0, -1, 0, 0, 0)), (13, (0, 0, 0, 0, 0))]), (4, [(-9, (0, -1, 0, 0, 0)), (64, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0))]), (5, [(-1, (0, -1, -1, 0, 0)), (-29, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 1, 0)), (1, (0, 0, -1, 0, 0)), (-1, (0, 0, 0, 0, -1)), (150, (0, 0, 0, 0, 0)), (10, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0))]), (6, [(-5, (0, -1, -1, 0, 0)), (-40, (0, -1, 0, 0, 0)), (-6, (0, -1, 0, 1, 0)), (1, (0, 0, -1, 0, -1)), (5, (0, 0, -1, 0, 0)), (-5, (0, 0, 0, 0, -1)), (171, (0, 0, 0, 0, 0)), (33, (0, 0, 0, 1, 0)), (5, (0, 0, 1, 0, 0))]), (7, [(-7, (0, -1, -1, 0, 0)), (-1, (0, -1, -1, 1, 0)), (-22, (0, -1, 0, 0, 0)), (-10, (0, -1, 0, 1, 0)), (3, (0, 0, -1, 0, -1)), (7, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, 0)), (-7, (0, 0, 0, 0, -1)), (86, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, -1)), (41, (0, 0, 0, 1, 0)), (7, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0))]), (8, [(-2, (0, -1, -1, 0, 0)), (-2, (0, -1, -1, 1, 0)), (-4, (0, -1, 0, 0, 0)), (-4, (0, -1, 0, 1, 0)), (1, (0, 0, -1, 0, -1)), (2, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, -1)), (2, (0, 0, -1, 1, 0)), (-2, (0, 0, 0, 0, -1)), (15, (0, 0, 0, 0, 0)), (-2, (0, 0, 0, 1, -1)), (15, (0, 0, 0, 1, 0)), (2, (0, 0, 1, 0, 0)), (2, (0, 0, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S2_01234789 : detFuel 8 OuterDet2M [0, 1, 2, 3, 4, 7, 8, 9] 2 = OuterDet2S2_01234789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 2, 3, 4, 7, 8, 9] 3))) (addUP (mulEntry (Entry.diag 3) (detFuel 7 OuterDet2M [0, 1, 3, 4, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 1, 2, 4, 7, 8, 9] 3))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 1, 2, 3, 4, 8, 9] 3))) ([])))) = OuterDet2S2_01234789Val
  rw [OuterDet2S3_0234789, OuterDet2S3_0134789, OuterDet2S3_0124789, OuterDet2S3_0123489]
  all_goals rfl

def OuterDet2S2_01235789Val : UPoly := [(2, [(-1, (0, 0, 0, 0, 0))]), (3, [(1, (0, -1, 0, 0, 0)), (-13, (0, 0, 0, 0, 0))]), (4, [(10, (0, -1, 0, 0, 0)), (-1, (0, 0, 0, -1, 0)), (-64, (0, 0, 0, 0, 0))]), (5, [(1, (0, -1, -1, 0, 0)), (1, (0, -1, 0, -1, 0)), (37, (0, -1, 0, 0, 0)), (-1, (0, 0, -1, 0, 0)), (-10, (0, 0, 0, -1, 0)), (1, (0, 0, 0, 0, -1)), (-150, (0, 0, 0, 0, 0)), (-1, (0, 0, 1, 0, 0))]), (6, [(6, (0, -1, -1, 0, 0)), (6, (0, -1, 0, -1, 0)), (62, (0, -1, 0, 0, 0)), (-1, (0, 0, -1, 0, -1)), (-5, (0, 0, -1, 0, 0)), (-33, (0, 0, 0, -1, 0)), (6, (0, 0, 0, 0, -1)), (-171, (0, 0, 0, 0, 0)), (-5, (0, 0, 1, 0, 0))]), (7, [(1, (0, -1, -1, -1, 0)), (11, (0, -1, -1, 0, 0)), (10, (0, -1, 0, -1, 0)), (46, (0, -1, 0, 0, 0)), (-1, (0, 0, -1, -1, 0)), (-4, (0, 0, -1, 0, -1)), (-7, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, -1)), (-41, (0, 0, 0, -1, 0)), (11, (0, 0, 0, 0, -1)), (-86, (0, 0, 0, 0, 0)), (-1, (0, 0, 1, -1, 0)), (-7, (0, 0, 1, 0, 0))]), (8, [(2, (0, -1, -1, -1, 0)), (6, (0, -1, -1, 0, 0)), (4, (0, -1, 0, -1, 0)), (12, (0, -1, 0, 0, 0)), (-1, (0, 0, -1, -1, -1)), (-2, (0, 0, -1, -1, 0)), (-3, (0, 0, -1, 0, -1)), (-2, (0, 0, -1, 0, 0)), (2, (0, 0, 0, -1, -1)), (-15, (0, 0, 0, -1, 0)), (6, (0, 0, 0, 0, -1)), (-15, (0, 0, 0, 0, 0)), (-2, (0, 0, 1, -1, 0)), (-2, (0, 0, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S2_01235789 : detFuel 8 OuterDet2M [0, 1, 2, 3, 5, 7, 8, 9] 2 = OuterDet2S2_01235789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 2, 3, 5, 7, 8, 9] 3))) (addUP (mulEntry (Entry.diag 3) (detFuel 7 OuterDet2M [0, 1, 3, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 1, 2, 5, 7, 8, 9] 3))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 1, 2, 3, 5, 8, 9] 3))) ([])))) = OuterDet2S2_01235789Val
  rw [OuterDet2S3_0235789, OuterDet2S3_0135789, OuterDet2S3_0125789, OuterDet2S3_0123589]
  all_goals rfl

def OuterDet2S2_01236789Val : UPoly := [(2, [(1, (-1, 0, 0, 0, 0))]), (3, [(14, (-1, 0, 0, 0, 0))]), (4, [(1, (-1, -1, 0, 0, 0)), (74, (-1, 0, 0, 0, 0))]), (5, [(8, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 0, 1)), (1, (-1, 0, -1, 0, 0)), (187, (-1, 0, 0, 0, 0)), (1, (-1, 0, 1, 0, 0)), (1, (-1, 1, 0, 0, -1))]), (6, [(1, (-1, -1, -1, 0, 0)), (22, (-1, -1, 0, 0, 0)), (6, (-1, -1, 0, 0, 1)), (5, (-1, 0, -1, 0, 0)), (1, (-1, 0, 0, 0, -1)), (232, (-1, 0, 0, 0, 0)), (5, (-1, 0, 1, 0, 0)), (6, (-1, 1, 0, 0, -1))]), (7, [(4, (-1, -1, -1, 0, 0)), (24, (-1, -1, 0, 0, 0)), (11, (-1, -1, 0, 0, 1)), (1, (-1, -1, 1, 0, 1)), (-1, (-1, 0, -1, 0, -1)), (7, (-1, 0, -1, 0, 0)), (4, (-1, 0, 0, 0, -1)), (126, (-1, 0, 0, 0, 0)), (7, (-1, 0, 1, 0, 0)), (1, (-1, 1, -1, 0, -1)), (11, (-1, 1, 0, 0, -1))]), (8, [(4, (-1, -1, -1, 0, 0)), (8, (-1, -1, 0, 0, 0)), (6, (-1, -1, 0, 0, 1)), (2, (-1, -1, 1, 0, 1)), (-2, (-1, 0, -1, 0, -1)), (2, (-1, 0, -1, 0, 0)), (4, (-1, 0, 0, 0, -1)), (20, (-1, 0, 0, 0, 0)), (2, (-1, 0, 1, 0, 0)), (2, (-1, 1, -1, 0, -1)), (6, (-1, 1, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S2_01236789 : detFuel 8 OuterDet2M [0, 1, 2, 3, 6, 7, 8, 9] 2 = OuterDet2S2_01236789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 2, 3, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.diag 3) (detFuel 7 OuterDet2M [0, 1, 3, 6, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 1, 2, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 1, 2, 3, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 1, 2, 3, 6, 8, 9] 3))) ([]))))) = OuterDet2S2_01236789Val
  rw [OuterDet2S3_0236789, OuterDet2S3_0136789, OuterDet2S3_0126789, OuterDet2S3_0123789, OuterDet2S3_0123689]
  all_goals rfl

def OuterDet2S2_01346789Val : UPoly := [(2, [(-1, (0, 0, 0, 0, 0))]), (3, [(-13, (0, 0, 0, 0, 0)), (1, (0, 1, 0, 0, 0))]), (4, [(-64, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, 0)), (9, (0, 1, 0, 0, 0))]), (5, [(-1, (0, -1, 0, 0, 1)), (-150, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 1)), (-10, (0, 0, 0, 1, 0)), (-1, (0, 1, 0, 0, -1)), (29, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, 0)), (1, (0, 1, 1, 0, 0))]), (6, [(-5, (0, -1, 0, 0, 1)), (-171, (0, 0, 0, 0, 0)), (5, (0, 0, 0, 0, 1)), (-33, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, 0, 1)), (-5, (0, 1, 0, 0, -1)), (40, (0, 1, 0, 0, 0)), (6, (0, 1, 0, 1, 0)), (5, (0, 1, 1, 0, 0))]), (7, [(-7, (0, -1, 0, 0, 1)), (-1, (0, -1, 0, 1, 1)), (-86, (0, 0, 0, 0, 0)), (7, (0, 0, 0, 0, 1)), (-41, (0, 0, 0, 1, 0)), (1, (0, 0, 0, 1, 1)), (-3, (0, 0, 1, 0, 1)), (-7, (0, 1, 0, 0, -1)), (22, (0, 1, 0, 0, 0)), (-1, (0, 1, 0, 1, -1)), (10, (0, 1, 0, 1, 0)), (7, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 1, 0))]), (8, [(-2, (0, -1, 0, 0, 1)), (-2, (0, -1, 0, 1, 1)), (-15, (0, 0, 0, 0, 0)), (2, (0, 0, 0, 0, 1)), (-15, (0, 0, 0, 1, 0)), (2, (0, 0, 0, 1, 1)), (-1, (0, 0, 1, 0, 1)), (-1, (0, 0, 1, 1, 1)), (-2, (0, 1, 0, 0, -1)), (4, (0, 1, 0, 0, 0)), (-2, (0, 1, 0, 1, -1)), (4, (0, 1, 0, 1, 0)), (2, (0, 1, 1, 0, 0)), (2, (0, 1, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S2_01346789 : detFuel 8 OuterDet2M [0, 1, 3, 4, 6, 7, 8, 9] 2 = OuterDet2S2_01346789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 3, 4, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 1, 4, 6, 7, 8, 9] 3)) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 1, 3, 4, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 1, 3, 4, 6, 8, 9] 3))) ([])))) = OuterDet2S2_01346789Val
  rw [OuterDet2S3_0346789, OuterDet2S3_0146789, OuterDet2S3_0134789, OuterDet2S3_0134689]
  all_goals rfl

def OuterDet2S2_01356789Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(14, (0, 0, 0, 0, 0)), (-1, (0, 1, 0, 0, 0))]), (4, [(1, (0, 0, 0, -1, 0)), (75, (0, 0, 0, 0, 0)), (-9, (0, 1, 0, 0, 0))]), (5, [(1, (0, -1, 0, 0, 1)), (10, (0, 0, 0, -1, 0)), (194, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 0, 1)), (-1, (0, 1, 0, -1, 0)), (1, (0, 1, 0, 0, -1)), (-29, (0, 1, 0, 0, 0)), (-1, (0, 1, 1, 0, 0))]), (6, [(6, (0, -1, 0, 0, 1)), (33, (0, 0, 0, -1, 0)), (250, (0, 0, 0, 0, 0)), (-5, (0, 0, 0, 0, 1)), (1, (0, 0, 1, 0, 1)), (-6, (0, 1, 0, -1, 0)), (6, (0, 1, 0, 0, -1)), (-40, (0, 1, 0, 0, 0)), (-5, (0, 1, 1, 0, 0))]), (7, [(1, (0, -1, 0, -1, 1)), (11, (0, -1, 0, 0, 1)), (41, (0, 0, 0, -1, 0)), (-1, (0, 0, 0, -1, 1)), (147, (0, 0, 0, 0, 0)), (-7, (0, 0, 0, 0, 1)), (3, (0, 0, 1, 0, 1)), (1, (0, 1, 0, -1, -1)), (-10, (0, 1, 0, -1, 0)), (11, (0, 1, 0, 0, -1)), (-22, (0, 1, 0, 0, 0)), (-1, (0, 1, 1, -1, 0)), (-7, (0, 1, 1, 0, 0))]), (8, [(2, (0, -1, 0, -1, 1)), (6, (0, -1, 0, 0, 1)), (15, (0, 0, 0, -1, 0)), (-2, (0, 0, 0, -1, 1)), (29, (0, 0, 0, 0, 0)), (-2, (0, 0, 0, 0, 1)), (1, (0, 0, 1, -1, 1)), (1, (0, 0, 1, 0, 1)), (2, (0, 1, 0, -1, -1)), (-4, (0, 1, 0, -1, 0)), (6, (0, 1, 0, 0, -1)), (-4, (0, 1, 0, 0, 0)), (-2, (0, 1, 1, -1, 0)), (-2, (0, 1, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S2_01356789 : detFuel 8 OuterDet2M [0, 1, 3, 5, 6, 7, 8, 9] 2 = OuterDet2S2_01356789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 3, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 1, 5, 6, 7, 8, 9] 3)) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 1, 3, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 1, 3, 5, 6, 8, 9] 3))) ([])))) = OuterDet2S2_01356789Val
  rw [OuterDet2S3_0356789, OuterDet2S3_0156789, OuterDet2S3_0135789, OuterDet2S3_0135689]
  all_goals rfl

def OuterDet2S2_02345789Val : UPoly := [(2, [(-1, (1, 0, 0, 0, 0))]), (3, [(-13, (1, 0, 0, 0, 0))]), (4, [(-64, (1, 0, 0, 0, 0)), (-1, (1, 0, 0, 1, 0))]), (5, [(-1, (1, 0, -1, 0, 0)), (-150, (1, 0, 0, 0, 0)), (-10, (1, 0, 0, 1, 0)), (-1, (1, 0, 1, 0, 0))]), (6, [(-5, (1, 0, -1, 0, 0)), (-171, (1, 0, 0, 0, 0)), (-33, (1, 0, 0, 1, 0)), (-5, (1, 0, 1, 0, 0))]), (7, [(-7, (1, 0, -1, 0, 0)), (-1, (1, 0, -1, 1, 0)), (-86, (1, 0, 0, 0, 0)), (-41, (1, 0, 0, 1, 0)), (-7, (1, 0, 1, 0, 0)), (-1, (1, 0, 1, 1, 0))]), (8, [(-2, (1, 0, -1, 0, 0)), (-2, (1, 0, -1, 1, 0)), (-15, (1, 0, 0, 0, 0)), (-15, (1, 0, 0, 1, 0)), (-2, (1, 0, 1, 0, 0)), (-2, (1, 0, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S2_02345789 : detFuel 8 OuterDet2M [0, 2, 3, 4, 5, 7, 8, 9] 2 = OuterDet2S2_02345789Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 OuterDet2M [0, 3, 4, 5, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 2, 4, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 2, 3, 4, 5, 8, 9] 3))) ([]))) = OuterDet2S2_02345789Val
  rw [OuterDet2S3_0345789, OuterDet2S3_0245789, OuterDet2S3_0234589]
  all_goals rfl

def OuterDet2S2_02346789Val : UPoly := [(1, [(-1, (0, 0, 0, 0, 0))]), (2, [(-16, (0, 0, 0, 0, 0))]), (3, [(-100, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, 0))]), (4, [(-1, (0, -1, 0, 0, 1)), (-1, (0, 0, -1, 0, 0)), (-313, (0, 0, 0, 0, 0)), (-13, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, 0, 0)), (-1, (0, 1, 0, 0, -1))]), (5, [(-7, (0, -1, 0, 0, 1)), (-7, (0, 0, -1, 0, 0)), (-519, (0, 0, 0, 0, 0)), (-60, (0, 0, 0, 1, 0)), (-7, (0, 0, 1, 0, 0)), (-7, (0, 1, 0, 0, -1))]), (6, [(-16, (0, -1, 0, 0, 1)), (-1, (0, -1, 0, 1, 1)), (-1, (0, -1, 1, 0, 1)), (-16, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 1, 0)), (-442, (0, 0, 0, 0, 0)), (-120, (0, 0, 0, 1, 0)), (-16, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 1, 0)), (-1, (0, 1, -1, 0, -1)), (-16, (0, 1, 0, 0, -1)), (-1, (0, 1, 0, 1, -1))]), (7, [(-13, (0, -1, 0, 0, 1)), (-4, (0, -1, 0, 1, 1)), (-3, (0, -1, 1, 0, 1)), (-13, (0, 0, -1, 0, 0)), (-4, (0, 0, -1, 1, 0)), (-174, (0, 0, 0, 0, 0)), (-99, (0, 0, 0, 1, 0)), (-13, (0, 0, 1, 0, 0)), (-4, (0, 0, 1, 1, 0)), (-3, (0, 1, -1, 0, -1)), (-13, (0, 1, 0, 0, -1)), (-4, (0, 1, 0, 1, -1))]), (8, [(-3, (0, -1, 0, 0, 1)), (-3, (0, -1, 0, 1, 1)), (-1, (0, -1, 1, 0, 1)), (-1, (0, -1, 1, 1, 1)), (-3, (0, 0, -1, 0, 0)), (-3, (0, 0, -1, 1, 0)), (-25, (0, 0, 0, 0, 0)), (-25, (0, 0, 0, 1, 0)), (-3, (0, 0, 1, 0, 0)), (-3, (0, 0, 1, 1, 0)), (-1, (0, 1, -1, 0, -1)), (-1, (0, 1, -1, 1, -1)), (-3, (0, 1, 0, 0, -1)), (-3, (0, 1, 0, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S2_02346789 : detFuel 8 OuterDet2M [0, 2, 3, 4, 6, 7, 8, 9] 2 = OuterDet2S2_02346789Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 OuterDet2M [0, 3, 4, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 2, 4, 6, 7, 8, 9] 3)) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 2, 3, 4, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 2, 3, 4, 6, 8, 9] 3))) ([])))) = OuterDet2S2_02346789Val
  rw [OuterDet2S3_0346789, OuterDet2S3_0246789, OuterDet2S3_0234789, OuterDet2S3_0234689]
  all_goals rfl

def OuterDet2S2_02356789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(17, (0, 0, 0, 0, 0))]), (3, [(1, (0, 0, 0, -1, 0)), (114, (0, 0, 0, 0, 0))]), (4, [(1, (0, -1, 0, 0, 1)), (1, (0, 0, -1, 0, 0)), (13, (0, 0, 0, -1, 0)), (387, (0, 0, 0, 0, 0)), (1, (0, 0, 1, 0, 0)), (1, (0, 1, 0, 0, -1))]), (5, [(8, (0, -1, 0, 0, 1)), (8, (0, 0, -1, 0, 0)), (60, (0, 0, 0, -1, 0)), (706, (0, 0, 0, 0, 0)), (8, (0, 0, 1, 0, 0)), (8, (0, 1, 0, 0, -1))]), (6, [(1, (0, -1, 0, -1, 1)), (22, (0, -1, 0, 0, 1)), (1, (0, -1, 1, 0, 1)), (1, (0, 0, -1, -1, 0)), (21, (0, 0, -1, 0, 0)), (120, (0, 0, 0, -1, 0)), (674, (0, 0, 0, 0, 0)), (1, (0, 0, 1, -1, 0)), (21, (0, 0, 1, 0, 0)), (1, (0, 1, -1, 0, -1)), (1, (0, 1, 0, -1, -1)), (22, (0, 1, 0, 0, -1))]), (7, [(4, (0, -1, 0, -1, 1)), (24, (0, -1, 0, 0, 1)), (4, (0, -1, 1, 0, 1)), (4, (0, 0, -1, -1, 0)), (20, (0, 0, -1, 0, 0)), (99, (0, 0, 0, -1, 0)), (300, (0, 0, 0, 0, 0)), (4, (0, 0, 1, -1, 0)), (20, (0, 0, 1, 0, 0)), (4, (0, 1, -1, 0, -1)), (4, (0, 1, 0, -1, -1)), (24, (0, 1, 0, 0, -1))]), (8, [(3, (0, -1, 0, -1, 1)), (9, (0, -1, 0, 0, 1)), (1, (0, -1, 1, -1, 1)), (3, (0, -1, 1, 0, 1)), (3, (0, 0, -1, -1, 0)), (5, (0, 0, -1, 0, 0)), (25, (0, 0, 0, -1, 0)), (45, (0, 0, 0, 0, 0)), (3, (0, 0, 1, -1, 0)), (5, (0, 0, 1, 0, 0)), (1, (0, 1, -1, -1, -1)), (3, (0, 1, -1, 0, -1)), (3, (0, 1, 0, -1, -1)), (9, (0, 1, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S2_02356789 : detFuel 8 OuterDet2M [0, 2, 3, 5, 6, 7, 8, 9] 2 = OuterDet2S2_02356789Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 OuterDet2M [0, 3, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 2, 5, 6, 7, 8, 9] 3)) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 2, 3, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 2, 3, 5, 6, 8, 9] 3))) ([])))) = OuterDet2S2_02356789Val
  rw [OuterDet2S3_0356789, OuterDet2S3_0256789, OuterDet2S3_0235789, OuterDet2S3_0235689]
  all_goals rfl

def OuterDet2S2_03456789Val : UPoly := [(3, [(1, (1, 1, 0, 0, 0))]), (4, [(9, (1, 1, 0, 0, 0))]), (5, [(1, (1, 0, 0, 0, 1)), (29, (1, 1, 0, 0, 0)), (1, (1, 1, 0, 1, 0)), (1, (1, 1, 1, 0, 0))]), (6, [(5, (1, 0, 0, 0, 1)), (-1, (1, 0, 1, 0, 1)), (40, (1, 1, 0, 0, 0)), (6, (1, 1, 0, 1, 0)), (5, (1, 1, 1, 0, 0))]), (7, [(7, (1, 0, 0, 0, 1)), (1, (1, 0, 0, 1, 1)), (-3, (1, 0, 1, 0, 1)), (22, (1, 1, 0, 0, 0)), (10, (1, 1, 0, 1, 0)), (7, (1, 1, 1, 0, 0)), (1, (1, 1, 1, 1, 0))]), (8, [(2, (1, 0, 0, 0, 1)), (2, (1, 0, 0, 1, 1)), (-1, (1, 0, 1, 0, 1)), (-1, (1, 0, 1, 1, 1)), (4, (1, 1, 0, 0, 0)), (4, (1, 1, 0, 1, 0)), (2, (1, 1, 1, 0, 0)), (2, (1, 1, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S2_03456789 : detFuel 8 OuterDet2M [0, 3, 4, 5, 6, 7, 8, 9] 2 = OuterDet2S2_03456789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 4, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 3, 4, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [0, 3, 4, 5, 6, 8, 9] 3))) ([]))) = OuterDet2S2_03456789Val
  rw [OuterDet2S3_0456789, OuterDet2S3_0345789, OuterDet2S3_0345689]
  all_goals rfl

def OuterDet2S2_12345789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(-1, (0, -1, 0, 0, 0)), (16, (0, 0, 0, 0, 0))]), (3, [(-13, (0, -1, 0, 0, 0)), (102, (0, 0, 0, 0, 0))]), (4, [(-1, (0, -1, -1, 0, 0)), (-65, (0, -1, 0, 0, 0)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (-1, (0, 0, 0, 0, -1)), (331, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0))]), (5, [(-9, (0, -1, -1, 0, 0)), (-1, (0, -1, 0, -1, 0)), (-157, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 1, 0)), (1, (0, 0, -1, 0, -1)), (8, (0, 0, -1, 0, 0)), (10, (0, 0, 0, -1, 0)), (-9, (0, 0, 0, 0, -1)), (578, (0, 0, 0, 0, 0)), (10, (0, 0, 0, 1, 0)), (8, (0, 0, 1, 0, 0))]), (6, [(-27, (0, -1, -1, 0, 0)), (-6, (0, -1, 0, -1, 0)), (-188, (0, -1, 0, 0, 0)), (-6, (0, -1, 0, 1, 0)), (7, (0, 0, -1, 0, -1)), (21, (0, 0, -1, 0, 0)), (33, (0, 0, 0, -1, 0)), (-27, (0, 0, 0, 0, -1)), (525, (0, 0, 0, 0, 0)), (33, (0, 0, 0, 1, 0)), (21, (0, 0, 1, 0, 0))]), (7, [(-1, (0, -1, -1, -1, 0)), (-31, (0, -1, -1, 0, 0)), (-1, (0, -1, -1, 1, 0)), (-10, (0, -1, 0, -1, 0)), (-102, (0, -1, 0, 0, 0)), (-10, (0, -1, 0, 1, 0)), (1, (0, 0, -1, -1, 0)), (13, (0, 0, -1, 0, -1)), (20, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, 0)), (-1, (0, 0, 0, -1, -1)), (41, (0, 0, 0, -1, 0)), (-31, (0, 0, 0, 0, -1)), (217, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, -1)), (41, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, 0)), (20, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0))]), (8, [(-2, (0, -1, -1, -1, 0)), (-10, (0, -1, -1, 0, 0)), (-2, (0, -1, -1, 1, 0)), (-4, (0, -1, 0, -1, 0)), (-20, (0, -1, 0, 0, 0)), (-4, (0, -1, 0, 1, 0)), (1, (0, 0, -1, -1, -1)), (2, (0, 0, -1, -1, 0)), (5, (0, 0, -1, 0, -1)), (4, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, -1)), (2, (0, 0, -1, 1, 0)), (-2, (0, 0, 0, -1, -1)), (15, (0, 0, 0, -1, 0)), (-10, (0, 0, 0, 0, -1)), (30, (0, 0, 0, 0, 0)), (-2, (0, 0, 0, 1, -1)), (15, (0, 0, 0, 1, 0)), (2, (0, 0, 1, -1, 0)), (4, (0, 0, 1, 0, 0)), (2, (0, 0, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S2_12345789 : detFuel 8 OuterDet2M [1, 2, 3, 4, 5, 7, 8, 9] 2 = OuterDet2S2_12345789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [2, 3, 4, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 OuterDet2M [1, 3, 4, 5, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [1, 2, 4, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [1, 2, 3, 4, 5, 8, 9] 3))) ([])))) = OuterDet2S2_12345789Val
  rw [OuterDet2S3_2345789, OuterDet2S3_1345789, OuterDet2S3_1245789, OuterDet2S3_1234589]
  all_goals rfl

def OuterDet2S2_12346789Val : UPoly := [(1, [(-1, (-1, 0, 0, 0, 0))]), (2, [(-16, (-1, 0, 0, 0, 0))]), (3, [(-1, (-1, -1, 0, 0, 0)), (-101, (-1, 0, 0, 0, 0))]), (4, [(-10, (-1, -1, 0, 0, 0)), (-1, (-1, -1, 0, 0, 1)), (-1, (-1, 0, -1, 0, 0)), (-323, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 1, 0, 0)), (-1, (-1, 1, 0, 0, -1))]), (5, [(-1, (-1, -1, -1, 0, 0)), (-37, (-1, -1, 0, 0, 0)), (-8, (-1, -1, 0, 0, 1)), (-7, (-1, 0, -1, 0, 0)), (-1, (-1, 0, 0, 0, -1)), (-556, (-1, 0, 0, 0, 0)), (-7, (-1, 0, 1, 0, 0)), (-8, (-1, 1, 0, 0, -1))]), (6, [(-6, (-1, -1, -1, 0, 0)), (-62, (-1, -1, 0, 0, 0)), (-22, (-1, -1, 0, 0, 1)), (-1, (-1, -1, 1, 0, 1)), (1, (-1, 0, -1, 0, -1)), (-16, (-1, 0, -1, 0, 0)), (-6, (-1, 0, 0, 0, -1)), (-503, (-1, 0, 0, 0, 0)), (-16, (-1, 0, 1, 0, 0)), (-1, (-1, 1, -1, 0, -1)), (-22, (-1, 1, 0, 0, -1))]), (7, [(-11, (-1, -1, -1, 0, 0)), (-46, (-1, -1, 0, 0, 0)), (-24, (-1, -1, 0, 0, 1)), (-4, (-1, -1, 1, 0, 1)), (4, (-1, 0, -1, 0, -1)), (-13, (-1, 0, -1, 0, 0)), (-11, (-1, 0, 0, 0, -1)), (-214, (-1, 0, 0, 0, 0)), (-13, (-1, 0, 1, 0, 0)), (-4, (-1, 1, -1, 0, -1)), (-24, (-1, 1, 0, 0, -1))]), (8, [(-6, (-1, -1, -1, 0, 0)), (-12, (-1, -1, 0, 0, 0)), (-9, (-1, -1, 0, 0, 1)), (-3, (-1, -1, 1, 0, 1)), (3, (-1, 0, -1, 0, -1)), (-3, (-1, 0, -1, 0, 0)), (-6, (-1, 0, 0, 0, -1)), (-30, (-1, 0, 0, 0, 0)), (-3, (-1, 0, 1, 0, 0)), (-3, (-1, 1, -1, 0, -1)), (-9, (-1, 1, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S2_12346789 : detFuel 8 OuterDet2M [1, 2, 3, 4, 6, 7, 8, 9] 2 = OuterDet2S2_12346789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [2, 3, 4, 6, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 OuterDet2M [1, 3, 4, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [1, 2, 4, 6, 7, 8, 9] 3)) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 OuterDet2M [1, 2, 3, 4, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [1, 2, 3, 4, 6, 8, 9] 3))) ([]))))) = OuterDet2S2_12346789Val
  rw [OuterDet2S3_2346789, OuterDet2S3_1346789, OuterDet2S3_1246789, OuterDet2S3_1234789, OuterDet2S3_1234689]
  all_goals rfl

def OuterDet2S2_12356789Val : UPoly := [(2, [(-1, (-1, 0, 0, 0, 0))]), (3, [(1, (-1, 0, 0, -1, 0)), (-14, (-1, 0, 0, 0, 0))]), (4, [(-1, (-1, -1, 0, 0, 0)), (12, (-1, 0, 0, -1, 0)), (-74, (-1, 0, 0, 0, 0))]), (5, [(1, (-1, -1, 0, -1, 0)), (-8, (-1, -1, 0, 0, 0)), (-1, (-1, -1, 0, 0, 1)), (-1, (-1, 0, -1, 0, 0)), (50, (-1, 0, 0, -1, 0)), (-187, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 1, 0, 0)), (-1, (-1, 1, 0, 0, -1))]), (6, [(-1, (-1, -1, -1, 0, 0)), (6, (-1, -1, 0, -1, 0)), (1, (-1, -1, 0, -1, 1)), (-22, (-1, -1, 0, 0, 0)), (-6, (-1, -1, 0, 0, 1)), (1, (-1, 0, -1, -1, 0)), (-5, (-1, 0, -1, 0, 0)), (87, (-1, 0, 0, -1, 0)), (-1, (-1, 0, 0, 0, -1)), (-232, (-1, 0, 0, 0, 0)), (1, (-1, 0, 1, -1, 0)), (-5, (-1, 0, 1, 0, 0)), (1, (-1, 1, 0, -1, -1)), (-6, (-1, 1, 0, 0, -1))]), (7, [(1, (-1, -1, -1, -1, 0)), (-4, (-1, -1, -1, 0, 0)), (10, (-1, -1, 0, -1, 0)), (4, (-1, -1, 0, -1, 1)), (-24, (-1, -1, 0, 0, 0)), (-11, (-1, -1, 0, 0, 1)), (-1, (-1, -1, 1, 0, 1)), (3, (-1, 0, -1, -1, 0)), (1, (-1, 0, -1, 0, -1)), (-7, (-1, 0, -1, 0, 0)), (1, (-1, 0, 0, -1, -1)), (58, (-1, 0, 0, -1, 0)), (-4, (-1, 0, 0, 0, -1)), (-126, (-1, 0, 0, 0, 0)), (3, (-1, 0, 1, -1, 0)), (-7, (-1, 0, 1, 0, 0)), (-1, (-1, 1, -1, 0, -1)), (4, (-1, 1, 0, -1, -1)), (-11, (-1, 1, 0, 0, -1))]), (8, [(2, (-1, -1, -1, -1, 0)), (-4, (-1, -1, -1, 0, 0)), (4, (-1, -1, 0, -1, 0)), (3, (-1, -1, 0, -1, 1)), (-8, (-1, -1, 0, 0, 0)), (-6, (-1, -1, 0, 0, 1)), (1, (-1, -1, 1, -1, 1)), (-2, (-1, -1, 1, 0, 1)), (-1, (-1, 0, -1, -1, -1)), (1, (-1, 0, -1, -1, 0)), (2, (-1, 0, -1, 0, -1)), (-2, (-1, 0, -1, 0, 0)), (2, (-1, 0, 0, -1, -1)), (10, (-1, 0, 0, -1, 0)), (-4, (-1, 0, 0, 0, -1)), (-20, (-1, 0, 0, 0, 0)), (1, (-1, 0, 1, -1, 0)), (-2, (-1, 0, 1, 0, 0)), (1, (-1, 1, -1, -1, -1)), (-2, (-1, 1, -1, 0, -1)), (3, (-1, 1, 0, -1, -1)), (-6, (-1, 1, 0, 0, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S2_12356789 : detFuel 8 OuterDet2M [1, 2, 3, 5, 6, 7, 8, 9] 2 = OuterDet2S2_12356789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [2, 3, 5, 6, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 7 OuterDet2M [1, 3, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [1, 2, 5, 6, 7, 8, 9] 3)) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 OuterDet2M [1, 2, 3, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [1, 2, 3, 5, 6, 8, 9] 3))) ([]))))) = OuterDet2S2_12356789Val
  rw [OuterDet2S3_2356789, OuterDet2S3_1356789, OuterDet2S3_1256789, OuterDet2S3_1235789, OuterDet2S3_1235689]
  all_goals rfl

def OuterDet2S2_13456789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(17, (0, 0, 0, 0, 0)), (-1, (0, 1, 0, 0, 0))]), (3, [(115, (0, 0, 0, 0, 0)), (-12, (0, 1, 0, 0, 0))]), (4, [(1, (0, -1, 0, 0, 1)), (1, (0, 0, 0, -1, 0)), (396, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 0, 1)), (1, (0, 0, 0, 1, 0)), (1, (0, 1, 0, 0, -1)), (-55, (0, 1, 0, 0, 0)), (-1, (0, 1, 1, 0, 0))]), (5, [(9, (0, -1, 0, 0, 1)), (10, (0, 0, 0, -1, 0)), (736, (0, 0, 0, 0, 0)), (-8, (0, 0, 0, 0, 1)), (10, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 1)), (-1, (0, 1, 0, -1, 0)), (9, (0, 1, 0, 0, -1)), (-120, (0, 1, 0, 0, 0)), (-1, (0, 1, 0, 1, 0)), (-8, (0, 1, 1, 0, 0))]), (6, [(27, (0, -1, 0, 0, 1)), (33, (0, 0, 0, -1, 0)), (718, (0, 0, 0, 0, 0)), (-21, (0, 0, 0, 0, 1)), (33, (0, 0, 0, 1, 0)), (6, (0, 0, 1, 0, 1)), (-6, (0, 1, 0, -1, 0)), (27, (0, 1, 0, 0, -1)), (-126, (0, 1, 0, 0, 0)), (-6, (0, 1, 0, 1, 0)), (-21, (0, 1, 1, 0, 0))]), (7, [(1, (0, -1, 0, -1, 1)), (31, (0, -1, 0, 0, 1)), (1, (0, -1, 0, 1, 1)), (41, (0, 0, 0, -1, 0)), (-1, (0, 0, 0, -1, 1)), (326, (0, 0, 0, 0, 0)), (-20, (0, 0, 0, 0, 1)), (41, (0, 0, 0, 1, 0)), (-1, (0, 0, 0, 1, 1)), (9, (0, 0, 1, 0, 1)), (1, (0, 1, 0, -1, -1)), (-10, (0, 1, 0, -1, 0)), (31, (0, 1, 0, 0, -1)), (-56, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, -1)), (-10, (0, 1, 0, 1, 0)), (-1, (0, 1, 1, -1, 0)), (-20, (0, 1, 1, 0, 0)), (-1, (0, 1, 1, 1, 0))]), (8, [(2, (0, -1, 0, -1, 1)), (10, (0, -1, 0, 0, 1)), (2, (0, -1, 0, 1, 1)), (15, (0, 0, 0, -1, 0)), (-2, (0, 0, 0, -1, 1)), (51, (0, 0, 0, 0, 0)), (-4, (0, 0, 0, 0, 1)), (15, (0, 0, 0, 1, 0)), (-2, (0, 0, 0, 1, 1)), (1, (0, 0, 1, -1, 1)), (2, (0, 0, 1, 0, 1)), (1, (0, 0, 1, 1, 1)), (2, (0, 1, 0, -1, -1)), (-4, (0, 1, 0, -1, 0)), (10, (0, 1, 0, 0, -1)), (-8, (0, 1, 0, 0, 0)), (2, (0, 1, 0, 1, -1)), (-4, (0, 1, 0, 1, 0)), (-2, (0, 1, 1, -1, 0)), (-4, (0, 1, 1, 0, 0)), (-2, (0, 1, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S2_13456789 : detFuel 8 OuterDet2M [1, 3, 4, 5, 6, 7, 8, 9] 2 = OuterDet2S2_13456789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [3, 4, 5, 6, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [1, 4, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 OuterDet2M [1, 3, 4, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [1, 3, 4, 5, 6, 8, 9] 3))) ([])))) = OuterDet2S2_13456789Val
  rw [OuterDet2S3_3456789, OuterDet2S3_1456789, OuterDet2S3_1345789, OuterDet2S3_1345689]
  all_goals rfl

def OuterDet2S2_23456789Val : UPoly := [(0, [(1, (0, 0, 0, 0, 0))]), (1, [(20, (0, 0, 0, 0, 0))]), (2, [(163, (0, 0, 0, 0, 0))]), (3, [(1, (0, -1, 0, 0, 1)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (700, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0)), (1, (0, 1, 0, 0, -1))]), (4, [(11, (0, -1, 0, 0, 1)), (11, (0, 0, -1, 0, 0)), (13, (0, 0, 0, -1, 0)), (1708, (0, 0, 0, 0, 0)), (13, (0, 0, 0, 1, 0)), (11, (0, 0, 1, 0, 0)), (11, (0, 1, 0, 0, -1))]), (5, [(44, (0, -1, 0, 0, 1)), (1, (0, -1, 1, 0, 1)), (43, (0, 0, -1, 0, 0)), (60, (0, 0, 0, -1, 0)), (2375, (0, 0, 0, 0, 0)), (60, (0, 0, 0, 1, 0)), (43, (0, 0, 1, 0, 0)), (1, (0, 1, -1, 0, -1)), (44, (0, 1, 0, 0, -1))]), (6, [(1, (0, -1, 0, -1, 1)), (78, (0, -1, 0, 0, 1)), (1, (0, -1, 0, 1, 1)), (7, (0, -1, 1, 0, 1)), (1, (0, 0, -1, -1, 0)), (72, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, 0)), (120, (0, 0, 0, -1, 0)), (1784, (0, 0, 0, 0, 0)), (120, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, 0)), (72, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0)), (7, (0, 1, -1, 0, -1)), (1, (0, 1, 0, -1, -1)), (78, (0, 1, 0, 0, -1)), (1, (0, 1, 0, 1, -1))]), (7, [(4, (0, -1, 0, -1, 1)), (59, (0, -1, 0, 0, 1)), (4, (0, -1, 0, 1, 1)), (13, (0, -1, 1, 0, 1)), (4, (0, 0, -1, -1, 0)), (48, (0, 0, -1, 0, 0)), (4, (0, 0, -1, 1, 0)), (99, (0, 0, 0, -1, 0)), (637, (0, 0, 0, 0, 0)), (99, (0, 0, 0, 1, 0)), (4, (0, 0, 1, -1, 0)), (48, (0, 0, 1, 0, 0)), (4, (0, 0, 1, 1, 0)), (13, (0, 1, -1, 0, -1)), (4, (0, 1, 0, -1, -1)), (59, (0, 1, 0, 0, -1)), (4, (0, 1, 0, 1, -1))]), (8, [(3, (0, -1, 0, -1, 1)), (15, (0, -1, 0, 0, 1)), (3, (0, -1, 0, 1, 1)), (1, (0, -1, 1, -1, 1)), (5, (0, -1, 1, 0, 1)), (1, (0, -1, 1, 1, 1)), (3, (0, 0, -1, -1, 0)), (9, (0, 0, -1, 0, 0)), (3, (0, 0, -1, 1, 0)), (25, (0, 0, 0, -1, 0)), (80, (0, 0, 0, 0, 0)), (25, (0, 0, 0, 1, 0)), (3, (0, 0, 1, -1, 0)), (9, (0, 0, 1, 0, 0)), (3, (0, 0, 1, 1, 0)), (1, (0, 1, -1, -1, -1)), (5, (0, 1, -1, 0, -1)), (1, (0, 1, -1, 1, -1)), (3, (0, 1, 0, -1, -1)), (15, (0, 1, 0, 0, -1)), (3, (0, 1, 0, 1, -1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S2_23456789 : detFuel 8 OuterDet2M [2, 3, 4, 5, 6, 7, 8, 9] 2 = OuterDet2S2_23456789Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 7 OuterDet2M [3, 4, 5, 6, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [2, 4, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 OuterDet2M [2, 3, 4, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet2M [2, 3, 4, 5, 6, 8, 9] 3))) ([])))) = OuterDet2S2_23456789Val
  rw [OuterDet2S3_3456789, OuterDet2S3_2456789, OuterDet2S3_2345789, OuterDet2S3_2345689]
  all_goals rfl

def OuterDet2S1_012346789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(-1, (-1, 0, 0, 0, 0)), (19, (0, 0, 0, 0, 0))]), (3, [(-16, (-1, 0, 0, 0, 0)), (146, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0))]), (4, [(-1, (-1, -1, 0, 0, 0)), (-101, (-1, 0, 0, 0, 0)), (1, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 0, 1)), (1, (0, 0, -1, 0, 0)), (587, (0, 0, 0, 0, 0)), (16, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0)), (1, (0, 1, 0, 0, -1)), (1, (0, 1, 0, 0, 0))]), (5, [(-10, (-1, -1, 0, 0, 0)), (-1, (-1, -1, 0, 0, 1)), (-1, (-1, 0, -1, 0, 0)), (-323, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 1, 0, 0)), (-1, (-1, 1, 0, 0, -1)), (9, (0, -1, 0, 0, 0)), (10, (0, -1, 0, 0, 1)), (10, (0, 0, -1, 0, 0)), (1330, (0, 0, 0, 0, 0)), (97, (0, 0, 0, 1, 0)), (10, (0, 0, 1, 0, 0)), (10, (0, 1, 0, 0, -1)), (9, (0, 1, 0, 0, 0))]), (6, [(-1, (-1, -1, -1, 0, 0)), (-37, (-1, -1, 0, 0, 0)), (-8, (-1, -1, 0, 0, 1)), (-7, (-1, 0, -1, 0, 0)), (-1, (-1, 0, 0, 0, -1)), (-556, (-1, 0, 0, 0, 0)), (-7, (-1, 0, 1, 0, 0)), (-8, (-1, 1, 0, 0, -1)), (1, (0, -1, -1, 0, 0)), (29, (0, -1, 0, 0, 0)), (36, (0, -1, 0, 0, 1)), (1, (0, -1, 0, 1, 0)), (1, (0, -1, 0, 1, 1)), (1, (0, -1, 1, 0, 1)), (36, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, 0)), (1, (0, 0, 0, 0, -1)), (1699, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 1)), (280, (0, 0, 0, 1, 0)), (36, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0)), (1, (0, 1, -1, 0, -1)), (36, (0, 1, 0, 0, -1)), (29, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, -1)), (1, (0, 1, 0, 1, 0)), (1, (0, 1, 1, 0, 0))]), (7, [(-6, (-1, -1, -1, 0, 0)), (-62, (-1, -1, 0, 0, 0)), (-22, (-1, -1, 0, 0, 1)), (-1, (-1, -1, 1, 0, 1)), (1, (-1, 0, -1, 0, -1)), (-16, (-1, 0, -1, 0, 0)), (-6, (-1, 0, 0, 0, -1)), (-503, (-1, 0, 0, 0, 0)), (-16, (-1, 0, 1, 0, 0)), (-1, (-1, 1, -1, 0, -1)), (-22, (-1, 1, 0, 0, -1)), (5, (0, -1, -1, 0, 0)), (40, (0, -1, 0, 0, 0)), (56, (0, -1, 0, 0, 1)), (6, (0, -1, 0, 1, 0)), (7, (0, -1, 0, 1, 1)), (6, (0, -1, 1, 0, 1)), (-1, (0, 0, -1, 0, -1)), (56, (0, 0, -1, 0, 0)), (7, (0, 0, -1, 1, 0)), (5, (0, 0, 0, 0, -1)), (1158, (0, 0, 0, 0, 0)), (5, (0, 0, 0, 0, 1)), (393, (0, 0, 0, 1, 0)), (56, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 0, 1)), (7, (0, 0, 1, 1, 0)), (6, (0, 1, -1, 0, -1)), (56, (0, 1, 0, 0, -1)), (40, (0, 1, 0, 0, 0)), (7, (0, 1, 0, 1, -1)), (6, (0, 1, 0, 1, 0)), (5, (0, 1, 1, 0, 0))]), (8, [(-11, (-1, -1, -1, 0, 0)), (-46, (-1, -1, 0, 0, 0)), (-24, (-1, -1, 0, 0, 1)), (-4, (-1, -1, 1, 0, 1)), (4, (-1, 0, -1, 0, -1)), (-13, (-1, 0, -1, 0, 0)), (-11, (-1, 0, 0, 0, -1)), (-214, (-1, 0, 0, 0, 0)), (-13, (-1, 0, 1, 0, 0)), (-4, (-1, 1, -1, 0, -1)), (-24, (-1, 1, 0, 0, -1)), (7, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 1, 0)), (22, (0, -1, 0, 0, 0)), (35, (0, -1, 0, 0, 1)), (10, (0, -1, 0, 1, 0)), (14, (0, -1, 0, 1, 1)), (10, (0, -1, 1, 0, 1)), (1, (0, -1, 1, 1, 1)), (-3, (0, 0, -1, 0, -1)), (35, (0, 0, -1, 0, 0)), (14, (0, 0, -1, 1, 0)), (7, (0, 0, 0, 0, -1)), (375, (0, 0, 0, 0, 0)), (7, (0, 0, 0, 0, 1)), (1, (0, 0, 0, 1, -1)), (240, (0, 0, 0, 1, 0)), (1, (0, 0, 0, 1, 1)), (35, (0, 0, 1, 0, 0)), (-3, (0, 0, 1, 0, 1)), (14, (0, 0, 1, 1, 0)), (10, (0, 1, -1, 0, -1)), (1, (0, 1, -1, 1, -1)), (35, (0, 1, 0, 0, -1)), (22, (0, 1, 0, 0, 0)), (14, (0, 1, 0, 1, -1)), (10, (0, 1, 0, 1, 0)), (7, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 1, 0))]), (9, [(-6, (-1, -1, -1, 0, 0)), (-12, (-1, -1, 0, 0, 0)), (-9, (-1, -1, 0, 0, 1)), (-3, (-1, -1, 1, 0, 1)), (3, (-1, 0, -1, 0, -1)), (-3, (-1, 0, -1, 0, 0)), (-6, (-1, 0, 0, 0, -1)), (-30, (-1, 0, 0, 0, 0)), (-3, (-1, 0, 1, 0, 0)), (-3, (-1, 1, -1, 0, -1)), (-9, (-1, 1, 0, 0, -1)), (2, (0, -1, -1, 0, 0)), (2, (0, -1, -1, 1, 0)), (4, (0, -1, 0, 0, 0)), (7, (0, -1, 0, 0, 1)), (4, (0, -1, 0, 1, 0)), (7, (0, -1, 0, 1, 1)), (3, (0, -1, 1, 0, 1)), (3, (0, -1, 1, 1, 1)), (-1, (0, 0, -1, 0, -1)), (7, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 1, -1)), (7, (0, 0, -1, 1, 0)), (2, (0, 0, 0, 0, -1)), (45, (0, 0, 0, 0, 0)), (2, (0, 0, 0, 0, 1)), (2, (0, 0, 0, 1, -1)), (45, (0, 0, 0, 1, 0)), (2, (0, 0, 0, 1, 1)), (7, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 0, 1)), (7, (0, 0, 1, 1, 0)), (-1, (0, 0, 1, 1, 1)), (3, (0, 1, -1, 0, -1)), (3, (0, 1, -1, 1, -1)), (7, (0, 1, 0, 0, -1)), (4, (0, 1, 0, 0, 0)), (7, (0, 1, 0, 1, -1)), (4, (0, 1, 0, 1, 0)), (2, (0, 1, 1, 0, 0)), (2, (0, 1, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S1_012346789 : detFuel 9 OuterDet2M [0, 1, 2, 3, 4, 6, 7, 8, 9] 1 = OuterDet2S1_012346789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet2M [1, 2, 3, 4, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 8 OuterDet2M [0, 2, 3, 4, 6, 7, 8, 9] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet2M [0, 1, 3, 4, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet2M [0, 1, 2, 3, 4, 7, 8, 9] 2))) ([])))) = OuterDet2S1_012346789Val
  rw [OuterDet2S2_12346789, OuterDet2S2_02346789, OuterDet2S2_01346789, OuterDet2S2_01234789]
  all_goals rfl

def OuterDet2S1_012356789Val : UPoly := [(1, [(-1, (0, 0, 0, 0, 0))]), (2, [(-20, (0, 0, 0, 0, 0))]), (3, [(-1, (-1, 0, 0, 0, 0)), (-1, (0, 0, 0, -1, 0)), (-162, (0, 0, 0, 0, 0))]), (4, [(1, (-1, 0, 0, -1, 0)), (-14, (-1, 0, 0, 0, 0)), (-1, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 0, 1)), (-1, (0, 0, -1, 0, 0)), (-16, (0, 0, 0, -1, 0)), (-688, (0, 0, 0, 0, 0)), (-1, (0, 0, 1, 0, 0)), (-1, (0, 1, 0, 0, -1)), (-1, (0, 1, 0, 0, 0))]), (5, [(-1, (-1, -1, 0, 0, 0)), (12, (-1, 0, 0, -1, 0)), (-74, (-1, 0, 0, 0, 0)), (-9, (0, -1, 0, 0, 0)), (-11, (0, -1, 0, 0, 1)), (-11, (0, 0, -1, 0, 0)), (-97, (0, 0, 0, -1, 0)), (-1654, (0, 0, 0, 0, 0)), (-11, (0, 0, 1, 0, 0)), (-11, (0, 1, 0, 0, -1)), (-9, (0, 1, 0, 0, 0))]), (6, [(1, (-1, -1, 0, -1, 0)), (-8, (-1, -1, 0, 0, 0)), (-1, (-1, -1, 0, 0, 1)), (-1, (-1, 0, -1, 0, 0)), (50, (-1, 0, 0, -1, 0)), (-187, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 1, 0, 0)), (-1, (-1, 1, 0, 0, -1)), (-1, (0, -1, -1, 0, 0)), (-1, (0, -1, 0, -1, 0)), (-1, (0, -1, 0, -1, 1)), (-29, (0, -1, 0, 0, 0)), (-44, (0, -1, 0, 0, 1)), (-1, (0, -1, 1, 0, 1)), (-1, (0, 0, -1, -1, 0)), (-43, (0, 0, -1, 0, 0)), (-280, (0, 0, 0, -1, 0)), (-1, (0, 0, 0, 0, -1)), (-2261, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 0, 1)), (-1, (0, 0, 1, -1, 0)), (-43, (0, 0, 1, 0, 0)), (-1, (0, 1, -1, 0, -1)), (-1, (0, 1, 0, -1, -1)), (-1, (0, 1, 0, -1, 0)), (-44, (0, 1, 0, 0, -1)), (-29, (0, 1, 0, 0, 0)), (-1, (0, 1, 1, 0, 0))]), (7, [(-1, (-1, -1, -1, 0, 0)), (6, (-1, -1, 0, -1, 0)), (1, (-1, -1, 0, -1, 1)), (-22, (-1, -1, 0, 0, 0)), (-6, (-1, -1, 0, 0, 1)), (1, (-1, 0, -1, -1, 0)), (-5, (-1, 0, -1, 0, 0)), (87, (-1, 0, 0, -1, 0)), (-1, (-1, 0, 0, 0, -1)), (-232, (-1, 0, 0, 0, 0)), (1, (-1, 0, 1, -1, 0)), (-5, (-1, 0, 1, 0, 0)), (1, (-1, 1, 0, -1, -1)), (-6, (-1, 1, 0, 0, -1)), (-5, (0, -1, -1, 0, 0)), (-6, (0, -1, 0, -1, 0)), (-7, (0, -1, 0, -1, 1)), (-40, (0, -1, 0, 0, 0)), (-78, (0, -1, 0, 0, 1)), (-7, (0, -1, 1, 0, 1)), (-7, (0, 0, -1, -1, 0)), (1, (0, 0, -1, 0, -1)), (-73, (0, 0, -1, 0, 0)), (-393, (0, 0, 0, -1, 0)), (-5, (0, 0, 0, 0, -1)), (-1669, (0, 0, 0, 0, 0)), (-5, (0, 0, 0, 0, 1)), (-7, (0, 0, 1, -1, 0)), (-73, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 0, 1)), (-7, (0, 1, -1, 0, -1)), (-7, (0, 1, 0, -1, -1)), (-6, (0, 1, 0, -1, 0)), (-78, (0, 1, 0, 0, -1)), (-40, (0, 1, 0, 0, 0)), (-5, (0, 1, 1, 0, 0))]), (8, [(1, (-1, -1, -1, -1, 0)), (-4, (-1, -1, -1, 0, 0)), (10, (-1, -1, 0, -1, 0)), (4, (-1, -1, 0, -1, 1)), (-24, (-1, -1, 0, 0, 0)), (-11, (-1, -1, 0, 0, 1)), (-1, (-1, -1, 1, 0, 1)), (3, (-1, 0, -1, -1, 0)), (1, (-1, 0, -1, 0, -1)), (-7, (-1, 0, -1, 0, 0)), (1, (-1, 0, 0, -1, -1)), (58, (-1, 0, 0, -1, 0)), (-4, (-1, 0, 0, 0, -1)), (-126, (-1, 0, 0, 0, 0)), (3, (-1, 0, 1, -1, 0)), (-7, (-1, 0, 1, 0, 0)), (-1, (-1, 1, -1, 0, -1)), (4, (-1, 1, 0, -1, -1)), (-11, (-1, 1, 0, 0, -1)), (-1, (0, -1, -1, -1, 0)), (-7, (0, -1, -1, 0, 0)), (-10, (0, -1, 0, -1, 0)), (-14, (0, -1, 0, -1, 1)), (-22, (0, -1, 0, 0, 0)), (-59, (0, -1, 0, 0, 1)), (-1, (0, -1, 1, -1, 1)), (-14, (0, -1, 1, 0, 1)), (-14, (0, 0, -1, -1, 0)), (3, (0, 0, -1, 0, -1)), (-51, (0, 0, -1, 0, 0)), (-1, (0, 0, 0, -1, -1)), (-240, (0, 0, 0, -1, 0)), (-1, (0, 0, 0, -1, 1)), (-7, (0, 0, 0, 0, -1)), (-586, (0, 0, 0, 0, 0)), (-7, (0, 0, 0, 0, 1)), (-14, (0, 0, 1, -1, 0)), (-51, (0, 0, 1, 0, 0)), (3, (0, 0, 1, 0, 1)), (-1, (0, 1, -1, -1, -1)), (-14, (0, 1, -1, 0, -1)), (-14, (0, 1, 0, -1, -1)), (-10, (0, 1, 0, -1, 0)), (-59, (0, 1, 0, 0, -1)), (-22, (0, 1, 0, 0, 0)), (-1, (0, 1, 1, -1, 0)), (-7, (0, 1, 1, 0, 0))]), (9, [(2, (-1, -1, -1, -1, 0)), (-4, (-1, -1, -1, 0, 0)), (4, (-1, -1, 0, -1, 0)), (3, (-1, -1, 0, -1, 1)), (-8, (-1, -1, 0, 0, 0)), (-6, (-1, -1, 0, 0, 1)), (1, (-1, -1, 1, -1, 1)), (-2, (-1, -1, 1, 0, 1)), (-1, (-1, 0, -1, -1, -1)), (1, (-1, 0, -1, -1, 0)), (2, (-1, 0, -1, 0, -1)), (-2, (-1, 0, -1, 0, 0)), (2, (-1, 0, 0, -1, -1)), (10, (-1, 0, 0, -1, 0)), (-4, (-1, 0, 0, 0, -1)), (-20, (-1, 0, 0, 0, 0)), (1, (-1, 0, 1, -1, 0)), (-2, (-1, 0, 1, 0, 0)), (1, (-1, 1, -1, -1, -1)), (-2, (-1, 1, -1, 0, -1)), (3, (-1, 1, 0, -1, -1)), (-6, (-1, 1, 0, 0, -1)), (-2, (0, -1, -1, -1, 0)), (-2, (0, -1, -1, 0, 0)), (-4, (0, -1, 0, -1, 0)), (-7, (0, -1, 0, -1, 1)), (-4, (0, -1, 0, 0, 0)), (-15, (0, -1, 0, 0, 1)), (-3, (0, -1, 1, -1, 1)), (-7, (0, -1, 1, 0, 1)), (1, (0, 0, -1, -1, -1)), (-7, (0, 0, -1, -1, 0)), (1, (0, 0, -1, 0, -1)), (-11, (0, 0, -1, 0, 0)), (-2, (0, 0, 0, -1, -1)), (-45, (0, 0, 0, -1, 0)), (-2, (0, 0, 0, -1, 1)), (-2, (0, 0, 0, 0, -1)), (-71, (0, 0, 0, 0, 0)), (-2, (0, 0, 0, 0, 1)), (-7, (0, 0, 1, -1, 0)), (1, (0, 0, 1, -1, 1)), (-11, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 0, 1)), (-3, (0, 1, -1, -1, -1)), (-7, (0, 1, -1, 0, -1)), (-7, (0, 1, 0, -1, -1)), (-4, (0, 1, 0, -1, 0)), (-15, (0, 1, 0, 0, -1)), (-4, (0, 1, 0, 0, 0)), (-2, (0, 1, 1, -1, 0)), (-2, (0, 1, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S1_012356789 : detFuel 9 OuterDet2M [0, 1, 2, 3, 5, 6, 7, 8, 9] 1 = OuterDet2S1_012356789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet2M [1, 2, 3, 5, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 8 OuterDet2M [0, 2, 3, 5, 6, 7, 8, 9] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet2M [0, 1, 3, 5, 6, 7, 8, 9] 2)) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0)) (detFuel 8 OuterDet2M [0, 1, 2, 3, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet2M [0, 1, 2, 3, 5, 7, 8, 9] 2))) ([]))))) = OuterDet2S1_012356789Val
  rw [OuterDet2S2_12356789, OuterDet2S2_02356789, OuterDet2S2_01356789, OuterDet2S2_01236789, OuterDet2S2_01235789]
  all_goals rfl

def OuterDet2S1_023456789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(20, (0, 0, 0, 0, 0)), (-1, (1, 0, 0, 0, 0))]), (3, [(163, (0, 0, 0, 0, 0)), (-15, (1, 0, 0, 0, 0))]), (4, [(1, (0, -1, 0, 0, 1)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (700, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0)), (1, (0, 1, 0, 0, -1)), (-87, (1, 0, 0, 0, 0)), (-1, (1, 0, 0, 1, 0)), (-1, (1, 1, 0, 0, 0))]), (5, [(11, (0, -1, 0, 0, 1)), (11, (0, 0, -1, 0, 0)), (13, (0, 0, 0, -1, 0)), (1708, (0, 0, 0, 0, 0)), (13, (0, 0, 0, 1, 0)), (11, (0, 0, 1, 0, 0)), (11, (0, 1, 0, 0, -1)), (-1, (1, -1, 0, 0, 1)), (-1, (1, 0, -1, 0, 0)), (-249, (1, 0, 0, 0, 0)), (-12, (1, 0, 0, 1, 0)), (-1, (1, 0, 1, 0, 0)), (-1, (1, 1, 0, 0, -1)), (-9, (1, 1, 0, 0, 0))]), (6, [(44, (0, -1, 0, 0, 1)), (1, (0, -1, 1, 0, 1)), (43, (0, 0, -1, 0, 0)), (60, (0, 0, 0, -1, 0)), (2375, (0, 0, 0, 0, 0)), (60, (0, 0, 0, 1, 0)), (43, (0, 0, 1, 0, 0)), (1, (0, 1, -1, 0, -1)), (44, (0, 1, 0, 0, -1)), (-7, (1, -1, 0, 0, 1)), (-6, (1, 0, -1, 0, 0)), (-369, (1, 0, 0, 0, 0)), (-1, (1, 0, 0, 0, 1)), (-50, (1, 0, 0, 1, 0)), (-6, (1, 0, 1, 0, 0)), (-7, (1, 1, 0, 0, -1)), (-29, (1, 1, 0, 0, 0)), (-1, (1, 1, 0, 1, 0)), (-1, (1, 1, 1, 0, 0))]), (7, [(1, (0, -1, 0, -1, 1)), (78, (0, -1, 0, 0, 1)), (1, (0, -1, 0, 1, 1)), (7, (0, -1, 1, 0, 1)), (1, (0, 0, -1, -1, 0)), (72, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, 0)), (120, (0, 0, 0, -1, 0)), (1784, (0, 0, 0, 0, 0)), (120, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, 0)), (72, (0, 0, 1, 0, 0)), (1, (0, 0, 1, 1, 0)), (7, (0, 1, -1, 0, -1)), (1, (0, 1, 0, -1, -1)), (78, (0, 1, 0, 0, -1)), (1, (0, 1, 0, 1, -1)), (-16, (1, -1, 0, 0, 1)), (-1, (1, -1, 0, 1, 1)), (-1, (1, -1, 1, 0, 1)), (-11, (1, 0, -1, 0, 0)), (-1, (1, 0, -1, 1, 0)), (-271, (1, 0, 0, 0, 0)), (-5, (1, 0, 0, 0, 1)), (-87, (1, 0, 0, 1, 0)), (-11, (1, 0, 1, 0, 0)), (1, (1, 0, 1, 0, 1)), (-1, (1, 0, 1, 1, 0)), (-1, (1, 1, -1, 0, -1)), (-16, (1, 1, 0, 0, -1)), (-40, (1, 1, 0, 0, 0)), (-1, (1, 1, 0, 1, -1)), (-6, (1, 1, 0, 1, 0)), (-5, (1, 1, 1, 0, 0))]), (8, [(4, (0, -1, 0, -1, 1)), (59, (0, -1, 0, 0, 1)), (4, (0, -1, 0, 1, 1)), (13, (0, -1, 1, 0, 1)), (4, (0, 0, -1, -1, 0)), (48, (0, 0, -1, 0, 0)), (4, (0, 0, -1, 1, 0)), (99, (0, 0, 0, -1, 0)), (637, (0, 0, 0, 0, 0)), (99, (0, 0, 0, 1, 0)), (4, (0, 0, 1, -1, 0)), (48, (0, 0, 1, 0, 0)), (4, (0, 0, 1, 1, 0)), (13, (0, 1, -1, 0, -1)), (4, (0, 1, 0, -1, -1)), (59, (0, 1, 0, 0, -1)), (4, (0, 1, 0, 1, -1)), (-13, (1, -1, 0, 0, 1)), (-4, (1, -1, 0, 1, 1)), (-3, (1, -1, 1, 0, 1)), (-6, (1, 0, -1, 0, 0)), (-3, (1, 0, -1, 1, 0)), (-88, (1, 0, 0, 0, 0)), (-7, (1, 0, 0, 0, 1)), (-58, (1, 0, 0, 1, 0)), (-1, (1, 0, 0, 1, 1)), (-6, (1, 0, 1, 0, 0)), (3, (1, 0, 1, 0, 1)), (-3, (1, 0, 1, 1, 0)), (-3, (1, 1, -1, 0, -1)), (-13, (1, 1, 0, 0, -1)), (-22, (1, 1, 0, 0, 0)), (-4, (1, 1, 0, 1, -1)), (-10, (1, 1, 0, 1, 0)), (-7, (1, 1, 1, 0, 0)), (-1, (1, 1, 1, 1, 0))]), (9, [(3, (0, -1, 0, -1, 1)), (15, (0, -1, 0, 0, 1)), (3, (0, -1, 0, 1, 1)), (1, (0, -1, 1, -1, 1)), (5, (0, -1, 1, 0, 1)), (1, (0, -1, 1, 1, 1)), (3, (0, 0, -1, -1, 0)), (9, (0, 0, -1, 0, 0)), (3, (0, 0, -1, 1, 0)), (25, (0, 0, 0, -1, 0)), (80, (0, 0, 0, 0, 0)), (25, (0, 0, 0, 1, 0)), (3, (0, 0, 1, -1, 0)), (9, (0, 0, 1, 0, 0)), (3, (0, 0, 1, 1, 0)), (1, (0, 1, -1, -1, -1)), (5, (0, 1, -1, 0, -1)), (1, (0, 1, -1, 1, -1)), (3, (0, 1, 0, -1, -1)), (15, (0, 1, 0, 0, -1)), (3, (0, 1, 0, 1, -1)), (-3, (1, -1, 0, 0, 1)), (-3, (1, -1, 0, 1, 1)), (-1, (1, -1, 1, 0, 1)), (-1, (1, -1, 1, 1, 1)), (-1, (1, 0, -1, 0, 0)), (-1, (1, 0, -1, 1, 0)), (-10, (1, 0, 0, 0, 0)), (-2, (1, 0, 0, 0, 1)), (-10, (1, 0, 0, 1, 0)), (-2, (1, 0, 0, 1, 1)), (-1, (1, 0, 1, 0, 0)), (1, (1, 0, 1, 0, 1)), (-1, (1, 0, 1, 1, 0)), (1, (1, 0, 1, 1, 1)), (-1, (1, 1, -1, 0, -1)), (-1, (1, 1, -1, 1, -1)), (-3, (1, 1, 0, 0, -1)), (-4, (1, 1, 0, 0, 0)), (-3, (1, 1, 0, 1, -1)), (-4, (1, 1, 0, 1, 0)), (-2, (1, 1, 1, 0, 0)), (-2, (1, 1, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S1_023456789 : detFuel 9 OuterDet2M [0, 2, 3, 4, 5, 6, 7, 8, 9] 1 = OuterDet2S1_023456789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet2M [2, 3, 4, 5, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet2M [0, 3, 4, 5, 6, 7, 8, 9] 2))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0)) (detFuel 8 OuterDet2M [0, 2, 3, 4, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet2M [0, 2, 3, 4, 5, 7, 8, 9] 2))) ([])))) = OuterDet2S1_023456789Val
  rw [OuterDet2S2_23456789, OuterDet2S2_03456789, OuterDet2S2_02346789, OuterDet2S2_02345789]
  all_goals rfl

def OuterDet2S1_123456789Val : UPoly := [(0, [(1, (0, 0, 0, 0, 0))]), (1, [(23, (0, 0, 0, 0, 0))]), (2, [(220, (0, 0, 0, 0, 0))]), (3, [(1, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 0, 1)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (1140, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0)), (1, (0, 1, 0, 0, -1)), (1, (0, 1, 0, 0, 0))]), (4, [(12, (0, -1, 0, 0, 0)), (14, (0, -1, 0, 0, 1)), (14, (0, 0, -1, 0, 0)), (16, (0, 0, 0, -1, 0)), (3490, (0, 0, 0, 0, 0)), (16, (0, 0, 0, 1, 0)), (14, (0, 0, 1, 0, 0)), (14, (0, 1, 0, 0, -1)), (12, (0, 1, 0, 0, 0))]), (5, [(1, (0, -1, -1, 0, 0)), (55, (0, -1, 0, 0, 0)), (75, (0, -1, 0, 0, 1)), (1, (0, -1, 1, 0, 1)), (74, (0, 0, -1, 0, 0)), (97, (0, 0, 0, -1, 0)), (1, (0, 0, 0, 0, -1)), (6449, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 1)), (97, (0, 0, 0, 1, 0)), (74, (0, 0, 1, 0, 0)), (1, (0, 1, -1, 0, -1)), (75, (0, 1, 0, 0, -1)), (55, (0, 1, 0, 0, 0)), (1, (0, 1, 1, 0, 0))]), (6, [(8, (0, -1, -1, 0, 0)), (1, (0, -1, 0, -1, 0)), (1, (0, -1, 0, -1, 1)), (120, (0, -1, 0, 0, 0)), (193, (0, -1, 0, 0, 1)), (1, (0, -1, 0, 1, 0)), (1, (0, -1, 0, 1, 1)), (10, (0, -1, 1, 0, 1)), (1, (0, 0, -1, -1, 0)), (-1, (0, 0, -1, 0, -1)), (186, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, 0)), (280, (0, 0, 0, -1, 0)), (8, (0, 0, 0, 0, -1)), (7039, (0, 0, 0, 0, 0)), (8, (0, 0, 0, 0, 1)), (280, (0, 0, 0, 1, 0)), (1, (0, 0, 1, -1, 0)), (186, (0, 0, 1, 0, 0)), (-1, (0, 0, 1, 0, 1)), (1, (0, 0, 1, 1, 0)), (10, (0, 1, -1, 0, -1)), (1, (0, 1, 0, -1, -1)), (1, (0, 1, 0, -1, 0)), (193, (0, 1, 0, 0, -1)), (120, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, -1)), (1, (0, 1, 0, 1, 0)), (8, (0, 1, 1, 0, 0))]), (7, [(21, (0, -1, -1, 0, 0)), (6, (0, -1, 0, -1, 0)), (7, (0, -1, 0, -1, 1)), (126, (0, -1, 0, 0, 0)), (244, (0, -1, 0, 0, 1)), (6, (0, -1, 0, 1, 0)), (7, (0, -1, 0, 1, 1)), (33, (0, -1, 1, 0, 1)), (7, (0, 0, -1, -1, 0)), (-6, (0, 0, -1, 0, -1)), (227, (0, 0, -1, 0, 0)), (7, (0, 0, -1, 1, 0)), (393, (0, 0, 0, -1, 0)), (21, (0, 0, 0, 0, -1)), (4243, (0, 0, 0, 0, 0)), (21, (0, 0, 0, 0, 1)), (393, (0, 0, 0, 1, 0)), (7, (0, 0, 1, -1, 0)), (227, (0, 0, 1, 0, 0)), (-6, (0, 0, 1, 0, 1)), (7, (0, 0, 1, 1, 0)), (33, (0, 1, -1, 0, -1)), (7, (0, 1, 0, -1, -1)), (6, (0, 1, 0, -1, 0)), (244, (0, 1, 0, 0, -1)), (126, (0, 1, 0, 0, 0)), (7, (0, 1, 0, 1, -1)), (6, (0, 1, 0, 1, 0)), (21, (0, 1, 1, 0, 0))]), (8, [(1, (0, -1, -1, -1, 0)), (20, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 1, 0)), (10, (0, -1, 0, -1, 0)), (14, (0, -1, 0, -1, 1)), (56, (0, -1, 0, 0, 0)), (137, (0, -1, 0, 0, 1)), (10, (0, -1, 0, 1, 0)), (14, (0, -1, 0, 1, 1)), (1, (0, -1, 1, -1, 1)), (40, (0, -1, 1, 0, 1)), (1, (0, -1, 1, 1, 1)), (14, (0, 0, -1, -1, 0)), (-9, (0, 0, -1, 0, -1)), (120, (0, 0, -1, 0, 0)), (14, (0, 0, -1, 1, 0)), (1, (0, 0, 0, -1, -1)), (240, (0, 0, 0, -1, 0)), (1, (0, 0, 0, -1, 1)), (20, (0, 0, 0, 0, -1)), (1234, (0, 0, 0, 0, 0)), (20, (0, 0, 0, 0, 1)), (1, (0, 0, 0, 1, -1)), (240, (0, 0, 0, 1, 0)), (1, (0, 0, 0, 1, 1)), (14, (0, 0, 1, -1, 0)), (120, (0, 0, 1, 0, 0)), (-9, (0, 0, 1, 0, 1)), (14, (0, 0, 1, 1, 0)), (1, (0, 1, -1, -1, -1)), (40, (0, 1, -1, 0, -1)), (1, (0, 1, -1, 1, -1)), (14, (0, 1, 0, -1, -1)), (10, (0, 1, 0, -1, 0)), (137, (0, 1, 0, 0, -1)), (56, (0, 1, 0, 0, 0)), (14, (0, 1, 0, 1, -1)), (10, (0, 1, 0, 1, 0)), (1, (0, 1, 1, -1, 0)), (20, (0, 1, 1, 0, 0)), (1, (0, 1, 1, 1, 0))]), (9, [(2, (0, -1, -1, -1, 0)), (4, (0, -1, -1, 0, 0)), (2, (0, -1, -1, 1, 0)), (4, (0, -1, 0, -1, 0)), (7, (0, -1, 0, -1, 1)), (8, (0, -1, 0, 0, 0)), (26, (0, -1, 0, 0, 1)), (4, (0, -1, 0, 1, 0)), (7, (0, -1, 0, 1, 1)), (3, (0, -1, 1, -1, 1)), (12, (0, -1, 1, 0, 1)), (3, (0, -1, 1, 1, 1)), (-1, (0, 0, -1, -1, -1)), (7, (0, 0, -1, -1, 0)), (-2, (0, 0, -1, 0, -1)), (20, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 1, -1)), (7, (0, 0, -1, 1, 0)), (2, (0, 0, 0, -1, -1)), (45, (0, 0, 0, -1, 0)), (2, (0, 0, 0, -1, 1)), (4, (0, 0, 0, 0, -1)), (129, (0, 0, 0, 0, 0)), (4, (0, 0, 0, 0, 1)), (2, (0, 0, 0, 1, -1)), (45, (0, 0, 0, 1, 0)), (2, (0, 0, 0, 1, 1)), (7, (0, 0, 1, -1, 0)), (-1, (0, 0, 1, -1, 1)), (20, (0, 0, 1, 0, 0)), (-2, (0, 0, 1, 0, 1)), (7, (0, 0, 1, 1, 0)), (-1, (0, 0, 1, 1, 1)), (3, (0, 1, -1, -1, -1)), (12, (0, 1, -1, 0, -1)), (3, (0, 1, -1, 1, -1)), (7, (0, 1, 0, -1, -1)), (4, (0, 1, 0, -1, 0)), (26, (0, 1, 0, 0, -1)), (8, (0, 1, 0, 0, 0)), (7, (0, 1, 0, 1, -1)), (4, (0, 1, 0, 1, 0)), (2, (0, 1, 1, -1, 0)), (4, (0, 1, 1, 0, 0)), (2, (0, 1, 1, 1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S1_123456789 : detFuel 9 OuterDet2M [1, 2, 3, 4, 5, 6, 7, 8, 9] 1 = OuterDet2S1_123456789Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 8 OuterDet2M [2, 3, 4, 5, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet2M [1, 3, 4, 5, 6, 7, 8, 9] 2))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0)) (detFuel 8 OuterDet2M [1, 2, 3, 4, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet2M [1, 2, 3, 4, 5, 7, 8, 9] 2))) ([])))) = OuterDet2S1_123456789Val
  rw [OuterDet2S2_23456789, OuterDet2S2_13456789, OuterDet2S2_12346789, OuterDet2S2_12345789]
  all_goals rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet2S0_0123456789 : detFuel 10 OuterDet2M [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] 0 = OuterDet2UP := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 9 OuterDet2M [1, 2, 3, 4, 5, 6, 7, 8, 9] 1)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 9 OuterDet2M [0, 2, 3, 4, 5, 6, 7, 8, 9] 1))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 9 OuterDet2M [0, 1, 2, 3, 5, 6, 7, 8, 9] 1)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 9 OuterDet2M [0, 1, 2, 3, 4, 6, 7, 8, 9] 1))) ([])))) = OuterDet2UP
  rw [OuterDet2S1_123456789, OuterDet2S1_023456789, OuterDet2S1_012356789, OuterDet2S1_012346789]
  all_goals rfl

lemma OuterDet2Eq : detFuel 10 OuterDet2M (List.finRange 10) 0 = OuterDet2UP :=
  OuterDet2S0_0123456789

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

def OuterDet5M (i k : Fin 10) : Entry :=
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
  | 2, 2 => Entry.diag 2
  | 2, 6 => Entry.off (0, -1, 0, 0, 0)
  | 3, 3 => Entry.diag 2
  | 3, 4 => Entry.off (0, 0, 0, 0, 0)
  | 3, 7 => Entry.off (0, 0, -1, 0, 0)
  | 4, 0 => Entry.off (0, 0, 0, 0, 0)
  | 4, 3 => Entry.off (0, 0, 0, 0, 0)
  | 4, 4 => Entry.diag 3
  | 4, 5 => Entry.off (0, 0, 0, 0, 0)
  | 4, 7 => Entry.off (0, 0, 0, 0, 0)
  | 4, 8 => Entry.off (0, 0, 0, 0, 0)
  | 5, 0 => Entry.off (0, 0, 0, 0, 0)
  | 5, 1 => Entry.off (1, 0, 0, 0, 0)
  | 5, 4 => Entry.off (0, 0, 0, 0, 0)
  | 5, 5 => Entry.diag 3
  | 5, 6 => Entry.off (1, 0, 0, 0, 0)
  | 5, 8 => Entry.off (0, 0, 0, -1, 0)
  | 6, 1 => Entry.off (0, 0, 0, 0, 0)
  | 6, 2 => Entry.off (0, 1, 0, 0, 0)
  | 6, 5 => Entry.off (-1, 0, 0, 0, 0)
  | 6, 6 => Entry.diag 2
  | 7, 3 => Entry.off (0, 0, 1, 0, 0)
  | 7, 4 => Entry.off (0, 0, 0, 0, 0)
  | 7, 7 => Entry.diag 3
  | 7, 8 => Entry.off (0, 0, 0, 0, 0)
  | 7, 9 => Entry.off (0, 0, 0, 0, 0)
  | 8, 4 => Entry.off (0, 0, 0, 0, 0)
  | 8, 5 => Entry.off (0, 0, 0, 1, 0)
  | 8, 7 => Entry.off (0, 0, 0, 0, 0)
  | 8, 8 => Entry.diag 3
  | 8, 9 => Entry.off (0, 0, 0, 0, -1)
  | 9, 7 => Entry.off (0, 0, 0, 0, 0)
  | 9, 8 => Entry.off (0, 0, 0, 0, 1)
  | 9, 9 => Entry.diag 2
  | _, _ => Entry.zero
def OuterDet5UP : UPoly := OuterGap5UP
def OuterDet5S3_0123789Val : UPoly := [(3, [(-1, (-1, -1, 0, 0, 0))]), (4, [(-10, (-1, -1, 0, 0, 0))]), (5, [(-33, (-1, -1, 0, 0, 0))]), (6, [(-1, (-1, -1, 0, 0, -1)), (-41, (-1, -1, 0, 0, 0)), (-1, (-1, -1, 0, 0, 1))]), (7, [(-2, (-1, -1, 0, 0, -1)), (-15, (-1, -1, 0, 0, 0)), (-2, (-1, -1, 0, 0, 1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S3_0123789 : detFuel 7 OuterDet5M [0, 1, 2, 3, 7, 8, 9] 3 = OuterDet5S3_0123789Val := by
  all_goals rfl

def OuterDet5S3_0134789Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(12, (0, 0, 0, 0, 0))]), (4, [(50, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0))]), (5, [(1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, 0, -1)), (87, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 1)), (6, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0))]), (6, [(4, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, 0)), (3, (0, 0, 0, 0, -1)), (58, (0, 0, 0, 0, 0)), (3, (0, 0, 0, 0, 1)), (10, (0, 0, 0, 1, 0)), (1, (0, 0, 0, 1, 1)), (4, (0, 0, 1, 0, 0))]), (7, [(3, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 0, 1)), (2, (0, 0, -1, 1, 0)), (-1, (0, 0, -1, 1, 1)), (1, (0, 0, 0, 0, -1)), (10, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 1)), (4, (0, 0, 0, 1, 0)), (2, (0, 0, 0, 1, 1)), (1, (0, 0, 1, 0, -1)), (3, (0, 0, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S3_0134789 : detFuel 7 OuterDet5M [0, 1, 3, 4, 7, 8, 9] 3 = OuterDet5S3_0134789Val := by
  all_goals rfl

def OuterDet5S3_0135789Val : UPoly := [(2, [(-1, (0, 0, 0, 0, 0))]), (3, [(-11, (0, 0, 0, 0, 0))]), (4, [(-1, (0, 0, 0, -1, 0)), (-42, (0, 0, 0, 0, 0))]), (5, [(-6, (0, 0, 0, -1, 0)), (-1, (0, 0, 0, 0, -1)), (-67, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 0, 1))]), (6, [(-1, (0, 0, 0, -1, -1)), (-10, (0, 0, 0, -1, 0)), (-3, (0, 0, 0, 0, -1)), (-42, (0, 0, 0, 0, 0)), (-3, (0, 0, 0, 0, 1)), (-1, (0, 0, 1, -1, 0))]), (7, [(-2, (0, 0, 0, -1, -1)), (-4, (0, 0, 0, -1, 0)), (-2, (0, 0, 0, 0, -1)), (-7, (0, 0, 0, 0, 0)), (-2, (0, 0, 0, 0, 1)), (1, (0, 0, 1, -1, -1)), (-2, (0, 0, 1, -1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S3_0135789 : detFuel 7 OuterDet5M [0, 1, 3, 5, 7, 8, 9] 3 = OuterDet5S3_0135789Val := by
  all_goals rfl

def OuterDet5S3_0136789Val : UPoly := [(2, [(1, (-1, 0, 0, 0, 0))]), (3, [(11, (-1, 0, 0, 0, 0))]), (4, [(43, (-1, 0, 0, 0, 0))]), (5, [(1, (-1, 0, 0, 0, -1)), (74, (-1, 0, 0, 0, 0)), (1, (-1, 0, 0, 0, 1))]), (6, [(3, (-1, 0, 0, 0, -1)), (56, (-1, 0, 0, 0, 0)), (3, (-1, 0, 0, 0, 1))]), (7, [(2, (-1, 0, 0, 0, -1)), (15, (-1, 0, 0, 0, 0)), (2, (-1, 0, 0, 0, 1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S3_0136789 : detFuel 7 OuterDet5M [0, 1, 3, 6, 7, 8, 9] 3 = OuterDet5S3_0136789Val := by
  all_goals rfl

def OuterDet5S3_0234789Val : UPoly := [(2, [(1, (0, -1, 0, 0, 0))]), (3, [(12, (0, -1, 0, 0, 0))]), (4, [(50, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, 0))]), (5, [(1, (0, -1, -1, 0, 0)), (1, (0, -1, 0, 0, -1)), (87, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 0, 1)), (6, (0, -1, 0, 1, 0)), (1, (0, -1, 1, 0, 0))]), (6, [(4, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 1, 0)), (3, (0, -1, 0, 0, -1)), (58, (0, -1, 0, 0, 0)), (3, (0, -1, 0, 0, 1)), (10, (0, -1, 0, 1, 0)), (1, (0, -1, 0, 1, 1)), (4, (0, -1, 1, 0, 0))]), (7, [(3, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 0, 1)), (2, (0, -1, -1, 1, 0)), (-1, (0, -1, -1, 1, 1)), (1, (0, -1, 0, 0, -1)), (10, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 0, 1)), (4, (0, -1, 0, 1, 0)), (2, (0, -1, 0, 1, 1)), (1, (0, -1, 1, 0, -1)), (3, (0, -1, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S3_0234789 : detFuel 7 OuterDet5M [0, 2, 3, 4, 7, 8, 9] 3 = OuterDet5S3_0234789Val := by
  all_goals rfl

def OuterDet5S3_0235789Val : UPoly := [(2, [(-1, (0, -1, 0, 0, 0))]), (3, [(-12, (0, -1, 0, 0, 0))]), (4, [(-1, (0, -1, 0, -1, 0)), (-52, (0, -1, 0, 0, 0))]), (5, [(-6, (0, -1, 0, -1, 0)), (-1, (0, -1, 0, 0, -1)), (-100, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 0, 1))]), (6, [(-1, (0, -1, 0, -1, -1)), (-10, (0, -1, 0, -1, 0)), (-4, (0, -1, 0, 0, -1)), (-83, (0, -1, 0, 0, 0)), (-4, (0, -1, 0, 0, 1)), (-1, (0, -1, 1, -1, 0))]), (7, [(-2, (0, -1, 0, -1, -1)), (-4, (0, -1, 0, -1, 0)), (-4, (0, -1, 0, 0, -1)), (-22, (0, -1, 0, 0, 0)), (-4, (0, -1, 0, 0, 1)), (1, (0, -1, 1, -1, -1)), (-2, (0, -1, 1, -1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S3_0235789 : detFuel 7 OuterDet5M [0, 2, 3, 5, 7, 8, 9] 3 = OuterDet5S3_0235789Val := by
  all_goals rfl

def OuterDet5S3_0236789Val : UPoly := [(3, [(-1, (-1, -1, 0, 0, 0))]), (4, [(-10, (-1, -1, 0, 0, 0))]), (5, [(-33, (-1, -1, 0, 0, 0))]), (6, [(-1, (-1, -1, 0, 0, -1)), (-41, (-1, -1, 0, 0, 0)), (-1, (-1, -1, 0, 0, 1))]), (7, [(-2, (-1, -1, 0, 0, -1)), (-15, (-1, -1, 0, 0, 0)), (-2, (-1, -1, 0, 0, 1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S3_0236789 : detFuel 7 OuterDet5M [0, 2, 3, 6, 7, 8, 9] 3 = OuterDet5S3_0236789Val := by
  all_goals rfl

def OuterDet5S3_0345789Val : UPoly := [(2, [(1, (1, 0, 0, 0, 0))]), (3, [(12, (1, 0, 0, 0, 0))]), (4, [(50, (1, 0, 0, 0, 0)), (1, (1, 0, 0, 1, 0))]), (5, [(1, (1, 0, -1, 0, 0)), (1, (1, 0, 0, 0, -1)), (87, (1, 0, 0, 0, 0)), (1, (1, 0, 0, 0, 1)), (6, (1, 0, 0, 1, 0)), (1, (1, 0, 1, 0, 0))]), (6, [(4, (1, 0, -1, 0, 0)), (1, (1, 0, -1, 1, 0)), (3, (1, 0, 0, 0, -1)), (58, (1, 0, 0, 0, 0)), (3, (1, 0, 0, 0, 1)), (10, (1, 0, 0, 1, 0)), (1, (1, 0, 0, 1, 1)), (4, (1, 0, 1, 0, 0))]), (7, [(3, (1, 0, -1, 0, 0)), (1, (1, 0, -1, 0, 1)), (2, (1, 0, -1, 1, 0)), (-1, (1, 0, -1, 1, 1)), (1, (1, 0, 0, 0, -1)), (10, (1, 0, 0, 0, 0)), (1, (1, 0, 0, 0, 1)), (4, (1, 0, 0, 1, 0)), (2, (1, 0, 0, 1, 1)), (1, (1, 0, 1, 0, -1)), (3, (1, 0, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S3_0345789 : detFuel 7 OuterDet5M [0, 3, 4, 5, 7, 8, 9] 3 = OuterDet5S3_0345789Val := by
  all_goals rfl

def OuterDet5S3_0346789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(14, (0, 0, 0, 0, 0))]), (3, [(74, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0))]), (4, [(1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, 0, -1)), (187, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 1)), (8, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0))]), (5, [(6, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, 0)), (5, (0, 0, 0, 0, -1)), (232, (0, 0, 0, 0, 0)), (5, (0, 0, 0, 0, 1)), (22, (0, 0, 0, 1, 0)), (1, (0, 0, 0, 1, 1)), (6, (0, 0, 1, 0, 0))]), (6, [(11, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 0, 1)), (4, (0, 0, -1, 1, 0)), (-1, (0, 0, -1, 1, 1)), (7, (0, 0, 0, 0, -1)), (126, (0, 0, 0, 0, 0)), (7, (0, 0, 0, 0, 1)), (24, (0, 0, 0, 1, 0)), (4, (0, 0, 0, 1, 1)), (1, (0, 0, 1, 0, -1)), (11, (0, 0, 1, 0, 0))]), (7, [(6, (0, 0, -1, 0, 0)), (2, (0, 0, -1, 0, 1)), (4, (0, 0, -1, 1, 0)), (-2, (0, 0, -1, 1, 1)), (2, (0, 0, 0, 0, -1)), (20, (0, 0, 0, 0, 0)), (2, (0, 0, 0, 0, 1)), (8, (0, 0, 0, 1, 0)), (4, (0, 0, 0, 1, 1)), (2, (0, 0, 1, 0, -1)), (6, (0, 0, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S3_0346789 : detFuel 7 OuterDet5M [0, 3, 4, 6, 7, 8, 9] 3 = OuterDet5S3_0346789Val := by
  all_goals rfl

def OuterDet5S3_0356789Val : UPoly := [(1, [(-1, (0, 0, 0, 0, 0))]), (2, [(-14, (0, 0, 0, 0, 0))]), (3, [(-1, (0, 0, 0, -1, 0)), (-75, (0, 0, 0, 0, 0))]), (4, [(-8, (0, 0, 0, -1, 0)), (-1, (0, 0, 0, 0, -1)), (-194, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 0, 1))]), (5, [(-1, (0, 0, 0, -1, -1)), (-22, (0, 0, 0, -1, 0)), (-6, (0, 0, 0, 0, -1)), (-250, (0, 0, 0, 0, 0)), (-6, (0, 0, 0, 0, 1)), (-1, (0, 0, 1, -1, 0))]), (6, [(-4, (0, 0, 0, -1, -1)), (-24, (0, 0, 0, -1, 0)), (-11, (0, 0, 0, 0, -1)), (-147, (0, 0, 0, 0, 0)), (-11, (0, 0, 0, 0, 1)), (1, (0, 0, 1, -1, -1)), (-4, (0, 0, 1, -1, 0))]), (7, [(-4, (0, 0, 0, -1, -1)), (-8, (0, 0, 0, -1, 0)), (-6, (0, 0, 0, 0, -1)), (-29, (0, 0, 0, 0, 0)), (-6, (0, 0, 0, 0, 1)), (2, (0, 0, 1, -1, -1)), (-4, (0, 0, 1, -1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S3_0356789 : detFuel 7 OuterDet5M [0, 3, 5, 6, 7, 8, 9] 3 = OuterDet5S3_0356789Val := by
  all_goals rfl

def OuterDet5S3_1234789Val : UPoly := [(2, [(1, (-1, -1, 0, 0, 0))]), (3, [(13, (-1, -1, 0, 0, 0))]), (4, [(60, (-1, -1, 0, 0, 0))]), (5, [(1, (-1, -1, -1, 0, 0)), (1, (-1, -1, 0, 0, -1)), (120, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 0, 1)), (1, (-1, -1, 1, 0, 0))]), (6, [(4, (-1, -1, -1, 0, 0)), (4, (-1, -1, 0, 0, -1)), (99, (-1, -1, 0, 0, 0)), (4, (-1, -1, 0, 0, 1)), (4, (-1, -1, 1, 0, 0))]), (7, [(3, (-1, -1, -1, 0, 0)), (1, (-1, -1, -1, 0, 1)), (3, (-1, -1, 0, 0, -1)), (25, (-1, -1, 0, 0, 0)), (3, (-1, -1, 0, 0, 1)), (1, (-1, -1, 1, 0, -1)), (3, (-1, -1, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S3_1234789 : detFuel 7 OuterDet5M [1, 2, 3, 4, 7, 8, 9] 3 = OuterDet5S3_1234789Val := by
  all_goals rfl

def OuterDet5S3_1235789Val : UPoly := [(3, [(1, (-1, -1, 0, 0, 0))]), (4, [(-1, (-1, -1, 0, -1, 0)), (10, (-1, -1, 0, 0, 0))]), (5, [(-6, (-1, -1, 0, -1, 0)), (33, (-1, -1, 0, 0, 0))]), (6, [(-1, (-1, -1, 0, -1, -1)), (-10, (-1, -1, 0, -1, 0)), (1, (-1, -1, 0, 0, -1)), (41, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 0, 1)), (-1, (-1, -1, 1, -1, 0))]), (7, [(-2, (-1, -1, 0, -1, -1)), (-4, (-1, -1, 0, -1, 0)), (2, (-1, -1, 0, 0, -1)), (15, (-1, -1, 0, 0, 0)), (2, (-1, -1, 0, 0, 1)), (1, (-1, -1, 1, -1, -1)), (-2, (-1, -1, 1, -1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S3_1235789 : detFuel 7 OuterDet5M [1, 2, 3, 5, 7, 8, 9] 3 = OuterDet5S3_1235789Val := by
  all_goals rfl

def OuterDet5S3_1345789Val : UPoly := [(1, [(-1, (0, 0, 0, 0, 0))]), (2, [(-15, (0, 0, 0, 0, 0))]), (3, [(-84, (0, 0, 0, 0, 0))]), (4, [(-1, (0, 0, -1, 0, 0)), (-1, (0, 0, 0, -1, 0)), (-1, (0, 0, 0, 0, -1)), (-220, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 0, 1)), (-1, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, 0, 0))]), (5, [(-6, (0, 0, -1, 0, 0)), (-6, (0, 0, 0, -1, 0)), (-6, (0, 0, 0, 0, -1)), (-273, (0, 0, 0, 0, 0)), (-6, (0, 0, 0, 0, 1)), (-6, (0, 0, 0, 1, 0)), (-6, (0, 0, 1, 0, 0))]), (6, [(-10, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 0, 1)), (-1, (0, 0, -1, 1, 0)), (-1, (0, 0, 0, -1, -1)), (-10, (0, 0, 0, -1, 0)), (-10, (0, 0, 0, 0, -1)), (-141, (0, 0, 0, 0, 0)), (-10, (0, 0, 0, 0, 1)), (-10, (0, 0, 0, 1, 0)), (-1, (0, 0, 0, 1, 1)), (-1, (0, 0, 1, -1, 0)), (-1, (0, 0, 1, 0, -1)), (-10, (0, 0, 1, 0, 0))]), (7, [(-4, (0, 0, -1, 0, 0)), (-2, (0, 0, -1, 0, 1)), (-2, (0, 0, -1, 1, 0)), (1, (0, 0, -1, 1, 1)), (-2, (0, 0, 0, -1, -1)), (-4, (0, 0, 0, -1, 0)), (-4, (0, 0, 0, 0, -1)), (-20, (0, 0, 0, 0, 0)), (-4, (0, 0, 0, 0, 1)), (-4, (0, 0, 0, 1, 0)), (-2, (0, 0, 0, 1, 1)), (1, (0, 0, 1, -1, -1)), (-2, (0, 0, 1, -1, 0)), (-2, (0, 0, 1, 0, -1)), (-4, (0, 0, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S3_1345789 : detFuel 7 OuterDet5M [1, 3, 4, 5, 7, 8, 9] 3 = OuterDet5S3_1345789Val := by
  all_goals rfl

def OuterDet5S3_1346789Val : UPoly := [(1, [(1, (-1, 0, 0, 0, 0))]), (2, [(14, (-1, 0, 0, 0, 0))]), (3, [(73, (-1, 0, 0, 0, 0))]), (4, [(1, (-1, 0, -1, 0, 0)), (1, (-1, 0, 0, 0, -1)), (180, (-1, 0, 0, 0, 0)), (1, (-1, 0, 0, 0, 1)), (1, (-1, 0, 1, 0, 0))]), (5, [(5, (-1, 0, -1, 0, 0)), (5, (-1, 0, 0, 0, -1)), (219, (-1, 0, 0, 0, 0)), (5, (-1, 0, 0, 0, 1)), (5, (-1, 0, 1, 0, 0))]), (6, [(7, (-1, 0, -1, 0, 0)), (1, (-1, 0, -1, 0, 1)), (7, (-1, 0, 0, 0, -1)), (124, (-1, 0, 0, 0, 0)), (7, (-1, 0, 0, 0, 1)), (1, (-1, 0, 1, 0, -1)), (7, (-1, 0, 1, 0, 0))]), (7, [(3, (-1, 0, -1, 0, 0)), (1, (-1, 0, -1, 0, 1)), (3, (-1, 0, 0, 0, -1)), (25, (-1, 0, 0, 0, 0)), (3, (-1, 0, 0, 0, 1)), (1, (-1, 0, 1, 0, -1)), (3, (-1, 0, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S3_1346789 : detFuel 7 OuterDet5M [1, 3, 4, 6, 7, 8, 9] 3 = OuterDet5S3_1346789Val := by
  all_goals rfl

def OuterDet5S3_1356789Val : UPoly := [(2, [(1, (-1, 0, 0, 0, 0))]), (3, [(-1, (-1, 0, 0, -1, 0)), (11, (-1, 0, 0, 0, 0))]), (4, [(-7, (-1, 0, 0, -1, 0)), (43, (-1, 0, 0, 0, 0))]), (5, [(-1, (-1, 0, 0, -1, -1)), (-16, (-1, 0, 0, -1, 0)), (1, (-1, 0, 0, 0, -1)), (74, (-1, 0, 0, 0, 0)), (1, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 1, -1, 0))]), (6, [(-3, (-1, 0, 0, -1, -1)), (-14, (-1, 0, 0, -1, 0)), (3, (-1, 0, 0, 0, -1)), (56, (-1, 0, 0, 0, 0)), (3, (-1, 0, 0, 0, 1)), (1, (-1, 0, 1, -1, -1)), (-3, (-1, 0, 1, -1, 0))]), (7, [(-2, (-1, 0, 0, -1, -1)), (-4, (-1, 0, 0, -1, 0)), (2, (-1, 0, 0, 0, -1)), (15, (-1, 0, 0, 0, 0)), (2, (-1, 0, 0, 0, 1)), (1, (-1, 0, 1, -1, -1)), (-2, (-1, 0, 1, -1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S3_1356789 : detFuel 7 OuterDet5M [1, 3, 5, 6, 7, 8, 9] 3 = OuterDet5S3_1356789Val := by
  all_goals rfl

def OuterDet5S3_2345789Val : UPoly := [(1, [(-1, (0, -1, 0, 0, 0))]), (2, [(-16, (0, -1, 0, 0, 0))]), (3, [(-97, (0, -1, 0, 0, 0))]), (4, [(-1, (0, -1, -1, 0, 0)), (-1, (0, -1, 0, -1, 0)), (-1, (0, -1, 0, 0, -1)), (-280, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 0, 1)), (-1, (0, -1, 0, 1, 0)), (-1, (0, -1, 1, 0, 0))]), (5, [(-7, (0, -1, -1, 0, 0)), (-6, (0, -1, 0, -1, 0)), (-7, (0, -1, 0, 0, -1)), (-393, (0, -1, 0, 0, 0)), (-7, (0, -1, 0, 0, 1)), (-6, (0, -1, 0, 1, 0)), (-7, (0, -1, 1, 0, 0))]), (6, [(-14, (0, -1, -1, 0, 0)), (-1, (0, -1, -1, 0, 1)), (-1, (0, -1, -1, 1, 0)), (-1, (0, -1, 0, -1, -1)), (-10, (0, -1, 0, -1, 0)), (-14, (0, -1, 0, 0, -1)), (-240, (0, -1, 0, 0, 0)), (-14, (0, -1, 0, 0, 1)), (-10, (0, -1, 0, 1, 0)), (-1, (0, -1, 0, 1, 1)), (-1, (0, -1, 1, -1, 0)), (-1, (0, -1, 1, 0, -1)), (-14, (0, -1, 1, 0, 0))]), (7, [(-7, (0, -1, -1, 0, 0)), (-3, (0, -1, -1, 0, 1)), (-2, (0, -1, -1, 1, 0)), (1, (0, -1, -1, 1, 1)), (-2, (0, -1, 0, -1, -1)), (-4, (0, -1, 0, -1, 0)), (-7, (0, -1, 0, 0, -1)), (-45, (0, -1, 0, 0, 0)), (-7, (0, -1, 0, 0, 1)), (-4, (0, -1, 0, 1, 0)), (-2, (0, -1, 0, 1, 1)), (1, (0, -1, 1, -1, -1)), (-2, (0, -1, 1, -1, 0)), (-3, (0, -1, 1, 0, -1)), (-7, (0, -1, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S3_2345789 : detFuel 7 OuterDet5M [2, 3, 4, 5, 7, 8, 9] 3 = OuterDet5S3_2345789Val := by
  all_goals rfl

def OuterDet5S3_2346789Val : UPoly := [(2, [(-1, (-1, -1, 0, 0, 0))]), (3, [(-13, (-1, -1, 0, 0, 0))]), (4, [(-60, (-1, -1, 0, 0, 0))]), (5, [(-1, (-1, -1, -1, 0, 0)), (-1, (-1, -1, 0, 0, -1)), (-120, (-1, -1, 0, 0, 0)), (-1, (-1, -1, 0, 0, 1)), (-1, (-1, -1, 1, 0, 0))]), (6, [(-4, (-1, -1, -1, 0, 0)), (-4, (-1, -1, 0, 0, -1)), (-99, (-1, -1, 0, 0, 0)), (-4, (-1, -1, 0, 0, 1)), (-4, (-1, -1, 1, 0, 0))]), (7, [(-3, (-1, -1, -1, 0, 0)), (-1, (-1, -1, -1, 0, 1)), (-3, (-1, -1, 0, 0, -1)), (-25, (-1, -1, 0, 0, 0)), (-3, (-1, -1, 0, 0, 1)), (-1, (-1, -1, 1, 0, -1)), (-3, (-1, -1, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S3_2346789 : detFuel 7 OuterDet5M [2, 3, 4, 6, 7, 8, 9] 3 = OuterDet5S3_2346789Val := by
  all_goals rfl

def OuterDet5S3_2356789Val : UPoly := [(3, [(-1, (-1, -1, 0, 0, 0))]), (4, [(1, (-1, -1, 0, -1, 0)), (-10, (-1, -1, 0, 0, 0))]), (5, [(6, (-1, -1, 0, -1, 0)), (-33, (-1, -1, 0, 0, 0))]), (6, [(1, (-1, -1, 0, -1, -1)), (10, (-1, -1, 0, -1, 0)), (-1, (-1, -1, 0, 0, -1)), (-41, (-1, -1, 0, 0, 0)), (-1, (-1, -1, 0, 0, 1)), (1, (-1, -1, 1, -1, 0))]), (7, [(2, (-1, -1, 0, -1, -1)), (4, (-1, -1, 0, -1, 0)), (-2, (-1, -1, 0, 0, -1)), (-15, (-1, -1, 0, 0, 0)), (-2, (-1, -1, 0, 0, 1)), (-1, (-1, -1, 1, -1, -1)), (2, (-1, -1, 1, -1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S3_2356789 : detFuel 7 OuterDet5M [2, 3, 5, 6, 7, 8, 9] 3 = OuterDet5S3_2356789Val := by
  all_goals rfl

def OuterDet5S3_3456789Val : UPoly := [(0, [(1, (0, 0, 0, 0, 0))]), (1, [(18, (0, 0, 0, 0, 0))]), (2, [(128, (0, 0, 0, 0, 0))]), (3, [(1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (1, (0, 0, 0, 0, -1)), (461, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 1)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0))]), (4, [(9, (0, 0, -1, 0, 0)), (8, (0, 0, 0, -1, 0)), (9, (0, 0, 0, 0, -1)), (893, (0, 0, 0, 0, 0)), (9, (0, 0, 0, 0, 1)), (8, (0, 0, 0, 1, 0)), (9, (0, 0, 1, 0, 0))]), (5, [(27, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 0, 1)), (1, (0, 0, -1, 1, 0)), (1, (0, 0, 0, -1, -1)), (22, (0, 0, 0, -1, 0)), (27, (0, 0, 0, 0, -1)), (906, (0, 0, 0, 0, 0)), (27, (0, 0, 0, 0, 1)), (22, (0, 0, 0, 1, 0)), (1, (0, 0, 0, 1, 1)), (1, (0, 0, 1, -1, 0)), (1, (0, 0, 1, 0, -1)), (27, (0, 0, 1, 0, 0))]), (6, [(31, (0, 0, -1, 0, 0)), (5, (0, 0, -1, 0, 1)), (4, (0, 0, -1, 1, 0)), (-1, (0, 0, -1, 1, 1)), (4, (0, 0, 0, -1, -1)), (24, (0, 0, 0, -1, 0)), (31, (0, 0, 0, 0, -1)), (426, (0, 0, 0, 0, 0)), (31, (0, 0, 0, 0, 1)), (24, (0, 0, 0, 1, 0)), (4, (0, 0, 0, 1, 1)), (-1, (0, 0, 1, -1, -1)), (4, (0, 0, 1, -1, 0)), (5, (0, 0, 1, 0, -1)), (31, (0, 0, 1, 0, 0))]), (7, [(11, (0, 0, -1, 0, 0)), (5, (0, 0, -1, 0, 1)), (4, (0, 0, -1, 1, 0)), (-2, (0, 0, -1, 1, 1)), (4, (0, 0, 0, -1, -1)), (8, (0, 0, 0, -1, 0)), (11, (0, 0, 0, 0, -1)), (65, (0, 0, 0, 0, 0)), (11, (0, 0, 0, 0, 1)), (8, (0, 0, 0, 1, 0)), (4, (0, 0, 0, 1, 1)), (-2, (0, 0, 1, -1, -1)), (4, (0, 0, 1, -1, 0)), (5, (0, 0, 1, 0, -1)), (11, (0, 0, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S3_3456789 : detFuel 7 OuterDet5M [3, 4, 5, 6, 7, 8, 9] 3 = OuterDet5S3_3456789Val := by
  all_goals rfl

def OuterDet5S2_01234789Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(-1, (0, -1, 0, 0, 0)), (14, (0, 0, 0, 0, 0))]), (4, [(-12, (0, -1, 0, 0, 0)), (74, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0))]), (5, [(-50, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 1, 0)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, 0, -1)), (187, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 1)), (8, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0))]), (6, [(-1, (0, -1, -1, 0, 0)), (-1, (0, -1, 0, 0, -1)), (-87, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 0, 1)), (-6, (0, -1, 0, 1, 0)), (-1, (0, -1, 1, 0, 0)), (6, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, 0)), (5, (0, 0, 0, 0, -1)), (232, (0, 0, 0, 0, 0)), (5, (0, 0, 0, 0, 1)), (22, (0, 0, 0, 1, 0)), (1, (0, 0, 0, 1, 1)), (6, (0, 0, 1, 0, 0))]), (7, [(-4, (0, -1, -1, 0, 0)), (-1, (0, -1, -1, 1, 0)), (-3, (0, -1, 0, 0, -1)), (-58, (0, -1, 0, 0, 0)), (-3, (0, -1, 0, 0, 1)), (-10, (0, -1, 0, 1, 0)), (-1, (0, -1, 0, 1, 1)), (-4, (0, -1, 1, 0, 0)), (11, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 0, 1)), (4, (0, 0, -1, 1, 0)), (-1, (0, 0, -1, 1, 1)), (7, (0, 0, 0, 0, -1)), (126, (0, 0, 0, 0, 0)), (7, (0, 0, 0, 0, 1)), (24, (0, 0, 0, 1, 0)), (4, (0, 0, 0, 1, 1)), (1, (0, 0, 1, 0, -1)), (11, (0, 0, 1, 0, 0))]), (8, [(-3, (0, -1, -1, 0, 0)), (-1, (0, -1, -1, 0, 1)), (-2, (0, -1, -1, 1, 0)), (1, (0, -1, -1, 1, 1)), (-1, (0, -1, 0, 0, -1)), (-10, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 0, 1)), (-4, (0, -1, 0, 1, 0)), (-2, (0, -1, 0, 1, 1)), (-1, (0, -1, 1, 0, -1)), (-3, (0, -1, 1, 0, 0)), (6, (0, 0, -1, 0, 0)), (2, (0, 0, -1, 0, 1)), (4, (0, 0, -1, 1, 0)), (-2, (0, 0, -1, 1, 1)), (2, (0, 0, 0, 0, -1)), (20, (0, 0, 0, 0, 0)), (2, (0, 0, 0, 0, 1)), (8, (0, 0, 0, 1, 0)), (4, (0, 0, 0, 1, 1)), (2, (0, 0, 1, 0, -1)), (6, (0, 0, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S2_01234789 : detFuel 8 OuterDet5M [0, 1, 2, 3, 4, 7, 8, 9] 2 = OuterDet5S2_01234789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet5M [0, 2, 3, 4, 7, 8, 9] 3))) (addUP (mulEntry (Entry.diag 2) (detFuel 7 OuterDet5M [0, 1, 3, 4, 7, 8, 9] 3)) ([])) = OuterDet5S2_01234789Val
  rw [OuterDet5S3_0234789, OuterDet5S3_0134789]
  all_goals rfl

def OuterDet5S2_01235789Val : UPoly := [(2, [(-1, (0, 0, 0, 0, 0))]), (3, [(1, (0, -1, 0, 0, 0)), (-13, (0, 0, 0, 0, 0))]), (4, [(12, (0, -1, 0, 0, 0)), (-1, (0, 0, 0, -1, 0)), (-64, (0, 0, 0, 0, 0))]), (5, [(1, (0, -1, 0, -1, 0)), (52, (0, -1, 0, 0, 0)), (-8, (0, 0, 0, -1, 0)), (-1, (0, 0, 0, 0, -1)), (-151, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 0, 1))]), (6, [(6, (0, -1, 0, -1, 0)), (1, (0, -1, 0, 0, -1)), (100, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 0, 1)), (-1, (0, 0, 0, -1, -1)), (-22, (0, 0, 0, -1, 0)), (-5, (0, 0, 0, 0, -1)), (-176, (0, 0, 0, 0, 0)), (-5, (0, 0, 0, 0, 1)), (-1, (0, 0, 1, -1, 0))]), (7, [(1, (0, -1, 0, -1, -1)), (10, (0, -1, 0, -1, 0)), (4, (0, -1, 0, 0, -1)), (83, (0, -1, 0, 0, 0)), (4, (0, -1, 0, 0, 1)), (1, (0, -1, 1, -1, 0)), (-4, (0, 0, 0, -1, -1)), (-24, (0, 0, 0, -1, 0)), (-8, (0, 0, 0, 0, -1)), (-91, (0, 0, 0, 0, 0)), (-8, (0, 0, 0, 0, 1)), (1, (0, 0, 1, -1, -1)), (-4, (0, 0, 1, -1, 0))]), (8, [(2, (0, -1, 0, -1, -1)), (4, (0, -1, 0, -1, 0)), (4, (0, -1, 0, 0, -1)), (22, (0, -1, 0, 0, 0)), (4, (0, -1, 0, 0, 1)), (-1, (0, -1, 1, -1, -1)), (2, (0, -1, 1, -1, 0)), (-4, (0, 0, 0, -1, -1)), (-8, (0, 0, 0, -1, 0)), (-4, (0, 0, 0, 0, -1)), (-14, (0, 0, 0, 0, 0)), (-4, (0, 0, 0, 0, 1)), (2, (0, 0, 1, -1, -1)), (-4, (0, 0, 1, -1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S2_01235789 : detFuel 8 OuterDet5M [0, 1, 2, 3, 5, 7, 8, 9] 2 = OuterDet5S2_01235789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet5M [0, 2, 3, 5, 7, 8, 9] 3))) (addUP (mulEntry (Entry.diag 2) (detFuel 7 OuterDet5M [0, 1, 3, 5, 7, 8, 9] 3)) ([])) = OuterDet5S2_01235789Val
  rw [OuterDet5S3_0235789, OuterDet5S3_0135789]
  all_goals rfl

def OuterDet5S2_01236789Val : UPoly := [(2, [(1, (-1, 0, 0, 0, 0))]), (3, [(13, (-1, 0, 0, 0, 0))]), (4, [(1, (-1, -1, 0, 0, 0)), (64, (-1, 0, 0, 0, 0))]), (5, [(10, (-1, -1, 0, 0, 0)), (1, (-1, 0, 0, 0, -1)), (150, (-1, 0, 0, 0, 0)), (1, (-1, 0, 0, 0, 1))]), (6, [(33, (-1, -1, 0, 0, 0)), (5, (-1, 0, 0, 0, -1)), (171, (-1, 0, 0, 0, 0)), (5, (-1, 0, 0, 0, 1))]), (7, [(1, (-1, -1, 0, 0, -1)), (41, (-1, -1, 0, 0, 0)), (1, (-1, -1, 0, 0, 1)), (7, (-1, 0, 0, 0, -1)), (86, (-1, 0, 0, 0, 0)), (7, (-1, 0, 0, 0, 1))]), (8, [(2, (-1, -1, 0, 0, -1)), (15, (-1, -1, 0, 0, 0)), (2, (-1, -1, 0, 0, 1)), (2, (-1, 0, 0, 0, -1)), (15, (-1, 0, 0, 0, 0)), (2, (-1, 0, 0, 0, 1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S2_01236789 : detFuel 8 OuterDet5M [0, 1, 2, 3, 6, 7, 8, 9] 2 = OuterDet5S2_01236789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet5M [0, 2, 3, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.diag 2) (detFuel 7 OuterDet5M [0, 1, 3, 6, 7, 8, 9] 3)) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 OuterDet5M [0, 1, 2, 3, 7, 8, 9] 3)) ([]))) = OuterDet5S2_01236789Val
  rw [OuterDet5S3_0236789, OuterDet5S3_0136789, OuterDet5S3_0123789]
  all_goals rfl

def OuterDet5S2_01346789Val : UPoly := [(2, [(-1, (0, 0, 0, 0, 0))]), (3, [(-14, (0, 0, 0, 0, 0)), (1, (0, 1, 0, 0, 0))]), (4, [(-74, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, 0)), (12, (0, 1, 0, 0, 0))]), (5, [(-1, (0, 0, -1, 0, 0)), (-1, (0, 0, 0, 0, -1)), (-187, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 0, 1)), (-8, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, 0, 0)), (50, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, 0))]), (6, [(-6, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 1, 0)), (-5, (0, 0, 0, 0, -1)), (-232, (0, 0, 0, 0, 0)), (-5, (0, 0, 0, 0, 1)), (-22, (0, 0, 0, 1, 0)), (-1, (0, 0, 0, 1, 1)), (-6, (0, 0, 1, 0, 0)), (1, (0, 1, -1, 0, 0)), (1, (0, 1, 0, 0, -1)), (87, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 0, 1)), (6, (0, 1, 0, 1, 0)), (1, (0, 1, 1, 0, 0))]), (7, [(-11, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 0, 1)), (-4, (0, 0, -1, 1, 0)), (1, (0, 0, -1, 1, 1)), (-7, (0, 0, 0, 0, -1)), (-126, (0, 0, 0, 0, 0)), (-7, (0, 0, 0, 0, 1)), (-24, (0, 0, 0, 1, 0)), (-4, (0, 0, 0, 1, 1)), (-1, (0, 0, 1, 0, -1)), (-11, (0, 0, 1, 0, 0)), (4, (0, 1, -1, 0, 0)), (1, (0, 1, -1, 1, 0)), (3, (0, 1, 0, 0, -1)), (58, (0, 1, 0, 0, 0)), (3, (0, 1, 0, 0, 1)), (10, (0, 1, 0, 1, 0)), (1, (0, 1, 0, 1, 1)), (4, (0, 1, 1, 0, 0))]), (8, [(-6, (0, 0, -1, 0, 0)), (-2, (0, 0, -1, 0, 1)), (-4, (0, 0, -1, 1, 0)), (2, (0, 0, -1, 1, 1)), (-2, (0, 0, 0, 0, -1)), (-20, (0, 0, 0, 0, 0)), (-2, (0, 0, 0, 0, 1)), (-8, (0, 0, 0, 1, 0)), (-4, (0, 0, 0, 1, 1)), (-2, (0, 0, 1, 0, -1)), (-6, (0, 0, 1, 0, 0)), (3, (0, 1, -1, 0, 0)), (1, (0, 1, -1, 0, 1)), (2, (0, 1, -1, 1, 0)), (-1, (0, 1, -1, 1, 1)), (1, (0, 1, 0, 0, -1)), (10, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 0, 1)), (4, (0, 1, 0, 1, 0)), (2, (0, 1, 0, 1, 1)), (1, (0, 1, 1, 0, -1)), (3, (0, 1, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S2_01346789 : detFuel 8 OuterDet5M [0, 1, 3, 4, 6, 7, 8, 9] 2 = OuterDet5S2_01346789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet5M [0, 3, 4, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 OuterDet5M [0, 1, 3, 4, 7, 8, 9] 3)) ([])) = OuterDet5S2_01346789Val
  rw [OuterDet5S3_0346789, OuterDet5S3_0134789]
  all_goals rfl

def OuterDet5S2_01356789Val : UPoly := [(2, [(1, (0, 0, 0, 0, 0))]), (3, [(14, (0, 0, 0, 0, 0)), (-1, (0, 1, 0, 0, 0))]), (4, [(1, (0, 0, 0, -1, 0)), (75, (0, 0, 0, 0, 0)), (-11, (0, 1, 0, 0, 0))]), (5, [(8, (0, 0, 0, -1, 0)), (1, (0, 0, 0, 0, -1)), (194, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 1)), (-1, (0, 1, 0, -1, 0)), (-42, (0, 1, 0, 0, 0))]), (6, [(1, (0, 0, 0, -1, -1)), (22, (0, 0, 0, -1, 0)), (6, (0, 0, 0, 0, -1)), (250, (0, 0, 0, 0, 0)), (6, (0, 0, 0, 0, 1)), (1, (0, 0, 1, -1, 0)), (-6, (0, 1, 0, -1, 0)), (-1, (0, 1, 0, 0, -1)), (-67, (0, 1, 0, 0, 0)), (-1, (0, 1, 0, 0, 1))]), (7, [(4, (0, 0, 0, -1, -1)), (24, (0, 0, 0, -1, 0)), (11, (0, 0, 0, 0, -1)), (147, (0, 0, 0, 0, 0)), (11, (0, 0, 0, 0, 1)), (-1, (0, 0, 1, -1, -1)), (4, (0, 0, 1, -1, 0)), (-1, (0, 1, 0, -1, -1)), (-10, (0, 1, 0, -1, 0)), (-3, (0, 1, 0, 0, -1)), (-42, (0, 1, 0, 0, 0)), (-3, (0, 1, 0, 0, 1)), (-1, (0, 1, 1, -1, 0))]), (8, [(4, (0, 0, 0, -1, -1)), (8, (0, 0, 0, -1, 0)), (6, (0, 0, 0, 0, -1)), (29, (0, 0, 0, 0, 0)), (6, (0, 0, 0, 0, 1)), (-2, (0, 0, 1, -1, -1)), (4, (0, 0, 1, -1, 0)), (-2, (0, 1, 0, -1, -1)), (-4, (0, 1, 0, -1, 0)), (-2, (0, 1, 0, 0, -1)), (-7, (0, 1, 0, 0, 0)), (-2, (0, 1, 0, 0, 1)), (1, (0, 1, 1, -1, -1)), (-2, (0, 1, 1, -1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S2_01356789 : detFuel 8 OuterDet5M [0, 1, 3, 5, 6, 7, 8, 9] 2 = OuterDet5S2_01356789Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet5M [0, 3, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 OuterDet5M [0, 1, 3, 5, 7, 8, 9] 3)) ([])) = OuterDet5S2_01356789Val
  rw [OuterDet5S3_0356789, OuterDet5S3_0135789]
  all_goals rfl

def OuterDet5S2_02345789Val : UPoly := [(2, [(-1, (1, 0, 0, 0, 0))]), (3, [(-14, (1, 0, 0, 0, 0))]), (4, [(-74, (1, 0, 0, 0, 0)), (-1, (1, 0, 0, 1, 0))]), (5, [(-1, (1, 0, -1, 0, 0)), (-1, (1, 0, 0, 0, -1)), (-187, (1, 0, 0, 0, 0)), (-1, (1, 0, 0, 0, 1)), (-8, (1, 0, 0, 1, 0)), (-1, (1, 0, 1, 0, 0))]), (6, [(-6, (1, 0, -1, 0, 0)), (-1, (1, 0, -1, 1, 0)), (-5, (1, 0, 0, 0, -1)), (-232, (1, 0, 0, 0, 0)), (-5, (1, 0, 0, 0, 1)), (-22, (1, 0, 0, 1, 0)), (-1, (1, 0, 0, 1, 1)), (-6, (1, 0, 1, 0, 0))]), (7, [(-11, (1, 0, -1, 0, 0)), (-1, (1, 0, -1, 0, 1)), (-4, (1, 0, -1, 1, 0)), (1, (1, 0, -1, 1, 1)), (-7, (1, 0, 0, 0, -1)), (-126, (1, 0, 0, 0, 0)), (-7, (1, 0, 0, 0, 1)), (-24, (1, 0, 0, 1, 0)), (-4, (1, 0, 0, 1, 1)), (-1, (1, 0, 1, 0, -1)), (-11, (1, 0, 1, 0, 0))]), (8, [(-6, (1, 0, -1, 0, 0)), (-2, (1, 0, -1, 0, 1)), (-4, (1, 0, -1, 1, 0)), (2, (1, 0, -1, 1, 1)), (-2, (1, 0, 0, 0, -1)), (-20, (1, 0, 0, 0, 0)), (-2, (1, 0, 0, 0, 1)), (-8, (1, 0, 0, 1, 0)), (-4, (1, 0, 0, 1, 1)), (-2, (1, 0, 1, 0, -1)), (-6, (1, 0, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S2_02345789 : detFuel 8 OuterDet5M [0, 2, 3, 4, 5, 7, 8, 9] 2 = OuterDet5S2_02345789Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 OuterDet5M [0, 3, 4, 5, 7, 8, 9] 3))) ([]) = OuterDet5S2_02345789Val
  rw [OuterDet5S3_0345789]
  all_goals rfl

def OuterDet5S2_02346789Val : UPoly := [(1, [(-1, (0, 0, 0, 0, 0))]), (2, [(-16, (0, 0, 0, 0, 0))]), (3, [(-101, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 1, 0))]), (4, [(-1, (0, 0, -1, 0, 0)), (-1, (0, 0, 0, 0, -1)), (-323, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 0, 1)), (-10, (0, 0, 0, 1, 0)), (-1, (0, 0, 1, 0, 0))]), (5, [(-8, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 1, 0)), (-7, (0, 0, 0, 0, -1)), (-556, (0, 0, 0, 0, 0)), (-7, (0, 0, 0, 0, 1)), (-37, (0, 0, 0, 1, 0)), (-1, (0, 0, 0, 1, 1)), (-8, (0, 0, 1, 0, 0))]), (6, [(-22, (0, 0, -1, 0, 0)), (-1, (0, 0, -1, 0, 1)), (-6, (0, 0, -1, 1, 0)), (1, (0, 0, -1, 1, 1)), (-16, (0, 0, 0, 0, -1)), (-503, (0, 0, 0, 0, 0)), (-16, (0, 0, 0, 0, 1)), (-62, (0, 0, 0, 1, 0)), (-6, (0, 0, 0, 1, 1)), (-1, (0, 0, 1, 0, -1)), (-22, (0, 0, 1, 0, 0))]), (7, [(-24, (0, 0, -1, 0, 0)), (-4, (0, 0, -1, 0, 1)), (-11, (0, 0, -1, 1, 0)), (4, (0, 0, -1, 1, 1)), (-13, (0, 0, 0, 0, -1)), (-214, (0, 0, 0, 0, 0)), (-13, (0, 0, 0, 0, 1)), (-46, (0, 0, 0, 1, 0)), (-11, (0, 0, 0, 1, 1)), (-4, (0, 0, 1, 0, -1)), (-24, (0, 0, 1, 0, 0))]), (8, [(-9, (0, 0, -1, 0, 0)), (-3, (0, 0, -1, 0, 1)), (-6, (0, 0, -1, 1, 0)), (3, (0, 0, -1, 1, 1)), (-3, (0, 0, 0, 0, -1)), (-30, (0, 0, 0, 0, 0)), (-3, (0, 0, 0, 0, 1)), (-12, (0, 0, 0, 1, 0)), (-6, (0, 0, 0, 1, 1)), (-3, (0, 0, 1, 0, -1)), (-9, (0, 0, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S2_02346789 : detFuel 8 OuterDet5M [0, 2, 3, 4, 6, 7, 8, 9] 2 = OuterDet5S2_02346789Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 OuterDet5M [0, 3, 4, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 OuterDet5M [0, 2, 3, 4, 7, 8, 9] 3)) ([])) = OuterDet5S2_02346789Val
  rw [OuterDet5S3_0346789, OuterDet5S3_0234789]
  all_goals rfl

def OuterDet5S2_02356789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(16, (0, 0, 0, 0, 0))]), (3, [(1, (0, 0, 0, -1, 0)), (102, (0, 0, 0, 0, 0))]), (4, [(10, (0, 0, 0, -1, 0)), (1, (0, 0, 0, 0, -1)), (332, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 1))]), (5, [(1, (0, 0, 0, -1, -1)), (37, (0, 0, 0, -1, 0)), (8, (0, 0, 0, 0, -1)), (586, (0, 0, 0, 0, 0)), (8, (0, 0, 0, 0, 1)), (1, (0, 0, 1, -1, 0))]), (6, [(6, (0, 0, 0, -1, -1)), (62, (0, 0, 0, -1, 0)), (22, (0, 0, 0, 0, -1)), (547, (0, 0, 0, 0, 0)), (22, (0, 0, 0, 0, 1)), (-1, (0, 0, 1, -1, -1)), (6, (0, 0, 1, -1, 0))]), (7, [(11, (0, 0, 0, -1, -1)), (46, (0, 0, 0, -1, 0)), (24, (0, 0, 0, 0, -1)), (240, (0, 0, 0, 0, 0)), (24, (0, 0, 0, 0, 1)), (-4, (0, 0, 1, -1, -1)), (11, (0, 0, 1, -1, 0))]), (8, [(6, (0, 0, 0, -1, -1)), (12, (0, 0, 0, -1, 0)), (8, (0, 0, 0, 0, -1)), (36, (0, 0, 0, 0, 0)), (8, (0, 0, 0, 0, 1)), (-3, (0, 0, 1, -1, -1)), (6, (0, 0, 1, -1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S2_02356789 : detFuel 8 OuterDet5M [0, 2, 3, 5, 6, 7, 8, 9] 2 = OuterDet5S2_02356789Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 OuterDet5M [0, 3, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 OuterDet5M [0, 2, 3, 5, 7, 8, 9] 3)) ([])) = OuterDet5S2_02356789Val
  rw [OuterDet5S3_0356789, OuterDet5S3_0235789]
  all_goals rfl

def OuterDet5S2_03456789Val : UPoly := [(3, [(1, (1, 1, 0, 0, 0))]), (4, [(12, (1, 1, 0, 0, 0))]), (5, [(50, (1, 1, 0, 0, 0)), (1, (1, 1, 0, 1, 0))]), (6, [(1, (1, 1, -1, 0, 0)), (1, (1, 1, 0, 0, -1)), (87, (1, 1, 0, 0, 0)), (1, (1, 1, 0, 0, 1)), (6, (1, 1, 0, 1, 0)), (1, (1, 1, 1, 0, 0))]), (7, [(4, (1, 1, -1, 0, 0)), (1, (1, 1, -1, 1, 0)), (3, (1, 1, 0, 0, -1)), (58, (1, 1, 0, 0, 0)), (3, (1, 1, 0, 0, 1)), (10, (1, 1, 0, 1, 0)), (1, (1, 1, 0, 1, 1)), (4, (1, 1, 1, 0, 0))]), (8, [(3, (1, 1, -1, 0, 0)), (1, (1, 1, -1, 0, 1)), (2, (1, 1, -1, 1, 0)), (-1, (1, 1, -1, 1, 1)), (1, (1, 1, 0, 0, -1)), (10, (1, 1, 0, 0, 0)), (1, (1, 1, 0, 0, 1)), (4, (1, 1, 0, 1, 0)), (2, (1, 1, 0, 1, 1)), (1, (1, 1, 1, 0, -1)), (3, (1, 1, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S2_03456789 : detFuel 8 OuterDet5M [0, 3, 4, 5, 6, 7, 8, 9] 2 = OuterDet5S2_03456789Val := by
  change addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 OuterDet5M [0, 3, 4, 5, 7, 8, 9] 3)) ([]) = OuterDet5S2_03456789Val
  rw [OuterDet5S3_0345789]
  all_goals rfl

def OuterDet5S2_12345789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(-1, (0, -1, 0, 0, 0)), (17, (0, 0, 0, 0, 0))]), (3, [(-16, (0, -1, 0, 0, 0)), (114, (0, 0, 0, 0, 0))]), (4, [(-97, (0, -1, 0, 0, 0)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (1, (0, 0, 0, 0, -1)), (388, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 1)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0))]), (5, [(-1, (0, -1, -1, 0, 0)), (-1, (0, -1, 0, -1, 0)), (-1, (0, -1, 0, 0, -1)), (-280, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 0, 1)), (-1, (0, -1, 0, 1, 0)), (-1, (0, -1, 1, 0, 0)), (8, (0, 0, -1, 0, 0)), (8, (0, 0, 0, -1, 0)), (8, (0, 0, 0, 0, -1)), (713, (0, 0, 0, 0, 0)), (8, (0, 0, 0, 0, 1)), (8, (0, 0, 0, 1, 0)), (8, (0, 0, 1, 0, 0))]), (6, [(-7, (0, -1, -1, 0, 0)), (-6, (0, -1, 0, -1, 0)), (-7, (0, -1, 0, 0, -1)), (-393, (0, -1, 0, 0, 0)), (-7, (0, -1, 0, 0, 1)), (-6, (0, -1, 0, 1, 0)), (-7, (0, -1, 1, 0, 0)), (22, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 0, 1)), (1, (0, 0, -1, 1, 0)), (1, (0, 0, 0, -1, -1)), (22, (0, 0, 0, -1, 0)), (22, (0, 0, 0, 0, -1)), (687, (0, 0, 0, 0, 0)), (22, (0, 0, 0, 0, 1)), (22, (0, 0, 0, 1, 0)), (1, (0, 0, 0, 1, 1)), (1, (0, 0, 1, -1, 0)), (1, (0, 0, 1, 0, -1)), (22, (0, 0, 1, 0, 0))]), (7, [(-14, (0, -1, -1, 0, 0)), (-1, (0, -1, -1, 0, 1)), (-1, (0, -1, -1, 1, 0)), (-1, (0, -1, 0, -1, -1)), (-10, (0, -1, 0, -1, 0)), (-14, (0, -1, 0, 0, -1)), (-240, (0, -1, 0, 0, 0)), (-14, (0, -1, 0, 0, 1)), (-10, (0, -1, 0, 1, 0)), (-1, (0, -1, 0, 1, 1)), (-1, (0, -1, 1, -1, 0)), (-1, (0, -1, 1, 0, -1)), (-14, (0, -1, 1, 0, 0)), (24, (0, 0, -1, 0, 0)), (4, (0, 0, -1, 0, 1)), (4, (0, 0, -1, 1, 0)), (-1, (0, 0, -1, 1, 1)), (4, (0, 0, 0, -1, -1)), (24, (0, 0, 0, -1, 0)), (24, (0, 0, 0, 0, -1)), (302, (0, 0, 0, 0, 0)), (24, (0, 0, 0, 0, 1)), (24, (0, 0, 0, 1, 0)), (4, (0, 0, 0, 1, 1)), (-1, (0, 0, 1, -1, -1)), (4, (0, 0, 1, -1, 0)), (4, (0, 0, 1, 0, -1)), (24, (0, 0, 1, 0, 0))]), (8, [(-7, (0, -1, -1, 0, 0)), (-3, (0, -1, -1, 0, 1)), (-2, (0, -1, -1, 1, 0)), (1, (0, -1, -1, 1, 1)), (-2, (0, -1, 0, -1, -1)), (-4, (0, -1, 0, -1, 0)), (-7, (0, -1, 0, 0, -1)), (-45, (0, -1, 0, 0, 0)), (-7, (0, -1, 0, 0, 1)), (-4, (0, -1, 0, 1, 0)), (-2, (0, -1, 0, 1, 1)), (1, (0, -1, 1, -1, -1)), (-2, (0, -1, 1, -1, 0)), (-3, (0, -1, 1, 0, -1)), (-7, (0, -1, 1, 0, 0)), (8, (0, 0, -1, 0, 0)), (4, (0, 0, -1, 0, 1)), (4, (0, 0, -1, 1, 0)), (-2, (0, 0, -1, 1, 1)), (4, (0, 0, 0, -1, -1)), (8, (0, 0, 0, -1, 0)), (8, (0, 0, 0, 0, -1)), (40, (0, 0, 0, 0, 0)), (8, (0, 0, 0, 0, 1)), (8, (0, 0, 0, 1, 0)), (4, (0, 0, 0, 1, 1)), (-2, (0, 0, 1, -1, -1)), (4, (0, 0, 1, -1, 0)), (4, (0, 0, 1, 0, -1)), (8, (0, 0, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S2_12345789 : detFuel 8 OuterDet5M [1, 2, 3, 4, 5, 7, 8, 9] 2 = OuterDet5S2_12345789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet5M [2, 3, 4, 5, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 OuterDet5M [1, 3, 4, 5, 7, 8, 9] 3))) ([])) = OuterDet5S2_12345789Val
  rw [OuterDet5S3_2345789, OuterDet5S3_1345789]
  all_goals rfl

def OuterDet5S2_12346789Val : UPoly := [(1, [(-1, (-1, 0, 0, 0, 0))]), (2, [(-16, (-1, 0, 0, 0, 0))]), (3, [(-1, (-1, -1, 0, 0, 0)), (-100, (-1, 0, 0, 0, 0))]), (4, [(-13, (-1, -1, 0, 0, 0)), (-1, (-1, 0, -1, 0, 0)), (-1, (-1, 0, 0, 0, -1)), (-313, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 1, 0, 0))]), (5, [(-60, (-1, -1, 0, 0, 0)), (-7, (-1, 0, -1, 0, 0)), (-7, (-1, 0, 0, 0, -1)), (-519, (-1, 0, 0, 0, 0)), (-7, (-1, 0, 0, 0, 1)), (-7, (-1, 0, 1, 0, 0))]), (6, [(-1, (-1, -1, -1, 0, 0)), (-1, (-1, -1, 0, 0, -1)), (-120, (-1, -1, 0, 0, 0)), (-1, (-1, -1, 0, 0, 1)), (-1, (-1, -1, 1, 0, 0)), (-16, (-1, 0, -1, 0, 0)), (-1, (-1, 0, -1, 0, 1)), (-16, (-1, 0, 0, 0, -1)), (-442, (-1, 0, 0, 0, 0)), (-16, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 1, 0, -1)), (-16, (-1, 0, 1, 0, 0))]), (7, [(-4, (-1, -1, -1, 0, 0)), (-4, (-1, -1, 0, 0, -1)), (-99, (-1, -1, 0, 0, 0)), (-4, (-1, -1, 0, 0, 1)), (-4, (-1, -1, 1, 0, 0)), (-13, (-1, 0, -1, 0, 0)), (-3, (-1, 0, -1, 0, 1)), (-13, (-1, 0, 0, 0, -1)), (-174, (-1, 0, 0, 0, 0)), (-13, (-1, 0, 0, 0, 1)), (-3, (-1, 0, 1, 0, -1)), (-13, (-1, 0, 1, 0, 0))]), (8, [(-3, (-1, -1, -1, 0, 0)), (-1, (-1, -1, -1, 0, 1)), (-3, (-1, -1, 0, 0, -1)), (-25, (-1, -1, 0, 0, 0)), (-3, (-1, -1, 0, 0, 1)), (-1, (-1, -1, 1, 0, -1)), (-3, (-1, -1, 1, 0, 0)), (-3, (-1, 0, -1, 0, 0)), (-1, (-1, 0, -1, 0, 1)), (-3, (-1, 0, 0, 0, -1)), (-25, (-1, 0, 0, 0, 0)), (-3, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 1, 0, -1)), (-3, (-1, 0, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S2_12346789 : detFuel 8 OuterDet5M [1, 2, 3, 4, 6, 7, 8, 9] 2 = OuterDet5S2_12346789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet5M [2, 3, 4, 6, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 OuterDet5M [1, 3, 4, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 OuterDet5M [1, 2, 3, 4, 7, 8, 9] 3)) ([]))) = OuterDet5S2_12346789Val
  rw [OuterDet5S3_2346789, OuterDet5S3_1346789, OuterDet5S3_1234789]
  all_goals rfl

def OuterDet5S2_12356789Val : UPoly := [(2, [(-1, (-1, 0, 0, 0, 0))]), (3, [(1, (-1, 0, 0, -1, 0)), (-13, (-1, 0, 0, 0, 0))]), (4, [(-1, (-1, -1, 0, 0, 0)), (9, (-1, 0, 0, -1, 0)), (-64, (-1, 0, 0, 0, 0))]), (5, [(1, (-1, -1, 0, -1, 0)), (-10, (-1, -1, 0, 0, 0)), (1, (-1, 0, 0, -1, -1)), (29, (-1, 0, 0, -1, 0)), (-1, (-1, 0, 0, 0, -1)), (-150, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 0, 0, 1)), (1, (-1, 0, 1, -1, 0))]), (6, [(6, (-1, -1, 0, -1, 0)), (-33, (-1, -1, 0, 0, 0)), (5, (-1, 0, 0, -1, -1)), (40, (-1, 0, 0, -1, 0)), (-5, (-1, 0, 0, 0, -1)), (-171, (-1, 0, 0, 0, 0)), (-5, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 1, -1, -1)), (5, (-1, 0, 1, -1, 0))]), (7, [(1, (-1, -1, 0, -1, -1)), (10, (-1, -1, 0, -1, 0)), (-1, (-1, -1, 0, 0, -1)), (-41, (-1, -1, 0, 0, 0)), (-1, (-1, -1, 0, 0, 1)), (1, (-1, -1, 1, -1, 0)), (7, (-1, 0, 0, -1, -1)), (22, (-1, 0, 0, -1, 0)), (-7, (-1, 0, 0, 0, -1)), (-86, (-1, 0, 0, 0, 0)), (-7, (-1, 0, 0, 0, 1)), (-3, (-1, 0, 1, -1, -1)), (7, (-1, 0, 1, -1, 0))]), (8, [(2, (-1, -1, 0, -1, -1)), (4, (-1, -1, 0, -1, 0)), (-2, (-1, -1, 0, 0, -1)), (-15, (-1, -1, 0, 0, 0)), (-2, (-1, -1, 0, 0, 1)), (-1, (-1, -1, 1, -1, -1)), (2, (-1, -1, 1, -1, 0)), (2, (-1, 0, 0, -1, -1)), (4, (-1, 0, 0, -1, 0)), (-2, (-1, 0, 0, 0, -1)), (-15, (-1, 0, 0, 0, 0)), (-2, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 1, -1, -1)), (2, (-1, 0, 1, -1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S2_12356789 : detFuel 8 OuterDet5M [1, 2, 3, 5, 6, 7, 8, 9] 2 = OuterDet5S2_12356789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet5M [2, 3, 5, 6, 7, 8, 9] 3)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 OuterDet5M [1, 3, 5, 6, 7, 8, 9] 3))) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 OuterDet5M [1, 2, 3, 5, 7, 8, 9] 3)) ([]))) = OuterDet5S2_12356789Val
  rw [OuterDet5S3_2356789, OuterDet5S3_1356789, OuterDet5S3_1235789]
  all_goals rfl

def OuterDet5S2_13456789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(18, (0, 0, 0, 0, 0)), (-1, (0, 1, 0, 0, 0))]), (3, [(128, (0, 0, 0, 0, 0)), (-15, (0, 1, 0, 0, 0))]), (4, [(1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (1, (0, 0, 0, 0, -1)), (461, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 1)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0)), (-84, (0, 1, 0, 0, 0))]), (5, [(9, (0, 0, -1, 0, 0)), (8, (0, 0, 0, -1, 0)), (9, (0, 0, 0, 0, -1)), (893, (0, 0, 0, 0, 0)), (9, (0, 0, 0, 0, 1)), (8, (0, 0, 0, 1, 0)), (9, (0, 0, 1, 0, 0)), (-1, (0, 1, -1, 0, 0)), (-1, (0, 1, 0, -1, 0)), (-1, (0, 1, 0, 0, -1)), (-220, (0, 1, 0, 0, 0)), (-1, (0, 1, 0, 0, 1)), (-1, (0, 1, 0, 1, 0)), (-1, (0, 1, 1, 0, 0))]), (6, [(27, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 0, 1)), (1, (0, 0, -1, 1, 0)), (1, (0, 0, 0, -1, -1)), (22, (0, 0, 0, -1, 0)), (27, (0, 0, 0, 0, -1)), (906, (0, 0, 0, 0, 0)), (27, (0, 0, 0, 0, 1)), (22, (0, 0, 0, 1, 0)), (1, (0, 0, 0, 1, 1)), (1, (0, 0, 1, -1, 0)), (1, (0, 0, 1, 0, -1)), (27, (0, 0, 1, 0, 0)), (-6, (0, 1, -1, 0, 0)), (-6, (0, 1, 0, -1, 0)), (-6, (0, 1, 0, 0, -1)), (-273, (0, 1, 0, 0, 0)), (-6, (0, 1, 0, 0, 1)), (-6, (0, 1, 0, 1, 0)), (-6, (0, 1, 1, 0, 0))]), (7, [(31, (0, 0, -1, 0, 0)), (5, (0, 0, -1, 0, 1)), (4, (0, 0, -1, 1, 0)), (-1, (0, 0, -1, 1, 1)), (4, (0, 0, 0, -1, -1)), (24, (0, 0, 0, -1, 0)), (31, (0, 0, 0, 0, -1)), (426, (0, 0, 0, 0, 0)), (31, (0, 0, 0, 0, 1)), (24, (0, 0, 0, 1, 0)), (4, (0, 0, 0, 1, 1)), (-1, (0, 0, 1, -1, -1)), (4, (0, 0, 1, -1, 0)), (5, (0, 0, 1, 0, -1)), (31, (0, 0, 1, 0, 0)), (-10, (0, 1, -1, 0, 0)), (-1, (0, 1, -1, 0, 1)), (-1, (0, 1, -1, 1, 0)), (-1, (0, 1, 0, -1, -1)), (-10, (0, 1, 0, -1, 0)), (-10, (0, 1, 0, 0, -1)), (-141, (0, 1, 0, 0, 0)), (-10, (0, 1, 0, 0, 1)), (-10, (0, 1, 0, 1, 0)), (-1, (0, 1, 0, 1, 1)), (-1, (0, 1, 1, -1, 0)), (-1, (0, 1, 1, 0, -1)), (-10, (0, 1, 1, 0, 0))]), (8, [(11, (0, 0, -1, 0, 0)), (5, (0, 0, -1, 0, 1)), (4, (0, 0, -1, 1, 0)), (-2, (0, 0, -1, 1, 1)), (4, (0, 0, 0, -1, -1)), (8, (0, 0, 0, -1, 0)), (11, (0, 0, 0, 0, -1)), (65, (0, 0, 0, 0, 0)), (11, (0, 0, 0, 0, 1)), (8, (0, 0, 0, 1, 0)), (4, (0, 0, 0, 1, 1)), (-2, (0, 0, 1, -1, -1)), (4, (0, 0, 1, -1, 0)), (5, (0, 0, 1, 0, -1)), (11, (0, 0, 1, 0, 0)), (-4, (0, 1, -1, 0, 0)), (-2, (0, 1, -1, 0, 1)), (-2, (0, 1, -1, 1, 0)), (1, (0, 1, -1, 1, 1)), (-2, (0, 1, 0, -1, -1)), (-4, (0, 1, 0, -1, 0)), (-4, (0, 1, 0, 0, -1)), (-20, (0, 1, 0, 0, 0)), (-4, (0, 1, 0, 0, 1)), (-4, (0, 1, 0, 1, 0)), (-2, (0, 1, 0, 1, 1)), (1, (0, 1, 1, -1, -1)), (-2, (0, 1, 1, -1, 0)), (-2, (0, 1, 1, 0, -1)), (-4, (0, 1, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S2_13456789 : detFuel 8 OuterDet5M [1, 3, 4, 5, 6, 7, 8, 9] 2 = OuterDet5S2_13456789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 7 OuterDet5M [3, 4, 5, 6, 7, 8, 9] 3)) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 OuterDet5M [1, 3, 4, 5, 7, 8, 9] 3)) ([])) = OuterDet5S2_13456789Val
  rw [OuterDet5S3_3456789, OuterDet5S3_1345789]
  all_goals rfl

def OuterDet5S2_23456789Val : UPoly := [(0, [(1, (0, 0, 0, 0, 0))]), (1, [(20, (0, 0, 0, 0, 0))]), (2, [(163, (0, 0, 0, 0, 0))]), (3, [(1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (1, (0, 0, 0, 0, -1)), (701, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 1)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0))]), (4, [(11, (0, 0, -1, 0, 0)), (10, (0, 0, 0, -1, 0)), (11, (0, 0, 0, 0, -1)), (1718, (0, 0, 0, 0, 0)), (11, (0, 0, 0, 0, 1)), (10, (0, 0, 0, 1, 0)), (11, (0, 0, 1, 0, 0))]), (5, [(44, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 0, 1)), (1, (0, 0, -1, 1, 0)), (1, (0, 0, 0, -1, -1)), (37, (0, 0, 0, -1, 0)), (44, (0, 0, 0, 0, -1)), (2412, (0, 0, 0, 0, 0)), (44, (0, 0, 0, 0, 1)), (37, (0, 0, 0, 1, 0)), (1, (0, 0, 0, 1, 1)), (1, (0, 0, 1, -1, 0)), (1, (0, 0, 1, 0, -1)), (44, (0, 0, 1, 0, 0))]), (6, [(78, (0, 0, -1, 0, 0)), (7, (0, 0, -1, 0, 1)), (6, (0, 0, -1, 1, 0)), (-1, (0, 0, -1, 1, 1)), (6, (0, 0, 0, -1, -1)), (62, (0, 0, 0, -1, 0)), (78, (0, 0, 0, 0, -1)), (1845, (0, 0, 0, 0, 0)), (78, (0, 0, 0, 0, 1)), (62, (0, 0, 0, 1, 0)), (6, (0, 0, 0, 1, 1)), (-1, (0, 0, 1, -1, -1)), (6, (0, 0, 1, -1, 0)), (7, (0, 0, 1, 0, -1)), (78, (0, 0, 1, 0, 0))]), (7, [(59, (0, 0, -1, 0, 0)), (14, (0, 0, -1, 0, 1)), (11, (0, 0, -1, 1, 0)), (-4, (0, 0, -1, 1, 1)), (11, (0, 0, 0, -1, -1)), (46, (0, 0, 0, -1, 0)), (59, (0, 0, 0, 0, -1)), (677, (0, 0, 0, 0, 0)), (59, (0, 0, 0, 0, 1)), (46, (0, 0, 0, 1, 0)), (11, (0, 0, 0, 1, 1)), (-4, (0, 0, 1, -1, -1)), (11, (0, 0, 1, -1, 0)), (14, (0, 0, 1, 0, -1)), (59, (0, 0, 1, 0, 0))]), (8, [(15, (0, 0, -1, 0, 0)), (7, (0, 0, -1, 0, 1)), (6, (0, 0, -1, 1, 0)), (-3, (0, 0, -1, 1, 1)), (6, (0, 0, 0, -1, -1)), (12, (0, 0, 0, -1, 0)), (15, (0, 0, 0, 0, -1)), (85, (0, 0, 0, 0, 0)), (15, (0, 0, 0, 0, 1)), (12, (0, 0, 0, 1, 0)), (6, (0, 0, 0, 1, 1)), (-3, (0, 0, 1, -1, -1)), (6, (0, 0, 1, -1, 0)), (7, (0, 0, 1, 0, -1)), (15, (0, 0, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S2_23456789 : detFuel 8 OuterDet5M [2, 3, 4, 5, 6, 7, 8, 9] 2 = OuterDet5S2_23456789Val := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 7 OuterDet5M [3, 4, 5, 6, 7, 8, 9] 3)) (addUP (mulEntry (Entry.off (0, 1, 0, 0, 0)) (detFuel 7 OuterDet5M [2, 3, 4, 5, 7, 8, 9] 3)) ([])) = OuterDet5S2_23456789Val
  rw [OuterDet5S3_3456789, OuterDet5S3_2345789]
  all_goals rfl

def OuterDet5S1_012346789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(-1, (-1, 0, 0, 0, 0)), (19, (0, 0, 0, 0, 0))]), (3, [(-16, (-1, 0, 0, 0, 0)), (147, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 1, 0))]), (4, [(-1, (-1, -1, 0, 0, 0)), (-100, (-1, 0, 0, 0, 0)), (1, (0, -1, 0, 0, 0)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, 0, -1)), (598, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 1)), (13, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0)), (1, (0, 1, 0, 0, 0))]), (5, [(-13, (-1, -1, 0, 0, 0)), (-1, (-1, 0, -1, 0, 0)), (-1, (-1, 0, 0, 0, -1)), (-313, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 1, 0, 0)), (12, (0, -1, 0, 0, 0)), (11, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 1, 0)), (10, (0, 0, 0, 0, -1)), (1377, (0, 0, 0, 0, 0)), (10, (0, 0, 0, 0, 1)), (65, (0, 0, 0, 1, 0)), (1, (0, 0, 0, 1, 1)), (11, (0, 0, 1, 0, 0)), (12, (0, 1, 0, 0, 0))]), (6, [(-60, (-1, -1, 0, 0, 0)), (-7, (-1, 0, -1, 0, 0)), (-7, (-1, 0, 0, 0, -1)), (-519, (-1, 0, 0, 0, 0)), (-7, (-1, 0, 0, 0, 1)), (-7, (-1, 0, 1, 0, 0)), (50, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 1, 0)), (44, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 0, 1)), (9, (0, 0, -1, 1, 0)), (-1, (0, 0, -1, 1, 1)), (35, (0, 0, 0, 0, -1)), (1797, (0, 0, 0, 0, 0)), (35, (0, 0, 0, 0, 1)), (157, (0, 0, 0, 1, 0)), (9, (0, 0, 0, 1, 1)), (1, (0, 0, 1, 0, -1)), (44, (0, 0, 1, 0, 0)), (50, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 1, 0))]), (7, [(-1, (-1, -1, -1, 0, 0)), (-1, (-1, -1, 0, 0, -1)), (-120, (-1, -1, 0, 0, 0)), (-1, (-1, -1, 0, 0, 1)), (-1, (-1, -1, 1, 0, 0)), (-16, (-1, 0, -1, 0, 0)), (-1, (-1, 0, -1, 0, 1)), (-16, (-1, 0, 0, 0, -1)), (-442, (-1, 0, 0, 0, 0)), (-16, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 1, 0, -1)), (-16, (-1, 0, 1, 0, 0)), (1, (0, -1, -1, 0, 0)), (1, (0, -1, 0, 0, -1)), (87, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 0, 1)), (6, (0, -1, 0, 1, 0)), (1, (0, -1, 1, 0, 0)), (78, (0, 0, -1, 0, 0)), (7, (0, 0, -1, 0, 1)), (27, (0, 0, -1, 1, 0)), (-7, (0, 0, -1, 1, 1)), (51, (0, 0, 0, 0, -1)), (1259, (0, 0, 0, 0, 0)), (51, (0, 0, 0, 0, 1)), (188, (0, 0, 0, 1, 0)), (27, (0, 0, 0, 1, 1)), (7, (0, 0, 1, 0, -1)), (78, (0, 0, 1, 0, 0)), (1, (0, 1, -1, 0, 0)), (1, (0, 1, 0, 0, -1)), (87, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 0, 1)), (6, (0, 1, 0, 1, 0)), (1, (0, 1, 1, 0, 0))]), (8, [(-4, (-1, -1, -1, 0, 0)), (-4, (-1, -1, 0, 0, -1)), (-99, (-1, -1, 0, 0, 0)), (-4, (-1, -1, 0, 0, 1)), (-4, (-1, -1, 1, 0, 0)), (-13, (-1, 0, -1, 0, 0)), (-3, (-1, 0, -1, 0, 1)), (-13, (-1, 0, 0, 0, -1)), (-174, (-1, 0, 0, 0, 0)), (-13, (-1, 0, 0, 0, 1)), (-3, (-1, 0, 1, 0, -1)), (-13, (-1, 0, 1, 0, 0)), (4, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 1, 0)), (3, (0, -1, 0, 0, -1)), (58, (0, -1, 0, 0, 0)), (3, (0, -1, 0, 0, 1)), (10, (0, -1, 0, 1, 0)), (1, (0, -1, 0, 1, 1)), (4, (0, -1, 1, 0, 0)), (59, (0, 0, -1, 0, 0)), (13, (0, 0, -1, 0, 1)), (31, (0, 0, -1, 1, 0)), (-13, (0, 0, -1, 1, 1)), (28, (0, 0, 0, 0, -1)), (420, (0, 0, 0, 0, 0)), (28, (0, 0, 0, 0, 1)), (102, (0, 0, 0, 1, 0)), (31, (0, 0, 0, 1, 1)), (13, (0, 0, 1, 0, -1)), (59, (0, 0, 1, 0, 0)), (4, (0, 1, -1, 0, 0)), (1, (0, 1, -1, 1, 0)), (3, (0, 1, 0, 0, -1)), (58, (0, 1, 0, 0, 0)), (3, (0, 1, 0, 0, 1)), (10, (0, 1, 0, 1, 0)), (1, (0, 1, 0, 1, 1)), (4, (0, 1, 1, 0, 0))]), (9, [(-3, (-1, -1, -1, 0, 0)), (-1, (-1, -1, -1, 0, 1)), (-3, (-1, -1, 0, 0, -1)), (-25, (-1, -1, 0, 0, 0)), (-3, (-1, -1, 0, 0, 1)), (-1, (-1, -1, 1, 0, -1)), (-3, (-1, -1, 1, 0, 0)), (-3, (-1, 0, -1, 0, 0)), (-1, (-1, 0, -1, 0, 1)), (-3, (-1, 0, 0, 0, -1)), (-25, (-1, 0, 0, 0, 0)), (-3, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 1, 0, -1)), (-3, (-1, 0, 1, 0, 0)), (3, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 0, 1)), (2, (0, -1, -1, 1, 0)), (-1, (0, -1, -1, 1, 1)), (1, (0, -1, 0, 0, -1)), (10, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 0, 1)), (4, (0, -1, 0, 1, 0)), (2, (0, -1, 0, 1, 1)), (1, (0, -1, 1, 0, -1)), (3, (0, -1, 1, 0, 0)), (15, (0, 0, -1, 0, 0)), (5, (0, 0, -1, 0, 1)), (10, (0, 0, -1, 1, 0)), (-5, (0, 0, -1, 1, 1)), (5, (0, 0, 0, 0, -1)), (50, (0, 0, 0, 0, 0)), (5, (0, 0, 0, 0, 1)), (20, (0, 0, 0, 1, 0)), (10, (0, 0, 0, 1, 1)), (5, (0, 0, 1, 0, -1)), (15, (0, 0, 1, 0, 0)), (3, (0, 1, -1, 0, 0)), (1, (0, 1, -1, 0, 1)), (2, (0, 1, -1, 1, 0)), (-1, (0, 1, -1, 1, 1)), (1, (0, 1, 0, 0, -1)), (10, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 0, 1)), (4, (0, 1, 0, 1, 0)), (2, (0, 1, 0, 1, 1)), (1, (0, 1, 1, 0, -1)), (3, (0, 1, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S1_012346789 : detFuel 9 OuterDet5M [0, 1, 2, 3, 4, 6, 7, 8, 9] 1 = OuterDet5S1_012346789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet5M [1, 2, 3, 4, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 8 OuterDet5M [0, 2, 3, 4, 6, 7, 8, 9] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet5M [0, 1, 3, 4, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet5M [0, 1, 2, 3, 4, 7, 8, 9] 2))) ([])))) = OuterDet5S1_012346789Val
  rw [OuterDet5S2_12346789, OuterDet5S2_02346789, OuterDet5S2_01346789, OuterDet5S2_01234789]
  all_goals rfl

def OuterDet5S1_012356789Val : UPoly := [(1, [(-1, (0, 0, 0, 0, 0))]), (2, [(-19, (0, 0, 0, 0, 0))]), (3, [(-1, (-1, 0, 0, 0, 0)), (-1, (0, 0, 0, -1, 0)), (-147, (0, 0, 0, 0, 0))]), (4, [(1, (-1, 0, 0, -1, 0)), (-13, (-1, 0, 0, 0, 0)), (-1, (0, -1, 0, 0, 0)), (-13, (0, 0, 0, -1, 0)), (-1, (0, 0, 0, 0, -1)), (-598, (0, 0, 0, 0, 0)), (-1, (0, 0, 0, 0, 1)), (-1, (0, 1, 0, 0, 0))]), (5, [(-1, (-1, -1, 0, 0, 0)), (9, (-1, 0, 0, -1, 0)), (-64, (-1, 0, 0, 0, 0)), (-11, (0, -1, 0, 0, 0)), (-1, (0, 0, 0, -1, -1)), (-65, (0, 0, 0, -1, 0)), (-11, (0, 0, 0, 0, -1)), (-1379, (0, 0, 0, 0, 0)), (-11, (0, 0, 0, 0, 1)), (-1, (0, 0, 1, -1, 0)), (-11, (0, 1, 0, 0, 0))]), (6, [(1, (-1, -1, 0, -1, 0)), (-10, (-1, -1, 0, 0, 0)), (1, (-1, 0, 0, -1, -1)), (29, (-1, 0, 0, -1, 0)), (-1, (-1, 0, 0, 0, -1)), (-150, (-1, 0, 0, 0, 0)), (-1, (-1, 0, 0, 0, 1)), (1, (-1, 0, 1, -1, 0)), (-1, (0, -1, 0, -1, 0)), (-42, (0, -1, 0, 0, 0)), (-9, (0, 0, 0, -1, -1)), (-157, (0, 0, 0, -1, 0)), (-43, (0, 0, 0, 0, -1)), (-1810, (0, 0, 0, 0, 0)), (-43, (0, 0, 0, 0, 1)), (1, (0, 0, 1, -1, -1)), (-9, (0, 0, 1, -1, 0)), (-1, (0, 1, 0, -1, 0)), (-42, (0, 1, 0, 0, 0))]), (7, [(6, (-1, -1, 0, -1, 0)), (-33, (-1, -1, 0, 0, 0)), (5, (-1, 0, 0, -1, -1)), (40, (-1, 0, 0, -1, 0)), (-5, (-1, 0, 0, 0, -1)), (-171, (-1, 0, 0, 0, 0)), (-5, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 1, -1, -1)), (5, (-1, 0, 1, -1, 0)), (-6, (0, -1, 0, -1, 0)), (-1, (0, -1, 0, 0, -1)), (-67, (0, -1, 0, 0, 0)), (-1, (0, -1, 0, 0, 1)), (-27, (0, 0, 0, -1, -1)), (-188, (0, 0, 0, -1, 0)), (-74, (0, 0, 0, 0, -1)), (-1284, (0, 0, 0, 0, 0)), (-74, (0, 0, 0, 0, 1)), (7, (0, 0, 1, -1, -1)), (-27, (0, 0, 1, -1, 0)), (-6, (0, 1, 0, -1, 0)), (-1, (0, 1, 0, 0, -1)), (-67, (0, 1, 0, 0, 0)), (-1, (0, 1, 0, 0, 1))]), (8, [(1, (-1, -1, 0, -1, -1)), (10, (-1, -1, 0, -1, 0)), (-1, (-1, -1, 0, 0, -1)), (-41, (-1, -1, 0, 0, 0)), (-1, (-1, -1, 0, 0, 1)), (1, (-1, -1, 1, -1, 0)), (7, (-1, 0, 0, -1, -1)), (22, (-1, 0, 0, -1, 0)), (-7, (-1, 0, 0, 0, -1)), (-86, (-1, 0, 0, 0, 0)), (-7, (-1, 0, 0, 0, 1)), (-3, (-1, 0, 1, -1, -1)), (7, (-1, 0, 1, -1, 0)), (-1, (0, -1, 0, -1, -1)), (-10, (0, -1, 0, -1, 0)), (-3, (0, -1, 0, 0, -1)), (-42, (0, -1, 0, 0, 0)), (-3, (0, -1, 0, 0, 1)), (-1, (0, -1, 1, -1, 0)), (-31, (0, 0, 0, -1, -1)), (-102, (0, 0, 0, -1, 0)), (-54, (0, 0, 0, 0, -1)), (-432, (0, 0, 0, 0, 0)), (-54, (0, 0, 0, 0, 1)), (13, (0, 0, 1, -1, -1)), (-31, (0, 0, 1, -1, 0)), (-1, (0, 1, 0, -1, -1)), (-10, (0, 1, 0, -1, 0)), (-3, (0, 1, 0, 0, -1)), (-42, (0, 1, 0, 0, 0)), (-3, (0, 1, 0, 0, 1)), (-1, (0, 1, 1, -1, 0))]), (9, [(2, (-1, -1, 0, -1, -1)), (4, (-1, -1, 0, -1, 0)), (-2, (-1, -1, 0, 0, -1)), (-15, (-1, -1, 0, 0, 0)), (-2, (-1, -1, 0, 0, 1)), (-1, (-1, -1, 1, -1, -1)), (2, (-1, -1, 1, -1, 0)), (2, (-1, 0, 0, -1, -1)), (4, (-1, 0, 0, -1, 0)), (-2, (-1, 0, 0, 0, -1)), (-15, (-1, 0, 0, 0, 0)), (-2, (-1, 0, 0, 0, 1)), (-1, (-1, 0, 1, -1, -1)), (2, (-1, 0, 1, -1, 0)), (-2, (0, -1, 0, -1, -1)), (-4, (0, -1, 0, -1, 0)), (-2, (0, -1, 0, 0, -1)), (-7, (0, -1, 0, 0, 0)), (-2, (0, -1, 0, 0, 1)), (1, (0, -1, 1, -1, -1)), (-2, (0, -1, 1, -1, 0)), (-10, (0, 0, 0, -1, -1)), (-20, (0, 0, 0, -1, 0)), (-12, (0, 0, 0, 0, -1)), (-50, (0, 0, 0, 0, 0)), (-12, (0, 0, 0, 0, 1)), (5, (0, 0, 1, -1, -1)), (-10, (0, 0, 1, -1, 0)), (-2, (0, 1, 0, -1, -1)), (-4, (0, 1, 0, -1, 0)), (-2, (0, 1, 0, 0, -1)), (-7, (0, 1, 0, 0, 0)), (-2, (0, 1, 0, 0, 1)), (1, (0, 1, 1, -1, -1)), (-2, (0, 1, 1, -1, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S1_012356789 : detFuel 9 OuterDet5M [0, 1, 2, 3, 5, 6, 7, 8, 9] 1 = OuterDet5S1_012356789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet5M [1, 2, 3, 5, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 8 OuterDet5M [0, 2, 3, 5, 6, 7, 8, 9] 2))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet5M [0, 1, 3, 5, 6, 7, 8, 9] 2)) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0)) (detFuel 8 OuterDet5M [0, 1, 2, 3, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet5M [0, 1, 2, 3, 5, 7, 8, 9] 2))) ([]))))) = OuterDet5S1_012356789Val
  rw [OuterDet5S2_12356789, OuterDet5S2_02356789, OuterDet5S2_01356789, OuterDet5S2_01236789, OuterDet5S2_01235789]
  all_goals rfl

def OuterDet5S1_023456789Val : UPoly := [(1, [(1, (0, 0, 0, 0, 0))]), (2, [(20, (0, 0, 0, 0, 0)), (-1, (1, 0, 0, 0, 0))]), (3, [(163, (0, 0, 0, 0, 0)), (-15, (1, 0, 0, 0, 0))]), (4, [(1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (1, (0, 0, 0, 0, -1)), (701, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 1)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0)), (-87, (1, 0, 0, 0, 0)), (-1, (1, 0, 0, 1, 0)), (-1, (1, 1, 0, 0, 0))]), (5, [(11, (0, 0, -1, 0, 0)), (10, (0, 0, 0, -1, 0)), (11, (0, 0, 0, 0, -1)), (1718, (0, 0, 0, 0, 0)), (11, (0, 0, 0, 0, 1)), (10, (0, 0, 0, 1, 0)), (11, (0, 0, 1, 0, 0)), (-1, (1, 0, -1, 0, 0)), (-1, (1, 0, 0, 0, -1)), (-249, (1, 0, 0, 0, 0)), (-1, (1, 0, 0, 0, 1)), (-9, (1, 0, 0, 1, 0)), (-1, (1, 0, 1, 0, 0)), (-12, (1, 1, 0, 0, 0))]), (6, [(44, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 0, 1)), (1, (0, 0, -1, 1, 0)), (1, (0, 0, 0, -1, -1)), (37, (0, 0, 0, -1, 0)), (44, (0, 0, 0, 0, -1)), (2412, (0, 0, 0, 0, 0)), (44, (0, 0, 0, 0, 1)), (37, (0, 0, 0, 1, 0)), (1, (0, 0, 0, 1, 1)), (1, (0, 0, 1, -1, 0)), (1, (0, 0, 1, 0, -1)), (44, (0, 0, 1, 0, 0)), (-7, (1, 0, -1, 0, 0)), (-1, (1, 0, -1, 1, 0)), (-6, (1, 0, 0, 0, -1)), (-369, (1, 0, 0, 0, 0)), (-6, (1, 0, 0, 0, 1)), (-29, (1, 0, 0, 1, 0)), (-1, (1, 0, 0, 1, 1)), (-7, (1, 0, 1, 0, 0)), (-50, (1, 1, 0, 0, 0)), (-1, (1, 1, 0, 1, 0))]), (7, [(78, (0, 0, -1, 0, 0)), (7, (0, 0, -1, 0, 1)), (6, (0, 0, -1, 1, 0)), (-1, (0, 0, -1, 1, 1)), (6, (0, 0, 0, -1, -1)), (62, (0, 0, 0, -1, 0)), (78, (0, 0, 0, 0, -1)), (1845, (0, 0, 0, 0, 0)), (78, (0, 0, 0, 0, 1)), (62, (0, 0, 0, 1, 0)), (6, (0, 0, 0, 1, 1)), (-1, (0, 0, 1, -1, -1)), (6, (0, 0, 1, -1, 0)), (7, (0, 0, 1, 0, -1)), (78, (0, 0, 1, 0, 0)), (-16, (1, 0, -1, 0, 0)), (-1, (1, 0, -1, 0, 1)), (-5, (1, 0, -1, 1, 0)), (1, (1, 0, -1, 1, 1)), (-11, (1, 0, 0, 0, -1)), (-271, (1, 0, 0, 0, 0)), (-11, (1, 0, 0, 0, 1)), (-40, (1, 0, 0, 1, 0)), (-5, (1, 0, 0, 1, 1)), (-1, (1, 0, 1, 0, -1)), (-16, (1, 0, 1, 0, 0)), (-1, (1, 1, -1, 0, 0)), (-1, (1, 1, 0, 0, -1)), (-87, (1, 1, 0, 0, 0)), (-1, (1, 1, 0, 0, 1)), (-6, (1, 1, 0, 1, 0)), (-1, (1, 1, 1, 0, 0))]), (8, [(59, (0, 0, -1, 0, 0)), (14, (0, 0, -1, 0, 1)), (11, (0, 0, -1, 1, 0)), (-4, (0, 0, -1, 1, 1)), (11, (0, 0, 0, -1, -1)), (46, (0, 0, 0, -1, 0)), (59, (0, 0, 0, 0, -1)), (677, (0, 0, 0, 0, 0)), (59, (0, 0, 0, 0, 1)), (46, (0, 0, 0, 1, 0)), (11, (0, 0, 0, 1, 1)), (-4, (0, 0, 1, -1, -1)), (11, (0, 0, 1, -1, 0)), (14, (0, 0, 1, 0, -1)), (59, (0, 0, 1, 0, 0)), (-13, (1, 0, -1, 0, 0)), (-3, (1, 0, -1, 0, 1)), (-7, (1, 0, -1, 1, 0)), (3, (1, 0, -1, 1, 1)), (-6, (1, 0, 0, 0, -1)), (-88, (1, 0, 0, 0, 0)), (-6, (1, 0, 0, 0, 1)), (-22, (1, 0, 0, 1, 0)), (-7, (1, 0, 0, 1, 1)), (-3, (1, 0, 1, 0, -1)), (-13, (1, 0, 1, 0, 0)), (-4, (1, 1, -1, 0, 0)), (-1, (1, 1, -1, 1, 0)), (-3, (1, 1, 0, 0, -1)), (-58, (1, 1, 0, 0, 0)), (-3, (1, 1, 0, 0, 1)), (-10, (1, 1, 0, 1, 0)), (-1, (1, 1, 0, 1, 1)), (-4, (1, 1, 1, 0, 0))]), (9, [(15, (0, 0, -1, 0, 0)), (7, (0, 0, -1, 0, 1)), (6, (0, 0, -1, 1, 0)), (-3, (0, 0, -1, 1, 1)), (6, (0, 0, 0, -1, -1)), (12, (0, 0, 0, -1, 0)), (15, (0, 0, 0, 0, -1)), (85, (0, 0, 0, 0, 0)), (15, (0, 0, 0, 0, 1)), (12, (0, 0, 0, 1, 0)), (6, (0, 0, 0, 1, 1)), (-3, (0, 0, 1, -1, -1)), (6, (0, 0, 1, -1, 0)), (7, (0, 0, 1, 0, -1)), (15, (0, 0, 1, 0, 0)), (-3, (1, 0, -1, 0, 0)), (-1, (1, 0, -1, 0, 1)), (-2, (1, 0, -1, 1, 0)), (1, (1, 0, -1, 1, 1)), (-1, (1, 0, 0, 0, -1)), (-10, (1, 0, 0, 0, 0)), (-1, (1, 0, 0, 0, 1)), (-4, (1, 0, 0, 1, 0)), (-2, (1, 0, 0, 1, 1)), (-1, (1, 0, 1, 0, -1)), (-3, (1, 0, 1, 0, 0)), (-3, (1, 1, -1, 0, 0)), (-1, (1, 1, -1, 0, 1)), (-2, (1, 1, -1, 1, 0)), (1, (1, 1, -1, 1, 1)), (-1, (1, 1, 0, 0, -1)), (-10, (1, 1, 0, 0, 0)), (-1, (1, 1, 0, 0, 1)), (-4, (1, 1, 0, 1, 0)), (-2, (1, 1, 0, 1, 1)), (-1, (1, 1, 1, 0, -1)), (-3, (1, 1, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S1_023456789 : detFuel 9 OuterDet5M [0, 2, 3, 4, 5, 6, 7, 8, 9] 1 = OuterDet5S1_023456789Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet5M [2, 3, 4, 5, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet5M [0, 3, 4, 5, 6, 7, 8, 9] 2))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0)) (detFuel 8 OuterDet5M [0, 2, 3, 4, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet5M [0, 2, 3, 4, 5, 7, 8, 9] 2))) ([])))) = OuterDet5S1_023456789Val
  rw [OuterDet5S2_23456789, OuterDet5S2_03456789, OuterDet5S2_02346789, OuterDet5S2_02345789]
  all_goals rfl

def OuterDet5S1_123456789Val : UPoly := [(0, [(1, (0, 0, 0, 0, 0))]), (1, [(23, (0, 0, 0, 0, 0))]), (2, [(220, (0, 0, 0, 0, 0))]), (3, [(1, (0, -1, 0, 0, 0)), (1, (0, 0, -1, 0, 0)), (1, (0, 0, 0, -1, 0)), (1, (0, 0, 0, 0, -1)), (1139, (0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 1)), (1, (0, 0, 0, 1, 0)), (1, (0, 0, 1, 0, 0)), (1, (0, 1, 0, 0, 0))]), (4, [(15, (0, -1, 0, 0, 0)), (14, (0, 0, -1, 0, 0)), (13, (0, 0, 0, -1, 0)), (14, (0, 0, 0, 0, -1)), (3479, (0, 0, 0, 0, 0)), (14, (0, 0, 0, 0, 1)), (13, (0, 0, 0, 1, 0)), (14, (0, 0, 1, 0, 0)), (15, (0, 1, 0, 0, 0))]), (5, [(84, (0, -1, 0, 0, 0)), (74, (0, 0, -1, 0, 0)), (1, (0, 0, -1, 0, 1)), (1, (0, 0, -1, 1, 0)), (1, (0, 0, 0, -1, -1)), (65, (0, 0, 0, -1, 0)), (74, (0, 0, 0, 0, -1)), (6404, (0, 0, 0, 0, 0)), (74, (0, 0, 0, 0, 1)), (65, (0, 0, 0, 1, 0)), (1, (0, 0, 0, 1, 1)), (1, (0, 0, 1, -1, 0)), (1, (0, 0, 1, 0, -1)), (74, (0, 0, 1, 0, 0)), (84, (0, 1, 0, 0, 0))]), (6, [(1, (0, -1, -1, 0, 0)), (1, (0, -1, 0, -1, 0)), (1, (0, -1, 0, 0, -1)), (220, (0, -1, 0, 0, 0)), (1, (0, -1, 0, 0, 1)), (1, (0, -1, 0, 1, 0)), (1, (0, -1, 1, 0, 0)), (186, (0, 0, -1, 0, 0)), (10, (0, 0, -1, 0, 1)), (9, (0, 0, -1, 1, 0)), (-1, (0, 0, -1, 1, 1)), (9, (0, 0, 0, -1, -1)), (157, (0, 0, 0, -1, 0)), (186, (0, 0, 0, 0, -1)), (6956, (0, 0, 0, 0, 0)), (186, (0, 0, 0, 0, 1)), (157, (0, 0, 0, 1, 0)), (9, (0, 0, 0, 1, 1)), (-1, (0, 0, 1, -1, -1)), (9, (0, 0, 1, -1, 0)), (10, (0, 0, 1, 0, -1)), (186, (0, 0, 1, 0, 0)), (1, (0, 1, -1, 0, 0)), (1, (0, 1, 0, -1, 0)), (1, (0, 1, 0, 0, -1)), (220, (0, 1, 0, 0, 0)), (1, (0, 1, 0, 0, 1)), (1, (0, 1, 0, 1, 0)), (1, (0, 1, 1, 0, 0))]), (7, [(6, (0, -1, -1, 0, 0)), (6, (0, -1, 0, -1, 0)), (6, (0, -1, 0, 0, -1)), (273, (0, -1, 0, 0, 0)), (6, (0, -1, 0, 0, 1)), (6, (0, -1, 0, 1, 0)), (6, (0, -1, 1, 0, 0)), (228, (0, 0, -1, 0, 0)), (32, (0, 0, -1, 0, 1)), (27, (0, 0, -1, 1, 0)), (-7, (0, 0, -1, 1, 1)), (27, (0, 0, 0, -1, -1)), (188, (0, 0, 0, -1, 0)), (228, (0, 0, 0, 0, -1)), (4177, (0, 0, 0, 0, 0)), (228, (0, 0, 0, 0, 1)), (188, (0, 0, 0, 1, 0)), (27, (0, 0, 0, 1, 1)), (-7, (0, 0, 1, -1, -1)), (27, (0, 0, 1, -1, 0)), (32, (0, 0, 1, 0, -1)), (228, (0, 0, 1, 0, 0)), (6, (0, 1, -1, 0, 0)), (6, (0, 1, 0, -1, 0)), (6, (0, 1, 0, 0, -1)), (273, (0, 1, 0, 0, 0)), (6, (0, 1, 0, 0, 1)), (6, (0, 1, 0, 1, 0)), (6, (0, 1, 1, 0, 0))]), (8, [(10, (0, -1, -1, 0, 0)), (1, (0, -1, -1, 0, 1)), (1, (0, -1, -1, 1, 0)), (1, (0, -1, 0, -1, -1)), (10, (0, -1, 0, -1, 0)), (10, (0, -1, 0, 0, -1)), (141, (0, -1, 0, 0, 0)), (10, (0, -1, 0, 0, 1)), (10, (0, -1, 0, 1, 0)), (1, (0, -1, 0, 1, 1)), (1, (0, -1, 1, -1, 0)), (1, (0, -1, 1, 0, -1)), (10, (0, -1, 1, 0, 0)), (124, (0, 0, -1, 0, 0)), (37, (0, 0, -1, 0, 1)), (31, (0, 0, -1, 1, 0)), (-13, (0, 0, -1, 1, 1)), (31, (0, 0, 0, -1, -1)), (102, (0, 0, 0, -1, 0)), (124, (0, 0, 0, 0, -1)), (1214, (0, 0, 0, 0, 0)), (124, (0, 0, 0, 0, 1)), (102, (0, 0, 0, 1, 0)), (31, (0, 0, 0, 1, 1)), (-13, (0, 0, 1, -1, -1)), (31, (0, 0, 1, -1, 0)), (37, (0, 0, 1, 0, -1)), (124, (0, 0, 1, 0, 0)), (10, (0, 1, -1, 0, 0)), (1, (0, 1, -1, 0, 1)), (1, (0, 1, -1, 1, 0)), (1, (0, 1, 0, -1, -1)), (10, (0, 1, 0, -1, 0)), (10, (0, 1, 0, 0, -1)), (141, (0, 1, 0, 0, 0)), (10, (0, 1, 0, 0, 1)), (10, (0, 1, 0, 1, 0)), (1, (0, 1, 0, 1, 1)), (1, (0, 1, 1, -1, 0)), (1, (0, 1, 1, 0, -1)), (10, (0, 1, 1, 0, 0))]), (9, [(4, (0, -1, -1, 0, 0)), (2, (0, -1, -1, 0, 1)), (2, (0, -1, -1, 1, 0)), (-1, (0, -1, -1, 1, 1)), (2, (0, -1, 0, -1, -1)), (4, (0, -1, 0, -1, 0)), (4, (0, -1, 0, 0, -1)), (20, (0, -1, 0, 0, 0)), (4, (0, -1, 0, 0, 1)), (4, (0, -1, 0, 1, 0)), (2, (0, -1, 0, 1, 1)), (-1, (0, -1, 1, -1, -1)), (2, (0, -1, 1, -1, 0)), (2, (0, -1, 1, 0, -1)), (4, (0, -1, 1, 0, 0)), (23, (0, 0, -1, 0, 0)), (11, (0, 0, -1, 0, 1)), (10, (0, 0, -1, 1, 0)), (-5, (0, 0, -1, 1, 1)), (10, (0, 0, 0, -1, -1)), (20, (0, 0, 0, -1, 0)), (23, (0, 0, 0, 0, -1)), (125, (0, 0, 0, 0, 0)), (23, (0, 0, 0, 0, 1)), (20, (0, 0, 0, 1, 0)), (10, (0, 0, 0, 1, 1)), (-5, (0, 0, 1, -1, -1)), (10, (0, 0, 1, -1, 0)), (11, (0, 0, 1, 0, -1)), (23, (0, 0, 1, 0, 0)), (4, (0, 1, -1, 0, 0)), (2, (0, 1, -1, 0, 1)), (2, (0, 1, -1, 1, 0)), (-1, (0, 1, -1, 1, 1)), (2, (0, 1, 0, -1, -1)), (4, (0, 1, 0, -1, 0)), (4, (0, 1, 0, 0, -1)), (20, (0, 1, 0, 0, 0)), (4, (0, 1, 0, 0, 1)), (4, (0, 1, 0, 1, 0)), (2, (0, 1, 0, 1, 1)), (-1, (0, 1, 1, -1, -1)), (2, (0, 1, 1, -1, 0)), (2, (0, 1, 1, 0, -1)), (4, (0, 1, 1, 0, 0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S1_123456789 : detFuel 9 OuterDet5M [1, 2, 3, 4, 5, 6, 7, 8, 9] 1 = OuterDet5S1_123456789Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 8 OuterDet5M [2, 3, 4, 5, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet5M [1, 3, 4, 5, 6, 7, 8, 9] 2))) (addUP (mulEntry (Entry.off (1, 0, 0, 0, 0)) (detFuel 8 OuterDet5M [1, 2, 3, 4, 6, 7, 8, 9] 2)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 8 OuterDet5M [1, 2, 3, 4, 5, 7, 8, 9] 2))) ([])))) = OuterDet5S1_123456789Val
  rw [OuterDet5S2_23456789, OuterDet5S2_13456789, OuterDet5S2_12346789, OuterDet5S2_12345789]
  all_goals rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma OuterDet5S0_0123456789 : detFuel 10 OuterDet5M [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] 0 = OuterDet5UP := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 9 OuterDet5M [1, 2, 3, 4, 5, 6, 7, 8, 9] 1)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 9 OuterDet5M [0, 2, 3, 4, 5, 6, 7, 8, 9] 1))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 9 OuterDet5M [0, 1, 2, 3, 5, 6, 7, 8, 9] 1)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0)) (detFuel 9 OuterDet5M [0, 1, 2, 3, 4, 6, 7, 8, 9] 1))) ([])))) = OuterDet5UP
  rw [OuterDet5S1_123456789, OuterDet5S1_023456789, OuterDet5S1_012356789, OuterDet5S1_012346789]
  all_goals rfl

lemma OuterDet5Eq : detFuel 10 OuterDet5M (List.finRange 10) 0 = OuterDet5UP :=
  OuterDet5S0_0123456789

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped BigOperators Matrix ComplexConjugate

local instance instDecEdgeOuter0 (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Decidable (IsEdge H u v) := by
  unfold IsEdge; infer_instance

def Outer0H : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0)}

def Outer0L : Fin 10 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, -1, false)
  | ⟨1, _⟩ => (-1, 0, false)
  | ⟨2, _⟩ => (-1, 1, false)
  | ⟨3, _⟩ => (-1, 2, false)
  | ⟨4, _⟩ => (-1, 3, false)
  | ⟨5, _⟩ => (0, -1, false)
  | ⟨6, _⟩ => (0, 0, false)
  | ⟨7, _⟩ => (0, 1, false)
  | ⟨8, _⟩ => (0, 2, false)
  | ⟨9, _⟩ => (1, -1, false)
def Outer0R : Fin 11 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, 0, true)
  | ⟨1, _⟩ => (-1, 1, true)
  | ⟨2, _⟩ => (-1, 2, true)
  | ⟨3, _⟩ => (-1, 3, true)
  | ⟨4, _⟩ => (0, -1, true)
  | ⟨5, _⟩ => (0, 0, true)
  | ⟨6, _⟩ => (0, 1, true)
  | ⟨7, _⟩ => (0, 2, true)
  | ⟨8, _⟩ => (0, 3, true)
  | ⟨9, _⟩ => (1, -1, true)
  | ⟨10, _⟩ => (1, 0, true)
def Outer0V : Fin 10 ⊕ Fin 11 → ℤ × ℤ × Bool
  | Sum.inl i => Outer0L i
  | Sum.inr j => Outer0R j

def Outer0Code (v : ℤ × ℤ × Bool) : Fin 10 ⊕ Fin 11 :=
  if v = (-1, -1, false) then Sum.inl 0 else
  if v = (-1, 0, false) then Sum.inl 1 else
  if v = (-1, 1, false) then Sum.inl 2 else
  if v = (-1, 2, false) then Sum.inl 3 else
  if v = (-1, 3, false) then Sum.inl 4 else
  if v = (0, -1, false) then Sum.inl 5 else
  if v = (0, 0, false) then Sum.inl 6 else
  if v = (0, 1, false) then Sum.inl 7 else
  if v = (0, 2, false) then Sum.inl 8 else
  if v = (1, -1, false) then Sum.inl 9 else
  if v = (-1, 0, true) then Sum.inr 0 else
  if v = (-1, 1, true) then Sum.inr 1 else
  if v = (-1, 2, true) then Sum.inr 2 else
  if v = (-1, 3, true) then Sum.inr 3 else
  if v = (0, -1, true) then Sum.inr 4 else
  if v = (0, 0, true) then Sum.inr 5 else
  if v = (0, 1, true) then Sum.inr 6 else
  if v = (0, 2, true) then Sum.inr 7 else
  if v = (0, 3, true) then Sum.inr 8 else
  if v = (1, -1, true) then Sum.inr 9 else
  if v = (1, 0, true) then Sum.inr 10 else
  Sum.inl 0
def Outer0Adj (i : Fin 10) (j : Fin 11) : Bool :=
  match i.val, j.val with
  | 0, 0 => true
  | 0, 4 => true
  | 1, 0 => true
  | 1, 1 => true
  | 1, 5 => true
  | 2, 1 => true
  | 2, 2 => true
  | 2, 6 => true
  | 3, 2 => true
  | 3, 3 => true
  | 3, 7 => true
  | 4, 3 => true
  | 4, 8 => true
  | 5, 4 => true
  | 5, 5 => true
  | 5, 9 => true
  | 6, 5 => true
  | 6, 6 => true
  | 6, 10 => true
  | 7, 6 => true
  | 7, 7 => true
  | 8, 7 => true
  | 8, 8 => true
  | 9, 9 => true
  | 9, 10 => true
  | _, _ => false
def Outer0Vec (i : Fin 10) (j : Fin 11) : Exp5 :=
  match i.val, j.val with
  | 5, 5 => (1, 0, 0, 0, 0)
  | 6, 6 => (0, 1, 0, 0, 0)
  | 7, 7 => (0, 0, 1, 0, 0)
  | 8, 8 => (0, 0, 0, 1, 0)
  | 9, 10 => (0, 0, 0, 0, 1)
  | _, _ => zeroVec
def Outer0M (i k : Fin 10) : Entry :=
  match i.val, k.val with
  | 0, 0 => Entry.diag 2
  | 0, 1 => Entry.off (0, 0, 0, 0, 0)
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
  | 3, 3 => Entry.diag 3
  | 3, 4 => Entry.off (0, 0, 0, 0, 0)
  | 3, 7 => Entry.off (0, 0, -1, 0, 0)
  | 3, 8 => Entry.off (0, 0, 0, 0, 0)
  | 4, 3 => Entry.off (0, 0, 0, 0, 0)
  | 4, 4 => Entry.diag 2
  | 4, 8 => Entry.off (0, 0, 0, -1, 0)
  | 5, 0 => Entry.off (0, 0, 0, 0, 0)
  | 5, 1 => Entry.off (1, 0, 0, 0, 0)
  | 5, 5 => Entry.diag 3
  | 5, 6 => Entry.off (1, 0, 0, 0, 0)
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
  | 7, 8 => Entry.off (0, 0, 1, 0, 0)
  | 8, 3 => Entry.off (0, 0, 0, 0, 0)
  | 8, 4 => Entry.off (0, 0, 0, 1, 0)
  | 8, 7 => Entry.off (0, 0, -1, 0, 0)
  | 8, 8 => Entry.diag 2
  | 9, 5 => Entry.off (0, 0, 0, 0, 0)
  | 9, 6 => Entry.off (0, 0, 0, 0, 1)
  | 9, 9 => Entry.diag 2
  | _, _ => Entry.zero
def Outer0Gauge (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : ℤ × ℤ × Bool → ℝ := fun v =>
  if v = (-1, -1, false) then 0 else
  if v = (-1, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) else
  if v = (-1, 1, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) else
  if v = (-1, 2, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) + (-θ (-1, 2, false) (-1, 2, true)) else
  if v = (-1, 3, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) + (-θ (-1, 2, false) (-1, 2, true)) + θ (-1, 2, false) (-1, 3, true) + (-θ (-1, 3, false) (-1, 3, true)) else
  if v = (0, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) else
  if v = (0, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) else
  if v = (0, 1, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) + (-θ (0, 1, false) (0, 1, true)) else
  if v = (0, 2, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) + (-θ (-1, 2, false) (-1, 2, true)) + θ (-1, 2, false) (0, 2, true) + (-θ (0, 2, false) (0, 2, true)) else
  if v = (1, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -1, false) (1, -1, true)) else
  if v = (-1, 0, true) then θ (-1, -1, false) (-1, 0, true) else
  if v = (-1, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) else
  if v = (-1, 2, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) else
  if v = (-1, 3, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) + (-θ (-1, 2, false) (-1, 2, true)) + θ (-1, 2, false) (-1, 3, true) else
  if v = (0, -1, true) then θ (-1, -1, false) (0, -1, true) else
  if v = (0, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) else
  if v = (0, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) else
  if v = (0, 2, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) + (-θ (-1, 2, false) (-1, 2, true)) + θ (-1, 2, false) (0, 2, true) else
  if v = (0, 3, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) + (-θ (-1, 2, false) (-1, 2, true)) + θ (-1, 2, false) (-1, 3, true) + (-θ (-1, 3, false) (-1, 3, true)) + θ (-1, 3, false) (0, 3, true) else
  if v = (1, -1, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) else
  if v = (1, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) + θ (0, 0, false) (1, 0, true) else
  0
def Outer0Flux (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => θ (0, -1, false) (0, 0, true) + Outer0Gauge θ (0, -1, false) - Outer0Gauge θ (0, 0, true)
  | ⟨1, _⟩ => θ (0, 0, false) (0, 1, true) + Outer0Gauge θ (0, 0, false) - Outer0Gauge θ (0, 1, true)
  | ⟨2, _⟩ => θ (0, 1, false) (0, 2, true) + Outer0Gauge θ (0, 1, false) - Outer0Gauge θ (0, 2, true)
  | ⟨3, _⟩ => θ (0, 2, false) (0, 3, true) + Outer0Gauge θ (0, 2, false) - Outer0Gauge θ (0, 3, true)
  | ⟨4, _⟩ => θ (1, -1, false) (1, 0, true) + Outer0Gauge θ (1, -1, false) - Outer0Gauge θ (1, 0, true)
lemma Outer0Code_left : Function.LeftInverse Outer0Code Outer0V := by
  have h : ∀ x : Fin 10 ⊕ Fin 11, Outer0Code (Outer0V x) = x := by decide
  exact h

lemma Outer0V_mem (x : Fin 10 ⊕ Fin 11) : Outer0V x ∈ verts Outer0H := by
  have h : ∀ x : Fin 10 ⊕ Fin 11, Outer0V x ∈ verts Outer0H := by decide
  exact h x

lemma Outer0V_card : Fintype.card (Fin 10 ⊕ Fin 11) = (verts Outer0H).card := by decide

noncomputable def Outer0Equiv : Fin 10 ⊕ Fin 11 ≃ verts Outer0H :=
  Equiv.ofBijective (fun x => ⟨Outer0V x, Outer0V_mem x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => Outer0Code_left.injective (congrArg Subtype.val h), by rw [Fintype.card_coe]; exact Outer0V_card⟩)

lemma Outer0Edge_LL (i j : Fin 10) : ¬ IsEdge Outer0H (Outer0L i) (Outer0L j) := by
  have h : ∀ i j : Fin 10, ¬ IsEdge Outer0H (Outer0L i) (Outer0L j) := by decide
  exact h i j
lemma Outer0Edge_RR (i j : Fin 11) : ¬ IsEdge Outer0H (Outer0R i) (Outer0R j) := by
  have h : ∀ i j : Fin 11, ¬ IsEdge Outer0H (Outer0R i) (Outer0R j) := by decide
  exact h i j
lemma Outer0Edge_LR (i : Fin 10) (j : Fin 11) : IsEdge Outer0H (Outer0L i) (Outer0R j) ↔ Outer0Adj i j=true := by
  have h : ∀ (i : Fin 10) (j : Fin 11), IsEdge Outer0H (Outer0L i) (Outer0R j) ↔ Outer0Adj i j=true := by decide
  exact h i j
lemma Outer0Edge_RL (j : Fin 11) (i : Fin 10) : IsEdge Outer0H (Outer0R j) (Outer0L i) ↔ Outer0Adj i j=true := by
  have h : ∀ (i : Fin 10) (j : Fin 11), IsEdge Outer0H (Outer0R j) (Outer0L i) ↔ Outer0Adj i j=true := by decide
  exact h i j

lemma Outer0EdgeCases : ∀ (i : Fin 10) (j : Fin 11), Outer0Adj i j=true →
    (i = 0 ∧ j = 0) ∨
    (i = 0 ∧ j = 4) ∨
    (i = 1 ∧ j = 0) ∨
    (i = 1 ∧ j = 1) ∨
    (i = 1 ∧ j = 5) ∨
    (i = 2 ∧ j = 1) ∨
    (i = 2 ∧ j = 2) ∨
    (i = 2 ∧ j = 6) ∨
    (i = 3 ∧ j = 2) ∨
    (i = 3 ∧ j = 3) ∨
    (i = 3 ∧ j = 7) ∨
    (i = 4 ∧ j = 3) ∨
    (i = 4 ∧ j = 8) ∨
    (i = 5 ∧ j = 4) ∨
    (i = 5 ∧ j = 5) ∨
    (i = 5 ∧ j = 9) ∨
    (i = 6 ∧ j = 5) ∨
    (i = 6 ∧ j = 6) ∨
    (i = 6 ∧ j = 10) ∨
    (i = 7 ∧ j = 6) ∨
    (i = 7 ∧ j = 7) ∨
    (i = 8 ∧ j = 7) ∨
    (i = 8 ∧ j = 8) ∨
    (i = 9 ∧ j = 9) ∨
    (i = 9 ∧ j = 10) := by decide

lemma Outer0Edge_phase (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (i : Fin 10) (j : Fin 11) (h : Outer0Adj i j=true) :
    θ (Outer0L i) (Outer0R j) + Outer0Gauge θ (Outer0L i) - Outer0Gauge θ (Outer0R j) =
      dotVec (Outer0Vec i j) (Outer0Flux θ) := by
  rcases Outer0EdgeCases i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [Outer0L,Outer0R,Outer0Gauge,Outer0Vec,Outer0Flux,dotVec,zeroVec] <;> try ring

lemma Outer0Diag : ∀ i, Outer0M i i = Entry.diag ((common Outer0Adj i i).card : ℤ) := by decide

lemma Outer0Off : ∀ i k, i≠k →
    (common Outer0Adj i k=∅ ∧ Outer0M i k=Entry.zero) ∨
    ∃ j : Fin 11, common Outer0Adj i k={j} ∧ Outer0M i k=Entry.off (addVec (Outer0Vec i j) (negVec (Outer0Vec k j))) := by decide

lemma Outer0NoDiag (i k : Fin 10) (d : ℤ) (h : Outer0M i k=Entry.diag d) : i=k := by
  by_contra hn
  rcases Outer0Off i k hn with ⟨_, hz⟩ | ⟨j,_,ho⟩
  · rw [hz] at h; contradiction
  · rw [ho] at h; contradiction

theorem Outer0BoundFromPolys
    (up : UPoly) (cert : List CertRow)
    (detEq : detFuel 10 Outer0M (List.finRange 10) 0 = up)
    (compEq : normUP up = normCert cert)
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian Outer0H θ) ≤ traceAbs (hamiltonian Outer0H fun _ _ => 0) := by
  rw [← OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1.traceAbs_gauge Outer0H θ (Outer0Gauge θ)]
  let B := codedB Outer0Adj Outer0Vec
  have hrew : ∀ φ : Fin 5 → ℝ, ∀ θ' : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ' v u = -θ' u v) →
      (∀ i j, Outer0Adj i j = true → θ' (Outer0L i) (Outer0R j) = dotVec (Outer0Vec i j) φ) →
      traceAbs (hamiltonian Outer0H θ') = traceAbs (Matrix.fromBlocks (0 : Matrix (Fin 10) (Fin 10) ℂ) (B φ) (B φ)ᴴ (0 : Matrix (Fin 11) (Fin 11) ℂ)) := by
    intro φ θ' hsk' hph'
    apply traceAbs_reindex_eq Outer0Equiv
    ext x y
    rcases x with i | j <;> rcases y with k | l
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, Outer0Equiv, Outer0V, hamiltonian, Outer0Edge_LL]
    · change hamiltonian Outer0H θ' ⟨Outer0L i, Outer0V_mem (Sum.inl i)⟩ ⟨Outer0R l, Outer0V_mem (Sum.inr l)⟩ = B φ i l
      simp only [hamiltonian, Outer0Edge_LR, B,codedB,phaseEntry]
      split_ifs with h
      · rw [hph' i l h]
      · rfl
    · change hamiltonian Outer0H θ' ⟨Outer0R j, Outer0V_mem (Sum.inr j)⟩ ⟨Outer0L k, Outer0V_mem (Sum.inl k)⟩ = star (B φ k j)
      simp only [hamiltonian, Outer0Edge_RL, B,codedB,phaseEntry]
      split_ifs with h
      · rw [hsk' (Outer0L k) (Outer0R j), hph' k j h, Complex.star_def, ← Complex.exp_conj]; congr 1; simp
      · simp
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, Outer0Equiv, Outer0V, hamiltonian, Outer0Edge_RR]
  rw [hrew (Outer0Flux θ) (fun u v => θ u v + Outer0Gauge θ u - Outer0Gauge θ v) (fun u v => by rw [hskew v u]; ring) (fun i j h => Outer0Edge_phase θ i j h)]
  rw [hrew (fun _ => 0) (fun _ _ => 0) (fun _ _ => by ring) (fun i j _ => by simp [dotVec])]
  apply traceAbs_bipartite_le_of_det_le
  intro t ht
  have hd : ∀ φ : Fin 5 → ℝ, (Matrix.det ((1 : Matrix (Fin 10) (Fin 10) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B φ * (B φ)ᴴ))).re = evalUPR φ up (t ^ 2) := by
    intro φ
    have H := detFuel_eq_det (M := Outer0M) (φ := φ) (u := ((t ^ 2 : ℝ) : ℂ)) (A := B φ * (B φ)ᴴ)
      (fun i => ⟨_, Outer0Diag i⟩) Outer0NoDiag
      (fun i k => BBH_eq Outer0Adj Outer0Vec Outer0M Outer0Diag Outer0Off φ i k)
    rw [← H, detEq,evalUP_re]
  rw [hd (Outer0Flux θ), hd (fun _ => 0)]
  exact evalUPR_le_cert (Outer0Flux θ) up cert (t^2) (sq_nonneg t) compEq

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped BigOperators Matrix ComplexConjugate

local instance instDecEdgeOuter2 (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Decidable (IsEdge H u v) := by
  unfold IsEdge; infer_instance

def Outer2H : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (0, 2), (1, -1), (1, 1)}

def Outer2L : Fin 10 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, -1, false)
  | ⟨1, _⟩ => (-1, 0, false)
  | ⟨2, _⟩ => (-1, 1, false)
  | ⟨3, _⟩ => (-1, 2, false)
  | ⟨4, _⟩ => (0, -2, false)
  | ⟨5, _⟩ => (0, -1, false)
  | ⟨6, _⟩ => (0, 0, false)
  | ⟨7, _⟩ => (0, 1, false)
  | ⟨8, _⟩ => (1, -2, false)
  | ⟨9, _⟩ => (1, 0, false)
def Outer2R : Fin 11 → ℤ × ℤ × Bool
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
  | ⟨10, _⟩ => (1, 1, true)
def Outer2V : Fin 10 ⊕ Fin 11 → ℤ × ℤ × Bool
  | Sum.inl i => Outer2L i
  | Sum.inr j => Outer2R j

def Outer2Code (v : ℤ × ℤ × Bool) : Fin 10 ⊕ Fin 11 :=
  if v = (-1, -1, false) then Sum.inl 0 else
  if v = (-1, 0, false) then Sum.inl 1 else
  if v = (-1, 1, false) then Sum.inl 2 else
  if v = (-1, 2, false) then Sum.inl 3 else
  if v = (0, -2, false) then Sum.inl 4 else
  if v = (0, -1, false) then Sum.inl 5 else
  if v = (0, 0, false) then Sum.inl 6 else
  if v = (0, 1, false) then Sum.inl 7 else
  if v = (1, -2, false) then Sum.inl 8 else
  if v = (1, 0, false) then Sum.inl 9 else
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
  if v = (1, 1, true) then Sum.inr 10 else
  Sum.inl 0
def Outer2Adj (i : Fin 10) (j : Fin 11) : Bool :=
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
  | 7, 10 => true
  | 8, 7 => true
  | 8, 8 => true
  | 9, 9 => true
  | 9, 10 => true
  | _, _ => false
def Outer2Vec (i : Fin 10) (j : Fin 11) : Exp5 :=
  match i.val, j.val with
  | 5, 4 => (1, 0, 0, 0, 0)
  | 6, 5 => (0, 1, 0, 0, 0)
  | 7, 6 => (0, 0, 1, 0, 0)
  | 8, 8 => (0, 0, 0, 1, 0)
  | 9, 10 => (0, 0, 0, 0, 1)
  | _, _ => zeroVec
def Outer2M (i k : Fin 10) : Entry :=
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
  | 6, 1 => Entry.off (0, 0, 0, 0, 0)
  | 6, 2 => Entry.off (0, 1, 0, 0, 0)
  | 6, 5 => Entry.off (-1, 0, 0, 0, 0)
  | 6, 6 => Entry.diag 3
  | 6, 7 => Entry.off (0, 1, 0, 0, 0)
  | 6, 9 => Entry.off (0, 0, 0, 0, 0)
  | 7, 2 => Entry.off (0, 0, 0, 0, 0)
  | 7, 3 => Entry.off (0, 0, 1, 0, 0)
  | 7, 6 => Entry.off (0, -1, 0, 0, 0)
  | 7, 7 => Entry.diag 3
  | 7, 9 => Entry.off (0, 0, 0, 0, -1)
  | 8, 4 => Entry.off (0, 0, 0, 0, 0)
  | 8, 5 => Entry.off (0, 0, 0, 1, 0)
  | 8, 8 => Entry.diag 2
  | 9, 6 => Entry.off (0, 0, 0, 0, 0)
  | 9, 7 => Entry.off (0, 0, 0, 0, 1)
  | 9, 9 => Entry.diag 2
  | _, _ => Entry.zero
def Outer2Gauge (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : ℤ × ℤ × Bool → ℝ := fun v =>
  if v = (-1, -1, false) then 0 else
  if v = (-1, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) else
  if v = (-1, 1, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) else
  if v = (-1, 2, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) + (-θ (-1, 2, false) (-1, 2, true)) else
  if v = (0, -2, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) else
  if v = (0, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) else
  if v = (0, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) else
  if v = (0, 1, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) + (-θ (0, 1, false) (0, 1, true)) else
  if v = (1, -2, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) + (-θ (1, -2, false) (1, -2, true)) else
  if v = (1, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) + θ (0, 0, false) (1, 0, true) + (-θ (1, 0, false) (1, 0, true)) else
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
  if v = (1, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) + (-θ (0, 1, false) (0, 1, true)) + θ (0, 1, false) (1, 1, true) else
  0
def Outer2Flux (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => θ (0, -1, false) (0, 0, true) + Outer2Gauge θ (0, -1, false) - Outer2Gauge θ (0, 0, true)
  | ⟨1, _⟩ => θ (0, 0, false) (0, 1, true) + Outer2Gauge θ (0, 0, false) - Outer2Gauge θ (0, 1, true)
  | ⟨2, _⟩ => θ (0, 1, false) (0, 2, true) + Outer2Gauge θ (0, 1, false) - Outer2Gauge θ (0, 2, true)
  | ⟨3, _⟩ => θ (1, -2, false) (1, -1, true) + Outer2Gauge θ (1, -2, false) - Outer2Gauge θ (1, -1, true)
  | ⟨4, _⟩ => θ (1, 0, false) (1, 1, true) + Outer2Gauge θ (1, 0, false) - Outer2Gauge θ (1, 1, true)
lemma Outer2Code_left : Function.LeftInverse Outer2Code Outer2V := by
  have h : ∀ x : Fin 10 ⊕ Fin 11, Outer2Code (Outer2V x) = x := by decide
  exact h

lemma Outer2V_mem (x : Fin 10 ⊕ Fin 11) : Outer2V x ∈ verts Outer2H := by
  have h : ∀ x : Fin 10 ⊕ Fin 11, Outer2V x ∈ verts Outer2H := by decide
  exact h x

lemma Outer2V_card : Fintype.card (Fin 10 ⊕ Fin 11) = (verts Outer2H).card := by decide

noncomputable def Outer2Equiv : Fin 10 ⊕ Fin 11 ≃ verts Outer2H :=
  Equiv.ofBijective (fun x => ⟨Outer2V x, Outer2V_mem x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => Outer2Code_left.injective (congrArg Subtype.val h), by rw [Fintype.card_coe]; exact Outer2V_card⟩)

lemma Outer2Edge_LL (i j : Fin 10) : ¬ IsEdge Outer2H (Outer2L i) (Outer2L j) := by
  have h : ∀ i j : Fin 10, ¬ IsEdge Outer2H (Outer2L i) (Outer2L j) := by decide
  exact h i j
lemma Outer2Edge_RR (i j : Fin 11) : ¬ IsEdge Outer2H (Outer2R i) (Outer2R j) := by
  have h : ∀ i j : Fin 11, ¬ IsEdge Outer2H (Outer2R i) (Outer2R j) := by decide
  exact h i j
lemma Outer2Edge_LR (i : Fin 10) (j : Fin 11) : IsEdge Outer2H (Outer2L i) (Outer2R j) ↔ Outer2Adj i j=true := by
  have h : ∀ (i : Fin 10) (j : Fin 11), IsEdge Outer2H (Outer2L i) (Outer2R j) ↔ Outer2Adj i j=true := by decide
  exact h i j
lemma Outer2Edge_RL (j : Fin 11) (i : Fin 10) : IsEdge Outer2H (Outer2R j) (Outer2L i) ↔ Outer2Adj i j=true := by
  have h : ∀ (i : Fin 10) (j : Fin 11), IsEdge Outer2H (Outer2R j) (Outer2L i) ↔ Outer2Adj i j=true := by decide
  exact h i j

lemma Outer2EdgeCases : ∀ (i : Fin 10) (j : Fin 11), Outer2Adj i j=true →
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
    (i = 7 ∧ j = 10) ∨
    (i = 8 ∧ j = 7) ∨
    (i = 8 ∧ j = 8) ∨
    (i = 9 ∧ j = 9) ∨
    (i = 9 ∧ j = 10) := by decide

lemma Outer2Edge_phase (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (i : Fin 10) (j : Fin 11) (h : Outer2Adj i j=true) :
    θ (Outer2L i) (Outer2R j) + Outer2Gauge θ (Outer2L i) - Outer2Gauge θ (Outer2R j) =
      dotVec (Outer2Vec i j) (Outer2Flux θ) := by
  rcases Outer2EdgeCases i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [Outer2L,Outer2R,Outer2Gauge,Outer2Vec,Outer2Flux,dotVec,zeroVec] <;> try ring

lemma Outer2Diag : ∀ i, Outer2M i i = Entry.diag ((common Outer2Adj i i).card : ℤ) := by decide

lemma Outer2Off : ∀ i k, i≠k →
    (common Outer2Adj i k=∅ ∧ Outer2M i k=Entry.zero) ∨
    ∃ j : Fin 11, common Outer2Adj i k={j} ∧ Outer2M i k=Entry.off (addVec (Outer2Vec i j) (negVec (Outer2Vec k j))) := by decide

lemma Outer2NoDiag (i k : Fin 10) (d : ℤ) (h : Outer2M i k=Entry.diag d) : i=k := by
  by_contra hn
  rcases Outer2Off i k hn with ⟨_, hz⟩ | ⟨j,_,ho⟩
  · rw [hz] at h; contradiction
  · rw [ho] at h; contradiction

theorem Outer2BoundFromPolys
    (up : UPoly) (cert : List CertRow)
    (detEq : detFuel 10 Outer2M (List.finRange 10) 0 = up)
    (compEq : normUP up = normCert cert)
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian Outer2H θ) ≤ traceAbs (hamiltonian Outer2H fun _ _ => 0) := by
  rw [← OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1.traceAbs_gauge Outer2H θ (Outer2Gauge θ)]
  let B := codedB Outer2Adj Outer2Vec
  have hrew : ∀ φ : Fin 5 → ℝ, ∀ θ' : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ' v u = -θ' u v) →
      (∀ i j, Outer2Adj i j = true → θ' (Outer2L i) (Outer2R j) = dotVec (Outer2Vec i j) φ) →
      traceAbs (hamiltonian Outer2H θ') = traceAbs (Matrix.fromBlocks (0 : Matrix (Fin 10) (Fin 10) ℂ) (B φ) (B φ)ᴴ (0 : Matrix (Fin 11) (Fin 11) ℂ)) := by
    intro φ θ' hsk' hph'
    apply traceAbs_reindex_eq Outer2Equiv
    ext x y
    rcases x with i | j <;> rcases y with k | l
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, Outer2Equiv, Outer2V, hamiltonian, Outer2Edge_LL]
    · change hamiltonian Outer2H θ' ⟨Outer2L i, Outer2V_mem (Sum.inl i)⟩ ⟨Outer2R l, Outer2V_mem (Sum.inr l)⟩ = B φ i l
      simp only [hamiltonian, Outer2Edge_LR, B,codedB,phaseEntry]
      split_ifs with h
      · rw [hph' i l h]
      · rfl
    · change hamiltonian Outer2H θ' ⟨Outer2R j, Outer2V_mem (Sum.inr j)⟩ ⟨Outer2L k, Outer2V_mem (Sum.inl k)⟩ = star (B φ k j)
      simp only [hamiltonian, Outer2Edge_RL, B,codedB,phaseEntry]
      split_ifs with h
      · rw [hsk' (Outer2L k) (Outer2R j), hph' k j h, Complex.star_def, ← Complex.exp_conj]; congr 1; simp
      · simp
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, Outer2Equiv, Outer2V, hamiltonian, Outer2Edge_RR]
  rw [hrew (Outer2Flux θ) (fun u v => θ u v + Outer2Gauge θ u - Outer2Gauge θ v) (fun u v => by rw [hskew v u]; ring) (fun i j h => Outer2Edge_phase θ i j h)]
  rw [hrew (fun _ => 0) (fun _ _ => 0) (fun _ _ => by ring) (fun i j _ => by simp [dotVec])]
  apply traceAbs_bipartite_le_of_det_le
  intro t ht
  have hd : ∀ φ : Fin 5 → ℝ, (Matrix.det ((1 : Matrix (Fin 10) (Fin 10) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B φ * (B φ)ᴴ))).re = evalUPR φ up (t ^ 2) := by
    intro φ
    have H := detFuel_eq_det (M := Outer2M) (φ := φ) (u := ((t ^ 2 : ℝ) : ℂ)) (A := B φ * (B φ)ᴴ)
      (fun i => ⟨_, Outer2Diag i⟩) Outer2NoDiag
      (fun i k => BBH_eq Outer2Adj Outer2Vec Outer2M Outer2Diag Outer2Off φ i k)
    rw [← H, detEq,evalUP_re]
  rw [hd (Outer2Flux θ), hd (fun _ => 0)]
  exact evalUPR_le_cert (Outer2Flux θ) up cert (t^2) (sq_nonneg t) compEq

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped BigOperators Matrix ComplexConjugate

local instance instDecEdgeOuter5 (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Decidable (IsEdge H u v) := by
  unfold IsEdge; infer_instance

def Outer5H : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (1, -2), (1, -1), (2, -2)}

def Outer5L : Fin 10 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, -1, false)
  | ⟨1, _⟩ => (-1, 0, false)
  | ⟨2, _⟩ => (-1, 1, false)
  | ⟨3, _⟩ => (0, -3, false)
  | ⟨4, _⟩ => (0, -2, false)
  | ⟨5, _⟩ => (0, -1, false)
  | ⟨6, _⟩ => (0, 0, false)
  | ⟨7, _⟩ => (1, -3, false)
  | ⟨8, _⟩ => (1, -2, false)
  | ⟨9, _⟩ => (2, -3, false)
def Outer5R : Fin 11 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, 0, true)
  | ⟨1, _⟩ => (-1, 1, true)
  | ⟨2, _⟩ => (0, -2, true)
  | ⟨3, _⟩ => (0, -1, true)
  | ⟨4, _⟩ => (0, 0, true)
  | ⟨5, _⟩ => (0, 1, true)
  | ⟨6, _⟩ => (1, -3, true)
  | ⟨7, _⟩ => (1, -2, true)
  | ⟨8, _⟩ => (1, -1, true)
  | ⟨9, _⟩ => (2, -3, true)
  | ⟨10, _⟩ => (2, -2, true)
def Outer5V : Fin 10 ⊕ Fin 11 → ℤ × ℤ × Bool
  | Sum.inl i => Outer5L i
  | Sum.inr j => Outer5R j

def Outer5Code (v : ℤ × ℤ × Bool) : Fin 10 ⊕ Fin 11 :=
  if v = (-1, -1, false) then Sum.inl 0 else
  if v = (-1, 0, false) then Sum.inl 1 else
  if v = (-1, 1, false) then Sum.inl 2 else
  if v = (0, -3, false) then Sum.inl 3 else
  if v = (0, -2, false) then Sum.inl 4 else
  if v = (0, -1, false) then Sum.inl 5 else
  if v = (0, 0, false) then Sum.inl 6 else
  if v = (1, -3, false) then Sum.inl 7 else
  if v = (1, -2, false) then Sum.inl 8 else
  if v = (2, -3, false) then Sum.inl 9 else
  if v = (-1, 0, true) then Sum.inr 0 else
  if v = (-1, 1, true) then Sum.inr 1 else
  if v = (0, -2, true) then Sum.inr 2 else
  if v = (0, -1, true) then Sum.inr 3 else
  if v = (0, 0, true) then Sum.inr 4 else
  if v = (0, 1, true) then Sum.inr 5 else
  if v = (1, -3, true) then Sum.inr 6 else
  if v = (1, -2, true) then Sum.inr 7 else
  if v = (1, -1, true) then Sum.inr 8 else
  if v = (2, -3, true) then Sum.inr 9 else
  if v = (2, -2, true) then Sum.inr 10 else
  Sum.inl 0
def Outer5Adj (i : Fin 10) (j : Fin 11) : Bool :=
  match i.val, j.val with
  | 0, 0 => true
  | 0, 3 => true
  | 1, 0 => true
  | 1, 1 => true
  | 1, 4 => true
  | 2, 1 => true
  | 2, 5 => true
  | 3, 2 => true
  | 3, 6 => true
  | 4, 2 => true
  | 4, 3 => true
  | 4, 7 => true
  | 5, 3 => true
  | 5, 4 => true
  | 5, 8 => true
  | 6, 4 => true
  | 6, 5 => true
  | 7, 6 => true
  | 7, 7 => true
  | 7, 9 => true
  | 8, 7 => true
  | 8, 8 => true
  | 8, 10 => true
  | 9, 9 => true
  | 9, 10 => true
  | _, _ => false
def Outer5Vec (i : Fin 10) (j : Fin 11) : Exp5 :=
  match i.val, j.val with
  | 5, 4 => (1, 0, 0, 0, 0)
  | 6, 5 => (0, 1, 0, 0, 0)
  | 7, 6 => (0, 0, 1, 0, 0)
  | 8, 8 => (0, 0, 0, 1, 0)
  | 9, 10 => (0, 0, 0, 0, 1)
  | _, _ => zeroVec
def Outer5M (i k : Fin 10) : Entry :=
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
  | 2, 2 => Entry.diag 2
  | 2, 6 => Entry.off (0, -1, 0, 0, 0)
  | 3, 3 => Entry.diag 2
  | 3, 4 => Entry.off (0, 0, 0, 0, 0)
  | 3, 7 => Entry.off (0, 0, -1, 0, 0)
  | 4, 0 => Entry.off (0, 0, 0, 0, 0)
  | 4, 3 => Entry.off (0, 0, 0, 0, 0)
  | 4, 4 => Entry.diag 3
  | 4, 5 => Entry.off (0, 0, 0, 0, 0)
  | 4, 7 => Entry.off (0, 0, 0, 0, 0)
  | 4, 8 => Entry.off (0, 0, 0, 0, 0)
  | 5, 0 => Entry.off (0, 0, 0, 0, 0)
  | 5, 1 => Entry.off (1, 0, 0, 0, 0)
  | 5, 4 => Entry.off (0, 0, 0, 0, 0)
  | 5, 5 => Entry.diag 3
  | 5, 6 => Entry.off (1, 0, 0, 0, 0)
  | 5, 8 => Entry.off (0, 0, 0, -1, 0)
  | 6, 1 => Entry.off (0, 0, 0, 0, 0)
  | 6, 2 => Entry.off (0, 1, 0, 0, 0)
  | 6, 5 => Entry.off (-1, 0, 0, 0, 0)
  | 6, 6 => Entry.diag 2
  | 7, 3 => Entry.off (0, 0, 1, 0, 0)
  | 7, 4 => Entry.off (0, 0, 0, 0, 0)
  | 7, 7 => Entry.diag 3
  | 7, 8 => Entry.off (0, 0, 0, 0, 0)
  | 7, 9 => Entry.off (0, 0, 0, 0, 0)
  | 8, 4 => Entry.off (0, 0, 0, 0, 0)
  | 8, 5 => Entry.off (0, 0, 0, 1, 0)
  | 8, 7 => Entry.off (0, 0, 0, 0, 0)
  | 8, 8 => Entry.diag 3
  | 8, 9 => Entry.off (0, 0, 0, 0, -1)
  | 9, 7 => Entry.off (0, 0, 0, 0, 0)
  | 9, 8 => Entry.off (0, 0, 0, 0, 1)
  | 9, 9 => Entry.diag 2
  | _, _ => Entry.zero
def Outer5Gauge (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : ℤ × ℤ × Bool → ℝ := fun v =>
  if v = (-1, -1, false) then 0 else
  if v = (-1, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) else
  if v = (-1, 1, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) else
  if v = (0, -3, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (0, -2, true) + (-θ (0, -3, false) (0, -2, true)) else
  if v = (0, -2, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) else
  if v = (0, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) else
  if v = (0, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) else
  if v = (1, -3, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) + (-θ (1, -3, false) (1, -2, true)) else
  if v = (1, -2, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) + (-θ (1, -2, false) (1, -2, true)) else
  if v = (2, -3, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) + (-θ (1, -3, false) (1, -2, true)) + θ (1, -3, false) (2, -3, true) + (-θ (2, -3, false) (2, -3, true)) else
  if v = (-1, 0, true) then θ (-1, -1, false) (-1, 0, true) else
  if v = (-1, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) else
  if v = (0, -2, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (0, -2, true) else
  if v = (0, -1, true) then θ (-1, -1, false) (0, -1, true) else
  if v = (0, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) else
  if v = (0, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) else
  if v = (1, -3, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (0, -2, true) + (-θ (0, -3, false) (0, -2, true)) + θ (0, -3, false) (1, -3, true) else
  if v = (1, -2, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) else
  if v = (1, -1, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) else
  if v = (2, -3, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) + (-θ (1, -3, false) (1, -2, true)) + θ (1, -3, false) (2, -3, true) else
  if v = (2, -2, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -2, false) (0, -1, true)) + θ (0, -2, false) (1, -2, true) + (-θ (1, -2, false) (1, -2, true)) + θ (1, -2, false) (2, -2, true) else
  0
def Outer5Flux (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => θ (0, -1, false) (0, 0, true) + Outer5Gauge θ (0, -1, false) - Outer5Gauge θ (0, 0, true)
  | ⟨1, _⟩ => θ (0, 0, false) (0, 1, true) + Outer5Gauge θ (0, 0, false) - Outer5Gauge θ (0, 1, true)
  | ⟨2, _⟩ => θ (1, -3, false) (1, -3, true) + Outer5Gauge θ (1, -3, false) - Outer5Gauge θ (1, -3, true)
  | ⟨3, _⟩ => θ (1, -2, false) (1, -1, true) + Outer5Gauge θ (1, -2, false) - Outer5Gauge θ (1, -1, true)
  | ⟨4, _⟩ => θ (2, -3, false) (2, -2, true) + Outer5Gauge θ (2, -3, false) - Outer5Gauge θ (2, -2, true)
lemma Outer5Code_left : Function.LeftInverse Outer5Code Outer5V := by
  have h : ∀ x : Fin 10 ⊕ Fin 11, Outer5Code (Outer5V x) = x := by decide
  exact h

lemma Outer5V_mem (x : Fin 10 ⊕ Fin 11) : Outer5V x ∈ verts Outer5H := by
  have h : ∀ x : Fin 10 ⊕ Fin 11, Outer5V x ∈ verts Outer5H := by decide
  exact h x

lemma Outer5V_card : Fintype.card (Fin 10 ⊕ Fin 11) = (verts Outer5H).card := by decide

noncomputable def Outer5Equiv : Fin 10 ⊕ Fin 11 ≃ verts Outer5H :=
  Equiv.ofBijective (fun x => ⟨Outer5V x, Outer5V_mem x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => Outer5Code_left.injective (congrArg Subtype.val h), by rw [Fintype.card_coe]; exact Outer5V_card⟩)

lemma Outer5Edge_LL (i j : Fin 10) : ¬ IsEdge Outer5H (Outer5L i) (Outer5L j) := by
  have h : ∀ i j : Fin 10, ¬ IsEdge Outer5H (Outer5L i) (Outer5L j) := by decide
  exact h i j
lemma Outer5Edge_RR (i j : Fin 11) : ¬ IsEdge Outer5H (Outer5R i) (Outer5R j) := by
  have h : ∀ i j : Fin 11, ¬ IsEdge Outer5H (Outer5R i) (Outer5R j) := by decide
  exact h i j
lemma Outer5Edge_LR (i : Fin 10) (j : Fin 11) : IsEdge Outer5H (Outer5L i) (Outer5R j) ↔ Outer5Adj i j=true := by
  have h : ∀ (i : Fin 10) (j : Fin 11), IsEdge Outer5H (Outer5L i) (Outer5R j) ↔ Outer5Adj i j=true := by decide
  exact h i j
lemma Outer5Edge_RL (j : Fin 11) (i : Fin 10) : IsEdge Outer5H (Outer5R j) (Outer5L i) ↔ Outer5Adj i j=true := by
  have h : ∀ (i : Fin 10) (j : Fin 11), IsEdge Outer5H (Outer5R j) (Outer5L i) ↔ Outer5Adj i j=true := by decide
  exact h i j

lemma Outer5EdgeCases : ∀ (i : Fin 10) (j : Fin 11), Outer5Adj i j=true →
    (i = 0 ∧ j = 0) ∨
    (i = 0 ∧ j = 3) ∨
    (i = 1 ∧ j = 0) ∨
    (i = 1 ∧ j = 1) ∨
    (i = 1 ∧ j = 4) ∨
    (i = 2 ∧ j = 1) ∨
    (i = 2 ∧ j = 5) ∨
    (i = 3 ∧ j = 2) ∨
    (i = 3 ∧ j = 6) ∨
    (i = 4 ∧ j = 2) ∨
    (i = 4 ∧ j = 3) ∨
    (i = 4 ∧ j = 7) ∨
    (i = 5 ∧ j = 3) ∨
    (i = 5 ∧ j = 4) ∨
    (i = 5 ∧ j = 8) ∨
    (i = 6 ∧ j = 4) ∨
    (i = 6 ∧ j = 5) ∨
    (i = 7 ∧ j = 6) ∨
    (i = 7 ∧ j = 7) ∨
    (i = 7 ∧ j = 9) ∨
    (i = 8 ∧ j = 7) ∨
    (i = 8 ∧ j = 8) ∨
    (i = 8 ∧ j = 10) ∨
    (i = 9 ∧ j = 9) ∨
    (i = 9 ∧ j = 10) := by decide

lemma Outer5Edge_phase (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (i : Fin 10) (j : Fin 11) (h : Outer5Adj i j=true) :
    θ (Outer5L i) (Outer5R j) + Outer5Gauge θ (Outer5L i) - Outer5Gauge θ (Outer5R j) =
      dotVec (Outer5Vec i j) (Outer5Flux θ) := by
  rcases Outer5EdgeCases i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [Outer5L,Outer5R,Outer5Gauge,Outer5Vec,Outer5Flux,dotVec,zeroVec] <;> try ring

lemma Outer5Diag : ∀ i, Outer5M i i = Entry.diag ((common Outer5Adj i i).card : ℤ) := by decide

lemma Outer5Off : ∀ i k, i≠k →
    (common Outer5Adj i k=∅ ∧ Outer5M i k=Entry.zero) ∨
    ∃ j : Fin 11, common Outer5Adj i k={j} ∧ Outer5M i k=Entry.off (addVec (Outer5Vec i j) (negVec (Outer5Vec k j))) := by decide

lemma Outer5NoDiag (i k : Fin 10) (d : ℤ) (h : Outer5M i k=Entry.diag d) : i=k := by
  by_contra hn
  rcases Outer5Off i k hn with ⟨_, hz⟩ | ⟨j,_,ho⟩
  · rw [hz] at h; contradiction
  · rw [ho] at h; contradiction

lemma Outer5Reindex (φ : Fin 5 → ℝ)
    (θ' : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (hsk' : ∀ u v, θ' v u = -θ' u v)
    (hph' : ∀ i j, Outer5Adj i j = true → θ' (Outer5L i) (Outer5R j) = dotVec (Outer5Vec i j) φ) :
    traceAbs (hamiltonian Outer5H θ') =
      traceAbs (Matrix.fromBlocks (0 : Matrix (Fin 10) (Fin 10) ℂ)
        (codedB Outer5Adj Outer5Vec φ) (codedB Outer5Adj Outer5Vec φ)ᴴ
        (0 : Matrix (Fin 11) (Fin 11) ℂ)) := by
  let B := codedB Outer5Adj Outer5Vec
  change traceAbs (hamiltonian Outer5H θ') =
    traceAbs (Matrix.fromBlocks (0 : Matrix (Fin 10) (Fin 10) ℂ) (B φ) (B φ)ᴴ
      (0 : Matrix (Fin 11) (Fin 11) ℂ))
  apply traceAbs_reindex_eq Outer5Equiv
  ext x y
  rcases x with i | j <;> rcases y with k | l
  · change hamiltonian Outer5H θ' ⟨Outer5L i, Outer5V_mem (Sum.inl i)⟩ ⟨Outer5L k, Outer5V_mem (Sum.inl k)⟩ = 0
    simp only [hamiltonian, Outer5Edge_LL, if_false]
  · change hamiltonian Outer5H θ' ⟨Outer5L i, Outer5V_mem (Sum.inl i)⟩ ⟨Outer5R l, Outer5V_mem (Sum.inr l)⟩ = B φ i l
    simp only [hamiltonian, Outer5Edge_LR, B,codedB,phaseEntry]
    split_ifs with h
    · rw [hph' i l h]
    · rfl
  · change hamiltonian Outer5H θ' ⟨Outer5R j, Outer5V_mem (Sum.inr j)⟩ ⟨Outer5L k, Outer5V_mem (Sum.inl k)⟩ = star (B φ k j)
    simp only [hamiltonian, Outer5Edge_RL, B,codedB,phaseEntry]
    split_ifs with h
    · rw [hsk' (Outer5L k) (Outer5R j), hph' k j h, Complex.star_def, ← Complex.exp_conj]; congr 1; simp
    · simp only [star_zero]
  · change hamiltonian Outer5H θ' ⟨Outer5R j, Outer5V_mem (Sum.inr j)⟩ ⟨Outer5R l, Outer5V_mem (Sum.inr l)⟩ = 0
    simp only [hamiltonian, Outer5Edge_RR, if_false]

theorem Outer5BoundFromPolys
    (up : UPoly) (cert : List CertRow)
    (detEq : detFuel 10 Outer5M (List.finRange 10) 0 = up)
    (compEq : normUP up = normCert cert)
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian Outer5H θ) ≤ traceAbs (hamiltonian Outer5H fun _ _ => 0) := by
  rw [← OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1.traceAbs_gauge Outer5H θ (Outer5Gauge θ)]
  let B := codedB Outer5Adj Outer5Vec
  rw [Outer5Reindex (Outer5Flux θ) (fun u v => θ u v + Outer5Gauge θ u - Outer5Gauge θ v) (fun u v => by rw [hskew v u]; ring) (fun i j h => Outer5Edge_phase θ i j h)]
  rw [Outer5Reindex (fun _ => 0) (fun _ _ => 0) (fun _ _ => by ring) (fun i j _ => by simp [dotVec])]
  apply traceAbs_bipartite_le_of_det_le
  intro t ht
  have hd : ∀ φ : Fin 5 → ℝ, (Matrix.det ((1 : Matrix (Fin 10) (Fin 10) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B φ * (B φ)ᴴ))).re = evalUPR φ up (t ^ 2) := by
    intro φ
    have H := detFuel_eq_det (M := Outer5M) (φ := φ) (u := ((t ^ 2 : ℝ) : ℂ)) (A := B φ * (B φ)ᴴ)
      (fun i => ⟨_, Outer5Diag i⟩) Outer5NoDiag
      (fun i k => BBH_eq Outer5Adj Outer5Vec Outer5M Outer5Diag Outer5Off φ i k)
    rw [← H, detEq,evalUP_re]
  rw [hd (Outer5Flux θ), hd (fun _ => 0)]
  exact evalUPR_le_cert (Outer5Flux θ) up cert (t^2) (sq_nonneg t) compEq

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive.OuterH2

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy Astra2.BenzenoidFive
open scoped BigOperators

def outerClassShape0 : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0)}
def outerClassShape2 : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (0, 2), (1, -1), (1, 1)}
def outerClassShape5 : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (1, -2), (1, -1), (2, -2)}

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

def outerSets : Finset (Finset (ℤ × ℤ)) :=
  ((rawPairs.filter fun p => 21 ≤ (verts (pairH p)).card ∧ leafCount (pairH p) ≤ 1).image pairH)

def outerLiteral : Finset (Finset (ℤ × ℤ)) := {
  {(-2, 0), (-1, 0), (0, 0), (0, 1), (1, 0)},
  {(-2, 1), (-1, 0), (0, 0), (0, 1), (1, 0)},
  {(-2, 2), (-1, 2), (0, 0), (0, 1), (1, 0)},
  {(-2, 3), (-1, 2), (0, 0), (0, 1), (1, 0)},
  {(-1, -1), (-1, 0), (0, 0), (0, 1), (1, 0)},
  {(-1, -1), (0, -1), (0, 0), (0, 1), (1, 0)},
  {(-1, 2), (-1, 3), (0, 0), (0, 1), (1, 0)},
  {(-1, 3), (0, 0), (0, 1), (0, 2), (1, 0)},
  {(0, -2), (0, -1), (0, 0), (0, 1), (1, 0)},
  {(0, -1), (0, 0), (0, 1), (1, -2), (1, 0)},
  {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0)},
  {(0, 0), (0, 1), (0, 2), (1, 0), (1, 2)},
  {(0, 0), (0, 1), (1, 0), (2, -2), (2, -1)},
  {(0, 0), (0, 1), (1, 0), (2, -1), (3, -2)},
  {(0, 0), (0, 1), (1, 0), (2, -1), (3, -1)},
  {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1)},
  {(0, 0), (0, 1), (1, 0), (2, 0), (3, -1)},
  {(0, 0), (0, 1), (1, 0), (2, 0), (3, 0)}
}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma outerSets_eq : outerSets = outerLiteral := by decide +kernel

lemma connected_five_mem_outer (H : Finset (ℤ × ℤ))
    (hconn : (cellGraph.induce (H : Set (ℤ × ℤ))).Connected)
    (hcard : H.card=5) (hv : 21 ≤ (verts H).card) (hl : leafCount H ≤ 1) (hs : triad⊆H) :
    H∈outerLiteral := by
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
  rw [← outerSets_eq]
  apply Finset.mem_image.mpr
  refine ⟨(c,d),Finset.mem_filter.mpr ⟨?_,?_⟩,?_⟩
  · apply Finset.mem_biUnion.mpr
    exact ⟨c,hcn,Finset.mem_image.mpr ⟨d,hdn,rfl⟩⟩
  · change 21 ≤ (verts (insert d S)).card ∧ leafCount (insert d S) ≤ 1
    rw [E]
    exact ⟨hv,hl⟩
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
lemma outerLiteral_bound
    (h0 : ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ, (∀ u v, θ v u = -θ u v) → traceAbs (hamiltonian outerClassShape0 θ) ≤ traceAbs (hamiltonian outerClassShape0 fun _ _ => 0))
    (h2 : ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ, (∀ u v, θ v u = -θ u v) → traceAbs (hamiltonian outerClassShape2 θ) ≤ traceAbs (hamiltonian outerClassShape2 fun _ _ => 0))
    (h5 : ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ, (∀ u v, θ v u = -θ u v) → traceAbs (hamiltonian outerClassShape5 θ) ≤ traceAbs (hamiltonian outerClassShape5 fun _ _ => 0))
    (H : Finset (ℤ × ℤ)) (h : H∈outerLiteral)
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0) := by
  simp only [outerLiteral,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply bound_of_perm ((((Equiv.refl _).trans shearCell).trans swapCell).trans (transCell (0) (0))) ((((Equiv.refl _).trans shearVert).trans swapVert).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(-2, 0), (-1, 0), (0, 0), (0, 1), (1, 0)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans shearCell).trans swapCell).trans (transCell (0) (0))) = outerClassShape0 := by decide
    rw [E]
    exact h0
  · apply bound_of_perm (((Equiv.refl _).trans swapCell).trans (transCell (0) (1))) (((Equiv.refl _).trans swapVert).trans (transVert (0) (1)))
      (fun u => by simp [cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(-2, 1), (-1, 0), (0, 0), (0, 1), (1, 0)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans swapCell).trans (transCell (0) (1))) = outerClassShape2 := by decide
    rw [E]
    exact h2
  · apply bound_of_perm ((((Equiv.refl _).trans swapCell).trans shearCell).trans (transCell (0) (1))) ((((Equiv.refl _).trans swapVert).trans shearVert).trans (transVert (0) (1)))
      (fun u => by simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(-2, 2), (-1, 2), (0, 0), (0, 1), (1, 0)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans swapCell).trans shearCell).trans (transCell (0) (1))) = outerClassShape2 := by decide
    rw [E]
    exact h2
  · apply bound_of_perm (((Equiv.refl _).trans shearCell).trans (transCell (0) (0))) (((Equiv.refl _).trans shearVert).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_shear, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(-2, 3), (-1, 2), (0, 0), (0, 1), (1, 0)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans shearCell).trans (transCell (0) (0))) = outerClassShape0 := by decide
    rw [E]
    exact h0
  · apply bound_of_perm (((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans (transCell (1) (-2))) (((((Equiv.refl _).trans swapVert).trans shearVert).trans swapVert).trans (transVert (1) (-2)))
      (fun u => by simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(-1, -1), (-1, 0), (0, 0), (0, 1), (1, 0)} : Finset (ℤ × ℤ)).image (((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans (transCell (1) (-2))) = outerClassShape5 := by decide
    rw [E]
    exact h5
  · apply bound_of_perm ((((Equiv.refl _).trans shearCell).trans swapCell).trans (transCell (1) (-2))) ((((Equiv.refl _).trans shearVert).trans swapVert).trans (transVert (1) (-2)))
      (fun u => by simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(-1, -1), (0, -1), (0, 0), (0, 1), (1, 0)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans shearCell).trans swapCell).trans (transCell (1) (-2))) = outerClassShape5 := by decide
    rw [E]
    exact h5
  · apply bound_of_perm ((Equiv.refl _).trans (transCell (1) (-2))) ((Equiv.refl _).trans (transVert (1) (-2)))
      (fun u => by simp [cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(-1, 2), (-1, 3), (0, 0), (0, 1), (1, 0)} : Finset (ℤ × ℤ)).image ((Equiv.refl _).trans (transCell (1) (-2))) = outerClassShape5 := by decide
    rw [E]
    exact h5
  · apply bound_of_perm (((Equiv.refl _).trans shearCell).trans (transCell (1) (-2))) (((Equiv.refl _).trans shearVert).trans (transVert (1) (-2)))
      (fun u => by simp [cellsOf_shear, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(-1, 3), (0, 0), (0, 1), (0, 2), (1, 0)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans shearCell).trans (transCell (1) (-2))) = outerClassShape5 := by decide
    rw [E]
    exact h5
  · apply bound_of_perm (((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans (transCell (0) (0))) (((((Equiv.refl _).trans swapVert).trans shearVert).trans swapVert).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(0, -2), (0, -1), (0, 0), (0, 1), (1, 0)} : Finset (ℤ × ℤ)).image (((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans (transCell (0) (0))) = outerClassShape0 := by decide
    rw [E]
    exact h0
  · apply bound_of_perm ((Equiv.refl _).trans (transCell (0) (1))) ((Equiv.refl _).trans (transVert (0) (1)))
      (fun u => by simp [cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(0, -1), (0, 0), (0, 1), (1, -2), (1, 0)} : Finset (ℤ × ℤ)).image ((Equiv.refl _).trans (transCell (0) (1))) = outerClassShape2 := by decide
    rw [E]
    exact h2
  · apply bound_of_perm ((Equiv.refl _).trans (transCell (0) (0))) ((Equiv.refl _).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 0)} : Finset (ℤ × ℤ)).image ((Equiv.refl _).trans (transCell (0) (0))) = outerClassShape0 := by decide
    rw [E]
    exact h0
  · apply bound_of_perm (((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans (transCell (0) (1))) (((((Equiv.refl _).trans swapVert).trans shearVert).trans swapVert).trans (transVert (0) (1)))
      (fun u => by simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 2)} : Finset (ℤ × ℤ)).image (((((Equiv.refl _).trans swapCell).trans shearCell).trans swapCell).trans (transCell (0) (1))) = outerClassShape2 := by decide
    rw [E]
    exact h2
  · apply bound_of_perm (((Equiv.refl _).trans shearCell).trans (transCell (0) (1))) (((Equiv.refl _).trans shearVert).trans (transVert (0) (1)))
      (fun u => by simp [cellsOf_shear, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(0, 0), (0, 1), (1, 0), (2, -2), (2, -1)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans shearCell).trans (transCell (0) (1))) = outerClassShape2 := by decide
    rw [E]
    exact h2
  · apply bound_of_perm ((((Equiv.refl _).trans swapCell).trans shearCell).trans (transCell (0) (0))) ((((Equiv.refl _).trans swapVert).trans shearVert).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(0, 0), (0, 1), (1, 0), (2, -1), (3, -2)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans swapCell).trans shearCell).trans (transCell (0) (0))) = outerClassShape0 := by decide
    rw [E]
    exact h0
  · apply bound_of_perm (((Equiv.refl _).trans swapCell).trans (transCell (1) (-2))) (((Equiv.refl _).trans swapVert).trans (transVert (1) (-2)))
      (fun u => by simp [cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(0, 0), (0, 1), (1, 0), (2, -1), (3, -1)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans swapCell).trans (transCell (1) (-2))) = outerClassShape5 := by decide
    rw [E]
    exact h5
  · apply bound_of_perm ((((Equiv.refl _).trans shearCell).trans swapCell).trans (transCell (0) (1))) ((((Equiv.refl _).trans shearVert).trans swapVert).trans (transVert (0) (1)))
      (fun u => by simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans shearCell).trans swapCell).trans (transCell (0) (1))) = outerClassShape2 := by decide
    rw [E]
    exact h2
  · apply bound_of_perm ((((Equiv.refl _).trans swapCell).trans shearCell).trans (transCell (1) (-2))) ((((Equiv.refl _).trans swapVert).trans shearVert).trans (transVert (1) (-2)))
      (fun u => by simp [cellsOf_shear, cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(0, 0), (0, 1), (1, 0), (2, 0), (3, -1)} : Finset (ℤ × ℤ)).image ((((Equiv.refl _).trans swapCell).trans shearCell).trans (transCell (1) (-2))) = outerClassShape5 := by decide
    rw [E]
    exact h5
  · apply bound_of_perm (((Equiv.refl _).trans swapCell).trans (transCell (0) (0))) (((Equiv.refl _).trans swapVert).trans (transVert (0) (0)))
      (fun u => by simp [cellsOf_swap, cellsOf_trans, Finset.image_image]) _ _ θ hskew
    have E : ({(0, 0), (0, 1), (1, 0), (2, 0), (3, 0)} : Finset (ℤ × ℤ)).image (((Equiv.refl _).trans swapCell).trans (transCell (0) (0))) = outerClassShape0 := by decide
    rw [E]
    exact h0

end Astra2.BenzenoidFive.OuterH2

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy Astra2.BenzenoidFive Astra2.BenzenoidFive.OuterH2 in
theorem benzenoidFiveOuterH2FromShapes
    (h0 : ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ, (∀ u v, θ v u = -θ u v) → traceAbs (hamiltonian outerClassShape0 θ) ≤ traceAbs (hamiltonian outerClassShape0 fun _ _ => 0))
    (h2 : ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ, (∀ u v, θ v u = -θ u v) → traceAbs (hamiltonian outerClassShape2 θ) ≤ traceAbs (hamiltonian outerClassShape2 fun _ _ => 0))
    (h5 : ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ, (∀ u v, θ v u = -θ u v) → traceAbs (hamiltonian outerClassShape5 θ) ≤ traceAbs (hamiltonian outerClassShape5 fun _ _ => 0)) : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1.H2 := by
  intro H hB hcard hvcard hleaf ⟨v, _, hthree⟩ θ hskew _
  change leafCount H ≤ 1 at hleaf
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
  have hv₁ : 21 ≤ (verts H₁).card := by
    have E := verts_perm_card (transCell (-v.1) (-v.2.1)) (transVert (-v.1) (-v.2.1)) (cellsOf_trans _ _) H
    exact E.symm ▸ hvcard
  have hl₁ : leafCount H₁ ≤ 1 := by
    rw [leafCount_perm _ (cellAdj_trans _ _) H]; exact hleaf
  have hsub₁ : cellsOf (0, 0, v.2.2) ⊆ H₁ := by
    have hv0 : transVert (-v.1) (-v.2.1) v = (0, 0, v.2.2) := by rcases v with ⟨a,b,s⟩;simp [transVert]
    rw [← hv0,cellsOf_trans]
    exact Finset.image_subset_image hsub_v
  cases hs : v.2.2
  · rw [hs] at hsub₁
    apply bound_of_perm flipCell flipVert cellsOf_flip H₁ _ θ₁ hsk₁
    intro θ₂ hsk₂
    apply outerLiteral_bound h0 h2 h5 _ _ θ₂ hsk₂
    apply connected_five_mem_outer _ (cellAdj_of_perm _ cellAdj_flip H₁ hc₁)
    · rw [Finset.card_image_of_injective _ flipCell.injective]; exact hcard₁
    · rw [verts_perm_card flipCell flipVert cellsOf_flip];exact hv₁
    · rw [leafCount_perm flipCell cellAdj_flip]; exact hl₁
    · have E : triad = (cellsOf (0,0,false)).image flipCell := by decide
      rw [E];exact Finset.image_subset_image hsub₁
  · rw [hs] at hsub₁
    have E : triad = cellsOf (0,0,true) := by decide
    exact outerLiteral_bound h0 h2 h5 H₁ (connected_five_mem_outer H₁ hc₁ hcard₁ hv₁ hl₁ (E ▸ hsub₁)) θ₁ hsk₁


namespace Astra2.BenzenoidFive

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy

theorem Outer0ActualBound
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian Outer0H θ) ≤ traceAbs (hamiltonian Outer0H fun _ _ => 0) := by
  apply Outer0BoundFromPolys OuterGap0UP OuterGap0Cert _ OuterGap0CompEq θ hskew
  have hm : Outer0M = OuterDet0M := rfl
  have hu : OuterDet0UP = OuterGap0UP := rfl
  rw [hm, ← hu]
  exact OuterDet0Eq

theorem Outer2ActualBound
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian Outer2H θ) ≤ traceAbs (hamiltonian Outer2H fun _ _ => 0) := by
  apply Outer2BoundFromPolys OuterGap2UP OuterGap2Cert _ OuterGap2CompEq θ hskew
  have hm : Outer2M = OuterDet2M := rfl
  have hu : OuterDet2UP = OuterGap2UP := rfl
  rw [hm, ← hu]
  exact OuterDet2Eq

theorem Outer5ActualBound
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian Outer5H θ) ≤ traceAbs (hamiltonian Outer5H fun _ _ => 0) := by
  apply Outer5BoundFromPolys OuterGap5UP OuterGap5Cert _ OuterGap5CompEq θ hskew
  have hm : Outer5M = OuterDet5M := rfl
  have hu : OuterDet5UP = OuterGap5UP := rfl
  rw [hm, ← hu]
  exact OuterDet5Eq

end Astra2.BenzenoidFive

open Astra2.BenzenoidFive in
theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1.H2 := by
  exact benzenoidFiveOuterH2FromShapes Outer0ActualBound Outer2ActualBound Outer5ActualBound
