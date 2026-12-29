import OMAReductions.R_oeis_a062730_R3_H2_R1

-- Step oeis-a062730.R3.H2.R1.H1: hypothesis H1 of reduction oeis-a062730.R3.H2.R1
-- Credit: @billylubanski
-- H1 := ∀ r i j k : ℕ, r ≤ 300 → 24 ≤ r → i < j → j < k → 2*k ≤ r →     j-i < k-j → k-j < 2*(j-i) → (k-j)*(r-j-k) < k →     (r-2*k+2)^2 ≤ r+2 →     (k-j-(j-i))*(r-i-j) < (k-j)*(k-i) →     k*(k-j-(j-i))^2 < 2*((j-i)*(k-j)*(k-i))^2 →     (6 ≤ k-j → ∀ p : ℕ, j < p → p ≤ k → ¬ p.Prime) →     (∀ q : ℕ, (q+1)*(j-i) ≤ q*(k-j) → r < 3*2^(8*q+8)) →     (k-j)*k.choose (k-j) ∣ (r-i-j-1).lcmUpto * (k-i-1).choose (j-i) →     (∀ p : ℕ, r-j < p → p ≤ r-i → ¬ p.Prime) →     2*r.choose j = r.choose i + r.choose k →     IsSquare (r+2) ∨ IsSquare (r+4)

-- Source: https://oeis.org/A062730 (Erich Friedman, T. D. Noe, Colin Barker).
-- Credit: @Dugongue (statement), @yuka30240 (R3), @walterreade (finite split).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07e64ce3b1ea1531ebd4de9fc830b21326d80434/proofs/oeis-a062730.R2.H2.R2.H1.R1.H1.lean#L412-L426 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b8b15f76065fceb74efe4ae090426b41913c20e0/proofs/oeis-a062730.R2.H2.R2.H1.R1.H1.lean
-- Credit: @ordinarybob, receipt 150807, for the Pascal-row recurrence, zipper scan and soundness lemmas adapted below.
-- Adapted for @billylubanski with Codex (GPT-6.3 Astra).

/-!
# Increasing gaps in the first 300 rows

The earlier scan tested left gaps at least three and right gaps at least one.
Here we test left gaps at least two and right gaps at least three.
This includes the new case of gaps two and three. Sliding a five-entry
window keeps every permitted left coefficient in the reversed prefix
and starts the right scan three columns after the center.
-/

namespace OMA.P_oeis_a062730_R3_H2_R1_H1

private def zipAddEven : List ℕ → List ℕ
  | a :: b :: rest => (a + b) :: zipAddEven (b :: rest)
  | _ => []

private def zipAddOdd : List ℕ → List ℕ
  | [a] => [a + a]
  | a :: b :: rest => (a + b) :: zipAddOdd (b :: rest)
  | [] => []

private def nextRow (r : ℕ) (row : List ℕ) : List ℕ :=
  match r % 2 with
  | 0 => 1 :: zipAddEven row
  | _ => 1 :: zipAddOdd row

private def dropGt (t : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if Nat.blt t x then dropGt t xs else x :: xs

private def checkJK (twoCj : ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | ck :: ks, is =>
    if Nat.ble twoCj ck then true
    else
      let t := twoCj - ck
      match dropGt t is with
      | [] => true
      | ci :: rest => (ci != t) && checkJK twoCj ks (ci :: rest)

private def checkRowLoop : List ℕ → List ℕ → Bool
  | revPref, a :: b :: cj :: x :: y :: ks =>
    checkJK (cj + cj) ks (a :: revPref) &&
    checkRowLoop (a :: revPref) (b :: cj :: x :: y :: ks)
  | _, _ => true

private def checkRow (row : List ℕ) : Bool := checkRowLoop [] row

private def runSteps : ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, r, row => some (r, row)
  | n + 1, r, row =>
    if Nat.ble 24 r && !checkRow row then none
    else runSteps n (r + 1) (nextRow r row)

private def runChunks : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | c + 1, r, row =>
    match runSteps 16 r row with
    | none => false
    | some (r', row') => runChunks c r' row'

private lemma check_all_rows : runChunks 19 0 [1] = true := by
  decide

private lemma zipAddEven_map (f : ℕ → ℕ) (off n : ℕ) :
    zipAddEven ((List.range (n + 1)).map fun m => f (off + m)) =
      (List.range n).map fun m => f (off + m) + f (off + m + 1) := by
  induction n generalizing off with
  | zero => simp [zipAddEven]
  | succ n ih =>
    have hshift : ∀ k, (List.range k).map ((fun m => f (off + m)) ∘ Nat.succ) =
        (List.range k).map fun m => f (off + 1 + m) := by
      intro k
      refine List.map_congr_left fun m _ => ?_
      dsimp only [Function.comp]
      congr 1; omega
    conv_lhs =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, hshift (n + 1)]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [zipAddEven, Nat.add_zero]
    have h2 : f (off + 1) :: (List.range n).map ((fun m => f (off + 1 + m)) ∘ Nat.succ) =
        (List.range (n + 1)).map fun m => f (off + 1 + m) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    rw [h2, ih (off + 1)]
    conv_rhs =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero]
    congr 1
    refine List.map_congr_left fun m _ => ?_
    dsimp only [Function.comp]
    congr 1 <;> congr 1 <;> omega

private lemma zipAddOdd_map (f : ℕ → ℕ) (off n : ℕ) :
    zipAddOdd ((List.range (n + 1)).map fun m => f (off + m)) =
      ((List.range n).map fun m => f (off + m) + f (off + m + 1)) ++ [f (off + n) + f (off + n)] := by
  induction n generalizing off with
  | zero => simp [zipAddOdd]
  | succ n ih =>
    have hshift : ∀ k, (List.range k).map ((fun m => f (off + m)) ∘ Nat.succ) =
        (List.range k).map fun m => f (off + 1 + m) := by
      intro k
      refine List.map_congr_left fun m _ => ?_
      dsimp only [Function.comp]
      congr 1; omega
    conv_lhs =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, hshift (n + 1)]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [zipAddOdd, Nat.add_zero]
    have h2 : f (off + 1) :: (List.range n).map ((fun m => f (off + 1 + m)) ∘ Nat.succ) =
        (List.range (n + 1)).map fun m => f (off + 1 + m) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    rw [h2, ih (off + 1)]
    conv_rhs =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero, List.cons_append]
    congr 1
    have hlast : off + 1 + n = off + (n + 1) := by omega
    rw [hlast]
    congr 1
    refine List.map_congr_left fun m _ => ?_
    dsimp only [Function.comp]
    congr 1 <;> congr 1 <;> omega

private def pascalRow (r : ℕ) : List ℕ :=
  (List.range (r / 2 + 1)).map (Nat.choose r)

private lemma nextRow_pascalRow (r : ℕ) : nextRow r (pascalRow r) = pascalRow (r + 1) := by
  unfold nextRow pascalRow
  cases hmod : r % 2 with
  | zero =>
    have hdiv : (r + 1) / 2 = r / 2 := by omega
    rw [hdiv]
    have hmap : (List.range (r / 2 + 1)).map (Nat.choose r) =
        (List.range (r / 2 + 1)).map fun m => r.choose (0 + m) := by simp
    rw [hmap, zipAddEven_map (Nat.choose r) 0 (r / 2)]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.choose_zero_right, List.cons.injEq, true_and]
    refine List.map_congr_left fun m _ => ?_
    simp [Function.comp, Nat.choose_succ_succ]
  | succ k =>
    have hk : k = 0 := by omega
    subst hk
    have hdiv : (r + 1) / 2 = r / 2 + 1 := by omega
    rw [hdiv]
    have hmap : (List.range (r / 2 + 1)).map (Nat.choose r) =
        (List.range (r / 2 + 1)).map fun m => r.choose (0 + m) := by simp
    rw [hmap, zipAddOdd_map (Nat.choose r) 0 (r / 2)]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.choose_zero_right, List.cons.injEq, true_and]
    rw [List.range_succ, List.map_append, List.map_singleton]
    congr 1
    · refine List.map_congr_left fun m _ => ?_
      simp [Function.comp, Nat.choose_succ_succ]
    · simp only [Nat.zero_add, Function.comp, List.singleton_inj]
      rw [Nat.choose_succ_succ]
      have hsym : r.choose (r / 2 + 1) = r.choose (r / 2) := by
        have h1 : r / 2 + 1 ≤ r := by omega
        have h2 : r - (r / 2 + 1) = r / 2 := by omega
        rw [← Nat.choose_symm h1, h2]
      rw [hsym]

private lemma runSteps_ok (n r : ℕ) (r' : ℕ) (row' : List ℕ)
    (h : runSteps n r (pascalRow r) = some (r', row')) :
    r' = r + n ∧ row' = pascalRow (r + n) ∧
      ∀ m, r ≤ m → m < r + n → 24 ≤ m → checkRow (pascalRow m) = true := by
  induction n generalizing r with
  | zero =>
    simp [runSteps] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, fun m h1 h2 _ => by omega⟩
  | succ n ih =>
    unfold runSteps at h
    split_ifs at h with hbad
    rw [nextRow_pascalRow] at h
    obtain ⟨hr', hrow', hall⟩ := ih (r + 1) h
    refine ⟨by omega, by rw [hrow']; congr 1; omega, ?_⟩
    intro m hrm hlt hm24
    by_cases hmr : m = r
    · subst hmr
      simp only [Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true'] at hbad
      by_contra hc
      have hcf : checkRow (pascalRow m) = false := Bool.eq_false_iff.mpr hc
      exact hbad ⟨hm24, hcf⟩
    · exact hall m (by omega) (by omega) hm24

private lemma runChunks_ok (c r : ℕ) (h : runChunks c r (pascalRow r) = true) :
    ∀ m, r ≤ m → m < r + 16 * c → 24 ≤ m → checkRow (pascalRow m) = true := by
  induction c generalizing r with
  | zero => intro m h1 h2 _; omega
  | succ c ih =>
    unfold runChunks at h
    cases hs : runSteps 16 r (pascalRow r) with
    | none => rw [hs] at h; simp at h
    | some p =>
      rcases p with ⟨r', row'⟩
      rw [hs] at h
      obtain ⟨rfl, rfl, h1⟩ := runSteps_ok 16 r r' row' hs
      have h2 := ih (r + 16) h
      intro m hrm hlt hm24
      by_cases hmid : m < r + 16
      · exact h1 m hrm hmid hm24
      · exact h2 m (by omega) (by omega) hm24

private lemma checkRow_pascalRow_of_bounds {r : ℕ} (h24 : 24 ≤ r) (h300 : r ≤ 300) :
    checkRow (pascalRow r) = true := by
  have hall := runChunks_ok 19 0 check_all_rows
  exact hall r (Nat.zero_le r) (by omega) h24

private lemma dropGt_spec (t : ℕ) (is : List ℕ) (hgt : is.Pairwise (· > ·)) :
    (dropGt t is).Pairwise (· > ·) ∧
    (∀ x ∈ is, x ≤ t → x ∈ dropGt t is) ∧
    (∀ y ∈ dropGt t is, y ≤ t) := by
  induction is with
  | nil => simp [dropGt]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hgt
    obtain ⟨h1, h2, h3⟩ := ih hgt.2
    unfold dropGt
    split_ifs with hlt
    · rw [Nat.blt_eq] at hlt
      refine ⟨h1, ?_, h3⟩
      intro z hz hzt
      rcases List.mem_cons.mp hz with rfl | hzs
      · omega
      · exact h2 z hzs hzt
    · rw [Nat.blt_eq, not_lt] at hlt
      refine ⟨List.pairwise_cons.mpr hgt, fun z hz _ => hz, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hys
      · exact hlt
      · have := hgt.1 y hys
        omega

private lemma checkJK_spec (twoCj : ℕ) (ks is : List ℕ)
    (hchk : checkJK twoCj ks is = true)
    (hks : ks.Pairwise (· < ·)) (his : is.Pairwise (· > ·))
    (hpos : ∀ x ∈ is, 0 < x) :
    ∀ ck ∈ ks, ∀ ci ∈ is, twoCj ≠ ci + ck := by
  induction ks generalizing is with
  | nil => intro ck hck; simp at hck
  | cons ck ks ih =>
    rw [List.pairwise_cons] at hks
    unfold checkJK at hchk
    split_ifs at hchk with hle
    · rw [Nat.ble_eq] at hle
      intro ck' hck' ci hci
      have hci_pos : 0 < ci := hpos ci hci
      rcases List.mem_cons.mp hck' with rfl | hmem
      · omega
      · have := hks.1 ck' hmem
        omega
    · rw [Nat.ble_eq, not_le] at hle
      set t := twoCj - ck
      obtain ⟨hgt', hmem', hle'⟩ := dropGt_spec t is his
      cases hd : dropGt t is with
      | nil =>
        intro ck' hck' ci hci heq
        have hci_le : ci ≤ t := by
          rcases List.mem_cons.mp hck' with rfl | hmem
          · omega
          · have := hks.1 ck' hmem; omega
        have := hmem' ci hci hci_le
        rw [hd] at this
        simp at this
      | cons c0 rest =>
        dsimp only at hchk
        rw [hd] at hchk hgt' hmem' hle'
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
        have hpos' : ∀ x ∈ c0 :: rest, 0 < x := by
          intro x hx
          have : x ∈ is := by
            have hsub : ∀ l, dropGt t l ⊆ l := by
              intro l; induction l with
              | nil => simp [dropGt]
              | cons a as ihl =>
                unfold dropGt; split_ifs
                · exact fun z hz => List.mem_cons_of_mem a (ihl hz)
                · exact List.Subset.refl _
            exact hsub is (hd ▸ hx)
          exact hpos x this
        have htail := ih (c0 :: rest) hchk.2 hks.2 hgt' hpos'
        intro ck' hck' ci hci heq
        rcases List.mem_cons.mp hck' with rfl | hmem
        · have hci_eq : ci = t := by omega
          have hci_in : ci ∈ c0 :: rest := hmem' ci hci (by omega)
          rw [List.pairwise_cons] at hgt'
          rcases List.mem_cons.mp hci_in with h0 | hrest
          · exact hchk.1 (h0.symm.trans hci_eq)
          · have hlt0 := hgt'.1 ci hrest
            have hc0_le := hle' c0 (List.mem_cons_self ..)
            omega
        · have hlt_ck := hks.1 ck' hmem
          have hci_le : ci ≤ t := by omega
          have hci_in : ci ∈ c0 :: rest := hmem' ci hci hci_le
          exact htail ck' hmem ci hci_in heq

private lemma checkRowLoop_spec (revPref rem : List ℕ)
    (hchk : checkRowLoop revPref rem = true)
    (hinc : (revPref.reverse ++ rem).Pairwise (· < ·))
    (hpos : ∀ x ∈ revPref.reverse ++ rem, 0 < x) :
    ∀ (i j k : ℕ) (hi : i < (revPref.reverse ++ rem).length)
      (hj : j < (revPref.reverse ++ rem).length)
      (hk : k < (revPref.reverse ++ rem).length),
      revPref.length + 2 ≤ j → i + 2 ≤ j → j + 3 ≤ k →
      2 * (revPref.reverse ++ rem)[j] ≠ (revPref.reverse ++ rem)[i] + (revPref.reverse ++ rem)[k] := by
  induction rem generalizing revPref with
  | nil =>
    intro i j k _ hj _ hj_lo _ _
    simp at hj
    omega
  | cons a rem1 ih =>
    cases rem1 with
    | nil =>
      intro i j k _ hj _ hj_lo _ _
      simp at hj; omega
    | cons b rem2 =>
      cases rem2 with
      | nil =>
        intro i j k _ hj _ hj_lo _ _
        simp at hj; omega
      | cons cj rem3 =>
        cases rem3 with
        | nil =>
          intro i j k _ _ hk hj_lo _ hjk
          simp at hk
          omega
        | cons x rem4 =>
          cases rem4 with
          | nil =>
            intro i j k _ _ hk hj_lo _ hjk
            simp at hk
            omega
          | cons y ks =>
            unfold checkRowLoop at hchk
            simp only [Bool.and_eq_true] at hchk
            intro i j k hi hj hk hj_lo hij hjk
            by_cases hjeq : j = revPref.length + 2
            · have hrow_j : (revPref.reverse ++ a :: b :: cj :: x :: y :: ks)[j] = cj := by
                rw [List.getElem_append_right (by rw [List.length_reverse]; omega)]
                have hsub : j - revPref.reverse.length = 2 := by rw [List.length_reverse]; omega
                simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
              have hrow_k : (revPref.reverse ++ a :: b :: cj :: x :: y :: ks)[k] ∈ ks := by
                rw [List.getElem_append_right (by rw [List.length_reverse]; omega)]
                have hidx : k - revPref.reverse.length = (k - revPref.length - 5) + 5 := by
                  rw [List.length_reverse]; omega
                simp only [hidx, List.getElem_cons_succ]
                exact List.getElem_mem _
              have hrow_i : (revPref.reverse ++ a :: b :: cj :: x :: y :: ks)[i] ∈ a :: revPref := by
                by_cases hilt : i < revPref.reverse.length
                · rw [List.getElem_append_left hilt]
                  have hmem : revPref.reverse[i] ∈ revPref.reverse := List.getElem_mem _
                  exact List.mem_cons_of_mem a (List.mem_reverse.mp hmem)
                · have hieq : i = revPref.reverse.length := by simp at hilt ⊢; omega
                  rw [List.getElem_append_right (by omega)]
                  simp [hieq]
              have hks_inc : ks.Pairwise (· < ·) := by
                have h1 := (List.pairwise_append.mp hinc).2.1
                have h2 := (List.pairwise_cons.mp h1).2
                have h3 := (List.pairwise_cons.mp h2).2
                have h4 := (List.pairwise_cons.mp h3).2
                have h5 := (List.pairwise_cons.mp h4).2
                exact (List.pairwise_cons.mp h5).2
              have his_dec : (a :: revPref).Pairwise (· > ·) := by
                have hrev : (revPref.reverse ++ [a]).Pairwise (· < ·) := by
                  have hsplit : revPref.reverse ++ a :: b :: cj :: x :: y :: ks =
                      (revPref.reverse ++ [a]) ++ (b :: cj :: x :: y :: ks) := by simp
                  rw [hsplit] at hinc
                  exact (List.pairwise_append.mp hinc).1
                have heq : a :: revPref = (revPref.reverse ++ [a]).reverse := by simp
                rw [heq]
                exact List.pairwise_reverse.mpr hrev
              have his_pos : ∀ x ∈ a :: revPref, 0 < x := by
                intro x hx
                apply hpos x
                rcases List.mem_cons.mp hx with rfl | hxm
                · simp
                · exact List.mem_append_left _ (List.mem_reverse.mpr hxm)
              have hne := checkJK_spec (cj + cj) ks (a :: revPref) hchk.1 hks_inc his_dec his_pos
                _ hrow_k _ hrow_i
              rw [hrow_j]
              omega
            · have hcat : (a :: revPref).reverse ++ b :: cj :: x :: y :: ks =
                  revPref.reverse ++ a :: b :: cj :: x :: y :: ks := by simp
              have hstep := ih (a :: revPref) hchk.2 (by rwa [hcat]) (by rwa [hcat])
              have h1 := hstep i j k (by rwa [hcat]) (by rwa [hcat]) (by rwa [hcat])
                (by simp; omega) hij hjk
              simpa only [hcat] using h1

private lemma choose_strictMono_half {r m : ℕ} (hm : m + 1 ≤ r / 2) :
    r.choose m < r.choose (m + 1) := by
  have h1 := Nat.choose_succ_right_eq r m
  have hpos : 0 < r.choose m := Nat.choose_pos (by omega)
  have hlt : m + 1 < r - m := by omega
  have hmul : (m + 1) * r.choose m < (r - m) * r.choose m := Nat.mul_lt_mul_of_pos_right hlt hpos
  have : r.choose (m + 1) * (m + 1) = r.choose m * (r - m) := by linarith
  nlinarith

private lemma pascalRow_pairwise_lt (r : ℕ) : (pascalRow r).Pairwise (· < ·) := by
  unfold pascalRow
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
  intro a b ha hb hab
  rw [List.mem_range] at ha hb
  have hstep : ∀ d : ℕ, a + d + 1 ≤ r / 2 → r.choose a < r.choose (a + d + 1) := by
    intro d
    induction d with
    | zero => intro hd; exact choose_strictMono_half hd
    | succ d ih =>
      intro hd
      exact lt_trans (ih (by omega)) (choose_strictMono_half (by omega))
  have hbd : b = a + (b - a - 1) + 1 := by omega
  rw [hbd]
  exact hstep (b - a - 1) (by omega)

private lemma pascalRow_pos (r : ℕ) : ∀ x ∈ pascalRow r, 0 < x := by
  intro x hx
  unfold pascalRow at hx
  rcases List.mem_map.mp hx with ⟨m, hm, rfl⟩
  rw [List.mem_range] at hm
  exact Nat.choose_pos (by omega)

private theorem exclusion (r i j k : ℕ) (hr24 : 24 ≤ r) (hr300 : r ≤ 300)
    (hi2 : i + 2 ≤ j) (hj3 : j + 3 ≤ k) (hk2 : 2 * k ≤ r) :
    2 * r.choose j ≠ r.choose i + r.choose k := by
  have hchk := checkRow_pascalRow_of_bounds hr24 hr300
  have hinc := pascalRow_pairwise_lt r
  have hpos := pascalRow_pos r
  have hlen : (pascalRow r).length = r / 2 + 1 := by simp [pascalRow]
  have hi_lt : i < (pascalRow r).length := by omega
  have hj_lt : j < (pascalRow r).length := by omega
  have hk_lt : k < (pascalRow r).length := by omega
  have hne := checkRowLoop_spec [] (pascalRow r) hchk (by simpa using hinc) (by simpa using hpos)
    i j k (by simpa using hi_lt) (by simpa using hj_lt) (by simpa using hk_lt)
    (by simp; omega) hi2 hj3
  simp only [List.reverse_nil, List.nil_append, pascalRow, List.getElem_map, List.getElem_range] at hne
  exact hne

end OMA.P_oeis_a062730_R3_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a062730_R3_H2_R1.H1 := by
  intro r i j k hu hl hij hjk hk hab hba _ _ _ _ _ _ _ _ hap
  have ha : i + 2 ≤ j := by omega
  have hb : j + 3 ≤ k := by omega
  exact (OMA.P_oeis_a062730_R3_H2_R1_H1.exclusion r i j k hl hu ha hb hk hap).elim
