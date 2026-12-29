import OMAReductions.R_two_head_two_way_nondeterminism_R2

-- Step two-head-two-way-nondeterminism.R2.H1: hypothesis H1 of reduction two-head-two-way-nondeterminism.R2
-- Credit: @csjune

namespace TwoHeadSTCONProof

open OMA.S_two_head_two_way_nondeterminism

private abbrev V := List Bool
private abbrev G := V × List (V × V) × V

private def bits (v : V) : List (Fin 4) :=
  v.map fun b => if b then (1 : Fin 4) else 0

private def edgeEnc (e : V × V) : List (Fin 4) :=
  bits e.1 ++ [2] ++ bits e.2 ++ [3]

private def word (g : G) : List (Fin 4) :=
  bits g.1 ++ [3] ++ g.2.1.flatMap edgeEnc ++ bits g.2.2

private def linked (g : G) : Prop :=
  Relation.ReflTransGen (fun a b => (a, b) ∈ g.2.1) g.1 g.2.2

private def LEND : Sym 4 := none
private def REND : Sym 4 := some none
private def B0 : Sym 4 := some (some 0)
private def B1 : Sym 4 := some (some 1)
private def SEP2 : Sym 4 := some (some 2)
private def SEP3 : Sym 4 := some (some 3)

private def bitSym (b : Bool) : Sym 4 :=
  if b then B1 else B0

private def dL : Fin 3 := 0
private def dS : Fin 3 := 1
private def dR : Fin 3 := 2

private def qStart : Fin 16 := 0
private def qScan1 : Fin 16 := 1
private def qCmpU1 : Fin 16 := 2
private def qCmpT1 : Fin 16 := 3
private def qScan2 : Fin 16 := 4
private def qCmpU2 : Fin 16 := 5
private def qCmpT2 : Fin 16 := 6
private def qAcc : Fin 16 := 7

private def sameBit (a b : Sym 4) : Bool :=
  (a == B0 && b == B0) || (a == B1 && b == B1)

private def stconDelta (q : Fin 16) (a b : Sym 4) : Finset (Fin 16 × Fin 3 × Fin 3) :=
  match q.val with
  | 0 => if a = LEND ∧ b = LEND then {(qScan1, dR, dS)} else ∅
  | 1 =>
    if b = SEP3 then
      {(qScan1, dS, dL), (qScan1, dS, dR), (qCmpU1, dS, dR), (qCmpT1, dS, dR)}
    else
      {(qScan1, dS, dL), (qScan1, dS, dR)}
  | 2 =>
    if sameBit a b then {(qCmpU1, dR, dR)}
    else if a = SEP3 ∧ b = SEP2 then {(qScan2, dS, dR)}
    else ∅
  | 3 =>
    if sameBit a b then {(qCmpT1, dR, dR)}
    else if a = SEP3 ∧ b = REND then {(qAcc, dS, dS)}
    else ∅
  | 4 =>
    if a = SEP3 then
      {(qScan2, dL, dS), (qScan2, dR, dS), (qCmpU2, dR, dS), (qCmpT2, dR, dS)}
    else
      {(qScan2, dL, dS), (qScan2, dR, dS)}
  | 5 =>
    if sameBit a b then {(qCmpU2, dR, dR)}
    else if a = SEP2 ∧ b = SEP3 then {(qScan1, dR, dS)}
    else ∅
  | 6 =>
    if sameBit a b then {(qCmpT2, dR, dR)}
    else if a = REND ∧ b = SEP3 then {(qAcc, dS, dS)}
    else ∅
  | _ => ∅

private def stconM : Automaton 4 16 where
  start := qStart
  accept := {qAcc}
  δ := stconDelta

section TapeAndBlocks

private lemma bitSym_ne_SEP2 (b : Bool) : bitSym b ≠ SEP2 := by
  cases b <;> decide

private lemma bitSym_ne_SEP3 (b : Bool) : bitSym b ≠ SEP3 := by
  cases b <;> decide

private lemma bitSym_ne_REND (b : Bool) : bitSym b ≠ REND := by
  cases b <;> decide

private lemma sameBit_iff (a b : Sym 4) :
    sameBit a b = true ↔ (a = B0 ∧ b = B0) ∨ (a = B1 ∧ b = B1) := by
  simp [sameBit]

private lemma sameBit_bitSym (b1 b2 : Bool) :
    sameBit (bitSym b1) (bitSym b2) = true ↔ b1 = b2 := by
  cases b1 <;> cases b2 <;> decide

private lemma sameBit_not_left_SEP3 (b : Sym 4) : sameBit SEP3 b = false := by
  rw [Bool.eq_false_iff, ne_eq, sameBit_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)

private lemma sameBit_not_left_SEP2 (b : Sym 4) : sameBit SEP2 b = false := by
  rw [Bool.eq_false_iff, ne_eq, sameBit_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)

private lemma sameBit_not_right_SEP2 (a : Sym 4) : sameBit a SEP2 = false := by
  rw [Bool.eq_false_iff, ne_eq, sameBit_iff]; rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)

private lemma sameBit_not_left_REND (b : Sym 4) : sameBit REND b = false := by
  rw [Bool.eq_false_iff, ne_eq, sameBit_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)

private lemma sameBit_not_right_REND (a : Sym 4) : sameBit a REND = false := by
  rw [Bool.eq_false_iff, ne_eq, sameBit_iff]; rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)

private lemma tapeAt_zero (w : List (Fin 4)) : tapeAt w 0 = LEND := by
  simp [tapeAt, LEND]

private lemma tapeAt_end (w : List (Fin 4)) : tapeAt w (w.length + 1) = REND := by
  simp [tapeAt, REND]

private lemma tapeAt_inner (w : List (Fin 4)) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ w.length) :
    tapeAt w i = some (some (w[i - 1]'(by omega))) := by
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ w.length + 1 := by omega
  simp only [tapeAt, if_neg h0, if_neg h1]
  rw [List.getElem?_eq_getElem (by omega)]

private lemma tapeAt_eq_some_some_iff (w : List (Fin 4)) (i : ℕ) (x : Fin 4) :
    tapeAt w i = some (some x) ↔ ∃ (hi1 : 1 ≤ i) (hi2 : i ≤ w.length), w[i - 1]'(by omega) = x := by
  constructor
  · intro h
    by_cases h0 : i = 0
    · rw [h0, tapeAt_zero] at h; cases h
    · by_cases h1 : i = w.length + 1
      · rw [h1, tapeAt_end] at h; cases h
      · simp only [tapeAt, if_neg h0, if_neg h1] at h
        have h' : w[i - 1]? = some x := Option.some.inj h
        by_cases hlt : i - 1 < w.length
        · rw [List.getElem?_eq_getElem hlt] at h'
          exact ⟨by omega, by omega, Option.some.inj h'⟩
        · rw [List.getElem?_eq_none (by omega)] at h'
          cases h'
  · rintro ⟨hi1, hi2, hx⟩
    rw [tapeAt_inner w hi1 hi2, hx]

private lemma bits_length (v : V) : (bits v).length = v.length := by
  simp [bits]

private lemma bits_getElem (v : V) {k : ℕ} (hk : k < v.length) :
    some (some ((bits v)[k]'(by rw [bits_length]; exact hk))) = bitSym (v[k]) := by
  simp only [bits, List.getElem_map, bitSym, B0, B1]
  cases v[k] <;> rfl

private lemma bits_ne_three (v : V) {k : ℕ} (hk : k < (bits v).length) :
    (bits v)[k] ≠ 3 := by
  simp only [bits, List.getElem_map]
  cases v[k]'(by rw [bits_length] at hk; exact hk) <;> decide

private lemma getElem_mid {α : Type*} (a b c : List α) {i : ℕ} (hi : i < b.length) :
    (a ++ b ++ c)[a.length + i]'(by simp; omega) = b[i] := by
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
  simp

private lemma getElem_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i j : ℕ}
    (hij : i = j) (hi : i < l₁.length) (hj : j < l₂.length) :
    l₁[i]'hi = l₂[j]'hj := by
  subst h; subst hij; rfl

/-- Position `p` (1-indexed on `⊢ w ⊣`) is the start of `bits v` immediately followed by `endSym`. -/
private def AtBlock (w : List (Fin 4)) (p : ℕ) (v : V) (endSym : Sym 4) : Prop :=
  1 ≤ p ∧ p + v.length ≤ w.length + 1 ∧
  (∀ k : ℕ, (hk : k < v.length) → tapeAt w (p + k) = bitSym (v[k])) ∧
  tapeAt w (p + v.length) = endSym

private lemma atBlock_of_slice (w pre suf : List (Fin 4)) (v : V) (c : Fin 4)
    (hw : w = pre ++ bits v ++ [c] ++ suf) :
    AtBlock w (pre.length + 1) v (some (some c)) := by
  have hlen : w.length = pre.length + v.length + 1 + suf.length := by
    rw [hw]; simp [bits_length]; omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro k hk
    rw [tapeAt_inner w (by omega) (by omega)]
    have hget : w[pre.length + 1 + k - 1]'(by omega) = (bits v)[k]'(by rw [bits_length]; exact hk) := by
      have hw' : w = pre ++ bits v ++ ([c] ++ suf) := by simpa [List.append_assoc] using hw
      have h1 := getElem_eq_of_eq hw' (show pre.length + 1 + k - 1 = pre.length + k by omega)
        (by omega) (by simp [bits_length]; omega)
      exact h1.trans (getElem_mid pre (bits v) ([c] ++ suf) (by rw [bits_length]; exact hk))
    rw [hget, bits_getElem v hk]
  · rw [tapeAt_inner w (by omega) (by omega)]
    have hget : w[pre.length + 1 + v.length - 1]'(by omega) = c := by
      have h1 := getElem_eq_of_eq hw
        (show pre.length + 1 + v.length - 1 = (pre ++ bits v).length + 0 by simp [bits_length])
        (by omega) (by simp [bits_length])
      exact h1.trans (getElem_mid (pre ++ bits v) [c] suf (by simp))
    rw [hget]

private lemma atBlock_of_suffix (w pre : List (Fin 4)) (v : V) (hw : w = pre ++ bits v) :
    AtBlock w (pre.length + 1) v REND := by
  have hlen : w.length = pre.length + v.length := by
    rw [hw]; simp [bits_length]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro k hk
    rw [tapeAt_inner w (by omega) (by omega)]
    have hget : w[pre.length + 1 + k - 1]'(by omega) = (bits v)[k]'(by rw [bits_length]; exact hk) := by
      have h1 := getElem_eq_of_eq hw (show pre.length + 1 + k - 1 = pre.length + k by omega)
        (by omega) (by simp [bits_length]; omega)
      rw [h1, List.getElem_append_right (by omega)]
      simp
    rw [hget, bits_getElem v hk]
  · have hEq : pre.length + 1 + v.length = w.length + 1 := by omega
    rw [hEq, tapeAt_end]

private lemma atBlock_start (g : G) : AtBlock (word g) 1 g.1 SEP3 := by
  have hw : word g = [] ++ bits g.1 ++ [3] ++ (g.2.1.flatMap edgeEnc ++ bits g.2.2) := by
    simp [word, List.append_assoc]
  simpa [SEP3] using atBlock_of_slice (word g) [] (g.2.1.flatMap edgeEnc ++ bits g.2.2) g.1 3 hw

private lemma pre_ends_three (s : V) (es : List (V × V)) :
    ∃ pre0 : List (Fin 4), bits s ++ [3] ++ es.flatMap edgeEnc = pre0 ++ [3] := by
  induction es using List.reverseRecOn with
  | nil => exact ⟨bits s, by simp⟩
  | append_singleton es e _ =>
    refine ⟨bits s ++ [3] ++ es.flatMap edgeEnc ++ bits e.1 ++ [2] ++ bits e.2, ?_⟩
    simp [edgeEnc, List.flatMap_append, List.append_assoc]

private lemma atBlock_target (g : G) :
    ∃ p : ℕ, tapeAt (word g) p = SEP3 ∧ AtBlock (word g) (p + 1) g.2.2 REND := by
  set pre := bits g.1 ++ [3] ++ g.2.1.flatMap edgeEnc
  obtain ⟨pre0, hpre0⟩ := pre_ends_three g.1 g.2.1
  have hpre : pre = pre0 ++ [3] := hpre0
  have hw : word g = pre ++ bits g.2.2 := by simp [word, pre, List.append_assoc]
  have hplen : pre.length = pre0.length + 1 := by rw [hpre]; simp
  refine ⟨pre.length, ?_, atBlock_of_suffix (word g) pre g.2.2 hw⟩
  change tapeAt (word g) pre.length = some (some 3)
  rw [tapeAt_eq_some_some_iff]
  refine ⟨by omega, by rw [hw]; simp, ?_⟩
  have hw2 : word g = pre0 ++ [3] ++ bits g.2.2 := by rw [hw, hpre]
  have h1 := getElem_eq_of_eq hw2 (show pre.length - 1 = pre0.length + 0 by omega)
    (by rw [hw]; simp; omega) (by simp)
  exact h1.trans (getElem_mid pre0 [3] (bits g.2.2) (by simp))

private lemma atBlock_edge_of_split (g : G) (es1 es2 : List (V × V)) (e : V × V)
    (hE : g.2.1 = es1 ++ e :: es2) :
    let p := (bits g.1 ++ [3] ++ es1.flatMap edgeEnc).length
    tapeAt (word g) p = SEP3 ∧
    AtBlock (word g) (p + 1) e.1 SEP2 ∧
    AtBlock (word g) (p + 1 + e.1.length + 1) e.2 SEP3 := by
  set pre := bits g.1 ++ [3] ++ es1.flatMap edgeEnc
  obtain ⟨pre0, hpre0⟩ := pre_ends_three g.1 es1
  have hpre : pre = pre0 ++ [3] := hpre0
  have hw : word g = pre ++ bits e.1 ++ [2] ++ bits e.2 ++ [3] ++ (es2.flatMap edgeEnc ++ bits g.2.2) := by
    simp only [word, hE, List.flatMap_append, List.flatMap_cons, edgeEnc, pre, List.append_assoc]
  have hw1 : word g = pre ++ bits e.1 ++ [2] ++ (bits e.2 ++ [3] ++ es2.flatMap edgeEnc ++ bits g.2.2) := by
    simpa [List.append_assoc] using hw
  have hw2 : word g = (pre ++ bits e.1 ++ [2]) ++ bits e.2 ++ [3] ++ (es2.flatMap edgeEnc ++ bits g.2.2) := by
    simpa [List.append_assoc] using hw
  have hplen : pre.length = pre0.length + 1 := by rw [hpre]; simp
  refine ⟨?_, atBlock_of_slice (word g) pre _ e.1 2 hw1, ?_⟩
  · change tapeAt (word g) pre.length = some (some 3)
    rw [tapeAt_eq_some_some_iff]
    refine ⟨by omega, by rw [hw]; simp, ?_⟩
    have hw3 : word g = pre0 ++ [3] ++ (bits e.1 ++ [2] ++ bits e.2 ++ [3] ++ es2.flatMap edgeEnc ++ bits g.2.2) := by
      rw [hw, hpre]; simp [List.append_assoc]
    have h1 := getElem_eq_of_eq hw3 (show pre.length - 1 = pre0.length + 0 by omega)
      (by rw [hw]; simp; omega) (by simp)
    exact h1.trans (getElem_mid pre0 [3] _ (by simp))
  · have h2 := atBlock_of_slice (word g) (pre ++ bits e.1 ++ [2]) (es2.flatMap edgeEnc ++ bits g.2.2) e.2 3 hw2
    have hlen2 : (pre ++ bits e.1 ++ [2]).length + 1 = pre.length + 1 + e.1.length + 1 := by
      simp [bits_length]; omega
    rwa [hlen2] at h2

private lemma atBlock_edge (g : G) {e : V × V} (he : e ∈ g.2.1) :
    ∃ p : ℕ, tapeAt (word g) p = SEP3 ∧
      AtBlock (word g) (p + 1) e.1 SEP2 ∧
      AtBlock (word g) (p + 1 + e.1.length + 1) e.2 SEP3 := by
  obtain ⟨es1, es2, hE⟩ := List.append_of_mem he
  exact ⟨_, atBlock_edge_of_split g es1 es2 e hE⟩

private lemma sep3_classify_aux (t : V) :
    ∀ (es : List (V × V)) (w pre : List (Fin 4)) (k : ℕ),
      w = pre ++ [3] ++ es.flatMap edgeEnc ++ bits t →
      (∀ j (hj : j < pre.length), pre[j] ≠ 3) →
      (hk : k < w.length) → w[k] = 3 →
      AtBlock w (k + 2) t REND ∨
      ∃ e ∈ es, AtBlock w (k + 2) e.1 SEP2 ∧ AtBlock w (k + 2 + e.1.length + 1) e.2 SEP3 := by
  intro es
  induction es with
  | nil =>
    intro w pre k hw hpre hk h3
    have hw' : w = pre ++ [3] ++ bits t := by simpa using hw
    have hlen : w.length = pre.length + 1 + t.length := by rw [hw']; simp [bits_length]; omega
    by_cases hlt : k < pre.length
    · exfalso
      have hw'' : w = pre ++ ([3] ++ bits t) := by simpa [List.append_assoc] using hw'
      have h1 := getElem_eq_of_eq hw'' rfl hk (by simp [bits_length]; omega)
      rw [List.getElem_append_left hlt] at h1
      exact hpre k hlt (h1.symm.trans h3)
    · by_cases heq : k = pre.length
      · left
        have hsuf := atBlock_of_suffix w (pre ++ [3]) t hw'
        have hpos : (pre ++ [3]).length + 1 = k + 2 := by simp; omega
        rwa [hpos] at hsuf
      · exfalso
        have h1 := getElem_eq_of_eq hw' rfl hk (by simp [bits_length]; omega)
        rw [List.getElem_append_right (by simp; omega)] at h1
        have hidx : k - (pre ++ [3]).length < (bits t).length := by simp [bits_length]; omega
        exact bits_ne_three t hidx (h1.symm.trans h3)
  | cons e es ih =>
    intro w pre k hw hpre hk h3
    have hw_cons : w = pre ++ [3] ++ bits e.1 ++ [2] ++ bits e.2 ++ [3] ++ es.flatMap edgeEnc ++ bits t := by
      simpa [List.flatMap_cons, edgeEnc, List.append_assoc] using hw
    by_cases hlt : k < pre.length
    · exfalso
      have hw'' : w = pre ++ ([3] ++ bits e.1 ++ [2] ++ bits e.2 ++ [3] ++ es.flatMap edgeEnc ++ bits t) := by
        simpa [List.append_assoc] using hw_cons
      have h1 := getElem_eq_of_eq hw'' rfl hk (by rw [← hw'']; exact hk)
      rw [List.getElem_append_left hlt] at h1
      exact hpre k hlt (h1.symm.trans h3)
    · by_cases heq : k = pre.length
      · right
        refine ⟨e, List.mem_cons_self, ?_, ?_⟩
        · have hw1 : w = (pre ++ [3]) ++ bits e.1 ++ [2] ++ (bits e.2 ++ [3] ++ es.flatMap edgeEnc ++ bits t) := by
            simpa [List.append_assoc] using hw_cons
          have hb1 := atBlock_of_slice w (pre ++ [3]) _ e.1 2 hw1
          have hpos : (pre ++ [3]).length + 1 = k + 2 := by simp; omega
          rwa [hpos] at hb1
        · have hw2 : w = (pre ++ [3] ++ bits e.1 ++ [2]) ++ bits e.2 ++ [3] ++ (es.flatMap edgeEnc ++ bits t) := by
            simpa [List.append_assoc] using hw_cons
          have hb2 := atBlock_of_slice w (pre ++ [3] ++ bits e.1 ++ [2]) _ e.2 3 hw2
          have hpos : (pre ++ [3] ++ bits e.1 ++ [2]).length + 1 = k + 2 + e.1.length + 1 := by
            simp [bits_length]; omega
          rwa [hpos] at hb2
      · set seg := bits e.1 ++ [2] ++ bits e.2
        have hseg_ne3 : ∀ j (hj : j < seg.length), seg[j] ≠ 3 := by
          intro j hj
          have hlen_seg : seg.length = e.1.length + 1 + e.2.length := by simp [seg, bits_length]; omega
          by_cases hj1 : j < e.1.length
          · have hseg' : seg = bits e.1 ++ ([2] ++ bits e.2) := by simp [seg, List.append_assoc]
            have h1 := getElem_eq_of_eq hseg' rfl hj (by rw [← hseg']; exact hj)
            have h2 := List.getElem_append_left (as := bits e.1) (bs := [2] ++ bits e.2)
              (i := j) (h := by rw [bits_length]; exact hj1) (h' := by rw [← hseg']; exact hj)
            rw [h1, h2]; exact bits_ne_three e.1 _
          · by_cases hj2 : j = e.1.length
            · have h1 := getElem_eq_of_eq (show seg = bits e.1 ++ [2] ++ bits e.2 from rfl)
                (show j = (bits e.1).length + 0 by rw [bits_length]; omega) hj (by simp [bits_length])
              rw [h1, getElem_mid (bits e.1) [2] (bits e.2) (by simp)]; decide
            · have h1 : seg[j] = (bits e.2)[j - (bits e.1 ++ [2]).length]'(by simp [bits_length]; omega) :=
                List.getElem_append_right (by simp [bits_length]; omega)
              rw [h1]; exact bits_ne_three e.2 _
        set w' := seg ++ [3] ++ es.flatMap edgeEnc ++ bits t
        have hw_split : w = (pre ++ [3]) ++ w' := by
          simpa [w', seg, List.append_assoc] using hw_cons
        set k' := k - (pre.length + 1)
        have hwlen : w.length = pre.length + 1 + w'.length := by rw [hw_split]; simp; omega
        have hk' : k' < w'.length := by omega
        have h3' : w'[k'] = 3 := by
          have h1 := getElem_eq_of_eq hw_split rfl hk (by rw [← hw_split]; exact hk)
          rw [List.getElem_append_right (by simp; omega)] at h1
          have hidx : k - (pre ++ [3]).length = k' := by simp [k']
          exact (getElem_eq_of_eq rfl hidx.symm hk' (by simp; omega)).trans (h1.symm.trans h3)
        have hres := ih w' seg k' rfl hseg_ne3 hk' h3'
        have hshift_block : ∀ (p' : ℕ) (v : V) (endSym : Sym 4),
            AtBlock w' p' v endSym → AtBlock w (pre.length + 1 + p') v endSym := by
          intro p' v endSym ⟨hp1, hp2, hbits, hend⟩
          have htape : ∀ q, 1 ≤ q → q ≤ w'.length + 1 → tapeAt w (pre.length + 1 + q) = tapeAt w' q := by
            intro q hq1 hq2
            by_cases hqend : q = w'.length + 1
            · rw [hqend, tapeAt_end]
              have : pre.length + 1 + (w'.length + 1) = w.length + 1 := by omega
              rw [this, tapeAt_end]
            · rw [tapeAt_inner w (by omega) (by omega), tapeAt_inner w' hq1 (by omega)]
              congr 2
              have h1 := getElem_eq_of_eq hw_split
                (rfl : pre.length + 1 + q - 1 = pre.length + 1 + q - 1)
                (by omega) (by rw [← hw_split]; omega)
              rw [List.getElem_append_right (by simp; omega)] at h1
              have hidx : pre.length + 1 + q - 1 - (pre ++ [3]).length = q - 1 := by simp; omega
              exact h1.trans (getElem_eq_of_eq (rfl : w' = w') hidx (by simp; omega) (by omega))
          refine ⟨by omega, by omega, ?_, ?_⟩
          · intro m hm
            have := htape (p' + m) (by omega) (by omega)
            rw [show pre.length + 1 + p' + m = pre.length + 1 + (p' + m) by omega, this, hbits m hm]
          · have := htape (p' + v.length) (by omega) (by omega)
            rw [show pre.length + 1 + p' + v.length = pre.length + 1 + (p' + v.length) by omega, this, hend]
        have hkpos : pre.length + 1 + (k' + 2) = k + 2 := by omega
        rcases hres with ht | ⟨e', he', hb1, hb2⟩
        · left; simpa [hkpos] using hshift_block (k' + 2) t REND ht
        · right
          refine ⟨e', List.mem_cons_of_mem e he', ?_, ?_⟩
          · simpa [hkpos] using hshift_block (k' + 2) e'.1 SEP2 hb1
          · have hkpos2 : pre.length + 1 + (k' + 2 + e'.1.length + 1) = k + 2 + e'.1.length + 1 := by omega
            simpa [hkpos2] using hshift_block (k' + 2 + e'.1.length + 1) e'.2 SEP3 hb2

private lemma sep3_classify (g : G) (p : ℕ) (hp : tapeAt (word g) p = SEP3) :
    AtBlock (word g) (p + 1) g.2.2 REND ∨
    ∃ e ∈ g.2.1, AtBlock (word g) (p + 1) e.1 SEP2 ∧
      AtBlock (word g) (p + 1 + e.1.length + 1) e.2 SEP3 := by
  obtain ⟨hp1, hp2, h3⟩ := (tapeAt_eq_some_some_iff (word g) p 3).mp hp
  have hres := sep3_classify_aux g.2.2 g.2.1 (word g) (bits g.1) (p - 1) rfl
    (fun j hj => bits_ne_three g.1 hj) (by omega) h3
  have hk2 : p - 1 + 2 = p + 1 := by omega
  simpa [hk2] using hres

end TapeAndBlocks

section Completeness

private lemma step_mk (w : List (Fin 4)) (q q' : Fin 16) (i j i' j' : ℕ) (d1 d2 : Fin 3)
    (hmem : (q', d1, d2) ∈ stconDelta q (tapeAt w i) (tapeAt w j))
    (hi' : (i' : ℤ) = shift i d1) (hj' : (j' : ℤ) = shift j d2)
    (hi0 : 0 ≤ shift i d1) (hi1 : shift i d1 ≤ w.length + 1)
    (hj0 : 0 ≤ shift j d2) (hj1 : shift j d2 ≤ w.length + 1) :
    stconM.Step w (q, i, j) (q', i', j') :=
  ⟨d1, d2, hmem, hi', hj', hi0, hi1, hj0, hj1⟩

private lemma scan1_step_right (w : List (Fin 4)) {i j : ℕ}
    (hi : i ≤ w.length + 1) (hj : j + 1 ≤ w.length + 1) :
    stconM.Step w (qScan1, i, j) (qScan1, i, j + 1) := by
  refine step_mk w qScan1 qScan1 i j i (j + 1) dS dR ?_
    (by simp [shift, dS]) (by simp [shift, dR]; omega)
    (by simp [shift, dS]) (by simp [shift, dS]; omega)
    (by simp [shift, dR]; omega) (by simp [shift, dR]; omega)
  dsimp only [stconDelta, qScan1]
  split_ifs <;> simp

private lemma scan1_step_left (w : List (Fin 4)) {i j : ℕ}
    (hi : i ≤ w.length + 1) (hj1 : 1 ≤ j) (hj2 : j ≤ w.length + 1) :
    stconM.Step w (qScan1, i, j) (qScan1, i, j - 1) := by
  refine step_mk w qScan1 qScan1 i j i (j - 1) dS dL ?_
    (by simp [shift, dS]) (by simp [shift, dL]; omega)
    (by simp [shift, dS]) (by simp [shift, dS]; omega)
    (by simp [shift, dL]; omega) (by simp [shift, dL]; omega)
  dsimp only [stconDelta, qScan1]
  split_ifs <;> simp

private lemma scan1_move (w : List (Fin 4)) (i : ℕ) (hi : i ≤ w.length + 1) :
    ∀ j j' : ℕ, j ≤ w.length + 1 → j' ≤ w.length + 1 →
      Relation.ReflTransGen (stconM.Step w) (qScan1, i, j) (qScan1, i, j') := by
  have hup : ∀ d j, j + d ≤ w.length + 1 →
      Relation.ReflTransGen (stconM.Step w) (qScan1, i, j) (qScan1, i, j + d) := by
    intro d; induction d with
    | zero => intro j _; exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro j hjd
      exact (ih j (by omega)).tail (scan1_step_right w hi (by omega))
  have hdn : ∀ d j, d ≤ j → j ≤ w.length + 1 →
      Relation.ReflTransGen (stconM.Step w) (qScan1, i, j) (qScan1, i, j - d) := by
    intro d; induction d with
    | zero => intro j _ _; exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro j hdj hj
      have h1 := ih j (by omega) hj
      have h2 := scan1_step_left w hi (j := j - d) (by omega) (by omega)
      have hsub : j - d - 1 = j - (d + 1) := by omega
      rw [hsub] at h2
      exact h1.tail h2
  intro j j' hj hj'
  by_cases hle : j ≤ j'
  · simpa [Nat.add_sub_cancel' hle] using hup (j' - j) j (by omega)
  · simpa [Nat.sub_sub_self (by omega : j' ≤ j)] using hdn (j - j') j (by omega) hj

private lemma scan2_step_right (w : List (Fin 4)) {i j : ℕ}
    (hi : i + 1 ≤ w.length + 1) (hj : j ≤ w.length + 1) :
    stconM.Step w (qScan2, i, j) (qScan2, i + 1, j) := by
  refine step_mk w qScan2 qScan2 i j (i + 1) j dR dS ?_
    (by simp [shift, dR]; omega) (by simp [shift, dS])
    (by simp [shift, dR]; omega) (by simp [shift, dR]; omega)
    (by simp [shift, dS]) (by simp [shift, dS]; omega)
  dsimp only [stconDelta, qScan2]
  split_ifs <;> simp

private lemma scan2_step_left (w : List (Fin 4)) {i j : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ w.length + 1) (hj : j ≤ w.length + 1) :
    stconM.Step w (qScan2, i, j) (qScan2, i - 1, j) := by
  refine step_mk w qScan2 qScan2 i j (i - 1) j dL dS ?_
    (by simp [shift, dL]; omega) (by simp [shift, dS])
    (by simp [shift, dL]; omega) (by simp [shift, dL]; omega)
    (by simp [shift, dS]) (by simp [shift, dS]; omega)
  dsimp only [stconDelta, qScan2]
  split_ifs <;> simp

private lemma scan2_move (w : List (Fin 4)) (j : ℕ) (hj : j ≤ w.length + 1) :
    ∀ i i' : ℕ, i ≤ w.length + 1 → i' ≤ w.length + 1 →
      Relation.ReflTransGen (stconM.Step w) (qScan2, i, j) (qScan2, i', j) := by
  have hup : ∀ d i, i + d ≤ w.length + 1 →
      Relation.ReflTransGen (stconM.Step w) (qScan2, i, j) (qScan2, i + d, j) := by
    intro d; induction d with
    | zero => intro i _; exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro i hid
      exact (ih i (by omega)).tail (scan2_step_right w (by omega) hj)
  have hdn : ∀ d i, d ≤ i → i ≤ w.length + 1 →
      Relation.ReflTransGen (stconM.Step w) (qScan2, i, j) (qScan2, i - d, j) := by
    intro d; induction d with
    | zero => intro i _ _; exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro i hdi hi
      have h1 := ih i (by omega) hi
      have h2 := scan2_step_left w (i := i - d) (by omega) (by omega) hj
      have hsub : i - d - 1 = i - (d + 1) := by omega
      rw [hsub] at h2
      exact h1.tail h2
  intro i i' hi hi'
  by_cases hle : i ≤ i'
  · simpa [Nat.add_sub_cancel' hle] using hup (i' - i) i (by omega)
  · simpa [Nat.sub_sub_self (by omega : i' ≤ i)] using hdn (i - i') i (by omega) hi

private lemma cmp_advance (w : List (Fin 4)) (q : Fin 16)
    (hq : ∀ b : Bool, (q, dR, dR) ∈ stconDelta q (bitSym b) (bitSym b))
    {p1 p2 : ℕ} {v : V} {e1 e2 : Sym 4}
    (hb1 : AtBlock w p1 v e1) (hb2 : AtBlock w p2 v e2) :
    Relation.ReflTransGen (stconM.Step w) (q, p1, p2) (q, p1 + v.length, p2 + v.length) := by
  have hstep : ∀ k : ℕ, k ≤ v.length →
      Relation.ReflTransGen (stconM.Step w) (q, p1, p2) (q, p1 + k, p2 + k) := by
    intro k
    induction k with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      refine (ih (by omega)).tail ?_
      have h1 := hb1.2.2.1 k (by omega)
      have h2 := hb2.2.2.1 k (by omega)
      refine step_mk w q q (p1 + k) (p2 + k) (p1 + k + 1) (p2 + k + 1) dR dR ?_
        (by simp [shift, dR]; omega) (by simp [shift, dR]; omega)
        (by simp [shift, dR]; omega) (by simp [shift, dR]; have := hb1.2.1; omega)
        (by simp [shift, dR]; omega) (by simp [shift, dR]; have := hb2.2.1; omega)
      rw [h1, h2]
      exact hq (v[k]'(by omega))
  exact hstep v.length (le_refl _)

private lemma cmpU1_bit (b : Bool) : (qCmpU1, dR, dR) ∈ stconDelta qCmpU1 (bitSym b) (bitSym b) := by
  have hsb : sameBit (bitSym b) (bitSym b) = true := (sameBit_bitSym b b).mpr rfl
  dsimp only [stconDelta, qCmpU1]; simp [hsb]

private lemma cmpT1_bit (b : Bool) : (qCmpT1, dR, dR) ∈ stconDelta qCmpT1 (bitSym b) (bitSym b) := by
  have hsb : sameBit (bitSym b) (bitSym b) = true := (sameBit_bitSym b b).mpr rfl
  dsimp only [stconDelta, qCmpT1]; simp [hsb]

private lemma cmpU2_bit (b : Bool) : (qCmpU2, dR, dR) ∈ stconDelta qCmpU2 (bitSym b) (bitSym b) := by
  have hsb : sameBit (bitSym b) (bitSym b) = true := (sameBit_bitSym b b).mpr rfl
  dsimp only [stconDelta, qCmpU2]; simp [hsb]

private lemma cmpT2_bit (b : Bool) : (qCmpT2, dR, dR) ∈ stconDelta qCmpT2 (bitSym b) (bitSym b) := by
  have hsb : sameBit (bitSym b) (bitSym b) = true := (sameBit_bitSym b b).mpr rfl
  dsimp only [stconDelta, qCmpT2]; simp [hsb]

private lemma reach_of_linked (g : G) : linked g → stconM.Accepts (word g) := by
  intro hlink
  have hstart_step : stconM.Step (word g) (qStart, 0, 0) (qScan1, 1, 0) := by
    refine step_mk (word g) qStart qScan1 0 0 1 0 dR dS ?_
      (by simp [shift, dR]) (by simp [shift, dS])
      (by simp [shift, dR]) (by simp [shift, dR])
      (by simp [shift, dS]) (by simp [shift, dS]; omega)
    dsimp only [stconDelta, qStart]
    simp [tapeAt_zero]
  have hreach_node : ∀ x : V, Relation.ReflTransGen (fun a b => (a, b) ∈ g.2.1) g.1 x →
      ∃ p j : ℕ, AtBlock (word g) p x SEP3 ∧ j ≤ (word g).length + 1 ∧
        (Relation.ReflTransGen (stconM.Step (word g)) (qStart, 0, 0) (qScan1, p, j) ∨
         Relation.ReflTransGen (stconM.Step (word g)) (qStart, 0, 0) (qScan2, j, p)) := by
    intro x hx
    induction hx with
    | refl =>
      exact ⟨1, 0, atBlock_start g, by omega, Or.inl (Relation.ReflTransGen.single hstart_step)⟩
    | @tail u v _ huv ih =>
      obtain ⟨p, j, hbu, hj, hreach1 | hreach2⟩ := ih
      · obtain ⟨q, hq3, hbe1, hbe2⟩ := atBlock_edge g huv
        dsimp only at hbe1 hbe2
        have hq_le : q ≤ (word g).length := ((tapeAt_eq_some_some_iff (word g) q 3).mp hq3).2.1
        have hp_le : p ≤ (word g).length + 1 := by have := hbu.2.1; omega
        have hmove := scan1_move (word g) p hp_le j q hj (by omega)
        have henter : stconM.Step (word g) (qScan1, p, q) (qCmpU1, p, q + 1) := by
          refine step_mk (word g) qScan1 qCmpU1 p q p (q + 1) dS dR ?_
            (by simp [shift, dS]) (by simp [shift, dR]; omega)
            (by simp [shift, dS]) (by simp [shift, dS]; omega)
            (by simp [shift, dR]; omega) (by simp [shift, dR]; omega)
          dsimp only [stconDelta, qScan1]; simp [hq3]
        have hcmp := cmp_advance (word g) qCmpU1 cmpU1_bit hbu hbe1
        have hexit : stconM.Step (word g) (qCmpU1, p + u.length, q + 1 + u.length)
            (qScan2, p + u.length, q + 1 + u.length + 1) := by
          have h1 := hbu.2.1
          have h2 := hbe2.2.1
          refine step_mk (word g) qCmpU1 qScan2 (p + u.length) (q + 1 + u.length)
            (p + u.length) (q + 1 + u.length + 1) dS dR ?_
            (by simp [shift, dS]) (by simp [shift, dR]; omega)
            (by simp [shift, dS]; omega) (by simp [shift, dS]; omega)
            (by simp [shift, dR]; omega) (by simp [shift, dR]; omega)
          rw [hbu.2.2.2, hbe1.2.2.2]
          dsimp only [stconDelta, qCmpU1]; simp [sameBit_not_left_SEP3]
        exact ⟨q + 1 + u.length + 1, p + u.length, hbe2, hbu.2.1,
          Or.inr ((((hreach1.trans hmove).tail henter).trans hcmp).tail hexit)⟩
      · obtain ⟨q, hq3, hbe1, hbe2⟩ := atBlock_edge g huv
        dsimp only at hbe1 hbe2
        have hq_le : q ≤ (word g).length := ((tapeAt_eq_some_some_iff (word g) q 3).mp hq3).2.1
        have hp_le : p ≤ (word g).length + 1 := by have := hbu.2.1; omega
        have hmove := scan2_move (word g) p hp_le j q hj (by omega)
        have henter : stconM.Step (word g) (qScan2, q, p) (qCmpU2, q + 1, p) := by
          refine step_mk (word g) qScan2 qCmpU2 q p (q + 1) p dR dS ?_
            (by simp [shift, dR]; omega) (by simp [shift, dS])
            (by simp [shift, dR]; omega) (by simp [shift, dR]; omega)
            (by simp [shift, dS]) (by simp [shift, dS]; omega)
          dsimp only [stconDelta, qScan2]; simp [hq3]
        have hcmp := cmp_advance (word g) qCmpU2 cmpU2_bit hbe1 hbu
        have hexit : stconM.Step (word g) (qCmpU2, q + 1 + u.length, p + u.length)
            (qScan1, q + 1 + u.length + 1, p + u.length) := by
          have h1 := hbu.2.1
          have h2 := hbe2.2.1
          refine step_mk (word g) qCmpU2 qScan1 (q + 1 + u.length) (p + u.length)
            (q + 1 + u.length + 1) (p + u.length) dR dS ?_
            (by simp [shift, dR]; omega) (by simp [shift, dS])
            (by simp [shift, dR]; omega) (by simp [shift, dR]; omega)
            (by simp [shift, dS]; omega) (by simp [shift, dS]; omega)
          rw [hbe1.2.2.2, hbu.2.2.2]
          dsimp only [stconDelta, qCmpU2]; simp [sameBit_not_left_SEP2]
        exact ⟨q + 1 + u.length + 1, p + u.length, hbe2, hbu.2.1,
          Or.inl ((((hreach2.trans hmove).tail henter).trans hcmp).tail hexit)⟩
  obtain ⟨p, j, hbt, hj, hreach1 | hreach2⟩ := hreach_node g.2.2 hlink
  · obtain ⟨q, hq3, hbt2⟩ := atBlock_target g
    have hq_le : q ≤ (word g).length := ((tapeAt_eq_some_some_iff (word g) q 3).mp hq3).2.1
    have hp_le : p ≤ (word g).length + 1 := by have := hbt.2.1; omega
    have hmove := scan1_move (word g) p hp_le j q hj (by omega)
    have henter : stconM.Step (word g) (qScan1, p, q) (qCmpT1, p, q + 1) := by
      refine step_mk (word g) qScan1 qCmpT1 p q p (q + 1) dS dR ?_
        (by simp [shift, dS]) (by simp [shift, dR]; omega)
        (by simp [shift, dS]) (by simp [shift, dS]; omega)
        (by simp [shift, dR]; omega) (by simp [shift, dR]; omega)
      dsimp only [stconDelta, qScan1]; simp [hq3]
    have hcmp := cmp_advance (word g) qCmpT1 cmpT1_bit hbt hbt2
    have hacc : stconM.Step (word g) (qCmpT1, p + g.2.2.length, q + 1 + g.2.2.length)
        (qAcc, p + g.2.2.length, q + 1 + g.2.2.length) := by
      have h1 := hbt.2.1
      have h2 := hbt2.2.1
      refine step_mk (word g) qCmpT1 qAcc (p + g.2.2.length) (q + 1 + g.2.2.length)
        (p + g.2.2.length) (q + 1 + g.2.2.length) dS dS ?_
        (by simp [shift, dS]) (by simp [shift, dS])
        (by simp [shift, dS]; omega) (by simp [shift, dS]; omega)
        (by simp [shift, dS]; omega) (by simp [shift, dS]; omega)
      rw [hbt.2.2.2, hbt2.2.2.2]
      dsimp only [stconDelta, qCmpT1]; simp [sameBit_not_left_SEP3]
    exact ⟨(qAcc, p + g.2.2.length, q + 1 + g.2.2.length),
      (((hreach1.trans hmove).tail henter).trans hcmp).tail hacc, by simp [stconM]⟩
  · obtain ⟨q, hq3, hbt2⟩ := atBlock_target g
    have hq_le : q ≤ (word g).length := ((tapeAt_eq_some_some_iff (word g) q 3).mp hq3).2.1
    have hp_le : p ≤ (word g).length + 1 := by have := hbt.2.1; omega
    have hmove := scan2_move (word g) p hp_le j q hj (by omega)
    have henter : stconM.Step (word g) (qScan2, q, p) (qCmpT2, q + 1, p) := by
      refine step_mk (word g) qScan2 qCmpT2 q p (q + 1) p dR dS ?_
        (by simp [shift, dR]; omega) (by simp [shift, dS])
        (by simp [shift, dR]; omega) (by simp [shift, dR]; omega)
        (by simp [shift, dS]) (by simp [shift, dS]; omega)
      dsimp only [stconDelta, qScan2]; simp [hq3]
    have hcmp := cmp_advance (word g) qCmpT2 cmpT2_bit hbt2 hbt
    have hacc : stconM.Step (word g) (qCmpT2, q + 1 + g.2.2.length, p + g.2.2.length)
        (qAcc, q + 1 + g.2.2.length, p + g.2.2.length) := by
      have h1 := hbt.2.1
      have h2 := hbt2.2.1
      refine step_mk (word g) qCmpT2 qAcc (q + 1 + g.2.2.length) (p + g.2.2.length)
        (q + 1 + g.2.2.length) (p + g.2.2.length) dS dS ?_
        (by simp [shift, dS]) (by simp [shift, dS])
        (by simp [shift, dS]; omega) (by simp [shift, dS]; omega)
        (by simp [shift, dS]; omega) (by simp [shift, dS]; omega)
      rw [hbt2.2.2.2, hbt.2.2.2]
      dsimp only [stconDelta, qCmpT2]; simp [sameBit_not_left_REND]
    exact ⟨(qAcc, q + 1 + g.2.2.length, p + g.2.2.length),
      (((hreach2.trans hmove).tail henter).trans hcmp).tail hacc, by simp [stconM]⟩

end Completeness

section Soundness

private def Reach (g : G) (x : V) : Prop :=
  Relation.ReflTransGen (fun a b => (a, b) ∈ g.2.1) g.1 x

private def CmpState (g : G) (i j : ℕ) : Prop :=
  ∃ p1 p2 x k, i = p1 + k ∧ j = p2 + k ∧ Reach g x ∧
    AtBlock (word g) p1 x SEP3 ∧ k ≤ x.length ∧
    ((AtBlock (word g) p2 g.2.2 REND ∧ k ≤ g.2.2.length ∧
        ∀ m, m < k → (h1 : m < x.length) → (h2 : m < g.2.2.length) → x[m] = g.2.2[m]) ∨
     (∃ e ∈ g.2.1, AtBlock (word g) p2 e.1 SEP2 ∧
        AtBlock (word g) (p2 + e.1.length + 1) e.2 SEP3 ∧ k ≤ e.1.length ∧
        ∀ m, m < k → (h1 : m < x.length) → (h2 : m < e.1.length) → x[m] = e.1[m]))

private def Good (g : G) (c : Fin 16 × ℕ × ℕ) : Prop :=
  let (q, i, j) := c
  match q.val with
  | 0 => i = 0 ∧ j = 0
  | 1 => ∃ x, Reach g x ∧ AtBlock (word g) i x SEP3
  | 2 => CmpState g i j
  | 3 => CmpState g i j
  | 4 => ∃ x, Reach g x ∧ AtBlock (word g) j x SEP3
  | 5 => CmpState g j i
  | 6 => CmpState g j i
  | 7 => Reach g g.2.2
  | _ => False

private lemma cmpState_init (g : G) {p1 q : ℕ} {x : V}
    (hr : Reach g x) (hb1 : AtBlock (word g) p1 x SEP3) (hq3 : tapeAt (word g) q = SEP3) :
    CmpState g p1 (q + 1) := by
  refine ⟨p1, q + 1, x, 0, by omega, by omega, hr, hb1, Nat.zero_le _, ?_⟩
  rcases sep3_classify g q hq3 with ht | ⟨e, he, hb2, hb3⟩
  · left; exact ⟨ht, Nat.zero_le _, fun m hm _ _ => absurd hm (Nat.not_lt_zero m)⟩
  · right; exact ⟨e, he, hb2, hb3, Nat.zero_le _, fun m hm _ _ => absurd hm (Nat.not_lt_zero m)⟩

private lemma cmpState_sameBit (g : G) {i j : ℕ}
    (hc : CmpState g i j) (hsb : sameBit (tapeAt (word g) i) (tapeAt (word g) j) = true) :
    CmpState g (i + 1) (j + 1) := by
  obtain ⟨p1, p2, x, k, rfl, rfl, hr, hb1, hk1, hbr⟩ := hc
  have hk1_lt : k < x.length := by
    by_contra hge
    have heq : k = x.length := by omega
    rw [heq, hb1.2.2.2, sameBit_not_left_SEP3] at hsb
    exact absurd hsb (by decide)
  have h1 : tapeAt (word g) (p1 + k) = bitSym (x[k]'hk1_lt) := hb1.2.2.1 k hk1_lt
  refine ⟨p1, p2, x, k + 1, by omega, by omega, hr, hb1, by omega, ?_⟩
  rcases hbr with ⟨hb2, hk2, hmatch⟩ | ⟨e, he, hb2, hb3, hk2, hmatch⟩
  · have hk2_lt : k < g.2.2.length := by
      by_contra hge
      have heq : k = g.2.2.length := by omega
      rw [heq, hb2.2.2.2, sameBit_not_right_REND] at hsb
      exact absurd hsb (by decide)
    have h2 : tapeAt (word g) (p2 + k) = bitSym (g.2.2[k]'hk2_lt) := hb2.2.2.1 k hk2_lt
    rw [h1, h2, sameBit_bitSym] at hsb
    left
    refine ⟨hb2, by omega, fun m hm hx ht => ?_⟩
    by_cases hmk : m < k
    · exact hmatch m hmk hx ht
    · have hmeq : m = k := by omega
      subst hmeq; exact hsb
  · have hk2_lt : k < e.1.length := by
      by_contra hge
      have heq : k = e.1.length := by omega
      rw [heq, hb2.2.2.2, sameBit_not_right_SEP2] at hsb
      exact absurd hsb (by decide)
    have h2 : tapeAt (word g) (p2 + k) = bitSym (e.1[k]'hk2_lt) := hb2.2.2.1 k hk2_lt
    rw [h1, h2, sameBit_bitSym] at hsb
    right
    refine ⟨e, he, hb2, hb3, by omega, fun m hm hx he1 => ?_⟩
    by_cases hmk : m < k
    · exact hmatch m hmk hx he1
    · have hmeq : m = k := by omega
      subst hmeq; exact hsb

private lemma cmpState_sep2 (g : G) {i j : ℕ}
    (hc : CmpState g i j)
    (hi3 : tapeAt (word g) i = SEP3) (hj2 : tapeAt (word g) j = SEP2) :
    ∃ v, Reach g v ∧ AtBlock (word g) (j + 1) v SEP3 := by
  obtain ⟨p1, p2, x, k, rfl, rfl, hr, hb1, hk1, hbr⟩ := hc
  have hk1_eq : k = x.length := by
    by_contra hne
    have hlt : k < x.length := by omega
    rw [hb1.2.2.1 k hlt] at hi3
    exact bitSym_ne_SEP3 _ hi3
  rcases hbr with ⟨hb2, hk2, _⟩ | ⟨e, he, hb2, hb3, hk2, hmatch⟩
  · exfalso
    by_cases hlt : k < g.2.2.length
    · rw [hb2.2.2.1 k hlt] at hj2; exact bitSym_ne_SEP2 _ hj2
    · have heq : k = g.2.2.length := by omega
      rw [heq, hb2.2.2.2] at hj2; exact absurd hj2 (by decide)
  · have hk2_eq : k = e.1.length := by
      by_contra hne
      have hlt : k < e.1.length := by omega
      rw [hb2.2.2.1 k hlt] at hj2
      exact bitSym_ne_SEP2 _ hj2
    have hxe : x = e.1 := List.ext_getElem (by omega) fun m h1 h2 => hmatch m (by omega) h1 h2
    refine ⟨e.2, hr.tail (hxe ▸ he), ?_⟩
    have hpos : p2 + k + 1 = p2 + e.1.length + 1 := by omega
    rwa [hpos]

private lemma cmpState_rend (g : G) {i j : ℕ}
    (hc : CmpState g i j)
    (hi3 : tapeAt (word g) i = SEP3) (hjR : tapeAt (word g) j = REND) :
    Reach g g.2.2 := by
  obtain ⟨p1, p2, x, k, rfl, rfl, hr, hb1, hk1, hbr⟩ := hc
  have hk1_eq : k = x.length := by
    by_contra hne
    have hlt : k < x.length := by omega
    rw [hb1.2.2.1 k hlt] at hi3
    exact bitSym_ne_SEP3 _ hi3
  rcases hbr with ⟨hb2, hk2, hmatch⟩ | ⟨e, _, hb2, _, hk2, _⟩
  · have hk2_eq : k = g.2.2.length := by
      by_contra hne
      have hlt : k < g.2.2.length := by omega
      rw [hb2.2.2.1 k hlt] at hjR
      exact bitSym_ne_REND _ hjR
    have hxt : x = g.2.2 := List.ext_getElem (by omega) fun m h1 h2 => hmatch m (by omega) h1 h2
    exact hxt ▸ hr
  · exfalso
    by_cases hlt : k < e.1.length
    · rw [hb2.2.2.1 k hlt] at hjR; exact bitSym_ne_REND _ hjR
    · have heq : k = e.1.length := by omega
      rw [heq, hb2.2.2.2] at hjR; exact absurd hjR (by decide)

private lemma shift_stay_eq {a b : ℕ} (h : (b : ℤ) = shift a dS) : b = a := by
  simp [shift, dS] at h; omega

private lemma shift_right_eq {a b : ℕ} (h : (b : ℤ) = shift a dR) : b = a + 1 := by
  simp [shift, dR] at h; omega

private lemma good_step (g : G) {c c' : Fin 16 × ℕ × ℕ}
    (hg : Good g c) (hstep : stconM.Step (word g) c c') : Good g c' := by
  rcases c with ⟨⟨qv, hqlt⟩, i, j⟩
  rcases c' with ⟨q', i', j'⟩
  obtain ⟨d1, d2, hmem, hi', hj', _, _, _, _⟩ := hstep
  dsimp only at hi' hj' hmem
  match qv, hqlt with
  | 0, _ =>
    change i = 0 ∧ j = 0 at hg
    rcases hg with ⟨rfl, rfl⟩
    change (q', d1, d2) ∈ (if tapeAt (word g) 0 = LEND ∧ tapeAt (word g) 0 = LEND
      then {(qScan1, dR, dS)} else ∅) at hmem
    simp only [tapeAt_zero, and_self, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    have hi1 : i' = 1 := shift_right_eq hi'
    subst hi1
    exact ⟨g.1, Relation.ReflTransGen.refl, atBlock_start g⟩
  | 1, _ =>
    change ∃ x, Reach g x ∧ AtBlock (word g) i x SEP3 at hg
    obtain ⟨x, hr, hbx⟩ := hg
    change (q', d1, d2) ∈ (if tapeAt (word g) j = SEP3
      then {(qScan1, dS, dL), (qScan1, dS, dR), (qCmpU1, dS, dR), (qCmpT1, dS, dR)}
      else {(qScan1, dS, dL), (qScan1, dS, dR)}) at hmem
    split_ifs at hmem with hj3
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have h := shift_stay_eq hi'; subst h; exact ⟨x, hr, hbx⟩
      · have h := shift_stay_eq hi'; subst h; exact ⟨x, hr, hbx⟩
      · have h1 := shift_stay_eq hi'; subst h1
        have h2 := shift_right_eq hj'; subst h2
        exact cmpState_init g hr hbx hj3
      · have h1 := shift_stay_eq hi'; subst h1
        have h2 := shift_right_eq hj'; subst h2
        exact cmpState_init g hr hbx hj3
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have h := shift_stay_eq hi'; subst h; exact ⟨x, hr, hbx⟩
      · have h := shift_stay_eq hi'; subst h; exact ⟨x, hr, hbx⟩
  | 2, _ =>
    change CmpState g i j at hg
    change (q', d1, d2) ∈ (if sameBit (tapeAt (word g) i) (tapeAt (word g) j)
      then {(qCmpU1, dR, dR)}
      else if tapeAt (word g) i = SEP3 ∧ tapeAt (word g) j = SEP2
      then {(qScan2, dS, dR)} else ∅) at hmem
    split_ifs at hmem with hsb h32
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      have h1 := shift_right_eq hi'; subst h1
      have h2 := shift_right_eq hj'; subst h2
      exact cmpState_sameBit g hg hsb
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      have h2 := shift_right_eq hj'; subst h2
      exact cmpState_sep2 g hg h32.1 h32.2
    · exact absurd hmem (Finset.notMem_empty _)
  | 3, _ =>
    change CmpState g i j at hg
    change (q', d1, d2) ∈ (if sameBit (tapeAt (word g) i) (tapeAt (word g) j)
      then {(qCmpT1, dR, dR)}
      else if tapeAt (word g) i = SEP3 ∧ tapeAt (word g) j = REND
      then {(qAcc, dS, dS)} else ∅) at hmem
    split_ifs at hmem with hsb h3r
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      have h1 := shift_right_eq hi'; subst h1
      have h2 := shift_right_eq hj'; subst h2
      exact cmpState_sameBit g hg hsb
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      exact cmpState_rend g hg h3r.1 h3r.2
    · exact absurd hmem (Finset.notMem_empty _)
  | 4, _ =>
    change ∃ x, Reach g x ∧ AtBlock (word g) j x SEP3 at hg
    obtain ⟨x, hr, hbx⟩ := hg
    change (q', d1, d2) ∈ (if tapeAt (word g) i = SEP3
      then {(qScan2, dL, dS), (qScan2, dR, dS), (qCmpU2, dR, dS), (qCmpT2, dR, dS)}
      else {(qScan2, dL, dS), (qScan2, dR, dS)}) at hmem
    split_ifs at hmem with hi3
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have h := shift_stay_eq hj'; subst h; exact ⟨x, hr, hbx⟩
      · have h := shift_stay_eq hj'; subst h; exact ⟨x, hr, hbx⟩
      · have h1 := shift_right_eq hi'; subst h1
        have h2 := shift_stay_eq hj'; subst h2
        exact cmpState_init g hr hbx hi3
      · have h1 := shift_right_eq hi'; subst h1
        have h2 := shift_stay_eq hj'; subst h2
        exact cmpState_init g hr hbx hi3
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have h := shift_stay_eq hj'; subst h; exact ⟨x, hr, hbx⟩
      · have h := shift_stay_eq hj'; subst h; exact ⟨x, hr, hbx⟩
  | 5, _ =>
    change CmpState g j i at hg
    change (q', d1, d2) ∈ (if sameBit (tapeAt (word g) i) (tapeAt (word g) j)
      then {(qCmpU2, dR, dR)}
      else if tapeAt (word g) i = SEP2 ∧ tapeAt (word g) j = SEP3
      then {(qScan1, dR, dS)} else ∅) at hmem
    split_ifs at hmem with hsb h23
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      have h1 := shift_right_eq hi'; subst h1
      have h2 := shift_right_eq hj'; subst h2
      have hsb' : sameBit (tapeAt (word g) j) (tapeAt (word g) i) = true := by
        rw [sameBit_iff] at hsb ⊢; exact hsb.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)
      exact cmpState_sameBit g hg hsb'
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      have h1 := shift_right_eq hi'; subst h1
      exact cmpState_sep2 g hg h23.2 h23.1
    · exact absurd hmem (Finset.notMem_empty _)
  | 6, _ =>
    change CmpState g j i at hg
    change (q', d1, d2) ∈ (if sameBit (tapeAt (word g) i) (tapeAt (word g) j)
      then {(qCmpT2, dR, dR)}
      else if tapeAt (word g) i = REND ∧ tapeAt (word g) j = SEP3
      then {(qAcc, dS, dS)} else ∅) at hmem
    split_ifs at hmem with hsb hr3
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      have h1 := shift_right_eq hi'; subst h1
      have h2 := shift_right_eq hj'; subst h2
      have hsb' : sameBit (tapeAt (word g) j) (tapeAt (word g) i) = true := by
        rw [sameBit_iff] at hsb ⊢; exact hsb.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)
      exact cmpState_sameBit g hg hsb'
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      exact cmpState_rend g hg hr3.2 hr3.1
    · exact absurd hmem (Finset.notMem_empty _)
  | _ + 7, _ =>
    change (q', d1, d2) ∈ (∅ : Finset (Fin 16 × Fin 3 × Fin 3)) at hmem
    exact absurd hmem (Finset.notMem_empty _)

private lemma linked_of_accepts (g : G) : stconM.Accepts (word g) → linked g := by
  rintro ⟨c, hreach, hacc⟩
  have hall : ∀ c', Relation.ReflTransGen (stconM.Step (word g)) (qStart, 0, 0) c' → Good g c' := by
    intro c' hr
    induction hr with
    | refl => exact ⟨rfl, rfl⟩
    | tail _ hstep ih => exact good_step g ih hstep
  have hgood := hall c hreach
  have hq : c.1 = qAcc := Finset.mem_singleton.mp hacc
  rcases c with ⟨q, i, j⟩
  dsimp only at hq
  subst hq
  exact hgood

end Soundness

theorem stcon_H1 : OMA.R_two_head_two_way_nondeterminism_R2.H1 := by
  refine ⟨stconM, fun g => ⟨linked_of_accepts g, reach_of_linked g⟩⟩

end TwoHeadSTCONProof

theorem OMA.solution : OMA.R_two_head_two_way_nondeterminism_R2.H1 :=
  TwoHeadSTCONProof.stcon_H1
