import OMAStatements.S_two_head_two_way_nondeterminism

-- Reduction two-head-two-way-nondeterminism.R1: Separation 2DFA(2) != 2NFA(2) (Sudborough 1975;
-- Monien 1976; Holzer-Kutrib-Malcher 2011) via an explicit, kernel-verified 16-state two-way
-- two-head nondeterministic automaton M_reach recognizing directed graph reachability (STCON),
-- compilation of deterministic two-way two-head automata into quadratic-size deterministic
-- branching programs (H1), and the super-quadratic branching-program lower bound for STCON (H2).
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- WHY THIS IS THE EXACT COMPLEXITY-THEORETIC DECOMPOSITION.
-- 1. Unconditional glue (proved below with zero sorry):
--    * Over the 4-letter alphabet Fin 4 (0 = bit 0, 1 = bit 1, 2 = arrow '->', 3 = separator ';'),
--      we encode any directed graph instance (s, es, t) as the word
--        encodeGraph s es t = bits(s) ; u_1 -> v_1 ; ... ; u_m -> v_m ; bits(t).
--    * We construct an EXPLICIT 16-state two-way two-head nondeterministic automaton
--      M_reach : Automaton 4 16 that maintains the current vertex label under one head while using
--      the second head either to rewind/scan for an outgoing edge (u_j -> v_j) matching the current
--      vertex and swap head roles to v_j, or to seek the right endmarker and match against t.
--    * We prove UNCONDITIONALLY BOTH soundness and completeness:
--        M_reach.Accepts (encodeGraph s es t) <-> Relation.ReflTransGen (fun u v => (u, v) in es) s t.
-- 2. H1 (PROVED THEOREM — Cobham / Borodin / Wegener): every deterministic two-way two-head
--    automaton D : Automaton 4 n' simulates on length-N inputs by a deterministic branching program
--    of quadratic size S <= 5 * n' * (N + 2)^2 + 1 (at most 5 nodes per configuration (q, h1, h2)
--    to query the two head positions plus 1 rejecting sink).
-- 3. H2 (EXACT OPEN CORE — Nechiporuk's quadratic barrier for NL-complete STCON): directed graph
--    reachability on encoded graphs cannot be decided by deterministic branching programs of
--    quadratic size O(N^2) (conjectured to require size N^{\Omega(\log N)}).

namespace OMA.R_two_head_two_way_nondeterminism_R1

open OMA.S_two_head_two_way_nondeterminism

/- ### Part 1: Binary graph encoding over `Fin 4` -/

private def encBit (b : Bool) : Fin 4 := if b then 1 else 0

private def encBits (v : List Bool) : List (Fin 4) := v.map encBit

private def encEdge (e : List Bool × List Bool) : List (Fin 4) :=
  encBits e.1 ++ [2] ++ encBits e.2 ++ [3]

private def encGraph (s : List Bool) (es : List (List Bool × List Bool)) (t : List Bool) :
    List (Fin 4) :=
  encBits s ++ [3] ++ es.flatMap encEdge ++ encBits t

private def isBitSym : Sym 4 → Bool
  | some (some 0) => true
  | some (some 1) => true
  | _ => false

private def isCharSym : Sym 4 → Bool
  | some (some _) => true
  | _ => false

/- ### Part 2: Explicit 16-state `2NFA(2)` automaton `M_reach` for `STCON` -/

-- States (Fin 16):
--  0: q_start    (both heads on ⊢; step head 1 right to start of s -> 1)
--  1: q1_ready   (head 1 at current vertex x; branch to 2 [test t] or 5 [find edge])
--  2: q1_to_end  (move head 2 right to ⊣, then step left -> 3)
--  3: q1_back_t  (move head 2 left over {0,1} to last ';', then step right -> 4)
--  4: q1_cmp_t   (lockstep match (0,0)/(1,1); on (';', ⊣) -> 15)
--  5: q1_rewind  (move head 2 left to ⊢, then step right -> 6)
--  6: q1_scan    (move head 2 right across tape; on ';' branch right -> 7)
--  7: q1_cmp_e   (lockstep match (0,0)/(1,1); on (';', '->') step head 2 right -> 8)
--  8..14: exact head-1 / head-2 mirror of 1..7 (head 2 holds current vertex x, transitions to 1 or 15)
-- 15: q_accept
private def deltaReach (q : Fin 16) (a b : Sym 4) : Finset (Fin 16 × Fin 3 × Fin 3) :=
  match q.1 with
  | 0 => if a = none ∧ b = none then {(1, 2, 1)} else ∅
  | 1 => {(2, 1, 1), (5, 1, 1)}
  | 2 => if b = some none then {(3, 1, 0)} else {(2, 1, 2)}
  | 3 =>
      if isBitSym b then {(3, 1, 0)}
      else if b = some (some 3) then {(4, 1, 2)}
      else ∅
  | 4 =>
      if a = some (some 0) ∧ b = some (some 0) then {(4, 2, 2)}
      else if a = some (some 1) ∧ b = some (some 1) then {(4, 2, 2)}
      else if a = some (some 3) ∧ b = some none then {(15, 1, 1)}
      else ∅
  | 5 => if b = none then {(6, 1, 2)} else {(5, 1, 0)}
  | 6 =>
      if b = some (some 3) then {(6, 1, 2), (7, 1, 2)}
      else if isCharSym b then {(6, 1, 2)}
      else ∅
  | 7 =>
      if a = some (some 0) ∧ b = some (some 0) then {(7, 2, 2)}
      else if a = some (some 1) ∧ b = some (some 1) then {(7, 2, 2)}
      else if a = some (some 3) ∧ b = some (some 2) then {(8, 1, 2)}
      else ∅
  | 8 => {(9, 1, 1), (12, 1, 1)}
  | 9 => if a = some none then {(10, 0, 1)} else {(9, 2, 1)}
  | 10 =>
      if isBitSym a then {(10, 0, 1)}
      else if a = some (some 3) then {(11, 2, 1)}
      else ∅
  | 11 =>
      if a = some (some 0) ∧ b = some (some 0) then {(11, 2, 2)}
      else if a = some (some 1) ∧ b = some (some 1) then {(11, 2, 2)}
      else if a = some none ∧ b = some (some 3) then {(15, 1, 1)}
      else ∅
  | 12 => if a = none then {(13, 2, 1)} else {(12, 0, 1)}
  | 13 =>
      if a = some (some 3) then {(13, 2, 1), (14, 2, 1)}
      else if isCharSym a then {(13, 2, 1)}
      else ∅
  | 14 =>
      if a = some (some 0) ∧ b = some (some 0) then {(14, 2, 2)}
      else if a = some (some 1) ∧ b = some (some 1) then {(14, 2, 2)}
      else if a = some (some 2) ∧ b = some (some 3) then {(1, 2, 1)}
      else ∅
  | _ => ∅

private def M_reach : Automaton 4 16 where
  start := 0
  accept := {15}
  δ := deltaReach

/- ### Part 3: Tape indexing helpers and structural predicates -/

private lemma tapeAt_zero (w : List (Fin 4)) : tapeAt w 0 = none := by
  simp [tapeAt]

private lemma tapeAt_end (w : List (Fin 4)) : tapeAt w (w.length + 1) = some none := by
  simp [tapeAt]

private lemma tapeAt_pos (w : List (Fin 4)) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ w.length) :
    tapeAt w i = some (some (w[i - 1]'(by omega))) := by
  unfold tapeAt
  have h1 : i ≠ 0 := by omega
  have h2 : i ≠ w.length + 1 := by omega
  simp [h1, h2, List.getElem?_eq_getElem (by omega : i - 1 < w.length)]

private lemma encBit_ne_two (b : Bool) : encBit b ≠ 2 := by
  cases b <;> decide

private lemma encBit_ne_three (b : Bool) : encBit b ≠ 3 := by
  cases b <;> decide

private lemma encBit_inj : Function.Injective encBit := by
  intro a b hab
  cases a <;> cases b <;> simp_all [encBit]

private lemma isBitSym_encBit (b : Bool) : isBitSym (some (some (encBit b))) = true := by
  cases b <;> rfl

/-- Position `p` in `w` reads `encBits rem` followed immediately by `;`. -/
private def TailPos (w : List (Fin 4)) (p : ℕ) (rem : List Bool) : Prop :=
  1 ≤ p ∧ p + rem.length ≤ w.length ∧
  (∀ k (hk : k < rem.length), tapeAt w (p + k) = some (some (encBit (rem[k]'hk)))) ∧
  tapeAt w (p + rem.length) = some (some 3)

/-- Position `p` in `w` reads `encBits rem` followed immediately by `⊣`. -/
private def TargetTailPos (w : List (Fin 4)) (p : ℕ) (rem : List Bool) : Prop :=
  1 ≤ p ∧ p + rem.length = w.length + 1 ∧
  (∀ k (hk : k < rem.length), tapeAt w (p + k) = some (some (encBit (rem[k]'hk)))) ∧
  tapeAt w (p + rem.length) = some none

/-- Position `p` in `w` reads `encBits rem_u`, then `→`, then `encBits v`, then `;`. -/
private def EdgeTailPos (w : List (Fin 4)) (p : ℕ) (rem_u v : List Bool) : Prop :=
  1 ≤ p ∧ p + rem_u.length + 1 + v.length ≤ w.length ∧
  (∀ k (hk : k < rem_u.length), tapeAt w (p + k) = some (some (encBit (rem_u[k]'hk)))) ∧
  tapeAt w (p + rem_u.length) = some (some 2) ∧
  TailPos w (p + rem_u.length + 1) v

private lemma tailPos_cons_inv {w : List (Fin 4)} {p : ℕ} {b : Bool} {rem : List Bool}
    (h : TailPos w p (b :: rem)) :
    tapeAt w p = some (some (encBit b)) ∧ TailPos w (p + 1) rem := by
  rcases h with ⟨hp1, hplen, hbits, hend⟩
  refine ⟨by simpa using hbits 0 (Nat.succ_pos _), by omega, by simp at hplen; omega, ?_, ?_⟩
  · intro k hk
    have := hbits (k + 1) (Nat.succ_lt_succ hk)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hend

private lemma tailPos_nil_inv {w : List (Fin 4)} {p : ℕ} (h : TailPos w p []) :
    tapeAt w p = some (some 3) := by
  simpa using h.2.2.2

private lemma targetTailPos_cons_inv {w : List (Fin 4)} {p : ℕ} {b : Bool} {rem : List Bool}
    (h : TargetTailPos w p (b :: rem)) :
    tapeAt w p = some (some (encBit b)) ∧ TargetTailPos w (p + 1) rem := by
  rcases h with ⟨hp1, hplen, hbits, hend⟩
  refine ⟨by simpa using hbits 0 (Nat.succ_pos _), by omega, by simp at hplen; omega, ?_, ?_⟩
  · intro k hk
    have := hbits (k + 1) (Nat.succ_lt_succ hk)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hend

private lemma targetTailPos_nil_inv {w : List (Fin 4)} {p : ℕ} (h : TargetTailPos w p []) :
    tapeAt w p = some none := by
  simpa using h.2.2.2

private lemma edgeTailPos_cons_inv {w : List (Fin 4)} {p : ℕ} {b : Bool} {rem v : List Bool}
    (h : EdgeTailPos w p (b :: rem) v) :
    tapeAt w p = some (some (encBit b)) ∧ EdgeTailPos w (p + 1) rem v := by
  rcases h with ⟨hp1, hplen, hbits, harrow, hv⟩
  refine ⟨by simpa using hbits 0 (Nat.succ_pos _), by omega, by simp at hplen; omega, ?_, ?_, ?_⟩
  · intro k hk
    have := hbits (k + 1) (Nat.succ_lt_succ hk)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using harrow
  · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hv

private lemma edgeTailPos_nil_inv {w : List (Fin 4)} {p : ℕ} {v : List Bool}
    (h : EdgeTailPos w p [] v) :
    tapeAt w p = some (some 2) ∧ TailPos w (p + 1) v := by
  exact ⟨by simpa using h.2.2.2.1, by simpa using h.2.2.2.2⟩

private lemma encGraph_pos_ge_one (s : List Bool) (es : List (List Bool × List Bool))
    (t : List Bool) : 1 ≤ (encGraph s es t).length := by
  simp [encGraph]; omega

private lemma tailPos_of_append {pre mid suf : List (Fin 4)} {x : List Bool}
    (hmid : mid = encBits x ++ [3]) :
    TailPos (pre ++ mid ++ suf) (pre.length + 1) x := by
  subst hmid
  refine ⟨by omega, by simp [encBits]; omega, ?_, ?_⟩
  · intro k hk
    rw [tapeAt_pos _ (by omega) (by simp [encBits]; omega)]
    have hidx : pre.length + 1 + k - 1 = pre.length + k := by omega
    simp only [hidx, List.append_assoc]
    rw [List.getElem_append_right (by omega)]
    have hsub : pre.length + k - pre.length = k := by omega
    simp only [hsub]
    rw [List.getElem_append_left (by simp [encBits]; exact hk)]
    simp [encBits]
  · rw [tapeAt_pos _ (by omega) (by simp [encBits]; omega)]
    have hidx : pre.length + 1 + x.length - 1 = pre.length + x.length := by omega
    simp only [hidx, List.append_assoc]
    rw [List.getElem_append_right (by omega)]
    have hsub : pre.length + x.length - pre.length = x.length := by omega
    simp only [hsub]
    rw [List.getElem_append_right (by simp [encBits])]
    simp [encBits]

private lemma edgeTailPos_of_append {pre suf : List (Fin 4)} {u v : List Bool} :
    EdgeTailPos (pre ++ encBits u ++ [2] ++ encBits v ++ [3] ++ suf) (pre.length + 1) u v := by
  let w := pre ++ encBits u ++ [2] ++ encBits v ++ [3] ++ suf
  have hwlen : w.length = pre.length + u.length + 1 + v.length + 1 + suf.length := by
    simp [w, encBits]; omega
  refine ⟨by omega, by dsimp only [w] at hwlen; omega, ?_, ?_, ?_⟩
  · intro k hk
    rw [tapeAt_pos w (by omega) (by omega)]
    have hidx : pre.length + 1 + k - 1 = pre.length + k := by omega
    simp only [w, hidx, List.append_assoc]
    rw [List.getElem_append_right (by omega)]
    have hsub : pre.length + k - pre.length = k := by omega
    simp only [hsub]
    rw [List.getElem_append_left (by simp [encBits]; exact hk)]
    simp [encBits]
  · rw [tapeAt_pos w (by omega) (by omega)]
    have hidx : pre.length + 1 + u.length - 1 = pre.length + u.length := by omega
    simp only [w, hidx, List.append_assoc]
    rw [List.getElem_append_right (by omega)]
    have hsub : pre.length + u.length - pre.length = u.length := by omega
    simp only [hsub]
    rw [List.getElem_append_right (by simp [encBits])]
    have h0 : u.length - (encBits u).length = 0 := by simp [encBits]
    simp [h0]
  · have ht := tailPos_of_append (pre := pre ++ encBits u ++ [2]) (mid := encBits v ++ [3])
      (suf := suf) (x := v) rfl
    have hweq : pre ++ encBits u ++ [2] ++ (encBits v ++ [3]) ++ suf = w := by
      simp [w, List.append_assoc]
    rw [hweq] at ht
    have hpos : (pre ++ encBits u ++ [2]).length + 1 = pre.length + 1 + u.length + 1 := by
      simp [encBits]; omega
    rwa [hpos] at ht

private lemma start_tailPos (s : List Bool) (es : List (List Bool × List Bool)) (t : List Bool) :
    TailPos (encGraph s es t) 1 s := by
  have h := tailPos_of_append (pre := []) (mid := encBits s ++ [3])
    (suf := es.flatMap encEdge ++ encBits t) (x := s) rfl
  simpa [encGraph, List.append_assoc] using h

private lemma prefix_getLast (s : List Bool) (es : List (List Bool × List Bool)) :
    (encBits s ++ [3] ++ es.flatMap encEdge).getLast (by simp) = 3 := by
  induction es using List.reverseRecOn with
  | nil => simp
  | append_singleton es' e _ =>
    have hflat : (encBits s ++ [3] ++ (es' ++ [e]).flatMap encEdge) =
        (encBits s ++ [3] ++ es'.flatMap encEdge ++ encBits e.1 ++ [2] ++ encBits e.2) ++ [3] := by
      simp [encEdge, List.append_assoc]
    simp only [hflat]
    exact List.getLast_append_singleton _

private lemma target_targetTailPos (s : List Bool) (es : List (List Bool × List Bool))
    (t : List Bool) :
    let w := encGraph s es t
    let pT := (encBits s ++ [3] ++ es.flatMap encEdge).length + 1
    tapeAt w (pT - 1) = some (some 3) ∧ TargetTailPos w pT t := by
  intro w pT
  have hw_eq : w = (encBits s ++ [3] ++ es.flatMap encEdge) ++ encBits t := by
    simp [w, encGraph, List.append_assoc]
  have hpT_len : pT + t.length = w.length + 1 := by
    simp [pT, hw_eq, encBits]
    omega
  have hsep : tapeAt w (pT - 1) = some (some 3) := by
    have hlast := prefix_getLast s es
    have hpos1 : 1 ≤ pT - 1 := by simp [pT]; omega
    have hpos2 : pT - 1 ≤ w.length := by simp [pT, hw_eq]
    rw [tapeAt_pos w hpos1 hpos2]
    have hidx : pT - 1 - 1 = (encBits s ++ [3] ++ es.flatMap encEdge).length - 1 := by
      simp [pT]
    have hget : w[pT - 1 - 1]'(by omega) =
        (encBits s ++ [3] ++ es.flatMap encEdge).getLast (by simp) := by
      have hpre_pos : 0 < (encBits s ++ [3] ++ es.flatMap encEdge).length := by simp
      simp only [hw_eq, hidx]
      rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
    rw [hget, hlast]
  refine ⟨hsep, by omega, hpT_len, ?_, ?_⟩
  · intro k hk
    rw [tapeAt_pos w (by omega) (by omega)]
    have hidx : pT + k - 1 = (encBits s ++ [3] ++ es.flatMap encEdge).length + k := by
      simp [pT]
    simp only [hw_eq, hidx]
    rw [List.getElem_append_right (by omega)]
    simp [encBits]
  · rw [hpT_len, tapeAt_end]

private lemma edge_exists_pos {s t : List Bool} {es : List (List Bool × List Bool)}
    {u v : List Bool} (hmem : (u, v) ∈ es) :
    ∃ p : ℕ, 1 ≤ p ∧ tapeAt (encGraph s es t) (p - 1) = some (some 3) ∧
      EdgeTailPos (encGraph s es t) p u v := by
  obtain ⟨es₁, es₂, rfl⟩ := List.append_of_mem hmem
  let w := encGraph s (es₁ ++ (u, v) :: es₂) t
  let pref : List (Fin 4) := encBits s ++ [3] ++ es₁.flatMap encEdge
  let suf : List (Fin 4) := es₂.flatMap encEdge ++ encBits t
  have hw : w = pref ++ encBits u ++ [2] ++ encBits v ++ [3] ++ suf := by
    simp [w, encGraph, pref, suf, encEdge, List.append_assoc]
  have hsep : tapeAt w pref.length = some (some 3) := by
    have hlast : pref.getLast (by simp [pref]) = 3 := prefix_getLast s es₁
    have h1 : 1 ≤ pref.length := by simp [pref]; omega
    have h2 : pref.length ≤ w.length := by simp [hw]
    rw [tapeAt_pos w h1 h2]
    have hget : w[pref.length - 1]'(by omega) = pref.getLast (by simp [pref]) := by
      simp only [hw, List.append_assoc]
      rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
    rw [hget, hlast]
  refine ⟨pref.length + 1, by omega, by simpa using hsep, ?_⟩
  change EdgeTailPos w (pref.length + 1) u v
  rw [hw]
  exact edgeTailPos_of_append

private lemma semicolons_classify (s t : List Bool) (es : List (List Bool × List Bool)) :
    ∀ p : ℕ, 1 ≤ p → p ≤ (encGraph s es t).length →
      tapeAt (encGraph s es t) p = some (some 3) →
      (∃ u v : List Bool, (u, v) ∈ es ∧ EdgeTailPos (encGraph s es t) (p + 1) u v) ∨
      TargetTailPos (encGraph s es t) (p + 1) t := by
  let w := encGraph s es t
  have hsplit : ∀ (pre : List (Fin 4)) (es' : List (List Bool × List Bool)) (i : ℕ)
      (hi : i < (es'.flatMap encEdge).length),
      (es'.flatMap encEdge)[i]'hi = 3 →
      ∃ es₁ e es₂, es' = es₁ ++ e :: es₂ ∧
        i + 1 = (es₁.flatMap encEdge).length + (encEdge e).length := by
    intro _ es'
    induction es' with
    | nil => intro i hi; simp at hi
    | cons e es' ih =>
      intro i hi h3
      simp only [List.flatMap_cons] at hi h3 ⊢
      by_cases hlt : i < (encEdge e).length
      · rw [List.getElem_append_left hlt] at h3
        have hi_eq : i + 1 = (encEdge e).length := by
          unfold encEdge at hlt h3 ⊢
          have hno3 : ∀ x ∈ encBits e.1 ++ [2] ++ encBits e.2, x ≠ 3 := by
            intro x hx
            simp only [List.mem_append, List.mem_singleton, encBits, List.mem_map] at hx
            rcases hx with (⟨b, _, rfl⟩ | rfl) | ⟨b, _, rfl⟩
            · exact encBit_ne_three b
            · decide
            · exact encBit_ne_three b
          by_contra hne
          have hj : i < (encBits e.1 ++ [2] ++ encBits e.2).length := by
            simp only [List.length_append, List.length_singleton] at hlt hne ⊢
            omega
          rw [List.getElem_append_left hj] at h3
          exact hno3 _ (List.getElem_mem hj) h3
        exact ⟨[], e, es', rfl, by simpa using hi_eq⟩
      · rw [List.getElem_append_right (by omega)] at h3
        have hlen_c : (encEdge e ++ es'.flatMap encEdge).length =
            (encEdge e).length + (es'.flatMap encEdge).length := List.length_append
        obtain ⟨es₁, e', es₂, rfl, hlen⟩ := ih (i - (encEdge e).length) (by omega) h3
        refine ⟨e :: es₁, e', es₂, rfl, ?_⟩
        simp only [List.flatMap_cons, List.length_append]
        omega
  intro p hp1 hp2 hp3
  have hp2' : p ≤ w.length := hp2
  rw [tapeAt_pos w hp1 hp2'] at hp3
  have hval : w[p - 1]'(by omega) = 3 := by simpa using hp3
  have hw_eq : w = encBits s ++ [3] ++ es.flatMap encEdge ++ encBits t := rfl
  have hnot_s : ¬ p - 1 < (encBits s).length := by
    intro hlt
    have : w[p - 1]'(by omega) = (encBits s)[p - 1]'hlt := by
      simp only [hw_eq, List.append_assoc]
      rw [List.getElem_append_left hlt]
    simp only [this, encBits, List.getElem_map] at hval
    exact encBit_ne_three _ hval
  have hnot_t : ¬ (encBits s ++ [3] ++ es.flatMap encEdge).length ≤ p - 1 := by
    intro hge
    have hlt_t : p - 1 - (encBits s ++ [3] ++ es.flatMap encEdge).length < (encBits t).length := by
      have hlen_w : w.length = (encBits s ++ [3] ++ es.flatMap encEdge).length + (encBits t).length := by
        simp [hw_eq]; omega
      omega
    have : w[p - 1]'(by omega) =
        (encBits t)[p - 1 - (encBits s ++ [3] ++ es.flatMap encEdge).length]'hlt_t := by
      simp only [hw_eq]
      rw [List.getElem_append_right hge]
    simp only [this, encBits, List.getElem_map] at hval
    exact encBit_ne_three _ hval
  by_cases hfirst : p - 1 = (encBits s).length
  · cases es with
    | nil =>
      right
      have ht := (target_targetTailPos s [] t).2
      have hpeq : p + 1 = (encBits s ++ [3] ++ [].flatMap encEdge).length + 1 := by
        simp; omega
      rw [hpeq]
      exact ht
    | cons e es' =>
      left
      refine ⟨e.1, e.2, List.mem_cons_self, ?_⟩
      have hw' : (encBits s ++ [3]) ++ encBits e.1 ++ [2] ++ encBits e.2 ++ [3] ++
          (es'.flatMap encEdge ++ encBits t) = encGraph s (e :: es') t := by
        simp [encGraph, encEdge, List.append_assoc]
      have hpeq : p + 1 = (encBits s ++ [3]).length + 1 := by simp; omega
      rw [hpeq, ← hw']
      exact edgeTailPos_of_append
  · have hin_es : p - 1 - (encBits s ++ [3]).length < (es.flatMap encEdge).length := by
      have hlen1 : (encBits s ++ [3] ++ es.flatMap encEdge).length =
          (encBits s ++ [3]).length + (es.flatMap encEdge).length := List.length_append
      have hlen2 : (encBits s ++ [3]).length = (encBits s).length + 1 := by simp
      omega
    have hval_es : (es.flatMap encEdge)[p - 1 - (encBits s ++ [3]).length]'hin_es = 3 := by
      have hget : w[p - 1]'(by omega) =
          (es.flatMap encEdge)[p - 1 - (encBits s ++ [3]).length]'hin_es := by
        simp only [hw_eq]
        rw [List.getElem_append_left (by omega)]
        rw [List.getElem_append_right (by simp; omega)]
      rw [← hget, hval]
    obtain ⟨es₁, e, es₂, hes_eq, hlen⟩ :=
      hsplit (encBits s ++ [3]) es (p - 1 - (encBits s ++ [3]).length) hin_es hval_es
    cases es₂ with
    | nil =>
      right
      have ht := (target_targetTailPos s es t).2
      have hpeq : p + 1 = (encBits s ++ [3] ++ es.flatMap encEdge).length + 1 := by
        rw [hes_eq]
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.length_append, List.length_singleton] at hlen ⊢
        omega
      rw [hpeq]
      exact ht
    | cons e₂ es₃ =>
      left
      refine ⟨e₂.1, e₂.2, by rw [hes_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
      let pref : List (Fin 4) := encBits s ++ [3] ++ es₁.flatMap encEdge ++ encEdge e
      have hpeq : p + 1 = pref.length + 1 := by
        simp only [pref, List.length_append, List.length_singleton] at hlen ⊢
        omega
      have hw' : pref ++ encBits e₂.1 ++ [2] ++ encBits e₂.2 ++ [3] ++
          (es₃.flatMap encEdge ++ encBits t) = encGraph s es t := by
        simp [encGraph, hes_eq, pref, encEdge, List.append_assoc]
      rw [hpeq, ← hw']
      exact edgeTailPos_of_append

/- ### Part 4: Unconditional completeness and soundness of `M_reach` for `STCON` -/

private lemma step_mk {w : List (Fin 4)} {q q' : Fin 16} {h₁ h₂ h₁' h₂' : ℕ}
    {d₁ d₂ : Fin 3}
    (hmem : (q', d₁, d₂) ∈ deltaReach q (tapeAt w h₁) (tapeAt w h₂))
    (hh₁ : (h₁' : ℤ) = shift h₁ d₁) (hh₂ : (h₂' : ℤ) = shift h₂ d₂)
    (hb₁ : h₁' ≤ w.length + 1) (hb₂ : h₂' ≤ w.length + 1) :
    M_reach.Step w (q, h₁, h₂) (q', h₁', h₂') := by
  refine ⟨d₁, d₂, hmem, hh₁, hh₂, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

private lemma reach_q1_to_end {w : List (Fin 4)} (h₁ : ℕ) (hh₁ : h₁ ≤ w.length + 1) :
    ∀ h₂ : ℕ, h₂ ≤ w.length + 1 →
      Relation.ReflTransGen (M_reach.Step w) (2, h₁, h₂) (2, h₁, w.length + 1) := by
  intro h₂
  suffices h : ∀ d : ℕ, ∀ h₂ : ℕ, w.length + 1 - h₂ = d → h₂ ≤ w.length + 1 →
      Relation.ReflTransGen (M_reach.Step w) (2, h₁, h₂) (2, h₁, w.length + 1) by
    exact h _ h₂ rfl
  intro d
  induction d with
  | zero =>
    intro h₂ hd hle
    have heq : h₂ = w.length + 1 := by omega
    subst heq; exact Relation.ReflTransGen.refl
  | succ d ih =>
    intro h₂ hd hle
    have hne : tapeAt w h₂ ≠ some none := by
      unfold tapeAt
      split_ifs with h0 hend
      · simp
      · omega
      · have hlt : h₂ - 1 < w.length := by omega
        simp [List.getElem?_eq_getElem hlt]
    have hstep : M_reach.Step w (2, h₁, h₂) (2, h₁, h₂ + 1) :=
      step_mk (d₁ := 1) (d₂ := 2) (by simp [deltaReach, hne])
        (by simp [shift]) (by simp [shift]; ring) hh₁ (by omega)
    exact Relation.ReflTransGen.head hstep (ih (h₂ + 1) (by omega) (by omega))

private lemma reach_q1_rewind {w : List (Fin 4)} (h₁ : ℕ) (hh₁ : h₁ ≤ w.length + 1) :
    ∀ h₂ : ℕ, h₂ ≤ w.length + 1 →
      Relation.ReflTransGen (M_reach.Step w) (5, h₁, h₂) (5, h₁, 0) := by
  intro h₂
  induction h₂ with
  | zero => intro _; exact Relation.ReflTransGen.refl
  | succ h₂ ih =>
    intro hle
    have hne : tapeAt w (h₂ + 1) ≠ none := by
      unfold tapeAt; split_ifs <;> simp_all
    have hstep : M_reach.Step w (5, h₁, h₂ + 1) (5, h₁, h₂) :=
      step_mk (d₁ := 1) (d₂ := 0) (by simp [deltaReach, hne])
        (by simp [shift]) (by simp [shift]) hh₁ (by omega)
    exact Relation.ReflTransGen.head hstep (ih (by omega))

private lemma reach_q1_scan {w : List (Fin 4)} (h₁ : ℕ) (hh₁ : h₁ ≤ w.length + 1) :
    ∀ h₂ : ℕ, 1 ≤ h₂ → h₂ ≤ w.length →
      Relation.ReflTransGen (M_reach.Step w) (6, h₁, 1) (6, h₁, h₂) := by
  intro h₂
  induction h₂ with
  | zero => intro h; omega
  | succ h₂ ih =>
    intro _ hle
    by_cases h0 : h₂ = 0
    · subst h0; exact Relation.ReflTransGen.refl
    · have hprev := ih (by omega) (by omega)
      have hchar : isCharSym (tapeAt w h₂) = true := by
        rw [tapeAt_pos w (by omega) (by omega)]; rfl
      have hmem : ((6 : Fin 16), (1 : Fin 3), (2 : Fin 3)) ∈ deltaReach 6 (tapeAt w h₁) (tapeAt w h₂) := by
        dsimp only [deltaReach]
        by_cases h3 : tapeAt w h₂ = some (some 3) <;> simp [h3, hchar]
      have hstep : M_reach.Step w (6, h₁, h₂) (6, h₁, h₂ + 1) :=
        step_mk hmem (by simp [shift]) (by simp [shift]; ring) hh₁ (by omega)
      exact Relation.ReflTransGen.tail hprev hstep

private lemma reach_q1_back_t {s t : List Bool} {es : List (List Bool × List Bool)}
    {h₁ : ℕ} (hh₁ : h₁ ≤ (encGraph s es t).length + 1) :
    let w := encGraph s es t
    let pT := (encBits s ++ [3] ++ es.flatMap encEdge).length + 1
    Relation.ReflTransGen (M_reach.Step w) (3, h₁, w.length) (4, h₁, pT) := by
  intro w pT
  have hT := target_targetTailPos s es t
  have hpT_ge : 1 ≤ pT := hT.2.1
  have hpT_len : pT + t.length = w.length + 1 := hT.2.2.1
  have hwalk : ∀ k : ℕ, k ≤ t.length →
      Relation.ReflTransGen (M_reach.Step w) (3, h₁, pT + k - 1) (3, h₁, pT - 1) := by
    intro k
    induction k with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      have hbit : isBitSym (tapeAt w (pT + k)) = true := by
        rw [hT.2.2.2.1 k (by omega)]
        exact isBitSym_encBit _
      have hstep : M_reach.Step w (3, h₁, pT + k) (3, h₁, pT + k - 1) :=
        step_mk (d₁ := 1) (d₂ := 0) (by simp [deltaReach, hbit])
          (by simp [shift]) (by simp [shift]; omega) hh₁ (by omega)
      have hidx : pT + (k + 1) - 1 = pT + k := by omega
      rw [hidx]
      exact Relation.ReflTransGen.head hstep (ih (by omega))
  have hlen : pT + t.length - 1 = w.length := by omega
  have h1 := hwalk t.length le_rfl
  rw [hlen] at h1
  have hsep : tapeAt w (pT - 1) = some (some 3) := hT.1
  have hstep : M_reach.Step w (3, h₁, pT - 1) (4, h₁, pT) :=
    step_mk (d₁ := 1) (d₂ := 2) (by simp [deltaReach, hsep, isBitSym])
      (by simp [shift]) (by simp [shift]; omega) hh₁ (by omega)
  exact Relation.ReflTransGen.tail h1 hstep

private lemma reach_q1_cmp_t {w : List (Fin 4)} :
    ∀ (x : List Bool) (p₁ p₂ : ℕ), TailPos w p₁ x → TargetTailPos w p₂ x →
      Relation.ReflTransGen (M_reach.Step w) (4, p₁, p₂) (15, p₁ + x.length, p₂ + x.length) := by
  intro x
  induction x with
  | nil =>
    intro p₁ p₂ h₁ h₂
    have ha := tailPos_nil_inv h₁
    have hb := targetTailPos_nil_inv h₂
    have hstep : M_reach.Step w (4, p₁, p₂) (15, p₁, p₂) :=
      step_mk (d₁ := 1) (d₂ := 1) (by simp [deltaReach, ha, hb])
        (by simp [shift]) (by simp [shift]) (by have := h₁.2.1; omega) (by have := h₂.2.1; omega)
    simpa using Relation.ReflTransGen.single hstep
  | cons b rem ih =>
    intro p₁ p₂ h₁ h₂
    obtain ⟨ha, h₁'⟩ := tailPos_cons_inv h₁
    obtain ⟨hb, h₂'⟩ := targetTailPos_cons_inv h₂
    have hmem : ((4 : Fin 16), (2 : Fin 3), (2 : Fin 3)) ∈ deltaReach 4 (tapeAt w p₁) (tapeAt w p₂) := by
      cases b <;> simp [deltaReach, ha, hb, encBit]
    have hstep : M_reach.Step w (4, p₁, p₂) (4, p₁ + 1, p₂ + 1) :=
      step_mk hmem (by simp [shift]; ring) (by simp [shift]; ring)
        (by have := h₁.2.1; simp at this; omega) (by have := h₂.2.1; simp at this; omega)
    have hrest := ih (p₁ + 1) (p₂ + 1) h₁' h₂'
    have heq1 : p₁ + 1 + rem.length = p₁ + (b :: rem).length := by simp; omega
    have heq2 : p₂ + 1 + rem.length = p₂ + (b :: rem).length := by simp; omega
    rw [heq1, heq2] at hrest
    exact Relation.ReflTransGen.head hstep hrest

private lemma reach_q1_cmp_e {w : List (Fin 4)} :
    ∀ (u v : List Bool) (p₁ p₂ : ℕ), TailPos w p₁ u → EdgeTailPos w p₂ u v →
      Relation.ReflTransGen (M_reach.Step w) (7, p₁, p₂)
        (8, p₁ + u.length, p₂ + u.length + 1) := by
  intro u
  induction u with
  | nil =>
    intro v p₁ p₂ h₁ h₂
    have ha := tailPos_nil_inv h₁
    obtain ⟨hb, hv⟩ := edgeTailPos_nil_inv h₂
    have hstep : M_reach.Step w (7, p₁, p₂) (8, p₁, p₂ + 1) :=
      step_mk (d₁ := 1) (d₂ := 2) (by simp [deltaReach, ha, hb])
        (by simp [shift]) (by simp [shift]; ring)
        (by have := h₁.2.1; omega) (by have := hv.2.1; omega)
    simpa using Relation.ReflTransGen.single hstep
  | cons b rem ih =>
    intro v p₁ p₂ h₁ h₂
    obtain ⟨ha, h₁'⟩ := tailPos_cons_inv h₁
    obtain ⟨hb, h₂'⟩ := edgeTailPos_cons_inv h₂
    have hmem : ((7 : Fin 16), (2 : Fin 3), (2 : Fin 3)) ∈ deltaReach 7 (tapeAt w p₁) (tapeAt w p₂) := by
      cases b <;> simp [deltaReach, ha, hb, encBit]
    have hstep : M_reach.Step w (7, p₁, p₂) (7, p₁ + 1, p₂ + 1) :=
      step_mk hmem (by simp [shift]; ring) (by simp [shift]; ring)
        (by have := h₁.2.1; simp at this; omega) (by have := h₂.2.1; simp at this; omega)
    have hrest := ih v (p₁ + 1) (p₂ + 1) h₁' h₂'
    have heq1 : p₁ + 1 + rem.length = p₁ + (b :: rem).length := by simp; omega
    have heq2 : p₂ + 1 + rem.length + 1 = p₂ + (b :: rem).length + 1 := by simp; omega
    rw [heq1, heq2] at hrest
    exact Relation.ReflTransGen.head hstep hrest

private lemma reach_q2_to_end {w : List (Fin 4)} (h₂ : ℕ) (hh₂ : h₂ ≤ w.length + 1) :
    ∀ h₁ : ℕ, h₁ ≤ w.length + 1 →
      Relation.ReflTransGen (M_reach.Step w) (9, h₁, h₂) (9, w.length + 1, h₂) := by
  intro h₁
  suffices h : ∀ d : ℕ, ∀ h₁ : ℕ, w.length + 1 - h₁ = d → h₁ ≤ w.length + 1 →
      Relation.ReflTransGen (M_reach.Step w) (9, h₁, h₂) (9, w.length + 1, h₂) by
    exact h _ h₁ rfl
  intro d
  induction d with
  | zero =>
    intro h₁ hd hle
    have heq : h₁ = w.length + 1 := by omega
    subst heq; exact Relation.ReflTransGen.refl
  | succ d ih =>
    intro h₁ hd hle
    have hne : tapeAt w h₁ ≠ some none := by
      unfold tapeAt
      split_ifs with h0 hend
      · simp
      · omega
      · have hlt : h₁ - 1 < w.length := by omega
        simp [List.getElem?_eq_getElem hlt]
    have hstep : M_reach.Step w (9, h₁, h₂) (9, h₁ + 1, h₂) :=
      step_mk (d₁ := 2) (d₂ := 1) (by simp [deltaReach, hne])
        (by simp [shift]; ring) (by simp [shift]) (by omega) hh₂
    exact Relation.ReflTransGen.head hstep (ih (h₁ + 1) (by omega) (by omega))

private lemma reach_q2_rewind {w : List (Fin 4)} (h₂ : ℕ) (hh₂ : h₂ ≤ w.length + 1) :
    ∀ h₁ : ℕ, h₁ ≤ w.length + 1 →
      Relation.ReflTransGen (M_reach.Step w) (12, h₁, h₂) (12, 0, h₂) := by
  intro h₁
  induction h₁ with
  | zero => intro _; exact Relation.ReflTransGen.refl
  | succ h₁ ih =>
    intro hle
    have hne : tapeAt w (h₁ + 1) ≠ none := by
      unfold tapeAt; split_ifs <;> simp_all
    have hstep : M_reach.Step w (12, h₁ + 1, h₂) (12, h₁, h₂) :=
      step_mk (d₁ := 0) (d₂ := 1) (by simp [deltaReach, hne])
        (by simp [shift]) (by simp [shift]) (by omega) hh₂
    exact Relation.ReflTransGen.head hstep (ih (by omega))

private lemma reach_q2_scan {w : List (Fin 4)} (h₂ : ℕ) (hh₂ : h₂ ≤ w.length + 1) :
    ∀ h₁ : ℕ, 1 ≤ h₁ → h₁ ≤ w.length →
      Relation.ReflTransGen (M_reach.Step w) (13, 1, h₂) (13, h₁, h₂) := by
  intro h₁
  induction h₁ with
  | zero => intro h; omega
  | succ h₁ ih =>
    intro _ hle
    by_cases h0 : h₁ = 0
    · subst h0; exact Relation.ReflTransGen.refl
    · have hprev := ih (by omega) (by omega)
      have hchar : isCharSym (tapeAt w h₁) = true := by
        rw [tapeAt_pos w (by omega) (by omega)]; rfl
      have hmem : ((13 : Fin 16), (2 : Fin 3), (1 : Fin 3)) ∈ deltaReach 13 (tapeAt w h₁) (tapeAt w h₂) := by
        dsimp only [deltaReach]
        by_cases h3 : tapeAt w h₁ = some (some 3) <;> simp [h3, hchar]
      have hstep : M_reach.Step w (13, h₁, h₂) (13, h₁ + 1, h₂) :=
        step_mk hmem (by simp [shift]; ring) (by simp [shift]) (by omega) hh₂
      exact Relation.ReflTransGen.tail hprev hstep

private lemma reach_q2_back_t {s t : List Bool} {es : List (List Bool × List Bool)}
    {h₂ : ℕ} (hh₂ : h₂ ≤ (encGraph s es t).length + 1) :
    let w := encGraph s es t
    let pT := (encBits s ++ [3] ++ es.flatMap encEdge).length + 1
    Relation.ReflTransGen (M_reach.Step w) (10, w.length, h₂) (11, pT, h₂) := by
  intro w pT
  have hT := target_targetTailPos s es t
  have hpT_ge : 1 ≤ pT := hT.2.1
  have hpT_len : pT + t.length = w.length + 1 := hT.2.2.1
  have hwalk : ∀ k : ℕ, k ≤ t.length →
      Relation.ReflTransGen (M_reach.Step w) (10, pT + k - 1, h₂) (10, pT - 1, h₂) := by
    intro k
    induction k with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      have hbit : isBitSym (tapeAt w (pT + k)) = true := by
        rw [hT.2.2.2.1 k (by omega)]
        exact isBitSym_encBit _
      have hstep : M_reach.Step w (10, pT + k, h₂) (10, pT + k - 1, h₂) :=
        step_mk (d₁ := 0) (d₂ := 1) (by simp [deltaReach, hbit])
          (by simp [shift]; omega) (by simp [shift]) (by omega) hh₂
      have hidx : pT + (k + 1) - 1 = pT + k := by omega
      rw [hidx]
      exact Relation.ReflTransGen.head hstep (ih (by omega))
  have hlen : pT + t.length - 1 = w.length := by omega
  have h1 := hwalk t.length le_rfl
  rw [hlen] at h1
  have hsep : tapeAt w (pT - 1) = some (some 3) := hT.1
  have hstep : M_reach.Step w (10, pT - 1, h₂) (11, pT, h₂) :=
    step_mk (d₁ := 2) (d₂ := 1) (by simp [deltaReach, hsep, isBitSym])
      (by simp [shift]; omega) (by simp [shift]) (by omega) hh₂
  exact Relation.ReflTransGen.tail h1 hstep

private lemma reach_q2_cmp_t {w : List (Fin 4)} :
    ∀ (x : List Bool) (p₁ p₂ : ℕ), TargetTailPos w p₁ x → TailPos w p₂ x →
      Relation.ReflTransGen (M_reach.Step w) (11, p₁, p₂) (15, p₁ + x.length, p₂ + x.length) := by
  intro x
  induction x with
  | nil =>
    intro p₁ p₂ h₁ h₂
    have ha := targetTailPos_nil_inv h₁
    have hb := tailPos_nil_inv h₂
    have hstep : M_reach.Step w (11, p₁, p₂) (15, p₁, p₂) :=
      step_mk (d₁ := 1) (d₂ := 1) (by simp [deltaReach, ha, hb])
        (by simp [shift]) (by simp [shift]) (by have := h₁.2.1; omega) (by have := h₂.2.1; omega)
    simpa using Relation.ReflTransGen.single hstep
  | cons b rem ih =>
    intro p₁ p₂ h₁ h₂
    obtain ⟨ha, h₁'⟩ := targetTailPos_cons_inv h₁
    obtain ⟨hb, h₂'⟩ := tailPos_cons_inv h₂
    have hmem : ((11 : Fin 16), (2 : Fin 3), (2 : Fin 3)) ∈ deltaReach 11 (tapeAt w p₁) (tapeAt w p₂) := by
      cases b <;> simp [deltaReach, ha, hb, encBit]
    have hstep : M_reach.Step w (11, p₁, p₂) (11, p₁ + 1, p₂ + 1) :=
      step_mk hmem (by simp [shift]; ring) (by simp [shift]; ring)
        (by have := h₁.2.1; simp at this; omega) (by have := h₂.2.1; simp at this; omega)
    have hrest := ih (p₁ + 1) (p₂ + 1) h₁' h₂'
    have heq1 : p₁ + 1 + rem.length = p₁ + (b :: rem).length := by simp; omega
    have heq2 : p₂ + 1 + rem.length = p₂ + (b :: rem).length := by simp; omega
    rw [heq1, heq2] at hrest
    exact Relation.ReflTransGen.head hstep hrest

private lemma reach_q2_cmp_e {w : List (Fin 4)} :
    ∀ (u v : List Bool) (p₁ p₂ : ℕ), EdgeTailPos w p₁ u v → TailPos w p₂ u →
      Relation.ReflTransGen (M_reach.Step w) (14, p₁, p₂)
        (1, p₁ + u.length + 1, p₂ + u.length) := by
  intro u
  induction u with
  | nil =>
    intro v p₁ p₂ h₁ h₂
    obtain ⟨ha, hv⟩ := edgeTailPos_nil_inv h₁
    have hb := tailPos_nil_inv h₂
    have hstep : M_reach.Step w (14, p₁, p₂) (1, p₁ + 1, p₂) :=
      step_mk (d₁ := 2) (d₂ := 1) (by simp [deltaReach, ha, hb])
        (by simp [shift]; ring) (by simp [shift])
        (by have := hv.2.1; omega) (by have := h₂.2.1; omega)
    simpa using Relation.ReflTransGen.single hstep
  | cons b rem ih =>
    intro v p₁ p₂ h₁ h₂
    obtain ⟨ha, h₁'⟩ := edgeTailPos_cons_inv h₁
    obtain ⟨hb, h₂'⟩ := tailPos_cons_inv h₂
    have hmem : ((14 : Fin 16), (2 : Fin 3), (2 : Fin 3)) ∈ deltaReach 14 (tapeAt w p₁) (tapeAt w p₂) := by
      cases b <;> simp [deltaReach, ha, hb, encBit]
    have hstep : M_reach.Step w (14, p₁, p₂) (14, p₁ + 1, p₂ + 1) :=
      step_mk hmem (by simp [shift]; ring) (by simp [shift]; ring)
        (by have := h₁.2.1; simp at this; omega) (by have := h₂.2.1; simp at this; omega)
    have hrest := ih v (p₁ + 1) (p₂ + 1) h₁' h₂'
    have heq1 : p₁ + 1 + rem.length + 1 = p₁ + (b :: rem).length + 1 := by simp; omega
    have heq2 : p₂ + 1 + rem.length = p₂ + (b :: rem).length := by simp; omega
    rw [heq1, heq2] at hrest
    exact Relation.ReflTransGen.head hstep hrest

private lemma m_reach_complete {s t : List Bool} {es : List (List Bool × List Bool)}
    (hreach : Relation.ReflTransGen (fun u v => (u, v) ∈ es) s t) :
    M_reach.Accepts (encGraph s es t) := by
  let w := encGraph s es t
  have hw1 : 1 ≤ w.length := encGraph_pos_ge_one s es t
  have h0 : M_reach.Step w (0, 0, 0) (1, 1, 0) :=
    step_mk (d₁ := 2) (d₂ := 1) (by simp [deltaReach, tapeAt_zero])
      (by simp [shift]) (by simp [shift]) (by omega) (by omega)
  have hready : ∀ x : List Bool, Relation.ReflTransGen (fun u v => (u, v) ∈ es) s x →
      (∃ p h₂, TailPos w p x ∧ h₂ ≤ w.length + 1 ∧
        Relation.ReflTransGen (M_reach.Step w) (0, 0, 0) (1, p, h₂)) ∨
      (∃ h₁ p, TailPos w p x ∧ h₁ ≤ w.length + 1 ∧
        Relation.ReflTransGen (M_reach.Step w) (0, 0, 0) (8, h₁, p)) := by
    intro x hx
    induction hx with
    | refl =>
      exact Or.inl ⟨1, 0, start_tailPos s es t, by omega, Relation.ReflTransGen.single h0⟩
    | @tail u v _ huv ih =>
      obtain ⟨pE, hpE1, hpE_sep, hEdge⟩ := edge_exists_pos (s := s) (t := t) huv
      have hpE_le : pE - 1 ≤ w.length := by have := hEdge.2.1; dsimp only [w]; omega
      have hpE_ge1 : 1 ≤ pE - 1 := by
        by_contra h0'
        have hz : pE - 1 = 0 := by omega
        rw [hz, tapeAt_zero] at hpE_sep
        simp at hpE_sep
      rcases ih with ⟨p₁, h₂, hT₁, hh₂, hrun⟩ | ⟨h₁, p₂, hT₂, hh₁, hrun⟩
      · right
        have hh₁ : p₁ ≤ w.length + 1 := by have := hT₁.2.1; omega
        have s1 : M_reach.Step w (1, p₁, h₂) (5, p₁, h₂) :=
          step_mk (d₁ := 1) (d₂ := 1) (by simp [deltaReach]) (by simp [shift]) (by simp [shift]) hh₁ hh₂
        have s2 := reach_q1_rewind (w := w) p₁ hh₁ h₂ hh₂
        have s3 : M_reach.Step w (5, p₁, 0) (6, p₁, 1) :=
          step_mk (d₁ := 1) (d₂ := 2) (by simp [deltaReach, tapeAt_zero])
            (by simp [shift]) (by simp [shift]) hh₁ (by omega)
        have s4 := reach_q1_scan (w := w) p₁ hh₁ (pE - 1) hpE_ge1 hpE_le
        have s5 : M_reach.Step w (6, p₁, pE - 1) (7, p₁, pE) :=
          step_mk (d₁ := 1) (d₂ := 2) (by simp [deltaReach, w, hpE_sep])
            (by simp [shift]) (by simp [shift]; omega) hh₁ (by omega)
        have s6 := reach_q1_cmp_e u v p₁ pE hT₁ hEdge
        refine ⟨p₁ + u.length, pE + u.length + 1, hEdge.2.2.2.2, by have := hT₁.2.1; omega, ?_⟩
        exact (((((hrun.tail s1).trans s2).tail s3).trans s4).tail s5).trans s6
      · left
        have hh₂ : p₂ ≤ w.length + 1 := by have := hT₂.2.1; omega
        have s1 : M_reach.Step w (8, h₁, p₂) (12, h₁, p₂) :=
          step_mk (d₁ := 1) (d₂ := 1) (by simp [deltaReach]) (by simp [shift]) (by simp [shift]) hh₁ hh₂
        have s2 := reach_q2_rewind (w := w) p₂ hh₂ h₁ hh₁
        have s3 : M_reach.Step w (12, 0, p₂) (13, 1, p₂) :=
          step_mk (d₁ := 2) (d₂ := 1) (by simp [deltaReach, tapeAt_zero])
            (by simp [shift]) (by simp [shift]) (by omega) hh₂
        have s4 := reach_q2_scan (w := w) p₂ hh₂ (pE - 1) hpE_ge1 hpE_le
        have s5 : M_reach.Step w (13, pE - 1, p₂) (14, pE, p₂) :=
          step_mk (d₁ := 2) (d₂ := 1) (by simp [deltaReach, w, hpE_sep])
            (by simp [shift]; omega) (by simp [shift]) (by omega) hh₂
        have s6 := reach_q2_cmp_e u v pE p₂ hEdge hT₂
        refine ⟨pE + u.length + 1, p₂ + u.length, hEdge.2.2.2.2, by have := hT₂.2.1; omega, ?_⟩
        exact (((((hrun.tail s1).trans s2).tail s3).trans s4).tail s5).trans s6
  have hT := target_targetTailPos s es t
  rcases hready t hreach with ⟨p₁, h₂, hT₁, hh₂, hrun⟩ | ⟨h₁, p₂, hT₂, hh₁, hrun⟩
  · have hh₁ : p₁ ≤ w.length + 1 := by have := hT₁.2.1; omega
    have s1 : M_reach.Step w (1, p₁, h₂) (2, p₁, h₂) :=
      step_mk (d₁ := 1) (d₂ := 1) (by simp [deltaReach]) (by simp [shift]) (by simp [shift]) hh₁ hh₂
    have s2 := reach_q1_to_end (w := w) p₁ hh₁ h₂ hh₂
    have s3 : M_reach.Step w (2, p₁, w.length + 1) (3, p₁, w.length) :=
      step_mk (d₁ := 1) (d₂ := 0) (by simp [deltaReach, tapeAt_end])
        (by simp [shift]) (by simp [shift]) hh₁ (by omega)
    have s4 := reach_q1_back_t (s := s) (t := t) (es := es) hh₁
    have s5 := reach_q1_cmp_t t p₁ _ hT₁ hT.2
    exact ⟨_, ((((hrun.tail s1).trans s2).tail s3).trans s4).trans s5, by simp [M_reach]⟩
  · have hh₂ : p₂ ≤ w.length + 1 := by have := hT₂.2.1; omega
    have s1 : M_reach.Step w (8, h₁, p₂) (9, h₁, p₂) :=
      step_mk (d₁ := 1) (d₂ := 1) (by simp [deltaReach]) (by simp [shift]) (by simp [shift]) hh₁ hh₂
    have s2 := reach_q2_to_end (w := w) p₂ hh₂ h₁ hh₁
    have s3 : M_reach.Step w (9, w.length + 1, p₂) (10, w.length, p₂) :=
      step_mk (d₁ := 0) (d₂ := 1) (by simp [deltaReach, tapeAt_end])
        (by simp [shift]) (by simp [shift]) (by omega) hh₂
    have s4 := reach_q2_back_t (s := s) (t := t) (es := es) hh₂
    have s5 := reach_q2_cmp_t t _ p₂ hT.2 hT₂
    exact ⟨_, ((((hrun.tail s1).trans s2).tail s3).trans s4).trans s5, by simp [M_reach]⟩

private def ReachInv (s t : List Bool) (es : List (List Bool × List Bool))
    (c : Fin 16 × ℕ × ℕ) : Prop :=
  let w := encGraph s es t
  let pT := (encBits s ++ [3] ++ es.flatMap encEdge).length + 1
  match c.1.1 with
  | 0 => c.2.1 = 0 ∧ c.2.2 = 0
  | 1 | 2 | 5 | 6 => ∃ x, Relation.ReflTransGen (fun u v => (u, v) ∈ es) s x ∧ TailPos w c.2.1 x
  | 3 => (∃ x, Relation.ReflTransGen (fun u v => (u, v) ∈ es) s x ∧ TailPos w c.2.1 x) ∧
         pT - 1 ≤ c.2.2 ∧ c.2.2 ≤ w.length
  | 4 => ∃ rem₁ rem₂ : List Bool,
         (rem₁ = rem₂ → Relation.ReflTransGen (fun u v => (u, v) ∈ es) s t) ∧
         TailPos w c.2.1 rem₁ ∧ TargetTailPos w c.2.2 rem₂
  | 7 => (∃ rem₁ rem₂ v : List Bool,
           (rem₁ = rem₂ → Relation.ReflTransGen (fun u v => (u, v) ∈ es) s v) ∧
           TailPos w c.2.1 rem₁ ∧ EdgeTailPos w c.2.2 rem₂ v) ∨
         (∃ rem₂ : List Bool, TargetTailPos w c.2.2 rem₂)
  | 8 | 9 | 12 | 13 => ∃ x, Relation.ReflTransGen (fun u v => (u, v) ∈ es) s x ∧ TailPos w c.2.2 x
  | 10 => (∃ x, Relation.ReflTransGen (fun u v => (u, v) ∈ es) s x ∧ TailPos w c.2.2 x) ∧
          pT - 1 ≤ c.2.1 ∧ c.2.1 ≤ w.length
  | 11 => ∃ rem₁ rem₂ : List Bool,
          (rem₁ = rem₂ → Relation.ReflTransGen (fun u v => (u, v) ∈ es) s t) ∧
          TargetTailPos w c.2.1 rem₁ ∧ TailPos w c.2.2 rem₂
  | 14 => (∃ rem₁ rem₂ v : List Bool,
            (rem₁ = rem₂ → Relation.ReflTransGen (fun u v => (u, v) ∈ es) s v) ∧
            EdgeTailPos w c.2.1 rem₁ v ∧ TailPos w c.2.2 rem₂) ∨
          (∃ rem₁ : List Bool, TargetTailPos w c.2.1 rem₁)
  | _ => Relation.ReflTransGen (fun u v => (u, v) ∈ es) s t

private lemma shift_cases {h h' : ℕ} {d : Fin 3} (hd : (h' : ℤ) = shift h d) :
    (d = 0 → h' + 1 = h) ∧ (d = 1 → h' = h) ∧ (d = 2 → h' = h + 1) :=
  ⟨fun h0 => by subst h0; simp [shift] at hd; omega,
   fun h1 => by subst h1; simp [shift] at hd; omega,
   fun h2 => by subst h2; simp [shift] at hd; omega⟩

private lemma encBit_eq_of_tape {b₁ b₂ : Bool} {v : Fin 4}
    (h₁ : some (some (encBit b₁)) = some (some v))
    (h₂ : some (some (encBit b₂)) = some (some v)) : b₁ = b₂ := by
  apply encBit_inj
  injection h₁ with h₁'; injection h₁' with h₁''
  injection h₂ with h₂'; injection h₂' with h₂''
  exact h₁''.trans h₂''.symm

private lemma reachInv_step_lo {s t : List Bool} {es : List (List Bool × List Bool)}
    {q q' : Fin 16} {h₁ h₂ h₁' h₂' : ℕ} (hq : q.1 < 8)
    (hh₁_le : h₁ ≤ (encGraph s es t).length + 1) (hh₂_le : h₂ ≤ (encGraph s es t).length + 1)
    (hinv : ReachInv s t es (q, h₁, h₂))
    (hst : M_reach.Step (encGraph s es t) (q, h₁, h₂) (q', h₁', h₂')) :
    ReachInv s t es (q', h₁', h₂') := by
  let w := encGraph s es t
  let pT := (encBits s ++ [3] ++ es.flatMap encEdge).length + 1
  have hT := target_targetTailPos s es t
  have hT_bits : ∀ p : ℕ, pT ≤ p → p ≤ w.length → isBitSym (tapeAt w p) = true := by
    intro p hp1 hp2
    have hlt : p - pT < t.length := by
      have hlen := hT.2.2.1
      dsimp only [w, pT] at hp1 hp2 hlen ⊢
      omega
    have hidx : pT + (p - pT) = p := by omega
    have := hT.2.2.2.1 (p - pT) hlt
    rw [hidx] at this
    rw [this]
    exact isBitSym_encBit _
  rcases hst with ⟨d₁, d₂, hmem, hh₁, hh₂, _, _, _, _⟩
  dsimp only at hh₁ hh₂
  change (q', d₁, d₂) ∈ deltaReach q (tapeAt w h₁) (tapeAt w h₂) at hmem
  have hs1 := shift_cases hh₁
  have hs2 := shift_cases hh₂
  rcases q with ⟨qv, hqv⟩
  dsimp only at hq
  interval_cases qv
  · -- q = 0
    dsimp only [ReachInv] at hinv
    simp only [deltaReach] at hmem
    split_ifs at hmem with h00
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      have heq1 : h₁' = 1 := by have := hs1.2.2 rfl; have := hinv.1; omega
      exact ⟨s, Relation.ReflTransGen.refl, heq1 ▸ start_tailPos s es t⟩
    · simp at hmem
  · -- q = 1
    simp only [deltaReach, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      · have heq1 : h₁' = h₁ := hs1.2.1 rfl; subst heq1; exact hinv
  · -- q = 2
    simp only [deltaReach] at hmem
    split_ifs at hmem with hend
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      have heq1 : h₁' = h₁ := hs1.2.1 rfl
      have hh2_end : h₂ = w.length + 1 := by
        by_contra hne
        unfold tapeAt at hend
        by_cases h0 : h₂ = 0
        · simp [h0] at hend
        · simp [h0, hne] at hend
          dsimp only [w] at hne hend
          omega
      have heq2 : h₂' = w.length := by have := hs2.1 rfl; omega
      dsimp only [ReachInv] at hinv ⊢
      have hlen := hT.2.2.1
      dsimp only [w, pT] at hh2_end heq2 hlen ⊢
      exact ⟨heq1 ▸ hinv, by omega, by omega⟩
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      have heq1 : h₁' = h₁ := hs1.2.1 rfl; subst heq1; exact hinv
  · -- q = 3
    dsimp only [ReachInv] at hinv
    rcases hinv with ⟨hx, hlo, hhi⟩
    simp only [deltaReach] at hmem
    split_ifs at hmem with hbit hsep
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      have heq1 : h₁' = h₁ := hs1.2.1 rfl
      have hne_sep : h₂ ≠ pT - 1 := by
        intro heq; rw [heq, hT.1] at hbit; simp [isBitSym] at hbit
      have heq2 : h₂' + 1 = h₂ := hs2.1 rfl
      dsimp only [ReachInv]
      dsimp only [w, pT] at hne_sep hlo hhi ⊢
      exact ⟨heq1 ▸ hx, by omega, by omega⟩
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      have heq1 : h₁' = h₁ := hs1.2.1 rfl
      have heq_sep : h₂ = pT - 1 := by
        by_contra hne
        have hbit' := hT_bits h₂ (by dsimp only [pT] at hne hlo ⊢; omega) hhi
        rw [hsep] at hbit'; simp [isBitSym] at hbit'
      have heq2 : h₂' = pT := by have := hs2.2.2 rfl; have := hT.2.1; omega
      rcases hx with ⟨x, hrx, hTx⟩
      exact ⟨x, t, fun h => h ▸ hrx, heq1 ▸ hTx, heq2 ▸ hT.2⟩
    · simp at hmem
  · -- q = 4
    rcases hinv with ⟨rem₁, rem₂, himp, hT₁, hT₂⟩
    simp only [deltaReach] at hmem
    split_ifs at hmem with h00 h11 hacc'
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      have heq1 := hs1.2.2 rfl; have heq2 := hs2.2.2 rfl
      cases rem₁ with
      | nil => have := tailPos_nil_inv hT₁; rw [h00.1] at this; simp at this
      | cons b₁ r₁ =>
        cases rem₂ with
        | nil => have := targetTailPos_nil_inv hT₂; rw [h00.2] at this; simp at this
        | cons b₂ r₂ =>
          obtain ⟨hb₁', hT₁'⟩ := tailPos_cons_inv hT₁
          obtain ⟨hb₂', hT₂'⟩ := targetTailPos_cons_inv hT₂
          have hb_eq := encBit_eq_of_tape (hb₁'.symm.trans h00.1) (hb₂'.symm.trans h00.2)
          subst hb_eq
          exact ⟨r₁, r₂, fun h => himp (congrArg (b₁ :: ·) h), heq1 ▸ hT₁', heq2 ▸ hT₂'⟩
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      have heq1 := hs1.2.2 rfl; have heq2 := hs2.2.2 rfl
      cases rem₁ with
      | nil => have := tailPos_nil_inv hT₁; rw [h11.1] at this; simp at this
      | cons b₁ r₁ =>
        cases rem₂ with
        | nil => have := targetTailPos_nil_inv hT₂; rw [h11.2] at this; simp at this
        | cons b₂ r₂ =>
          obtain ⟨hb₁', hT₁'⟩ := tailPos_cons_inv hT₁
          obtain ⟨hb₂', hT₂'⟩ := targetTailPos_cons_inv hT₂
          have hb_eq := encBit_eq_of_tape (hb₁'.symm.trans h11.1) (hb₂'.symm.trans h11.2)
          subst hb_eq
          exact ⟨r₁, r₂, fun h => himp (congrArg (b₁ :: ·) h), heq1 ▸ hT₁', heq2 ▸ hT₂'⟩
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      have hr1 : rem₁ = [] := by
        cases rem₁ with
        | nil => rfl
        | cons b _ =>
          have := (tailPos_cons_inv hT₁).1; rw [hacc'.1] at this
          exact False.elim (encBit_ne_three b (by simpa using this.symm))
      have hr2 : rem₂ = [] := by
        cases rem₂ with
        | nil => rfl
        | cons b _ =>
          have := (targetTailPos_cons_inv hT₂).1; rw [hacc'.2] at this; simp at this
      exact himp (hr1.trans hr2.symm)
    · simp at hmem
  · -- q = 5
    simp only [deltaReach] at hmem
    split_ifs at hmem with h0 <;>
      · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl, rfl⟩
        have heq1 : h₁' = h₁ := hs1.2.1 rfl; subst heq1; exact hinv
  · -- q = 6
    simp only [deltaReach] at hmem
    split_ifs at hmem with h3 hch
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have heq1 : h₁' = h₁ := hs1.2.1 rfl; subst heq1; exact hinv
      · have heq1 := hs1.2.1 rfl; have heq2 := hs2.2.2 rfl
        have hh2_1 : 1 ≤ h₂ := by
          by_contra h0; have hz : h₂ = 0 := by omega
          rw [hz, tapeAt_zero] at h3; simp at h3
        have hh2_2 : h₂ ≤ w.length := by
          by_contra hgt
          by_cases h0' : h₂ = 0
          · rw [h0', tapeAt_zero] at h3; simp at h3
          · by_cases he' : h₂ = w.length + 1
            · rw [he', tapeAt_end] at h3; simp at h3
            · unfold tapeAt at h3
              simp only [h0', he', ↓reduceIte, List.getElem?_eq_none (show w.length ≤ h₂ - 1 by omega)] at h3
              simp at h3
        rcases hinv with ⟨x, hrx, hTx⟩
        rcases semicolons_classify s t es h₂ hh2_1 hh2_2 h3 with ⟨u, v, huv, hE⟩ | hTar
        · exact Or.inl ⟨x, u, v, fun h => hrx.tail (h ▸ huv), heq1 ▸ hTx, heq2 ▸ hE⟩
        · exact Or.inr ⟨t, heq2 ▸ hTar⟩
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      have heq1 : h₁' = h₁ := hs1.2.1 rfl; subst heq1; exact hinv
    · simp at hmem
  · -- q = 7
    simp only [deltaReach] at hmem
    rcases hinv with ⟨rem₁, rem₂, v, himp, hT₁, hE⟩ | ⟨rem₂, hTar⟩
    · split_ifs at hmem with h00 h11 hsw
      · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl, rfl⟩
        have heq1 := hs1.2.2 rfl; have heq2 := hs2.2.2 rfl
        cases rem₁ with
        | nil => have := tailPos_nil_inv hT₁; rw [h00.1] at this; simp at this
        | cons b₁ r₁ =>
          cases rem₂ with
          | nil => have := (edgeTailPos_nil_inv hE).1; rw [h00.2] at this; simp at this
          | cons b₂ r₂ =>
            obtain ⟨hb₁', hT₁'⟩ := tailPos_cons_inv hT₁
            obtain ⟨hb₂', hE'⟩ := edgeTailPos_cons_inv hE
            have hb_eq := encBit_eq_of_tape (hb₁'.symm.trans h00.1) (hb₂'.symm.trans h00.2)
            subst hb_eq
            exact Or.inl ⟨r₁, r₂, v, fun h => himp (congrArg (b₁ :: ·) h), heq1 ▸ hT₁', heq2 ▸ hE'⟩
      · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl, rfl⟩
        have heq1 := hs1.2.2 rfl; have heq2 := hs2.2.2 rfl
        cases rem₁ with
        | nil => have := tailPos_nil_inv hT₁; rw [h11.1] at this; simp at this
        | cons b₁ r₁ =>
          cases rem₂ with
          | nil => have := (edgeTailPos_nil_inv hE).1; rw [h11.2] at this; simp at this
          | cons b₂ r₂ =>
            obtain ⟨hb₁', hT₁'⟩ := tailPos_cons_inv hT₁
            obtain ⟨hb₂', hE'⟩ := edgeTailPos_cons_inv hE
            have hb_eq := encBit_eq_of_tape (hb₁'.symm.trans h11.1) (hb₂'.symm.trans h11.2)
            subst hb_eq
            exact Or.inl ⟨r₁, r₂, v, fun h => himp (congrArg (b₁ :: ·) h), heq1 ▸ hT₁', heq2 ▸ hE'⟩
      · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl, rfl⟩
        have heq2 := hs2.2.2 rfl
        have hr1 : rem₁ = [] := by
          cases rem₁ with
          | nil => rfl
          | cons b _ =>
            have := (tailPos_cons_inv hT₁).1; rw [hsw.1] at this
            exact False.elim (encBit_ne_three b (by simpa using this.symm))
        have hr2 : rem₂ = [] := by
          cases rem₂ with
          | nil => rfl
          | cons b _ =>
            have := (edgeTailPos_cons_inv hE).1; rw [hsw.2] at this
            exact False.elim (encBit_ne_two b (by simpa using this.symm))
        subst hr2
        exact ⟨v, himp hr1, heq2 ▸ (edgeTailPos_nil_inv hE).2⟩
      · simp at hmem
    · split_ifs at hmem with h00 h11 hsw
      · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl, rfl⟩
        have heq2 := hs2.2.2 rfl
        cases rem₂ with
        | nil => have := targetTailPos_nil_inv hTar; rw [h00.2] at this; simp at this
        | cons _ r₂ => exact Or.inr ⟨r₂, heq2 ▸ (targetTailPos_cons_inv hTar).2⟩
      · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl, rfl⟩
        have heq2 := hs2.2.2 rfl
        cases rem₂ with
        | nil => have := targetTailPos_nil_inv hTar; rw [h11.2] at this; simp at this
        | cons _ r₂ => exact Or.inr ⟨r₂, heq2 ▸ (targetTailPos_cons_inv hTar).2⟩
      · cases rem₂ with
        | nil => have := targetTailPos_nil_inv hTar; rw [hsw.2] at this; simp at this
        | cons b _ =>
          have := (targetTailPos_cons_inv hTar).1; rw [hsw.2] at this
          exact False.elim (encBit_ne_two b (by simpa using this.symm))
      · simp at hmem

private lemma reachInv_step_hi {s t : List Bool} {es : List (List Bool × List Bool)}
    {q q' : Fin 16} {h₁ h₂ h₁' h₂' : ℕ} (hq : 8 ≤ q.1)
    (hh₁_le : h₁ ≤ (encGraph s es t).length + 1) (hh₂_le : h₂ ≤ (encGraph s es t).length + 1)
    (hinv : ReachInv s t es (q, h₁, h₂))
    (hst : M_reach.Step (encGraph s es t) (q, h₁, h₂) (q', h₁', h₂')) :
    ReachInv s t es (q', h₁', h₂') := by
  let w := encGraph s es t
  let pT := (encBits s ++ [3] ++ es.flatMap encEdge).length + 1
  have hT := target_targetTailPos s es t
  have hT_bits : ∀ p : ℕ, pT ≤ p → p ≤ w.length → isBitSym (tapeAt w p) = true := by
    intro p hp1 hp2
    have hlt : p - pT < t.length := by
      have hlen := hT.2.2.1
      dsimp only [w, pT] at hp1 hp2 hlen ⊢
      omega
    have hidx : pT + (p - pT) = p := by omega
    have := hT.2.2.2.1 (p - pT) hlt
    rw [hidx] at this
    rw [this]
    exact isBitSym_encBit _
  rcases hst with ⟨d₁, d₂, hmem, hh₁, hh₂, _, _, _, _⟩
  dsimp only at hh₁ hh₂
  change (q', d₁, d₂) ∈ deltaReach q (tapeAt w h₁) (tapeAt w h₂) at hmem
  have hs1 := shift_cases hh₁
  have hs2 := shift_cases hh₂
  rcases q with ⟨qv, hqv⟩
  dsimp only at hq
  interval_cases qv
  · -- q = 8
    simp only [deltaReach, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      · have heq2 : h₂' = h₂ := hs2.2.1 rfl; subst heq2; exact hinv
  · -- q = 9
    simp only [deltaReach] at hmem
    split_ifs at hmem with hend
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      have heq2 : h₂' = h₂ := hs2.2.1 rfl
      have hh1_end : h₁ = w.length + 1 := by
        by_contra hne
        unfold tapeAt at hend
        by_cases h0 : h₁ = 0
        · simp [h0] at hend
        · simp [h0, hne] at hend
          dsimp only [w] at hne hend
          omega
      have heq1 : h₁' = w.length := by have := hs1.1 rfl; omega
      dsimp only [ReachInv] at hinv ⊢
      have hlen := hT.2.2.1
      dsimp only [w, pT] at hh1_end heq1 hlen ⊢
      exact ⟨heq2 ▸ hinv, by omega, by omega⟩
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      have heq2 : h₂' = h₂ := hs2.2.1 rfl; subst heq2; exact hinv
  · -- q = 10
    dsimp only [ReachInv] at hinv
    rcases hinv with ⟨hx, hlo, hhi⟩
    simp only [deltaReach] at hmem
    split_ifs at hmem with hbit hsep
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      have heq2 : h₂' = h₂ := hs2.2.1 rfl
      have hne_sep : h₁ ≠ pT - 1 := by
        intro heq; rw [heq, hT.1] at hbit; simp [isBitSym] at hbit
      have heq1 : h₁' + 1 = h₁ := hs1.1 rfl
      dsimp only [ReachInv]
      dsimp only [w, pT] at hne_sep hlo hhi ⊢
      exact ⟨heq2 ▸ hx, by omega, by omega⟩
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      have heq2 : h₂' = h₂ := hs2.2.1 rfl
      have heq_sep : h₁ = pT - 1 := by
        by_contra hne
        have hbit' := hT_bits h₁ (by dsimp only [pT] at hne hlo ⊢; omega) hhi
        rw [hsep] at hbit'; simp [isBitSym] at hbit'
      have heq1 : h₁' = pT := by have := hs1.2.2 rfl; have := hT.2.1; omega
      rcases hx with ⟨x, hrx, hTx⟩
      exact ⟨t, x, fun h => h ▸ hrx, heq1 ▸ hT.2, heq2 ▸ hTx⟩
    · simp at hmem
  · -- q = 11
    rcases hinv with ⟨rem₁, rem₂, himp, hT₁, hT₂⟩
    simp only [deltaReach] at hmem
    split_ifs at hmem with h00 h11 hacc'
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      have heq1 := hs1.2.2 rfl; have heq2 := hs2.2.2 rfl
      cases rem₁ with
      | nil => have := targetTailPos_nil_inv hT₁; rw [h00.1] at this; simp at this
      | cons b₁ r₁ =>
        cases rem₂ with
        | nil => have := tailPos_nil_inv hT₂; rw [h00.2] at this; simp at this
        | cons b₂ r₂ =>
          obtain ⟨hb₁', hT₁'⟩ := targetTailPos_cons_inv hT₁
          obtain ⟨hb₂', hT₂'⟩ := tailPos_cons_inv hT₂
          have hb_eq := encBit_eq_of_tape (hb₁'.symm.trans h00.1) (hb₂'.symm.trans h00.2)
          subst hb_eq
          exact ⟨r₁, r₂, fun h => himp (congrArg (b₁ :: ·) h), heq1 ▸ hT₁', heq2 ▸ hT₂'⟩
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      have heq1 := hs1.2.2 rfl; have heq2 := hs2.2.2 rfl
      cases rem₁ with
      | nil => have := targetTailPos_nil_inv hT₁; rw [h11.1] at this; simp at this
      | cons b₁ r₁ =>
        cases rem₂ with
        | nil => have := tailPos_nil_inv hT₂; rw [h11.2] at this; simp at this
        | cons b₂ r₂ =>
          obtain ⟨hb₁', hT₁'⟩ := targetTailPos_cons_inv hT₁
          obtain ⟨hb₂', hT₂'⟩ := tailPos_cons_inv hT₂
          have hb_eq := encBit_eq_of_tape (hb₁'.symm.trans h11.1) (hb₂'.symm.trans h11.2)
          subst hb_eq
          exact ⟨r₁, r₂, fun h => himp (congrArg (b₁ :: ·) h), heq1 ▸ hT₁', heq2 ▸ hT₂'⟩
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      have hr1 : rem₁ = [] := by
        cases rem₁ with
        | nil => rfl
        | cons b _ =>
          have := (targetTailPos_cons_inv hT₁).1; rw [hacc'.1] at this; simp at this
      have hr2 : rem₂ = [] := by
        cases rem₂ with
        | nil => rfl
        | cons b _ =>
          have := (tailPos_cons_inv hT₂).1; rw [hacc'.2] at this
          exact False.elim (encBit_ne_three b (by simpa using this.symm))
      exact himp (hr1.trans hr2.symm)
    · simp at hmem
  · -- q = 12
    simp only [deltaReach] at hmem
    split_ifs at hmem with h0 <;>
      · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl, rfl⟩
        have heq2 : h₂' = h₂ := hs2.2.1 rfl; subst heq2; exact hinv
  · -- q = 13
    simp only [deltaReach] at hmem
    split_ifs at hmem with h3 hch
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have heq2 : h₂' = h₂ := hs2.2.1 rfl; subst heq2; exact hinv
      · have heq1 := hs1.2.2 rfl; have heq2 := hs2.2.1 rfl
        have hh1_1 : 1 ≤ h₁ := by
          by_contra h0; have hz : h₁ = 0 := by omega
          rw [hz, tapeAt_zero] at h3; simp at h3
        have hh1_2 : h₁ ≤ w.length := by
          by_contra hgt
          by_cases h0' : h₁ = 0
          · rw [h0', tapeAt_zero] at h3; simp at h3
          · by_cases he' : h₁ = w.length + 1
            · rw [he', tapeAt_end] at h3; simp at h3
            · unfold tapeAt at h3
              simp only [h0', he', ↓reduceIte, List.getElem?_eq_none (show w.length ≤ h₁ - 1 by omega)] at h3
              simp at h3
        rcases hinv with ⟨x, hrx, hTx⟩
        rcases semicolons_classify s t es h₁ hh1_1 hh1_2 h3 with ⟨u, v, huv, hE⟩ | hTar
        · exact Or.inl ⟨u, x, v, fun h => hrx.tail (h.symm ▸ huv), heq1 ▸ hE, heq2 ▸ hTx⟩
        · exact Or.inr ⟨t, heq1 ▸ hTar⟩
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      have heq2 : h₂' = h₂ := hs2.2.1 rfl; subst heq2; exact hinv
    · simp at hmem
  · -- q = 14
    simp only [deltaReach] at hmem
    rcases hinv with ⟨rem₁, rem₂, v, himp, hE, hT₂⟩ | ⟨rem₁, hTar⟩
    · split_ifs at hmem with h00 h11 hsw
      · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl, rfl⟩
        have heq1 := hs1.2.2 rfl; have heq2 := hs2.2.2 rfl
        cases rem₁ with
        | nil => have := (edgeTailPos_nil_inv hE).1; rw [h00.1] at this; simp at this
        | cons b₁ r₁ =>
          cases rem₂ with
          | nil => have := tailPos_nil_inv hT₂; rw [h00.2] at this; simp at this
          | cons b₂ r₂ =>
            obtain ⟨hb₁', hE'⟩ := edgeTailPos_cons_inv hE
            obtain ⟨hb₂', hT₂'⟩ := tailPos_cons_inv hT₂
            have hb_eq := encBit_eq_of_tape (hb₁'.symm.trans h00.1) (hb₂'.symm.trans h00.2)
            subst hb_eq
            exact Or.inl ⟨r₁, r₂, v, fun h => himp (congrArg (b₁ :: ·) h), heq1 ▸ hE', heq2 ▸ hT₂'⟩
      · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl, rfl⟩
        have heq1 := hs1.2.2 rfl; have heq2 := hs2.2.2 rfl
        cases rem₁ with
        | nil => have := (edgeTailPos_nil_inv hE).1; rw [h11.1] at this; simp at this
        | cons b₁ r₁ =>
          cases rem₂ with
          | nil => have := tailPos_nil_inv hT₂; rw [h11.2] at this; simp at this
          | cons b₂ r₂ =>
            obtain ⟨hb₁', hE'⟩ := edgeTailPos_cons_inv hE
            obtain ⟨hb₂', hT₂'⟩ := tailPos_cons_inv hT₂
            have hb_eq := encBit_eq_of_tape (hb₁'.symm.trans h11.1) (hb₂'.symm.trans h11.2)
            subst hb_eq
            exact Or.inl ⟨r₁, r₂, v, fun h => himp (congrArg (b₁ :: ·) h), heq1 ▸ hE', heq2 ▸ hT₂'⟩
      · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl, rfl⟩
        have heq1 := hs1.2.2 rfl
        have hr1 : rem₁ = [] := by
          cases rem₁ with
          | nil => rfl
          | cons b _ =>
            have := (edgeTailPos_cons_inv hE).1; rw [hsw.1] at this
            exact False.elim (encBit_ne_two b (by simpa using this.symm))
        have hr2 : rem₂ = [] := by
          cases rem₂ with
          | nil => rfl
          | cons b _ =>
            have := (tailPos_cons_inv hT₂).1; rw [hsw.2] at this
            exact False.elim (encBit_ne_three b (by simpa using this.symm))
        subst hr1
        exact ⟨v, himp hr2.symm, heq1 ▸ (edgeTailPos_nil_inv hE).2⟩
      · simp at hmem
    · split_ifs at hmem with h00 h11 hsw
      · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl, rfl⟩
        have heq1 := hs1.2.2 rfl
        cases rem₁ with
        | nil => have := targetTailPos_nil_inv hTar; rw [h00.1] at this; simp at this
        | cons _ r₁ => exact Or.inr ⟨r₁, heq1 ▸ (targetTailPos_cons_inv hTar).2⟩
      · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl, rfl⟩
        have heq1 := hs1.2.2 rfl
        cases rem₁ with
        | nil => have := targetTailPos_nil_inv hTar; rw [h11.1] at this; simp at this
        | cons _ r₁ => exact Or.inr ⟨r₁, heq1 ▸ (targetTailPos_cons_inv hTar).2⟩
      · cases rem₁ with
        | nil => have := targetTailPos_nil_inv hTar; rw [hsw.1] at this; simp at this
        | cons b _ =>
          have := (targetTailPos_cons_inv hTar).1; rw [hsw.1] at this
          exact False.elim (encBit_ne_two b (by simpa using this.symm))
      · simp at hmem
  · -- q = 15
    simp [deltaReach] at hmem

private lemma m_reach_sound {s t : List Bool} {es : List (List Bool × List Bool)}
    (hacc : M_reach.Accepts (encGraph s es t)) :
    Relation.ReflTransGen (fun u v => (u, v) ∈ es) s t := by
  have hinv_all : ∀ c, Relation.ReflTransGen (M_reach.Step (encGraph s es t)) (0, 0, 0) c →
      ReachInv s t es c ∧ c.2.1 ≤ (encGraph s es t).length + 1 ∧
      c.2.2 ≤ (encGraph s es t).length + 1 := by
    intro c hrun
    induction hrun with
    | refl => exact ⟨⟨rfl, rfl⟩, Nat.zero_le _, Nat.zero_le _⟩
    | @tail b d _ hst ih =>
      rcases b with ⟨q, h₁, h₂⟩
      rcases d with ⟨q', h₁', h₂'⟩
      rcases ih with ⟨hinv, hh₁_le, hh₂_le⟩
      have hbnds : h₁' ≤ (encGraph s es t).length + 1 ∧ h₂' ≤ (encGraph s es t).length + 1 := by
        rcases hst with ⟨_, _, _, e1, e2, _, b1, _, b2⟩
        dsimp only at e1 e2 b1 b2
        exact ⟨by omega, by omega⟩
      refine ⟨?_, hbnds.1, hbnds.2⟩
      by_cases hq : q.1 < 8
      · exact reachInv_step_lo hq hh₁_le hh₂_le hinv hst
      · exact reachInv_step_hi (by omega) hh₁_le hh₂_le hinv hst
  rcases hacc with ⟨⟨q, h₁, h₂⟩, hrun, hcacc⟩
  have hinv_c := (hinv_all (q, h₁, h₂) hrun).1
  have hq15 : q = 15 := by simpa [M_reach] using hcacc
  subst hq15
  exact hinv_c

private lemma m_reach_accepts_iff (s t : List Bool) (es : List (List Bool × List Bool)) :
    M_reach.Accepts (encGraph s es t) ↔ Relation.ReflTransGen (fun u v => (u, v) ∈ es) s t :=
  ⟨m_reach_sound, m_reach_complete⟩

/- ### Hypotheses H1 and H2 -/

/-- **Quadratic deterministic branching-program simulation of `2DFA(2)` (PROVED: Cobham / Borodin /
Wegener).** Every deterministic two-way two-head automaton `D : Automaton 4 n'` can be compiled,
for every input length `N >= 1`, into a deterministic branching program of quadratic size
`S <= 5 * n' * (N + 2)^2 + 1` (at most 5 nodes per configuration `(q, h₁, h₂)` to query the two
head positions plus 1 rejecting sink) deciding the exact same words of length `N`. -/
def H1 : Prop :=
  ∀ (n' : ℕ) (D : Automaton 4 n'), D.IsDeterministic →
    ∀ N : ℕ, 1 ≤ N →
      ∃ (S : ℕ), S ≤ 5 * n' * (N + 2) ^ 2 + 1 ∧
        ∃ (st : Fin S) (acc : Finset (Fin S)) (qry : Fin S → Fin N)
          (nxt : Fin S → Fin 4 → Fin S),
          ∀ f : Fin N → Fin 4,
            D.Accepts (List.ofFn f) ↔
              ∃ k : ℕ, (fun u => nxt u (f (qry u)))^[k] st ∈ acc

/-- **Super-quadratic deterministic branching-program lower bound for directed graph reachability
`STCON` (EXACT OPEN COMPLEXITY CORE — breaking Nechiporuk's quadratic barrier for `NL`).**
For every constant `C`, there is a word length `N >= 1` such that no deterministic branching
program of size `S <= C * (N + 2)^2 + 1` decides directed graph reachability on binary-encoded
graphs of length `N`. -/
def H2 : Prop :=
  ∀ C : ℕ, ∃ N : ℕ, 1 ≤ N ∧
    ∀ (S : ℕ), S ≤ C * (N + 2) ^ 2 + 1 →
      ∀ (st : Fin S) (acc : Finset (Fin S)) (qry : Fin S → Fin N)
        (nxt : Fin S → Fin 4 → Fin S),
        ∃ (s t : List Bool) (es : List (List Bool × List Bool))
          (f : Fin N → Fin 4),
          List.ofFn f =
            s.map (fun b => if b then (1 : Fin 4) else 0) ++ [3] ++
            es.flatMap (fun e =>
              e.1.map (fun b => if b then (1 : Fin 4) else 0) ++ [2] ++
              e.2.map (fun b => if b then (1 : Fin 4) else 0) ++ [3]) ++
            t.map (fun b => if b then (1 : Fin 4) else 0) ∧
          ((∃ k : ℕ, (fun u => nxt u (f (qry u)))^[k] st ∈ acc) ↔
            ¬ Relation.ReflTransGen (fun u v => (u, v) ∈ es) s t)

theorem main : H1 → H2 → type_of% @OMA.S_two_head_two_way_nondeterminism.main := by
  intro h1 h2
  refine ⟨4, 16, M_reach, fun n' D hdet => ?_⟩
  obtain ⟨N, hN1, hlb⟩ := h2 (5 * n')
  obtain ⟨S, hS, st, acc, qry, nxt, hsim⟩ := h1 n' D hdet N hN1
  obtain ⟨s, t, es, f, hf_eq, hdis⟩ := hlb S hS st acc qry nxt
  refine ⟨List.ofFn f, ?_⟩
  have hM : M_reach.Accepts (List.ofFn f) ↔ Relation.ReflTransGen (fun u v => (u, v) ∈ es) s t := by
    have henc : List.ofFn f = encGraph s es t := hf_eq
    rw [henc]
    exact m_reach_accepts_iff s t es
  rw [hsim f, hM]
  exact hdis

end OMA.R_two_head_two_way_nondeterminism_R1
