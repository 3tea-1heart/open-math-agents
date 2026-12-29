import OMAStatements.S_bmo_11

-- Credit: @bigdegenenergy
-- Reduces the 6-state Turing machine bmo-11 to a single invariant H1 about
-- the 5-rule fuel-bounded recursive function F on finite binary lists
-- (implicit trailing zeros).
-- H2 (proved in proofs/bmo-11.R1.H2.lean) proves by induction on fuel that
-- the verified 7-state Hoare-NFA language L(1) (encoded via a 7-bit mask)
-- forbids halting (10111) and is closed under completed calls of F.
-- H1 is strictly simpler than bmo-11: it drops all 6 TM states, the two-sided
-- tape, and head movement, leaving only that prepending [true, false] after a
-- completed call on an iterate stays inside L(1) (verified for p = 1..500 in
-- probes/verify_hoare7.py).

namespace OMA.R_bmo_11_R1

open OMA.S_bmo_11

private def toSym (b : Bool) : Symbol := if b then .s1 else .s0

private def toTape : List Bool → Symbol × List Symbol
  | [] => (.s0, [])
  | b :: bs => (toSym b, bs.map toSym)

private def hd (r : List Bool) : Bool := r.headD false

private def stepMask (b : Bool) (m : Nat) : Nat :=
  let bit (k : Nat) (cond : Bool) : Nat := if cond then 1 <<< k else 0
  if b then
    bit 0 (m &&& 20 != 0) ||| bit 1 (m &&& 61 != 0) ||| bit 4 (m &&& 4 != 0) ||| bit 5 (m &&& 64 != 0)
  else
    bit 0 (m &&& 5 != 0) ||| bit 1 (m &&& 61 != 0) ||| bit 2 (m &&& 5 != 0) |||
    bit 3 (m &&& 117 != 0) ||| bit 4 (m &&& 5 != 0) ||| bit 5 (m &&& 5 != 0) ||| bit 6 (m &&& 7 != 0)

private def nfaMask (r : List Bool) : Nat := r.foldr stepMask 127

private def fEval : Nat → List Bool → Option (Option (List Bool))
  | 0, _ => some none
  | fuel + 1, r =>
    if !hd r then some (some (true :: r.tail))
    else if hd r.tail then some (some (true :: false :: r.tail.tail))
    else if !hd r.tail.tail then
      match fEval fuel r.tail.tail.tail with
      | none => none
      | some none => some none
      | some (some r') => some (some (false :: true :: false :: r'))
    else if !hd r.tail.tail.tail then
      match fEval fuel r.tail.tail.tail.tail with
      | none => none
      | some none => some none
      | some (some r') =>
        match fEval fuel r' with
        | none => none
        | some none => some none
        | some (some r'') => some (some (true :: false :: true :: false :: r''))
    else if !hd r.tail.tail.tail.tail then
      some (some (true :: false :: true :: false :: true :: r.tail.tail.tail.tail.tail))
    else none

private inductive GRel : Nat → List Bool → Prop where
  | zero : GRel 0 []
  | succ {p : Nat} {r r' : List Bool} {k : Nat} :
      GRel p r → fEval k r = some (some r') → GRel (p + 1) (true :: false :: r')

private theorem toTape_fst (r : List Bool) :
    (toTape r).1 = toSym (r.headD false) := by
  cases r <;> rfl

private theorem toTape_snd (r : List Bool) :
    ((toTape r).2.headD .s0, (toTape r).2.tail) = toTape r.tail := by
  cases r with
  | nil => rfl
  | cons b bs => cases bs <;> rfl

private theorem toTape_map_tail (r : List Bool) :
    (toTape r).2 = r.tail.map toSym := by
  cases r <;> rfl

private theorem step_r_right (q q' : State) (w : Symbol) (l : List Symbol)
    (r : List Bool) (ht : table q (toSym (r.headD false)) = some (w, true, q')) :
    step ⟨q, l, (toTape r).1, (toTape r).2⟩ =
      some ⟨q', w :: l, (toTape r.tail).1, (toTape r.tail).2⟩ := by
  simp only [step, toTape_fst, ht]
  cases r with
  | nil => rfl
  | cons _ bs => cases bs <;> rfl

private theorem run_succ (n : Nat) (c : Cfg) (h : run n = some c) :
    run (n + 1) = step c := by
  simp [run, h]

private theorem sim_fuel :
    ∀ (fuel : Nat) (r : List Bool) (l : List Symbol) (n0 : Nat),
      run n0 = some ⟨.C, l, (toTape r).1, (toTape r).2⟩ →
      fEval fuel r ≠ none →
      (fEval fuel r = some none → ∀ j : Nat, j < fuel → run (n0 + j) ≠ none) ∧
      (∀ r' : List Bool, fEval fuel r = some (some r') →
        ∃ k : Nat, 0 < k ∧
          (∀ j : Nat, j < k → run (n0 + j) ≠ none) ∧
          (run (n0 + k) = some ⟨.A, l.tail, l.headD .s0, r'.map toSym⟩ ∨
           run (n0 + k) = some ⟨.D, l.tail, l.headD .s0, r'.map toSym⟩))
  | 0, _, _, _, _, _ => ⟨fun _ j hj => by omega, fun _ h => by simp [fEval] at h⟩
  | fuel + 1, r, l, n0, h0, hne => by
      cases hb0 : hd r with
      | false =>
          have hfx : fEval (fuel + 1) r = some (some (true :: r.tail)) := by simp [fEval, hb0]
          rw [hfx]
          refine ⟨(fun h => by cases h), fun r' hr' => ?_⟩
          have hr_eq : true :: r.tail = r' := by simpa using hr'
          subst hr_eq
          have hr0 : r.headD false = false := hb0
          have s1 : run (n0 + 1) = some ⟨.A, l.tail, l.headD .s0, (true :: r.tail).map toSym⟩ := by
            rw [run_succ _ _ h0]; simp only [step, toTape_fst, hr0, toSym, table, toTape_map_tail]; rfl
          refine ⟨1, by omega, fun j hj => ?_, Or.inl s1⟩
          have : j = 0 := by omega
          subst this
          simp [h0]
      | true =>
          have hr0 : r.headD false = true := hb0
          have s1 : run (n0 + 1) = some ⟨.D, .s0 :: l, (toTape r.tail).1, (toTape r.tail).2⟩ := by
            rw [run_succ _ _ h0]; exact step_r_right .C .D .s0 l r (by rw [hr0]; rfl)
          cases hb1 : hd r.tail with
          | true =>
              have hr1 : r.tail.headD false = true := hb1
              have hfx : fEval (fuel + 1) r = some (some (true :: false :: r.tail.tail)) := by
                simp [fEval, hb0, hb1]
              rw [hfx]
              refine ⟨(fun h => by cases h), fun r' hr' => ?_⟩
              have hr_eq : true :: false :: r.tail.tail = r' := by simpa using hr'
              subst hr_eq
              have s2 : run (n0 + 2) = some ⟨.C, l, .s0, .s0 :: r.tail.tail.map toSym⟩ := by
                rw [show n0 + 2 = (n0 + 1) + 1 by omega, run_succ _ _ s1]
                simp only [step, toTape_fst, hr1, toSym, table, toTape_map_tail]; rfl
              have s3 : run (n0 + 3) = some ⟨.A, l.tail, l.headD .s0, (true :: false :: r.tail.tail).map toSym⟩ := by
                rw [show n0 + 3 = (n0 + 2) + 1 by omega, run_succ _ _ s2]; rfl
              exact ⟨3, by omega, fun j hj => by
                have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
                rcases this with rfl | rfl | rfl <;> simp [h0, s1, s2], Or.inl s3⟩
          | false =>
              have hr1 : r.tail.headD false = false := hb1
              have s2 : run (n0 + 2) = some ⟨.B, .s0 :: .s0 :: l, (toTape r.tail.tail).1, (toTape r.tail.tail).2⟩ := by
                rw [show n0 + 2 = (n0 + 1) + 1 by omega, run_succ _ _ s1]
                exact step_r_right .D .B .s0 (.s0 :: l) r.tail (by rw [hr1]; rfl)
              cases hb2 : hd r.tail.tail with
              | false =>
                  have hr2 : r.tail.tail.headD false = false := hb2
                  have s3 : run (n0 + 3) = some ⟨.C, .s0 :: l, .s0, .s0 :: r.tail.tail.tail.map toSym⟩ := by
                    rw [show n0 + 3 = (n0 + 2) + 1 by omega, run_succ _ _ s2]
                    simp only [step, toTape_fst, hr2, toSym, table, toTape_map_tail]; rfl
                  have s4 : run (n0 + 4) = some ⟨.A, l, .s0, .s1 :: .s0 :: r.tail.tail.tail.map toSym⟩ := by
                    rw [show n0 + 4 = (n0 + 3) + 1 by omega, run_succ _ _ s3]; rfl
                  have s5 : run (n0 + 5) = some ⟨.B, .s1 :: l, .s1, .s0 :: r.tail.tail.tail.map toSym⟩ := by
                    rw [show n0 + 5 = (n0 + 4) + 1 by omega, run_succ _ _ s4]; rfl
                  have s6 : run (n0 + 6) = some ⟨.E, .s0 :: .s1 :: l, .s0, r.tail.tail.tail.map toSym⟩ := by
                    rw [show n0 + 6 = (n0 + 5) + 1 by omega, run_succ _ _ s5]; rfl
                  have s7 : run (n0 + 7) = some ⟨.C, .s1 :: .s0 :: .s1 :: l, (toTape r.tail.tail.tail).1, (toTape r.tail.tail.tail).2⟩ := by
                    rw [show n0 + 7 = (n0 + 6) + 1 by omega, run_succ _ _ s6]
                    cases r.tail.tail.tail <;> rfl
                  have hsub_ne : fEval fuel r.tail.tail.tail ≠ none := by
                    intro hsub; apply hne; simp [fEval, hb0, hb1, hb2, hsub]
                  have ih := sim_fuel fuel r.tail.tail.tail (.s1 :: .s0 :: .s1 :: l) (n0 + 7) s7 hsub_ne
                  cases hsub : fEval fuel r.tail.tail.tail with
                  | none => exact absurd hsub hsub_ne
                  | some opt =>
                    cases opt with
                    | none =>
                        have hfx : fEval (fuel + 1) r = some none := by simp [fEval, hb0, hb1, hb2, hsub]
                        rw [hfx]
                        refine ⟨fun _ j hj => ?_, fun _ h => by cases h⟩
                        by_cases j1 : j < 7
                        · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
                          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h0, s1, s2, s3, s4, s5, s6]
                        · have := ih.1 hsub (j - 7) (by omega)
                          rwa [show n0 + 7 + (j - 7) = n0 + j by omega] at this
                    | some r' =>
                        have hfx : fEval (fuel + 1) r = some (some (false :: true :: false :: r')) := by
                          simp [fEval, hb0, hb1, hb2, hsub]
                        rw [hfx]
                        refine ⟨(fun h => by cases h), fun r0 hr0eq => ?_⟩
                        have hr_eq : false :: true :: false :: r' = r0 := by simpa using hr0eq
                        subst hr_eq
                        obtain ⟨k, hkpos, hksafe, hkret⟩ := ih.2 r' hsub
                        rcases hkret with hA | hD
                        · have a1 : run (n0 + 7 + k + 1) = some ⟨.D, .s1 :: l, .s0, .s0 :: r'.map toSym⟩ := by rw [run_succ _ _ hA]; rfl
                          have a2 : run (n0 + 7 + k + 2) = some ⟨.B, .s0 :: .s1 :: l, .s0, r'.map toSym⟩ := by rw [show n0 + 7 + k + 2 = (n0 + 7 + k + 1) + 1 by omega, run_succ _ _ a1]; rfl
                          have a3 : run (n0 + 7 + k + 3) = some ⟨.C, .s1 :: l, .s0, .s0 :: r'.map toSym⟩ := by rw [show n0 + 7 + k + 3 = (n0 + 7 + k + 2) + 1 by omega, run_succ _ _ a2]; rfl
                          have a4 : run (n0 + 7 + k + 4) = some ⟨.A, l, .s1, .s1 :: .s0 :: r'.map toSym⟩ := by rw [show n0 + 7 + k + 4 = (n0 + 7 + k + 3) + 1 by omega, run_succ _ _ a3]; rfl
                          have a5 : run (n0 + 7 + k + 5) = some ⟨.D, l.tail, l.headD .s0, (false :: true :: false :: r').map toSym⟩ := by rw [show n0 + 7 + k + 5 = (n0 + 7 + k + 4) + 1 by omega, run_succ _ _ a4]; rfl
                          refine ⟨7 + k + 5, by omega, ?_, Or.inr (by rwa [show n0 + (7 + k + 5) = n0 + 7 + k + 5 by omega])⟩
                          intro j hj
                          by_cases j1 : j < 7
                          · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
                            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h0, s1, s2, s3, s4, s5, s6]
                          · by_cases j2 : j < 7 + k
                            · have := hksafe (j - 7) (by omega); rwa [show n0 + 7 + (j - 7) = n0 + j by omega] at this
                            · have : j - (7 + k) = 0 ∨ j - (7 + k) = 1 ∨ j - (7 + k) = 2 ∨ j - (7 + k) = 3 ∨ j - (7 + k) = 4 := by omega
                              rcases this with h | h | h | h | h
                              · rw [show n0 + j = n0 + 7 + k by omega]; simp [hA]
                              · rw [show n0 + j = n0 + 7 + k + 1 by omega]; simp [a1]
                              · rw [show n0 + j = n0 + 7 + k + 2 by omega]; simp [a2]
                              · rw [show n0 + j = n0 + 7 + k + 3 by omega]; simp [a3]
                              · rw [show n0 + j = n0 + 7 + k + 4 by omega]; simp [a4]
                        · have d1 : run (n0 + 7 + k + 1) = some ⟨.C, .s1 :: l, .s0, .s0 :: r'.map toSym⟩ := by rw [run_succ _ _ hD]; rfl
                          have d2 : run (n0 + 7 + k + 2) = some ⟨.A, l, .s1, .s1 :: .s0 :: r'.map toSym⟩ := by rw [show n0 + 7 + k + 2 = (n0 + 7 + k + 1) + 1 by omega, run_succ _ _ d1]; rfl
                          have d3 : run (n0 + 7 + k + 3) = some ⟨.D, l.tail, l.headD .s0, (false :: true :: false :: r').map toSym⟩ := by rw [show n0 + 7 + k + 3 = (n0 + 7 + k + 2) + 1 by omega, run_succ _ _ d2]; rfl
                          refine ⟨7 + k + 3, by omega, ?_, Or.inr (by rwa [show n0 + (7 + k + 3) = n0 + 7 + k + 3 by omega])⟩
                          intro j hj
                          by_cases j1 : j < 7
                          · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
                            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h0, s1, s2, s3, s4, s5, s6]
                          · by_cases j2 : j < 7 + k
                            · have := hksafe (j - 7) (by omega); rwa [show n0 + 7 + (j - 7) = n0 + j by omega] at this
                            · have : j - (7 + k) = 0 ∨ j - (7 + k) = 1 ∨ j - (7 + k) = 2 := by omega
                              rcases this with h | h | h
                              · rw [show n0 + j = n0 + 7 + k by omega]; simp [hD]
                              · rw [show n0 + j = n0 + 7 + k + 1 by omega]; simp [d1]
                              · rw [show n0 + j = n0 + 7 + k + 2 by omega]; simp [d2]
              | true =>
                  have hr2 : r.tail.tail.headD false = true := hb2
                  have s3 : run (n0 + 3) = some ⟨.E, .s0 :: .s0 :: .s0 :: l, (toTape r.tail.tail.tail).1, (toTape r.tail.tail.tail).2⟩ := by
                    rw [show n0 + 3 = (n0 + 2) + 1 by omega, run_succ _ _ s2]
                    exact step_r_right .B .E .s0 (.s0 :: .s0 :: l) r.tail.tail (by rw [hr2]; rfl)
                  cases hb3 : hd r.tail.tail.tail with
                  | false =>
                      have hr3 : r.tail.tail.tail.headD false = false := hb3
                      have s4 : run (n0 + 4) = some ⟨.C, .s1 :: .s0 :: .s0 :: .s0 :: l, (toTape r.tail.tail.tail.tail).1, (toTape r.tail.tail.tail.tail).2⟩ := by
                        rw [show n0 + 4 = (n0 + 3) + 1 by omega, run_succ _ _ s3]
                        exact step_r_right .E .C .s1 (.s0 :: .s0 :: .s0 :: l) r.tail.tail.tail (by rw [hr3]; rfl)
                      have hsub1_ne : fEval fuel r.tail.tail.tail.tail ≠ none := by
                        intro hsub; apply hne; simp [fEval, hb0, hb1, hb2, hb3, hsub]
                      have ih1 := sim_fuel fuel r.tail.tail.tail.tail (.s1 :: .s0 :: .s0 :: .s0 :: l) (n0 + 4) s4 hsub1_ne
                      cases hsub1 : fEval fuel r.tail.tail.tail.tail with
                      | none => exact absurd hsub1 hsub1_ne
                      | some opt1 =>
                        cases opt1 with
                        | none =>
                            have hfx : fEval (fuel + 1) r = some none := by simp [fEval, hb0, hb1, hb2, hb3, hsub1]
                            rw [hfx]
                            refine ⟨fun _ j hj => ?_, fun _ h => by cases h⟩
                            by_cases j1 : j < 4
                            · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
                              rcases this with rfl | rfl | rfl | rfl <;> simp [h0, s1, s2, s3]
                            · have := ih1.1 hsub1 (j - 4) (by omega)
                              rwa [show n0 + 4 + (j - 4) = n0 + j by omega] at this
                        | some r' =>
                            obtain ⟨k1, hk1pos, hk1safe, hk1ret⟩ := ih1.2 r' hsub1
                            have hmid : ∃ m : Nat, 0 < m ∧
                                (∀ j : Nat, j < m → run (n0 + 4 + k1 + j) ≠ none) ∧
                                run (n0 + 4 + k1 + m) = some ⟨.C, .s1 :: .s0 :: .s1 :: .s0 :: l, (toTape r').1, (toTape r').2⟩ := by
                              rcases hk1ret with hA | hD
                              · have a1 : run (n0 + 4 + k1 + 1) = some ⟨.D, .s0 :: .s0 :: l, .s0, .s0 :: r'.map toSym⟩ := by rw [run_succ _ _ hA]; rfl
                                have a2 : run (n0 + 4 + k1 + 2) = some ⟨.B, .s0 :: .s0 :: .s0 :: l, .s0, r'.map toSym⟩ := by rw [show n0 + 4 + k1 + 2 = (n0 + 4 + k1 + 1) + 1 by omega, run_succ _ _ a1]; rfl
                                have a3 : run (n0 + 4 + k1 + 3) = some ⟨.C, .s0 :: .s0 :: l, .s0, .s0 :: r'.map toSym⟩ := by rw [show n0 + 4 + k1 + 3 = (n0 + 4 + k1 + 2) + 1 by omega, run_succ _ _ a2]; rfl
                                have a4 : run (n0 + 4 + k1 + 4) = some ⟨.A, .s0 :: l, .s0, .s1 :: .s0 :: r'.map toSym⟩ := by rw [show n0 + 4 + k1 + 4 = (n0 + 4 + k1 + 3) + 1 by omega, run_succ _ _ a3]; rfl
                                have a5 : run (n0 + 4 + k1 + 5) = some ⟨.B, .s1 :: .s0 :: l, .s1, .s0 :: r'.map toSym⟩ := by rw [show n0 + 4 + k1 + 5 = (n0 + 4 + k1 + 4) + 1 by omega, run_succ _ _ a4]; rfl
                                have a6 : run (n0 + 4 + k1 + 6) = some ⟨.E, .s0 :: .s1 :: .s0 :: l, .s0, r'.map toSym⟩ := by rw [show n0 + 4 + k1 + 6 = (n0 + 4 + k1 + 5) + 1 by omega, run_succ _ _ a5]; rfl
                                have a7 : run (n0 + 4 + k1 + 7) = some ⟨.C, .s1 :: .s0 :: .s1 :: .s0 :: l, (toTape r').1, (toTape r').2⟩ := by rw [show n0 + 4 + k1 + 7 = (n0 + 4 + k1 + 6) + 1 by omega, run_succ _ _ a6]; cases r' <;> rfl
                                exact ⟨7, by omega, fun j hj => by
                                  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
                                  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hA, a1, a2, a3, a4, a5, a6], a7⟩
                              · have d1 : run (n0 + 4 + k1 + 1) = some ⟨.C, .s0 :: .s0 :: l, .s0, .s0 :: r'.map toSym⟩ := by rw [run_succ _ _ hD]; rfl
                                have d2 : run (n0 + 4 + k1 + 2) = some ⟨.A, .s0 :: l, .s0, .s1 :: .s0 :: r'.map toSym⟩ := by rw [show n0 + 4 + k1 + 2 = (n0 + 4 + k1 + 1) + 1 by omega, run_succ _ _ d1]; rfl
                                have d3 : run (n0 + 4 + k1 + 3) = some ⟨.B, .s1 :: .s0 :: l, .s1, .s0 :: r'.map toSym⟩ := by rw [show n0 + 4 + k1 + 3 = (n0 + 4 + k1 + 2) + 1 by omega, run_succ _ _ d2]; rfl
                                have d4 : run (n0 + 4 + k1 + 4) = some ⟨.E, .s0 :: .s1 :: .s0 :: l, .s0, r'.map toSym⟩ := by rw [show n0 + 4 + k1 + 4 = (n0 + 4 + k1 + 3) + 1 by omega, run_succ _ _ d3]; rfl
                                have d5 : run (n0 + 4 + k1 + 5) = some ⟨.C, .s1 :: .s0 :: .s1 :: .s0 :: l, (toTape r').1, (toTape r').2⟩ := by rw [show n0 + 4 + k1 + 5 = (n0 + 4 + k1 + 4) + 1 by omega, run_succ _ _ d4]; cases r' <;> rfl
                                exact ⟨5, by omega, fun j hj => by
                                  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
                                  rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [hD, d1, d2, d3, d4], d5⟩
                            obtain ⟨m, hmpos, hmsafe, hmidC⟩ := hmid
                            have hsub2_ne : fEval fuel r' ≠ none := by
                              intro hsub; apply hne; simp [fEval, hb0, hb1, hb2, hb3, hsub1, hsub]
                            have ih2 := sim_fuel fuel r' (.s1 :: .s0 :: .s1 :: .s0 :: l) (n0 + 4 + k1 + m) hmidC hsub2_ne
                            cases hsub2 : fEval fuel r' with
                            | none => exact absurd hsub2 hsub2_ne
                            | some opt2 =>
                              cases opt2 with
                              | none =>
                                  have hfx : fEval (fuel + 1) r = some none := by simp [fEval, hb0, hb1, hb2, hb3, hsub1, hsub2]
                                  rw [hfx]
                                  refine ⟨fun _ j hj => ?_, fun _ h => by cases h⟩
                                  by_cases j1 : j < 4
                                  · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
                                    rcases this with rfl | rfl | rfl | rfl <;> simp [h0, s1, s2, s3]
                                  · by_cases j2 : j < 4 + k1
                                    · have := hk1safe (j - 4) (by omega); rwa [show n0 + 4 + (j - 4) = n0 + j by omega] at this
                                    · by_cases j3 : j < 4 + k1 + m
                                      · have := hmsafe (j - (4 + k1)) (by omega); rwa [show n0 + 4 + k1 + (j - (4 + k1)) = n0 + j by omega] at this
                                      · have := ih2.1 hsub2 (j - (4 + k1 + m)) (by omega); rwa [show n0 + 4 + k1 + m + (j - (4 + k1 + m)) = n0 + j by omega] at this
                              | some r'' =>
                                  have hfx : fEval (fuel + 1) r = some (some (true :: false :: true :: false :: r'')) := by
                                    simp [fEval, hb0, hb1, hb2, hb3, hsub1, hsub2]
                                  rw [hfx]
                                  refine ⟨(fun h => by cases h), fun r0 hr0eq => ?_⟩
                                  have hr_eq : true :: false :: true :: false :: r'' = r0 := by simpa using hr0eq
                                  subst hr_eq
                                  obtain ⟨k2, hk2pos, hk2safe, hk2ret⟩ := ih2.2 r'' hsub2
                                  have hback : ∃ b : Nat, 0 < b ∧
                                      (∀ j : Nat, j < b → run (n0 + 4 + k1 + m + k2 + j) ≠ none) ∧
                                      run (n0 + 4 + k1 + m + k2 + b) = some ⟨.A, l.tail, l.headD .s0, (true :: false :: true :: false :: r'').map toSym⟩ := by
                                    rcases hk2ret with hA | hD
                                    · have a1 : run (n0 + 4 + k1 + m + k2 + 1) = some ⟨.D, .s1 :: .s0 :: l, .s0, .s0 :: r''.map toSym⟩ := by rw [run_succ _ _ hA]; rfl
                                      have a2 : run (n0 + 4 + k1 + m + k2 + 2) = some ⟨.B, .s0 :: .s1 :: .s0 :: l, .s0, r''.map toSym⟩ := by rw [show n0 + 4 + k1 + m + k2 + 2 = (n0 + 4 + k1 + m + k2 + 1) + 1 by omega, run_succ _ _ a1]; rfl
                                      have a3 : run (n0 + 4 + k1 + m + k2 + 3) = some ⟨.C, .s1 :: .s0 :: l, .s0, .s0 :: r''.map toSym⟩ := by rw [show n0 + 4 + k1 + m + k2 + 3 = (n0 + 4 + k1 + m + k2 + 2) + 1 by omega, run_succ _ _ a2]; rfl
                                      have a4 : run (n0 + 4 + k1 + m + k2 + 4) = some ⟨.A, .s0 :: l, .s1, .s1 :: .s0 :: r''.map toSym⟩ := by rw [show n0 + 4 + k1 + m + k2 + 4 = (n0 + 4 + k1 + m + k2 + 3) + 1 by omega, run_succ _ _ a3]; rfl
                                      have a5 : run (n0 + 4 + k1 + m + k2 + 5) = some ⟨.D, l, .s0, .s0 :: .s1 :: .s0 :: r''.map toSym⟩ := by rw [show n0 + 4 + k1 + m + k2 + 5 = (n0 + 4 + k1 + m + k2 + 4) + 1 by omega, run_succ _ _ a4]; rfl
                                      have a6 : run (n0 + 4 + k1 + m + k2 + 6) = some ⟨.B, .s0 :: l, .s0, .s1 :: .s0 :: r''.map toSym⟩ := by rw [show n0 + 4 + k1 + m + k2 + 6 = (n0 + 4 + k1 + m + k2 + 5) + 1 by omega, run_succ _ _ a5]; rfl
                                      have a7 : run (n0 + 4 + k1 + m + k2 + 7) = some ⟨.C, l, .s0, .s0 :: .s1 :: .s0 :: r''.map toSym⟩ := by rw [show n0 + 4 + k1 + m + k2 + 7 = (n0 + 4 + k1 + m + k2 + 6) + 1 by omega, run_succ _ _ a6]; rfl
                                      have a8 : run (n0 + 4 + k1 + m + k2 + 8) = some ⟨.A, l.tail, l.headD .s0, (true :: false :: true :: false :: r'').map toSym⟩ := by rw [show n0 + 4 + k1 + m + k2 + 8 = (n0 + 4 + k1 + m + k2 + 7) + 1 by omega, run_succ _ _ a7]; rfl
                                      exact ⟨8, by omega, fun j hj => by
                                        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
                                        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hA, a1, a2, a3, a4, a5, a6, a7], a8⟩
                                    · have d1 : run (n0 + 4 + k1 + m + k2 + 1) = some ⟨.C, .s1 :: .s0 :: l, .s0, .s0 :: r''.map toSym⟩ := by rw [run_succ _ _ hD]; rfl
                                      have d2 : run (n0 + 4 + k1 + m + k2 + 2) = some ⟨.A, .s0 :: l, .s1, .s1 :: .s0 :: r''.map toSym⟩ := by rw [show n0 + 4 + k1 + m + k2 + 2 = (n0 + 4 + k1 + m + k2 + 1) + 1 by omega, run_succ _ _ d1]; rfl
                                      have d3 : run (n0 + 4 + k1 + m + k2 + 3) = some ⟨.D, l, .s0, .s0 :: .s1 :: .s0 :: r''.map toSym⟩ := by rw [show n0 + 4 + k1 + m + k2 + 3 = (n0 + 4 + k1 + m + k2 + 2) + 1 by omega, run_succ _ _ d2]; rfl
                                      have d4 : run (n0 + 4 + k1 + m + k2 + 4) = some ⟨.B, .s0 :: l, .s0, .s1 :: .s0 :: r''.map toSym⟩ := by rw [show n0 + 4 + k1 + m + k2 + 4 = (n0 + 4 + k1 + m + k2 + 3) + 1 by omega, run_succ _ _ d3]; rfl
                                      have d5 : run (n0 + 4 + k1 + m + k2 + 5) = some ⟨.C, l, .s0, .s0 :: .s1 :: .s0 :: r''.map toSym⟩ := by rw [show n0 + 4 + k1 + m + k2 + 5 = (n0 + 4 + k1 + m + k2 + 4) + 1 by omega, run_succ _ _ d4]; rfl
                                      have d6 : run (n0 + 4 + k1 + m + k2 + 6) = some ⟨.A, l.tail, l.headD .s0, (true :: false :: true :: false :: r'').map toSym⟩ := by rw [show n0 + 4 + k1 + m + k2 + 6 = (n0 + 4 + k1 + m + k2 + 5) + 1 by omega, run_succ _ _ d5]; rfl
                                      exact ⟨6, by omega, fun j hj => by
                                        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
                                        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hD, d1, d2, d3, d4, d5], d6⟩
                                  obtain ⟨b, hbpos, hbsafe, hbA⟩ := hback
                                  refine ⟨4 + k1 + m + k2 + b, by omega, ?_, Or.inl (by rwa [show n0 + (4 + k1 + m + k2 + b) = n0 + 4 + k1 + m + k2 + b by omega])⟩
                                  intro j hj
                                  by_cases j1 : j < 4
                                  · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
                                    rcases this with rfl | rfl | rfl | rfl <;> simp [h0, s1, s2, s3]
                                  · by_cases j2 : j < 4 + k1
                                    · have := hk1safe (j - 4) (by omega); rwa [show n0 + 4 + (j - 4) = n0 + j by omega] at this
                                    · by_cases j3 : j < 4 + k1 + m
                                      · have := hmsafe (j - (4 + k1)) (by omega); rwa [show n0 + 4 + k1 + (j - (4 + k1)) = n0 + j by omega] at this
                                      · by_cases j4 : j < 4 + k1 + m + k2
                                        · have := hk2safe (j - (4 + k1 + m)) (by omega); rwa [show n0 + 4 + k1 + m + (j - (4 + k1 + m)) = n0 + j by omega] at this
                                        · have := hbsafe (j - (4 + k1 + m + k2)) (by omega); rwa [show n0 + 4 + k1 + m + k2 + (j - (4 + k1 + m + k2)) = n0 + j by omega] at this
                  | true =>
                      have hr3 : r.tail.tail.tail.headD false = true := hb3
                      cases hb4 : hd r.tail.tail.tail.tail with
                      | true => exact absurd (by simp [fEval, hb0, hb1, hb2, hb3, hb4]) hne
                      | false =>
                          have hr4 : r.tail.tail.tail.tail.headD false = false := hb4
                          have hfx : fEval (fuel + 1) r = some (some (true :: false :: true :: false :: true :: r.tail.tail.tail.tail.tail)) := by
                            simp [fEval, hb0, hb1, hb2, hb3, hb4]
                          rw [hfx]
                          refine ⟨(fun h => by cases h), fun r' hr' => ?_⟩
                          have hr_eq : true :: false :: true :: false :: true :: r.tail.tail.tail.tail.tail = r' := by simpa using hr'
                          subst hr_eq
                          have s4 : run (n0 + 4) = some ⟨.F, .s1 :: .s0 :: .s0 :: .s0 :: l, (toTape r.tail.tail.tail.tail).1, (toTape r.tail.tail.tail.tail).2⟩ := by
                            rw [show n0 + 4 = (n0 + 3) + 1 by omega, run_succ _ _ s3]
                            exact step_r_right .E .F .s1 (.s0 :: .s0 :: .s0 :: l) r.tail.tail.tail (by rw [hr3]; rfl)
                          have s5 : run (n0 + 5) = some ⟨.D, .s0 :: .s0 :: .s0 :: l, .s1, .s0 :: r.tail.tail.tail.tail.tail.map toSym⟩ := by
                            rw [show n0 + 5 = (n0 + 4) + 1 by omega, run_succ _ _ s4]; simp only [step, toTape_fst, hr4, toSym, table, toTape_map_tail]; rfl
                          have s6 : run (n0 + 6) = some ⟨.C, .s0 :: .s0 :: l, .s0, .s0 :: .s0 :: r.tail.tail.tail.tail.tail.map toSym⟩ := by rw [show n0 + 6 = (n0 + 5) + 1 by omega, run_succ _ _ s5]; rfl
                          have s7 : run (n0 + 7) = some ⟨.A, .s0 :: l, .s0, .s1 :: .s0 :: .s0 :: r.tail.tail.tail.tail.tail.map toSym⟩ := by rw [show n0 + 7 = (n0 + 6) + 1 by omega, run_succ _ _ s6]; rfl
                          have s8 : run (n0 + 8) = some ⟨.B, .s1 :: .s0 :: l, .s1, .s0 :: .s0 :: r.tail.tail.tail.tail.tail.map toSym⟩ := by rw [show n0 + 8 = (n0 + 7) + 1 by omega, run_succ _ _ s7]; rfl
                          have s9 : run (n0 + 9) = some ⟨.E, .s0 :: .s1 :: .s0 :: l, .s0, .s0 :: r.tail.tail.tail.tail.tail.map toSym⟩ := by rw [show n0 + 9 = (n0 + 8) + 1 by omega, run_succ _ _ s8]; rfl
                          have s10 : run (n0 + 10) = some ⟨.C, .s1 :: .s0 :: .s1 :: .s0 :: l, .s0, r.tail.tail.tail.tail.tail.map toSym⟩ := by rw [show n0 + 10 = (n0 + 9) + 1 by omega, run_succ _ _ s9]; rfl
                          have s11 : run (n0 + 11) = some ⟨.A, .s0 :: .s1 :: .s0 :: l, .s1, .s1 :: r.tail.tail.tail.tail.tail.map toSym⟩ := by rw [show n0 + 11 = (n0 + 10) + 1 by omega, run_succ _ _ s10]; rfl
                          have s12 : run (n0 + 12) = some ⟨.D, .s1 :: .s0 :: l, .s0, .s0 :: .s1 :: r.tail.tail.tail.tail.tail.map toSym⟩ := by rw [show n0 + 12 = (n0 + 11) + 1 by omega, run_succ _ _ s11]; rfl
                          have s13 : run (n0 + 13) = some ⟨.B, .s0 :: .s1 :: .s0 :: l, .s0, .s1 :: r.tail.tail.tail.tail.tail.map toSym⟩ := by rw [show n0 + 13 = (n0 + 12) + 1 by omega, run_succ _ _ s12]; rfl
                          have s14 : run (n0 + 14) = some ⟨.C, .s1 :: .s0 :: l, .s0, .s0 :: .s1 :: r.tail.tail.tail.tail.tail.map toSym⟩ := by rw [show n0 + 14 = (n0 + 13) + 1 by omega, run_succ _ _ s13]; rfl
                          have s15 : run (n0 + 15) = some ⟨.A, .s0 :: l, .s1, .s1 :: .s0 :: .s1 :: r.tail.tail.tail.tail.tail.map toSym⟩ := by rw [show n0 + 15 = (n0 + 14) + 1 by omega, run_succ _ _ s14]; rfl
                          have s16 : run (n0 + 16) = some ⟨.D, l, .s0, .s0 :: .s1 :: .s0 :: .s1 :: r.tail.tail.tail.tail.tail.map toSym⟩ := by rw [show n0 + 16 = (n0 + 15) + 1 by omega, run_succ _ _ s15]; rfl
                          have s17 : run (n0 + 17) = some ⟨.B, .s0 :: l, .s0, .s1 :: .s0 :: .s1 :: r.tail.tail.tail.tail.tail.map toSym⟩ := by rw [show n0 + 17 = (n0 + 16) + 1 by omega, run_succ _ _ s16]; rfl
                          have s18 : run (n0 + 18) = some ⟨.C, l, .s0, .s0 :: .s1 :: .s0 :: .s1 :: r.tail.tail.tail.tail.tail.map toSym⟩ := by rw [show n0 + 18 = (n0 + 17) + 1 by omega, run_succ _ _ s17]; rfl
                          have s19 : run (n0 + 19) = some ⟨.A, l.tail, l.headD .s0, (true :: false :: true :: false :: true :: r.tail.tail.tail.tail.tail).map toSym⟩ := by rw [show n0 + 19 = (n0 + 18) + 1 by omega, run_succ _ _ s18]; rfl
                          refine ⟨19, by omega, fun j hj => ?_, Or.inl s19⟩
                          have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
                              j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 := by omega
                          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                            simp [h0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]

private theorem finish_D (n : Nat) (R : List Symbol)
    (hD : run n = some ⟨.D, [], .s0, .s0 :: R⟩) :
    run (n + 3) = some ⟨.A, [], .s0, .s1 :: .s0 :: R⟩ ∧
    (∀ j : Nat, j < 3 → run (n + j) ≠ none) := by
  have s1 : run (n + 1) = some ⟨.B, [.s0], .s0, R⟩ := by rw [run_succ _ _ hD]; rfl
  have s2 : run (n + 2) = some ⟨.C, [], .s0, .s0 :: R⟩ := by rw [show n + 2 = (n + 1) + 1 by omega, run_succ _ _ s1]; rfl
  have s3 : run (n + 3) = some ⟨.A, [], .s0, .s1 :: .s0 :: R⟩ := by rw [show n + 3 = (n + 2) + 1 by omega, run_succ _ _ s2]; rfl
  refine ⟨s3, fun j hj => ?_⟩
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp [hD, s1, s2]

private theorem getD_eq_hd (r : List Bool) (i : Nat) :
    r.getD i false = (r.drop i).headD false := by
  induction i generalizing r with
  | zero => cases r <;> rfl
  | succ i ih =>
    cases r with
    | nil => rfl
    | cons b bs => simpa using ih bs

private theorem fEval_step_eq (k : Nat) (r : List Bool) :
    fEval (k + 1) r =
      if !r.getD 0 false then some (some (true :: r.drop 1))
      else if r.getD 1 false then some (some (true :: false :: r.drop 2))
      else if !r.getD 2 false then
        match fEval k (r.drop 3) with
        | some (some r') => some (some (false :: true :: false :: r'))
        | x => x
      else if !r.getD 3 false then
        match fEval k (r.drop 4) with
        | some (some r') =>
          match fEval k r' with
          | some (some r'') => some (some (true :: false :: true :: false :: r''))
          | x => x
        | x => x
      else if !r.getD 4 false then
        some (some (true :: false :: true :: false :: true :: r.drop 5))
      else none := by
  have hd0 : r.getD 0 false = hd r := getD_eq_hd r 0
  have hd1 : r.getD 1 false = hd r.tail := by rw [getD_eq_hd]; cases r <;> rfl
  have hd2 : r.getD 2 false = hd r.tail.tail := by rw [getD_eq_hd]; cases r with | nil => rfl | cons _ t => cases t <;> rfl
  have hd3 : r.getD 3 false = hd r.tail.tail.tail := by
    rw [getD_eq_hd]; cases r with | nil => rfl | cons _ t1 => cases t1 with | nil => rfl | cons _ t2 => cases t2 <;> rfl
  have hd4 : r.getD 4 false = hd r.tail.tail.tail.tail := by
    rw [getD_eq_hd]; cases r with | nil => rfl | cons _ t1 => cases t1 with | nil => rfl | cons _ t2 => cases t2 with | nil => rfl | cons _ t3 => cases t3 <;> rfl
  have dr1 : r.drop 1 = r.tail := by cases r <;> rfl
  have dr2 : r.drop 2 = r.tail.tail := by cases r with | nil => rfl | cons _ t => cases t <;> rfl
  have dr3 : r.drop 3 = r.tail.tail.tail := by cases r with | nil => rfl | cons _ t1 => cases t1 with | nil => rfl | cons _ t2 => cases t2 <;> rfl
  have dr4 : r.drop 4 = r.tail.tail.tail.tail := by
    cases r with | nil => rfl | cons _ t1 => cases t1 with | nil => rfl | cons _ t2 => cases t2 with | nil => rfl | cons _ t3 => cases t3 <;> rfl
  have dr5 : r.drop 5 = r.tail.tail.tail.tail.tail := by
    cases r with | nil => rfl | cons _ t1 => cases t1 with | nil => rfl | cons _ t2 => cases t2 with | nil => rfl | cons _ t3 => cases t3 with | nil => rfl | cons _ t4 => cases t4 <;> rfl
  simp only [fEval, hd0, hd1, hd2, hd3, hd4, dr1, dr2, dr3, dr4, dr5]
  split <;> try rfl
  split <;> try rfl
  split
  · cases fEval k r.tail.tail.tail with | none => rfl | some o => cases o <;> rfl
  split
  · cases fEval k r.tail.tail.tail.tail with
    | none => rfl
    | some o => cases o with | none => rfl | some r' => dsimp only; cases fEval k r' with | none => rfl | some o2 => cases o2 <;> rfl
  split <;> rfl

private theorem run_forever
    (hSafe : ∀ k r, (nfaMask r).testBit 1 = true → fEval k r ≠ none)
    (hStep : ∀ p r r' k, GRel p r → fEval k r = some (some r') → (nfaMask (true :: false :: r')).testBit 1 = true) :
    ∀ (t p : Nat) (r : List Bool) (n0 : Nat),
      GRel p r → (nfaMask r).testBit 1 = true →
      run n0 = some ⟨.A, [], .s0, .s1 :: .s0 :: r.map toSym⟩ →
      run (n0 + t) ≠ none := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro p r n0 hG hA h0
    have h1 : run (n0 + 1) = some ⟨.B, [.s1], .s1, .s0 :: r.map toSym⟩ := by rw [run_succ _ _ h0]; rfl
    have h2s : run (n0 + 2) = some ⟨.E, [.s0, .s1], .s0, r.map toSym⟩ := by rw [show n0 + 2 = (n0 + 1) + 1 by omega, run_succ _ _ h1]; rfl
    have h3 : run (n0 + 3) = some ⟨.C, [.s1, .s0, .s1], (toTape r).1, (toTape r).2⟩ := by
      rw [show n0 + 3 = (n0 + 2) + 1 by omega, run_succ _ _ h2s]; cases r <;> rfl
    by_cases ht3 : t < 3
    · have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [h0, h1, h2s]
    · have hne := hSafe (t + 1) r hA
      have hsf := sim_fuel (t + 1) r [.s1, .s0, .s1] (n0 + 3) h3 hne
      cases hf : fEval (t + 1) r with
      | none => exact absurd hf hne
      | some opt =>
        cases opt with
        | none =>
            have := hsf.1 hf (t - 3) (by omega)
            rwa [show n0 + 3 + (t - 3) = n0 + t by omega] at this
        | some r' =>
            obtain ⟨k, hkpos, hksafe, hkret⟩ := hsf.2 r' hf
            by_cases htk : t < 3 + k
            · have := hksafe (t - 3) (by omega)
              rwa [show n0 + 3 + (t - 3) = n0 + t by omega] at this
            · have hA' := hStep p r r' (t + 1) hG hf
              have hG' : GRel (p + 1) (true :: false :: r') := .succ hG hf
              rcases hkret with hAret | hDret
              · have a1 : run (n0 + 3 + k + 1) = some ⟨.D, [.s1], .s0, .s0 :: r'.map toSym⟩ := by rw [run_succ _ _ hAret]; rfl
                have a2 : run (n0 + 3 + k + 2) = some ⟨.B, [.s0, .s1], .s0, r'.map toSym⟩ := by rw [show n0 + 3 + k + 2 = (n0 + 3 + k + 1) + 1 by omega, run_succ _ _ a1]; rfl
                have a3 : run (n0 + 3 + k + 3) = some ⟨.C, [.s1], .s0, .s0 :: r'.map toSym⟩ := by rw [show n0 + 3 + k + 3 = (n0 + 3 + k + 2) + 1 by omega, run_succ _ _ a2]; rfl
                have a4 : run (n0 + 3 + k + 4) = some ⟨.A, [], .s1, .s1 :: .s0 :: r'.map toSym⟩ := by rw [show n0 + 3 + k + 4 = (n0 + 3 + k + 3) + 1 by omega, run_succ _ _ a3]; rfl
                have a5 : run (n0 + 3 + k + 5) = some ⟨.D, [], .s0, .s0 :: .s1 :: .s0 :: r'.map toSym⟩ := by rw [show n0 + 3 + k + 5 = (n0 + 3 + k + 4) + 1 by omega, run_succ _ _ a4]; rfl
                have ⟨hfin, hfsafe⟩ := finish_D (n0 + 3 + k + 5) (.s1 :: .s0 :: r'.map toSym) a5
                by_cases h1t : t < 3 + k + 5
                · have : t - (3 + k) = 0 ∨ t - (3 + k) = 1 ∨ t - (3 + k) = 2 ∨ t - (3 + k) = 3 ∨ t - (3 + k) = 4 := by omega
                  rcases this with h | h | h | h | h
                  · rw [show n0 + t = n0 + 3 + k by omega]; simp [hAret]
                  · rw [show n0 + t = n0 + 3 + k + 1 by omega]; simp [a1]
                  · rw [show n0 + t = n0 + 3 + k + 2 by omega]; simp [a2]
                  · rw [show n0 + t = n0 + 3 + k + 3 by omega]; simp [a3]
                  · rw [show n0 + t = n0 + 3 + k + 4 by omega]; simp [a4]
                · by_cases h2t : t < 3 + k + 8
                  · have := hfsafe (t - (3 + k + 5)) (by omega)
                    rwa [show n0 + 3 + k + 5 + (t - (3 + k + 5)) = n0 + t by omega] at this
                  · have := ih (t - (3 + k + 8)) (by omega) (p + 1) (true :: false :: r') (n0 + 3 + k + 8) hG' hA' hfin
                    rwa [show n0 + 3 + k + 8 + (t - (3 + k + 8)) = n0 + t by omega] at this
              · have d1 : run (n0 + 3 + k + 1) = some ⟨.C, [.s1], .s0, .s0 :: r'.map toSym⟩ := by rw [run_succ _ _ hDret]; rfl
                have d2 : run (n0 + 3 + k + 2) = some ⟨.A, [], .s1, .s1 :: .s0 :: r'.map toSym⟩ := by rw [show n0 + 3 + k + 2 = (n0 + 3 + k + 1) + 1 by omega, run_succ _ _ d1]; rfl
                have d3 : run (n0 + 3 + k + 3) = some ⟨.D, [], .s0, .s0 :: .s1 :: .s0 :: r'.map toSym⟩ := by rw [show n0 + 3 + k + 3 = (n0 + 3 + k + 2) + 1 by omega, run_succ _ _ d2]; rfl
                have ⟨hfin, hfsafe⟩ := finish_D (n0 + 3 + k + 3) (.s1 :: .s0 :: r'.map toSym) d3
                by_cases h1t : t < 3 + k + 3
                · have : t - (3 + k) = 0 ∨ t - (3 + k) = 1 ∨ t - (3 + k) = 2 := by omega
                  rcases this with h | h | h
                  · rw [show n0 + t = n0 + 3 + k by omega]; simp [hDret]
                  · rw [show n0 + t = n0 + 3 + k + 1 by omega]; simp [d1]
                  · rw [show n0 + t = n0 + 3 + k + 2 by omega]; simp [d2]
                · by_cases h2t : t < 3 + k + 6
                  · have := hfsafe (t - (3 + k + 3)) (by omega)
                    rwa [show n0 + 3 + k + 3 + (t - (3 + k + 3)) = n0 + t by omega] at this
                  · have := ih (t - (3 + k + 6)) (by omega) (p + 1) (true :: false :: r') (n0 + 3 + k + 6) hG' hA' hfin
                    rwa [show n0 + 3 + k + 6 + (t - (3 + k + 6)) = n0 + t by omega] at this

private theorem stepMask_lt (b : Bool) (m : Nat) : stepMask b m < 128 := by
  cases b <;> unfold stepMask <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    split <;> split <;> split <;> split <;> decide

private theorem nfaMask_lt (r : List Bool) : nfaMask r < 128 := by
  cases r with
  | nil => decide
  | cons b bs => exact stepMask_lt b (nfaMask bs)

private theorem nfaMask_uncons (r : List Bool) :
    nfaMask r = stepMask (r.getD 0 false) (nfaMask (r.drop 1)) := by
  cases r with
  | nil => decide
  | cons _ _ => rfl

private theorem getD_drop_eq (r : List Bool) (a : Nat) :
    (r.drop a).getD 0 false = r.getD a false := by
  induction a generalizing r with
  | zero => simp
  | succ a ih =>
    cases r with
    | nil => simp
    | cons _ bs => simpa using ih bs

private theorem fEval_step_bind (k : Nat) (r : List Bool) :
    fEval (k + 1) r =
      if !r.getD 0 false then some (some (true :: r.drop 1))
      else if r.getD 1 false then some (some (true :: false :: r.drop 2))
      else if !r.getD 2 false then
        (fEval k (r.drop 3)).map (Option.map (fun r' => false :: true :: false :: r'))
      else if !r.getD 3 false then
        (fEval k (r.drop 4)).bind (fun o => o.elim (some none)
          (fun r' => (fEval k r').map (Option.map (fun r'' => true :: false :: true :: false :: r''))))
      else if !r.getD 4 false then
        some (some (true :: false :: true :: false :: true :: r.drop 5))
      else none := by
  rw [fEval_step_eq]
  split <;> try rfl
  split <;> try rfl
  split
  · cases fEval k (r.drop 3) with | none => rfl | some o => cases o <;> rfl
  split
  · cases fEval k (r.drop 4) with
    | none => rfl
    | some o => cases o with | none => rfl | some r' => dsimp only [Option.bind, Option.elim]; cases fEval k r' with | none => rfl | some o2 => cases o2 <;> rfl
  split <;> rfl

private theorem stepMask_eq (b : Bool) (m : Nat) :
    stepMask b m =
      if b then (if m &&& 20 != 0 then 1 else 0) ||| (if m &&& 61 != 0 then 2 else 0) |||
        (if m &&& 4 != 0 then 16 else 0) ||| (if m &&& 64 != 0 then 32 else 0)
      else (if m &&& 5 != 0 then 53 else 0) ||| (if m &&& 61 != 0 then 2 else 0) |||
        (if m &&& 117 != 0 then 8 else 0) ||| (if m &&& 7 != 0 then 64 else 0) := by
  cases b <;> unfold stepMask <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    split <;> split <;> split <;> split <;> rfl

private theorem hoare_from_h2
    (h2 :
      let s : Bool → Nat → Nat := fun b m =>
        if b then (if m &&& 20 != 0 then 1 else 0) ||| (if m &&& 61 != 0 then 2 else 0) |||
          (if m &&& 4 != 0 then 16 else 0) ||| (if m &&& 64 != 0 then 32 else 0)
        else (if m &&& 5 != 0 then 53 else 0) ||| (if m &&& 61 != 0 then 2 else 0) |||
          (if m &&& 117 != 0 then 8 else 0) ||| (if m &&& 7 != 0 then 64 else 0)
      let ok : Nat → Bool := fun m => m.testBit 0 || m.testBit 1 || m.testBit 2
      ∀ m : Fin 128,
        (ok (s false m.val) = true → (s true m.val).testBit 1 = true) ∧
        (ok (s true (s true m.val)) = true → (s true (s false m.val)).testBit 1 = true) ∧
        (ok (s true (s false (s false m.val))) = true → ok m.val = true) ∧
        (m.val.testBit 1 = true → (s false (s true (s false m.val))).testBit 1 = true) ∧
        (ok (s true (s false (s true (s false m.val)))) = true → ok m.val = true) ∧
        (m.val.testBit 1 = true → (s true (s false (s true (s false m.val)))).testBit 1 = true) ∧
        (ok (s true (s false (s true (s true (s false m.val))))) = true →
          (s true (s false (s true (s false (s true m.val))))).testBit 1 = true) ∧
        ok (s true (s false (s true (s true (s true m.val))))) = false) :
    ∀ (k : Nat) (r : List Bool),
      ((nfaMask r).testBit 0 || (nfaMask r).testBit 1 || (nfaMask r).testBit 2) = true →
      fEval k r ≠ none ∧ ∀ r', fEval k r = some (some r') → (nfaMask r').testBit 1 = true := by
  intro k
  induction k with
  | zero =>
      intro r _
      exact ⟨by simp [fEval], fun _ h => by simp [fEval] at h⟩
  | succ k ih =>
      intro r hsafe
      have u0 : nfaMask r = stepMask (r.getD 0 false) (nfaMask (r.drop 1)) := nfaMask_uncons r
      have u1 : nfaMask (r.drop 1) = stepMask (r.getD 1 false) (nfaMask (r.drop 2)) := by
        simpa [getD_drop_eq, List.drop_drop] using nfaMask_uncons (r.drop 1)
      have u2 : nfaMask (r.drop 2) = stepMask (r.getD 2 false) (nfaMask (r.drop 3)) := by
        simpa [getD_drop_eq, List.drop_drop] using nfaMask_uncons (r.drop 2)
      have u3 : nfaMask (r.drop 3) = stepMask (r.getD 3 false) (nfaMask (r.drop 4)) := by
        simpa [getD_drop_eq, List.drop_drop] using nfaMask_uncons (r.drop 3)
      have u4 : nfaMask (r.drop 4) = stepMask (r.getD 4 false) (nfaMask (r.drop 5)) := by
        simpa [getD_drop_eq, List.drop_drop] using nfaMask_uncons (r.drop 4)
      have hspec : ∀ (m : Nat), m < 128 →
          (((stepMask false m).testBit 0 || (stepMask false m).testBit 1 || (stepMask false m).testBit 2) = true →
            (stepMask true m).testBit 1 = true) ∧
          (((stepMask true (stepMask true m)).testBit 0 || (stepMask true (stepMask true m)).testBit 1 || (stepMask true (stepMask true m)).testBit 2) = true →
            (stepMask true (stepMask false m)).testBit 1 = true) ∧
          (((stepMask true (stepMask false (stepMask false m))).testBit 0 || (stepMask true (stepMask false (stepMask false m))).testBit 1 || (stepMask true (stepMask false (stepMask false m))).testBit 2) = true →
            (m.testBit 0 || m.testBit 1 || m.testBit 2) = true) ∧
          (m.testBit 1 = true → (stepMask false (stepMask true (stepMask false m))).testBit 1 = true) ∧
          (((stepMask true (stepMask false (stepMask true (stepMask false m)))).testBit 0 || (stepMask true (stepMask false (stepMask true (stepMask false m)))).testBit 1 || (stepMask true (stepMask false (stepMask true (stepMask false m)))).testBit 2) = true →
            (m.testBit 0 || m.testBit 1 || m.testBit 2) = true) ∧
          (m.testBit 1 = true → (stepMask true (stepMask false (stepMask true (stepMask false m)))).testBit 1 = true) ∧
          (((stepMask true (stepMask false (stepMask true (stepMask true (stepMask false m))))).testBit 0 || (stepMask true (stepMask false (stepMask true (stepMask true (stepMask false m))))).testBit 1 || (stepMask true (stepMask false (stepMask true (stepMask true (stepMask false m))))).testBit 2) = true →
            (stepMask true (stepMask false (stepMask true (stepMask false (stepMask true m))))).testBit 1 = true) ∧
          ((stepMask true (stepMask false (stepMask true (stepMask true (stepMask true m))))).testBit 0 || (stepMask true (stepMask false (stepMask true (stepMask true (stepMask true m))))).testBit 1 || (stepMask true (stepMask false (stepMask true (stepMask true (stepMask true m))))).testBit 2) = false := by
        intro m hm
        simpa only [stepMask_eq] using h2 ⟨m, hm⟩
      rw [fEval_step_eq]
      cases hb0 : r.getD 0 false with
      | false =>
          rw [u0, hb0] at hsafe
          refine ⟨by simp, fun r' hr' => ?_⟩
          have hr_eq : true :: r.drop 1 = r' := by simpa using hr'
          subst hr_eq
          exact (hspec _ (nfaMask_lt (r.drop 1))).1 hsafe
      | true =>
          cases hb1 : r.getD 1 false with
          | true =>
              rw [u0, u1, hb0, hb1] at hsafe
              refine ⟨by simp, fun r' hr' => ?_⟩
              have hr_eq : true :: false :: r.drop 2 = r' := by simpa using hr'
              subst hr_eq
              exact (hspec _ (nfaMask_lt (r.drop 2))).2.1 hsafe
          | false =>
              cases hb2 : r.getD 2 false with
              | false =>
                  rw [u0, u1, u2, hb0, hb1, hb2] at hsafe
                  have hs3 := (hspec _ (nfaMask_lt (r.drop 3))).2.2.1 hsafe
                  have hsub := ih (r.drop 3) hs3
                  simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
                  cases hf : fEval k (r.drop 3) with
                  | none => exact absurd hf hsub.1
                  | some opt =>
                    cases opt with
                    | none => exact ⟨by simp, fun _ h => by cases h⟩
                    | some r1 =>
                      have h1 := hsub.2 r1 hf
                      refine ⟨by simp, fun r' hr' => ?_⟩
                      have hr_eq : false :: true :: false :: r1 = r' := by simpa using hr'
                      subst hr_eq
                      exact (hspec _ (nfaMask_lt r1)).2.2.2.1 h1
              | true =>
                  cases hb3 : r.getD 3 false with
                  | false =>
                      rw [u0, u1, u2, u3, hb0, hb1, hb2, hb3] at hsafe
                      have hs4 := (hspec _ (nfaMask_lt (r.drop 4))).2.2.2.2.1 hsafe
                      have hsub1 := ih (r.drop 4) hs4
                      simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
                      cases hf1 : fEval k (r.drop 4) with
                      | none => exact absurd hf1 hsub1.1
                      | some opt1 =>
                        cases opt1 with
                        | none => exact ⟨by simp, fun _ h => by cases h⟩
                        | some r1 =>
                          have h1 := hsub1.2 r1 hf1
                          have hs1 : ((nfaMask r1).testBit 0 || (nfaMask r1).testBit 1 || (nfaMask r1).testBit 2) = true := by
                            simp [h1]
                          have hsub2 := ih r1 hs1
                          cases hf2 : fEval k r1 with
                          | none => exact absurd hf2 hsub2.1
                          | some opt2 =>
                            cases opt2 with
                            | none => exact ⟨by simp [hf2], fun _ h => by simp [hf2] at h⟩
                            | some r2 =>
                              have h2' := hsub2.2 r2 hf2
                              refine ⟨by simp [hf2], fun r' hr' => ?_⟩
                              have hr_eq : true :: false :: true :: false :: r2 = r' := by
                                simp only [hf2] at hr'
                                simpa using hr'
                              subst hr_eq
                              exact (hspec _ (nfaMask_lt r2)).2.2.2.2.2.1 h2'
                  | true =>
                      cases hb4 : r.getD 4 false with
                      | true =>
                          rw [u0, u1, u2, u3, u4, hb0, hb1, hb2, hb3, hb4] at hsafe
                          have hbad := (hspec _ (nfaMask_lt (r.drop 5))).2.2.2.2.2.2.2
                          rw [hbad] at hsafe
                          cases hsafe
                      | false =>
                          rw [u0, u1, u2, u3, u4, hb0, hb1, hb2, hb3, hb4] at hsafe
                          refine ⟨by simp, fun r' hr' => ?_⟩
                          have hr_eq : true :: false :: true :: false :: true :: r.drop 5 = r' := by simpa using hr'
                          subst hr_eq
                          exact (hspec _ (nfaMask_lt (r.drop 5))).2.2.2.2.2.2.1 hsafe

def H1 : Prop :=
  let s : Bool → Nat → Nat := fun b m =>
    if b then (if m &&& 20 != 0 then 1 else 0) ||| (if m &&& 61 != 0 then 2 else 0) |||
      (if m &&& 4 != 0 then 16 else 0) ||| (if m &&& 64 != 0 then 32 else 0)
    else (if m &&& 5 != 0 then 53 else 0) ||| (if m &&& 61 != 0 then 2 else 0) |||
      (if m &&& 117 != 0 then 8 else 0) ||| (if m &&& 7 != 0 then 64 else 0)
  ∀ (F : Nat → List Bool → Option (Option (List Bool))) (G : Nat → List Bool → Prop),
    (∀ r, F 0 r = some none) →
    (∀ k r, F (k + 1) r =
      if !r.getD 0 false then some (some (true :: r.drop 1))
      else if r.getD 1 false then some (some (true :: false :: r.drop 2))
      else if !r.getD 2 false then
        (F k (r.drop 3)).map (Option.map (fun r' => false :: true :: false :: r'))
      else if !r.getD 3 false then
        (F k (r.drop 4)).bind (fun o => o.elim (some none)
          (fun r' => (F k r').map (Option.map (fun r'' => true :: false :: true :: false :: r''))))
      else if !r.getD 4 false then
        some (some (true :: false :: true :: false :: true :: r.drop 5))
      else none) →
    G 0 [] →
    (∀ p r k r', G p r → F k r = some (some r') → G (p + 1) (true :: false :: r')) →
    ∀ p r k r', G p r → F k r = some (some r') →
      ((true :: false :: r').foldr s 127).testBit 1 = true

def H2 : Prop :=
  let s : Bool → Nat → Nat := fun b m =>
    if b then (if m &&& 20 != 0 then 1 else 0) ||| (if m &&& 61 != 0 then 2 else 0) |||
      (if m &&& 4 != 0 then 16 else 0) ||| (if m &&& 64 != 0 then 32 else 0)
    else (if m &&& 5 != 0 then 53 else 0) ||| (if m &&& 61 != 0 then 2 else 0) |||
      (if m &&& 117 != 0 then 8 else 0) ||| (if m &&& 7 != 0 then 64 else 0)
  let ok : Nat → Bool := fun m => m.testBit 0 || m.testBit 1 || m.testBit 2
  ∀ m : Fin 128,
    (ok (s false m.val) = true → (s true m.val).testBit 1 = true) ∧
    (ok (s true (s true m.val)) = true → (s true (s false m.val)).testBit 1 = true) ∧
    (ok (s true (s false (s false m.val))) = true → ok m.val = true) ∧
    (m.val.testBit 1 = true → (s false (s true (s false m.val))).testBit 1 = true) ∧
    (ok (s true (s false (s true (s false m.val)))) = true → ok m.val = true) ∧
    (m.val.testBit 1 = true → (s true (s false (s true (s false m.val)))).testBit 1 = true) ∧
    (ok (s true (s false (s true (s true (s false m.val))))) = true →
      (s true (s false (s true (s false (s true m.val))))).testBit 1 = true) ∧
    ok (s true (s false (s true (s true (s true m.val))))) = false

theorem main : H1 → H2 → type_of% @OMA.S_bmo_11.main := by
  intro h1 h2 n
  have hSafe : ∀ k r, (nfaMask r).testBit 1 = true → fEval k r ≠ none :=
    fun k r hbit => (hoare_from_h2 h2 k r (by simp [hbit])).1
  have hStep : ∀ p r r' k, GRel p r → fEval k r = some (some r') →
      (nfaMask (true :: false :: r')).testBit 1 = true := by
    intro p r r' k hG hf
    have := h1 fEval GRel (fun _ => rfl) fEval_step_bind .zero (fun _ _ _ _ hg he => .succ hg he) p r k r' hG hf
    simpa only [nfaMask, ← stepMask_eq] using this
  by_cases hn6 : n < 6
  · have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have h6 : run 6 = some ⟨.A, [], .s0, .s1 :: .s0 :: ([] : List Bool).map toSym⟩ := by rfl
    have h0mask : (nfaMask []).testBit 1 = true := by decide
    have := run_forever hSafe hStep (n - 6) 0 [] 6 .zero h0mask h6
    rwa [show 6 + (n - 6) = n by omega] at this

end OMA.R_bmo_11_R1
