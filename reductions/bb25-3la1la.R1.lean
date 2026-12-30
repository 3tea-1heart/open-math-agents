import OMAStatements.S_bb25_3la1la

-- Reduction bb25-3la1la.R1 of BB(2,5): does the machine 1RB3LA1LA2RB2RA_2LA4RA3LB1RA--- ever halt?
-- Credit: @Pampasgras
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- The transducer reading of the right word follows the desk notes of @SirMacke and @survexman (24 Dec 2026).

/-!
Proved here, with no hypothesis: the machine simulates an abstract word model, sweep by sweep.
From step 42 on, every left record is `[A on 0] 3 3 1^k W e` with `W` a word over the letters `1`, `3`
and `e` an optional final `2`. Sweep `k` sends one `B` into `W` when `k` is even, `A A` when `k` is odd.
Each letter passes signals on: `1` takes `A` and becomes `3`; `1` turns `B` into `A A`; `3` turns `A`
into `B` and becomes `1`; `3` turns `B` into `A`. At the end: a blank takes `B` and becomes `2`, a blank
takes `A` and becomes `3 2`, a `2` takes `A` and becomes `1`. The rare event `2 takes B` sends a `B` back to
the left over the pending cells: through pending `2`s; at a pending `1` (a `3` passing `B` on as `A`) it
rewrites the end into `1 3 3 (1 3)^j 3 2` (lemma `special`); at a pending `4` (a `1` passing `B` on, first
`A`) the machine halts. `proc`, `sw` and `ar` compute this model; `proc_ok` and `sweep_ok` prove that the
machine follows it.

Open (both checked numerically for 2e9 sweeps, not proved): `H1`, the left-moving `B` never meets a pending
`4` inside the word; `H2`, it never leaves the word into the counter block.
`proc` has a recursion depth budget, `2 |W| + 16` per call; a larger budget only gives a result where a smaller
one gave none, so it only weakens `H1`. In 2e9 sweeps no call went deeper than one position past the length of the
word at the start of the call (the budget allows `|W| + 15`).
-/

namespace OMA.R_bb25_3la1la_R1
open OMA.S_bb25_3la1la
open State Symbol

/-! Abstract model. At every left record the tape is `[A on 0] 3 3 1^k W e`: `W` a word over the letters
`1` (`false`) and `3` (`true`), `e` an optional final `2` (`true`). Sweep `k` sends `B` into `W` when `k` is
even, `A A` when `k` is odd. `proc f w e s` delivers one signal (`s = false`: `A`, `true`: `B`) to the word
`w e`: `inl (w', e')` = it came back (as a left-moving `A`) and left `w' e'`; `inr c` = a left-moving `B`
came back with `c` cells of `3` to its right; `none` = halt (a `B` met a pending `4`) or the depth budget
`f` ran out. -/

private def sym (b : Bool) : Symbol := if b then s3 else s1

private def enc (w : List Bool) (e : Bool) : List Symbol := w.map sym ++ (if e then [s2] else [])

/-- the letters `(1 3)^j` -/
private def ot : ℕ → List Bool
  | 0 => []
  | j + 1 => false :: true :: ot j

/-- the new end `1 3 3 (1 3)^j 3`, followed by a final `2` -/
private def tailw (j : ℕ) : List Bool := false :: true :: true :: (ot j ++ [true])

private def proc : ℕ → List Bool → Bool → Bool → Option ((List Bool × Bool) ⊕ ℕ)
  | 0, _, _, _ => none
  | _ + 1, [], false, true => some (.inl ([], true))
  | _ + 1, [], false, false => some (.inl ([true], true))
  | _ + 1, [], true, false => some (.inl ([false], false))
  | _ + 1, [], true, true => some (.inr 1)
  | _ + 1, false :: w, e, false => some (.inl (true :: w, e))
  | f + 1, false :: w, e, true =>
    match proc f w e false with
    | some (.inl (w1, e1)) =>
      match proc f w1 e1 false with
      | some (.inl (w2, e2)) => some (.inl (false :: w2, e2))
      | some (.inr c) => some (.inr (c + 1))
      | none => none
    | _ => none
  | f + 1, true :: w, e, false =>
    match proc f w e true with
    | some (.inl (w1, e1)) => some (.inl (false :: w1, e1))
    | some (.inr c) => some (.inr (c + 1))
    | none => none
  | f + 1, true :: w, e, true =>
    match proc f w e false with
    | some (.inl (w1, e1)) => some (.inl (true :: w1, e1))
    | some (.inr c) => if c % 2 = 0 ∧ 0 < c then some (.inl (tailw (c / 2 - 1), true)) else none
    | none => none

/-- sweep `k` on the word `w e` -/
private def sw (k : ℕ) (w : List Bool) (e : Bool) : Option ((List Bool × Bool) ⊕ ℕ) :=
  if k % 2 = 0 then proc (2 * w.length + 16) w e true
  else
    match proc (2 * w.length + 16) w e false with
    | some (.inl (w1, e1)) => proc (2 * w1.length + 16) w1 e1 false
    | r => r

/-- the word after `k` sweeps, from the record at step 42 -/
private def ar : ℕ → Option (List Bool × Bool)
  | 0 => some ([true, true, true, false, true, true], true)
  | k + 1 =>
    match ar k with
    | some (w, e) =>
      match sw k w e with
      | some (.inl p) => some p
      | _ => none
    | none => none

/-! Simulation of the machine. -/

private def steps : ℕ → Cfg → Option Cfg
  | 0, c => some c
  | n + 1, c => (step c).bind (steps n)

private theorem steps_add (a b : ℕ) (c : Cfg) : steps (a + b) c = (steps a c).bind (steps b) := by
  induction a generalizing c with
  | zero => simp [steps]
  | succ a ih =>
    rw [Nat.succ_add, steps, steps]
    cases step c with
    | none => rfl
    | some d => exact ih d

private theorem run_add (t s : ℕ) : run (t + s) = (run t).bind (steps s) := by
  induction s with
  | zero => cases run t <;> rfl
  | succ s ih =>
    rw [← Nat.add_assoc, run, ih]
    cases run t with
    | none => rfl
    | some c =>
      show (steps s c).bind step = steps (s + 1) c
      rw [steps_add]
      cases steps s c with
      | none => rfl
      | some d => show step d = (step d).bind (steps 0); cases step d <;> rfl

private def Reach (c d : Cfg) : Prop := ∃ k, steps k c = some d

private theorem reach_refl (c : Cfg) : Reach c c := ⟨0, rfl⟩

private theorem reach_trans {c d e : Cfg} (h1 : Reach c d) (h2 : Reach d e) : Reach c e := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact ⟨a + b, by rw [steps_add, ha]; exact hb⟩

/-- one step, then `h` from the computed configuration -/
private theorem rs {c e : Cfg} (h : Reach ((step c).getD c) e) (hs : (step c).isSome = true) : Reach c e := by
  cases hc : step c with
  | none => rw [hc] at hs; cases hs
  | some d =>
    rw [hc] at h
    obtain ⟨k, hk⟩ := h
    exact ⟨k + 1, by rw [steps, hc]; exact hk⟩

/-- `B 1 1 -> 2 2 B` -/
private theorem block (j : ℕ) : ∀ (L T : List Symbol),
    Reach ⟨B, L, (List.replicate (2 * j) s1 ++ T).headD s0, (List.replicate (2 * j) s1 ++ T).tail⟩
      ⟨B, List.replicate (2 * j) s2 ++ L, T.headD s0, T.tail⟩ := by
  induction j with
  | zero => intro L T; exact reach_refl _
  | succ j ih =>
    intro L T
    have e1 : List.replicate (2 * (j + 1)) s1 ++ T = s1 :: s1 :: (List.replicate (2 * j) s1 ++ T) := by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]; simp [List.replicate_succ]
    have e2 : List.replicate (2 * (j + 1)) s2 ++ L = List.replicate (2 * j) s2 ++ (s2 :: s2 :: L) := by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, List.replicate_succ', List.replicate_succ']; simp
    rw [e1, e2]
    exact rs (rs (rs (rs (ih _ _) rfl) rfl) rfl) rfl

/-- `2^j <A -> <A 1^j` -/
private theorem back (j : ℕ) : ∀ (L R : List Symbol),
    Reach ⟨A, List.replicate j s2 ++ L, s2, R⟩ ⟨A, L.tail, L.headD s0, List.replicate (j + 1) s1 ++ R⟩ := by
  induction j with
  | zero => intro L R; exact rs (reach_refl _) rfl
  | succ j ih =>
    intro L R
    have := ih L (s1 :: R)
    rw [show List.replicate (j + 1 + 1) s1 ++ R = List.replicate (j + 1) s1 ++ s1 :: R by
      rw [List.replicate_succ' (n := j + 1)]; simp]
    exact rs this rfl

/-- `A` sweeping right over `3 3` cells: `A 3 3 -> 2 1 A` -/
private def pl : ℕ → List Symbol → List Symbol
  | 0, P => P
  | m + 1, P => pl m (s1 :: s2 :: P)

private theorem pl_succ (m : ℕ) : ∀ P, pl (m + 1) P = s1 :: s2 :: pl m P := by
  induction m with
  | zero => intro P; rfl
  | succ m ih => intro P; exact ih (s1 :: s2 :: P)

private theorem rpass (m : ℕ) : ∀ (P T : List Symbol),
    Reach ⟨A, P, (List.replicate (2 * m) s3 ++ T).headD s0, (List.replicate (2 * m) s3 ++ T).tail⟩
      ⟨A, pl m P, T.headD s0, T.tail⟩ := by
  induction m with
  | zero => intro P T; exact reach_refl _
  | succ m ih =>
    intro P T
    have e1 : List.replicate (2 * (m + 1)) s3 ++ T = s3 :: s3 :: (List.replicate (2 * m) s3 ++ T) := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]; simp [List.replicate_succ]
    rw [e1]
    exact rs (rs (ih _ _) rfl) rfl

private theorem ot_map (j : ℕ) (R : List Symbol) :
    (ot j).map sym ++ s1 :: s3 :: R = s1 :: s3 :: ((ot j).map sym ++ R) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [ot, List.map_cons, List.cons_append, ih]; rfl

/-- `<A` sweeping left over `2 1` pairs: `2 1 <A -> <A 1 3` -/
private theorem lpass (m : ℕ) : ∀ (X R : List Symbol),
    Reach ⟨A, s2 :: pl m X, s1, R⟩ ⟨A, X.tail, X.headD s0, (ot (m + 1)).map sym ++ R⟩ := by
  induction m with
  | zero => intro X R; exact rs (rs (reach_refl _) rfl) rfl
  | succ m ih =>
    intro X R
    rw [pl_succ]
    have := ih X (s1 :: s3 :: R)
    rw [ot_map] at this
    exact rs (rs this rfl) rfl

/-- the left-moving `B` meets a pending `1` with `2 j + 2` threes to its right -/
private theorem special (j : ℕ) (L : List Symbol) :
    Reach ⟨B, L, s1, List.replicate (2 * j + 2) s3⟩ ⟨A, L.tail, L.headD s0, enc (tailw j) true⟩ := by
  have r1 := rpass (j + 1) (s4 :: L) []
  rw [show 2 * (j + 1) = 2 * j + 2 by omega, List.append_nil] at r1
  have r2 := lpass j (s4 :: L) [s3, s2]
  have hx : enc (tailw j) true = s1 :: s3 :: s3 :: ((ot j).map sym ++ [s3, s2]) := by
    simp [enc, tailw, sym, List.map_append]
  rw [hx]
  refine rs (reach_trans r1 ?_) rfl
  rw [pl_succ]
  refine rs (rs (rs (reach_trans r2 ?_) rfl) rfl) rfl
  simp only [ot, List.map_cons, List.cons_append]
  exact rs (rs (rs (reach_refl _) rfl) rfl) rfl

private def qs (s : Bool) : State := if s then B else A

private theorem enc_cons (x : Bool) (w : List Bool) (e : Bool) : enc (x :: w) e = sym x :: enc w e := rfl

private theorem proc_ok (f : ℕ) : ∀ (w : List Bool) (e s : Bool) (L : List Symbol),
    (∀ w' e', proc f w e s = some (.inl (w', e')) →
      Reach ⟨qs s, L, (enc w e).headD s0, (enc w e).tail⟩ ⟨A, L.tail, L.headD s0, enc w' e'⟩) ∧
    (∀ c, proc f w e s = some (.inr c) →
      Reach ⟨qs s, L, (enc w e).headD s0, (enc w e).tail⟩ ⟨B, L.tail, L.headD s0, List.replicate c s3⟩) := by
  induction f with
  | zero => intro w e s L; simp [proc]
  | succ f ih =>
    intro w e s L
    cases w with
    | nil =>
      cases e <;> cases s
      · refine ⟨fun w' e' h => ?_, fun c h => ?_⟩ <;> simp only [proc] at h <;> cases h
        exact rs (rs (rs (reach_refl _) rfl) rfl) rfl
      · refine ⟨fun w' e' h => ?_, fun c h => ?_⟩ <;> simp only [proc] at h <;> cases h
        exact rs (reach_refl _) rfl
      · refine ⟨fun w' e' h => ?_, fun c h => ?_⟩ <;> simp only [proc] at h <;> cases h
        exact rs (reach_refl _) rfl
      · refine ⟨fun w' e' h => ?_, fun c h => ?_⟩ <;> simp only [proc] at h <;> cases h
        exact rs (reach_refl _) rfl
    | cons x w =>
      cases x <;> cases s
      · -- letter 1 gets A
        refine ⟨fun w' e' h => ?_, fun c h => ?_⟩ <;> simp only [proc] at h <;> cases h
        exact rs (reach_refl _) rfl
      · -- letter 1 gets B: two A's
        cases h1 : proc f w e false with
        | none => refine ⟨fun w' e' h => ?_, fun c h => ?_⟩ <;> simp only [proc, h1] at h <;> cases h
        | some r1 =>
          cases r1 with
          | inr c1 => refine ⟨fun w' e' h => ?_, fun c h => ?_⟩ <;> simp only [proc, h1] at h <;> cases h
          | inl p1 =>
            obtain ⟨w1, e1⟩ := p1
            have i1 := (ih w e false (s4 :: L)).1 w1 e1 h1
            cases h2 : proc f w1 e1 false with
            | none => refine ⟨fun w' e' h => ?_, fun c h => ?_⟩ <;> simp only [proc, h1, h2] at h <;> cases h
            | some r2 =>
              cases r2 with
              | inl p2 =>
                obtain ⟨w2, e2⟩ := p2
                have i2 := (ih w1 e1 false (s2 :: L)).1 w2 e2 h2
                refine ⟨fun w' e' h => ?_, fun c h => ?_⟩ <;> simp only [proc, h1, h2] at h <;> cases h
                exact rs (reach_trans i1 (rs (reach_trans i2 (rs (reach_refl _) rfl)) rfl)) rfl
              | inr c2 =>
                have i2 := (ih w1 e1 false (s2 :: L)).2 c2 h2
                refine ⟨fun w' e' h => ?_, fun c h => ?_⟩ <;> simp only [proc, h1, h2] at h <;> cases h
                exact rs (reach_trans i1 (rs (reach_trans i2 (rs (reach_refl _) rfl)) rfl)) rfl
      · -- letter 3 gets A: sends B, becomes 1
        cases h1 : proc f w e true with
        | none => refine ⟨fun w' e' h => ?_, fun c h => ?_⟩ <;> simp only [proc, h1] at h <;> cases h
        | some r1 =>
          cases r1 with
          | inl p1 =>
            obtain ⟨w1, e1⟩ := p1
            have i1 := (ih w e true (s2 :: L)).1 w1 e1 h1
            refine ⟨fun w' e' h => ?_, fun c h => ?_⟩ <;> simp only [proc, h1] at h <;> cases h
            exact rs (reach_trans i1 (rs (reach_refl _) rfl)) rfl
          | inr c1 =>
            have i1 := (ih w e true (s2 :: L)).2 c1 h1
            refine ⟨fun w' e' h => ?_, fun c h => ?_⟩ <;> simp only [proc, h1] at h <;> cases h
            exact rs (reach_trans i1 (rs (reach_refl _) rfl)) rfl
      · -- letter 3 gets B: sends A, stays 3
        cases h1 : proc f w e false with
        | none => refine ⟨fun w' e' h => ?_, fun c h => ?_⟩ <;> simp only [proc, h1] at h <;> cases h
        | some r1 =>
          cases r1 with
          | inl p1 =>
            obtain ⟨w1, e1⟩ := p1
            have i1 := (ih w e false (s1 :: L)).1 w1 e1 h1
            refine ⟨fun w' e' h => ?_, fun c h => ?_⟩ <;> simp only [proc, h1] at h <;> cases h
            exact rs (reach_trans i1 (rs (reach_refl _) rfl)) rfl
          | inr c1 =>
            have i1 := (ih w e false (s1 :: L)).2 c1 h1
            refine ⟨fun w' e' h => ?_, fun c h => ?_⟩ <;> simp only [proc, h1] at h
            · split at h
              · rename_i hc
                cases h
                have hc2 : c1 = 2 * (c1 / 2 - 1) + 2 := by omega
                rw [hc2] at i1
                exact rs (reach_trans i1 (special _ _)) rfl
              · cases h
            · split at h <;> cases h

private def cfg (k : ℕ) (w : List Bool) (e : Bool) : Cfg :=
  ⟨A, [], s0, s3 :: s3 :: (List.replicate k s1 ++ enc w e)⟩

private theorem rep_s2 (m : ℕ) (L : List Symbol) :
    List.replicate m s2 ++ s2 :: L = s2 :: (List.replicate m s2 ++ L) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, List.cons_append, ih]; rfl

private theorem sweep_ok (k : ℕ) (w : List Bool) (e : Bool) (w' : List Bool) (e' : Bool)
    (h : sw k w e = some (.inl (w', e'))) : ∃ s, steps (s + 1) (cfg k w e) = some (cfg (k + 1) w' e') := by
  suffices hr : Reach ((step (cfg k w e)).getD (cfg k w e)) (cfg (k + 1) w' e') by
    obtain ⟨s, hs⟩ := hr
    exact ⟨s, by rw [steps]; exact hs⟩
  obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
  · -- even sweep: one B
    have hk : (2 * j) % 2 = 0 := by omega
    simp only [sw, hk, if_true] at h
    have ip := (proc_ok _ w e true (s2 :: (List.replicate (2 * j) s2 ++ [s1, s1]))).1 w' e' h
    have bl := block j [s2, s1, s1] (enc w e)
    rw [rep_s2] at bl
    have bk := back (2 * j) [s1, s1] (enc w' e')
    refine rs (rs (reach_trans bl (reach_trans ip (reach_trans bk ?_))) rfl) rfl
    exact rs (rs (by rw [show 2 * j + 1 = 2 * j + 1 from rfl]; exact reach_refl _) rfl) rfl
  · -- odd sweep: two A's
    have hk : (2 * j + 1) % 2 = 1 := by omega
    simp only [sw, hk] at h
    cases h1 : proc (2 * w.length + 16) w e false with
    | none => rw [h1] at h; cases h
    | some r1 =>
      cases r1 with
      | inr c => rw [h1] at h; cases h
      | inl p1 =>
        obtain ⟨w1, e1⟩ := p1
        rw [h1] at h
        have eX : List.replicate (2 * j) s2 ++ [s2, s1, s1] = List.replicate (2 * j + 1) s2 ++ [s1, s1] := by
          rw [List.replicate_succ']; simp
        have i1 := (proc_ok _ w e false (s4 :: (List.replicate (2 * j) s2 ++ [s2, s1, s1]))).1 w1 e1 h1
        have i2 := (proc_ok _ w1 e1 false (s2 :: (List.replicate (2 * j) s2 ++ [s2, s1, s1]))).1 w' e' h
        have bl := block j [s2, s1, s1] (s1 :: enc w e)
        rw [eX] at i1 i2 bl
        have bk := back (2 * j + 1) [s1, s1] (enc w' e')
        have e0 : List.replicate (2 * j + 1) s1 ++ enc w e = List.replicate (2 * j) s1 ++ (s1 :: enc w e) := by
          rw [List.replicate_succ']; simp
        simp only [cfg]
        rw [e0]
        refine rs (rs (reach_trans bl (rs (reach_trans i1 (rs (reach_trans i2 (reach_trans bk ?_)) rfl)) rfl)) rfl) rfl
        exact rs (rs (reach_refl _) rfl) rfl

/-- the left record at step 42 -/
private theorem start : run 42 = some (cfg 0 [true, true, true, false, true, true] true) := rfl

private theorem none_stays (t : ℕ) (h : run t = none) : ∀ s, run (t + s) = none := by
  intro s
  induction s with
  | zero => exact h
  | succ s ih => rw [← Nat.add_assoc, run, ih]; rfl

/-- No sweep of the abstract run halts inside the word: a left-moving `B` never meets a pending `4`
(and the depth budget never runs out). -/
def H1 : Prop := ∀ (k : ℕ) (w : List Bool) (e : Bool), ar k = some (w, e) → sw k w e ≠ none

/-- No sweep of the abstract run sends a left-moving `B` back out of the word into the counter block. -/
def H2 : Prop := ∀ (k : ℕ) (w : List Bool) (e : Bool) (c : ℕ), ar k = some (w, e) → sw k w e ≠ some (.inr c)

theorem main : H1 → H2 → type_of% @OMA.S_bb25_3la1la.main := by
  intro h1 h2
  have key : ∀ k, ∃ w e, ar k = some (w, e) ∧ ∃ t, k ≤ t ∧ run t = some (cfg k w e) := by
    intro k
    induction k with
    | zero => exact ⟨_, _, rfl, 42, by omega, start⟩
    | succ k ih =>
      obtain ⟨w, e, hk, t, ht, hr⟩ := ih
      have n1 := h1 k w e hk
      cases hs : sw k w e with
      | none => exact absurd hs n1
      | some r =>
        cases r with
        | inr c => exact absurd hs (h2 k w e c hk)
        | inl p =>
          obtain ⟨w', e'⟩ := p
          obtain ⟨s, hs'⟩ := sweep_ok k w e w' e' hs
          refine ⟨w', e', ?_, t + (s + 1), by omega, ?_⟩
          · simp only [ar, hk, hs]
          · rw [run_add, hr]; exact hs'
  intro n
  obtain ⟨w, e, -, t, ht, hr⟩ := key n
  intro hn
  have := none_stays n hn (t - n)
  rw [Nat.add_sub_cancel' ht, hr] at this
  cases this

end OMA.R_bb25_3la1la_R1
