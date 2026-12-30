import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

-- Credit: @Genbox
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fca6ba2ca185e2bc2c5d1bf159ade2ff9100b0fb/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.lean
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean
-- This adapts the column 22 checker to the 130 rows of H2 with exponents 3240 * r + 2705.
-- The new table gives orbit checkpoints and 23 arc references per row.
-- The quotient bits repeat when the remainder returns to its initial value.
-- Counts of ones add across blocks, and removing a prefix adds its parity modulo two.
-- Each arc uses the two endpoint prefix parities and one orbit parity per return.

namespace A249609OrbitProof

open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1

private def wt (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

private lemma half (n : ℕ) : wt n = wt (n / 2) + n % 2 := by
  have h := count_ones_append (n / 2) 1 (n % 2) (by simpa using Nat.mod_lt n (by decide : 0 < 2))
  rw [pow_one, Nat.div_add_mod'] at h
  change wt n = wt (n / 2) + wt (n % 2) at h
  rw [h]
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with e | e <;> rw [e] <;> rfl

private lemma xorParity (a b : ℕ) : wt (a ^^^ b) % 2 = (wt a + wt b) % 2 := by
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases hn : n = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst_vars; rfl
    have hh := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
    have ha := half a
    have hb := half b
    have hab := half (a ^^^ b)
    rw [Nat.xor_div_two] at hab
    have hm := Nat.xor_mod_two_eq (m := a) (n := b)
    omega

private def state (d n : ℕ) : ℕ × ℕ := (n % d, wt (n / d) % 2)
private def run (d a w : ℕ) : ℕ × ℕ := state d (a * 2 ^ w)

private theorem appendState {d n r p w c : ℕ} (hd : 0 < d) (hc : c < 2 ^ w)
    (hs : state d n = (r, p)) :
    state d (n * 2 ^ w + c) = ((r * 2 ^ w + c) % d, (p + wt ((r * 2 ^ w + c) / d)) % 2) := by
  have hr : n % d = r := congrArg Prod.fst hs
  have hp : wt (n / d) % 2 = p := congrArg Prod.snd hs
  subst r p
  have he : n * 2 ^ w + c = (n % d * 2 ^ w + c) + (n / d * 2 ^ w) * d := by
    calc
      _ = (n % d + d * (n / d)) * 2 ^ w + c := by rw [Nat.mod_add_div]
      _ = _ := by ring
  have hv : (n % d * 2 ^ w + c) / d < 2 ^ w := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    have h := Nat.mul_le_mul_right (2 ^ w) (Nat.succ_le_of_lt (Nat.mod_lt n hd))
    rw [Nat.succ_mul] at h
    nlinarith only [h, hc]
  unfold state
  rw [he, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hd, Nat.add_comm _ (n / d * 2 ^ w)]
  have h := count_ones_append (n / d) w _ hv
  change wt _ = wt _ + wt _ at h
  rw [h, Nat.mod_add_mod]

private theorem chain {d a w b p u c q : ℕ} (hd : 0 < d)
    (h : run d a w = (b, p)) (k : run d b u = (c, q)) :
    run d a (w + u) = (c, (p + q) % 2) := by
  have hr : (b * 2 ^ u) % d = c := congrArg Prod.fst k
  have hp : wt ((b * 2 ^ u) / d) % 2 = q := congrArg Prod.snd k
  have hh := appendState (w := u) (c := 0) hd (by positivity) h
  simpa only [run, pow_add, ← Nat.mul_assoc, Nat.add_zero, hr, ← hp, Nat.add_mod_mod] using hh

private theorem interval {d a l pc u b p v c q e k out : ℕ} (hd : 0 < d)
    (cycle : run d a l = (a, pc)) (start : run d a u = (b, p)) (stop : run d a v = (c, q))
    (he : u + e = k * l + v) (ho : (k * pc + q + p) % 2 = out) :
    run d b e = (c, out) := by
  have rep (j : ℕ) : run d a (j * l + v) = (c, (j * pc + q) % 2) := by
    induction j with
    | zero =>
      have hq : wt ((a * 2 ^ v) / d) % 2 = q := congrArg Prod.snd stop
      simpa [← hq] using stop
    | succ j ih =>
      rw [Nat.succ_mul, show j * l + l + v = l + (j * l + v) by omega]
      rw [chain hd cycle ih, Nat.succ_mul]
      congr 1; omega
  obtain ⟨⟨x, y⟩, hxy⟩ := Exists.intro (run d b e) rfl
  have hj := chain hd start hxy
  rw [he, rep] at hj
  have hx := congrArg Prod.fst hj
  have hy := congrArg Prod.snd hj
  have hym : wt ((b * 2 ^ e) / d) % 2 = y := congrArg Prod.snd hxy
  dsimp only at hx hy
  rw [hxy, ← hx]; congr 1; omega

private theorem scaleRun {d a w r p : ℕ} (g : ℕ) (hg : 0 < g)
    (h : run d a w = (r, p)) : run (g * d) (g * a) w = (g * r, p) := by
  simpa only [run, state, Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_div_mul_left _ _ hg]
    using congrArg (fun s : ℕ × ℕ => (g * s.1, s.2)) h

private theorem zeroRun (d w : ℕ) : run d 0 w = (0, 0) := by simp [run, state, wt]

private def folded : ℕ → ℕ → ℕ
  | 0, n => wt n % 2
  | j + 1, n => let k := 1 <<< j; folded j ((n >>> k) ^^^ (n &&& ((1 <<< k) - 1)))

private theorem folded_spec (j n : ℕ) : folded j n = wt n % 2 := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    simp only [folded, ih, Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow,
      Nat.and_two_pow_sub_one_eq_mod, xorParity]
    have h := count_ones_append (n / 2 ^ (2 ^ j)) (2 ^ j) (n % 2 ^ (2 ^ j)) (Nat.mod_lt _ (by positivity))
    rw [Nat.div_add_mod'] at h
    exact congrArg (· % 2) h.symm

private def blocks22 (d q m : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, x => (a, folded 22 x)
  | j + 1, a, x => let v := a * m; blocks22 d q m j (v % d) (x ^^^ (a * q + v / d))

private theorem blocks22_spec (d w : ℕ) (hd : 0 < d) (j a x : ℕ) (ha : a < d) :
    blocks22 d (2 ^ w / d) (2 ^ w % d) j a x =
      ((a * 2 ^ (j * w)) % d, (wt x + wt ((a * 2 ^ (j * w)) / d)) % 2) := by
  induction j generalizing a x with
  | zero => simp [blocks22, folded_spec, ha, Nat.mod_eq_of_lt, Nat.div_eq_of_lt, wt]
  | succ j ih =>
    let v := a * (2 ^ w % d)
    have hv : a * 2 ^ w = v + a * (2 ^ w / d) * d := by
      dsimp [v]; conv_lhs => rw [← Nat.mod_add_div (2 ^ w) d]
      ring
    have hr : (a * 2 ^ w) % d = v % d := by rw [hv, Nat.add_mul_mod_self_right]
    have hq : (a * 2 ^ w) / d = a * (2 ^ w / d) + v / d := by
      rw [hv, Nat.add_mul_div_right _ _ hd, Nat.add_comm]
    have h1 : run d a w = (v % d, wt (a * (2 ^ w / d) + v / d) % 2) := by simp only [run, state, hr, hq]
    have hj := chain (c := (v % d * 2 ^ (j * w)) % d) (q := wt ((v % d * 2 ^ (j * w)) / d) % 2) hd h1 rfl
    rw [show w + j * w = (j + 1) * w by rw [Nat.succ_mul, Nat.add_comm]] at hj
    have he1 := congrArg Prod.fst hj; have he2 := congrArg Prod.snd hj
    change (a * 2 ^ ((j + 1) * w)) % d = _ at he1
    change wt ((a * 2 ^ ((j + 1) * w)) / d) % 2 = _ at he2
    simp only [blocks22, ih _ _ (Nat.mod_lt _ hd)]
    rw [he1]; congr 1
    have hxor := xorParity x (a * (2 ^ w / d) + v / d)
    change (wt (x ^^^ (a * (2 ^ w / d) + v / d)) + wt ((v % d * 2 ^ (j * w)) / d)) % 2 = _
    omega

private def exp22 : ℕ := 4194304
private def checkSegQM (d q m a e : ℕ) : ℕ × ℕ :=
  if e < exp22 then let n := a <<< e; (n % d, folded 22 (n / d))
  else let s := blocks22 d q m (e / exp22) a 0; let n := s.1 <<< (e % exp22); (n % d, (s.2 + folded 22 (n / d)) % 2)

private def twoPow22 : ℕ := (1 : ℕ) <<< exp22
private lemma twoPow22_eq : twoPow22 = 2 ^ exp22 := by unfold twoPow22; rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem segmentQM {d a e r p : ℕ} (hd : 0 < d) (ha : a < d)
    (h : checkSegQM d (twoPow22 / d) (twoPow22 % d) a e = (r, p)) : run d a e = (r, p) := by
  rw [← h, twoPow22_eq]; unfold checkSegQM
  by_cases hlt : e < exp22
  · rw [if_pos hlt]; simp only [run, state, Nat.shiftLeft_eq, folded_spec]
  · rw [if_neg hlt]
    simp only [Nat.shiftLeft_eq, blocks22_spec d exp22 hd _ _ _ ha, folded_spec, show wt 0 = 0 by rfl, Nat.zero_add]
    conv_lhs => rw [← Nat.div_add_mod' e exp22]
    simpa only [Nat.add_mod_mod] using (chain (d := d) (a := a) (w := e / exp22 * exp22) (u := e % exp22) hd rfl rfl)

private abbrev Point := ℕ × ℕ × ℕ
private abbrev edge (d : ℕ) (s t : Point) : Prop :=
  s.1 ≤ t.1 ∧ s.2.1 < d ∧ t.2.2 < 2 ∧ checkSegQM d (twoPow22 / d) (twoPow22 % d) s.2.1 (t.1 - s.1) = (t.2.1, (s.2.2 + t.2.2) % 2)
private inductive Path (d : ℕ) : Point → List Point → Prop where
  | nil (s) : Path d s []
  | cons {s t ts} : edge d s t → Path d t ts → Path d s (t :: ts)
private def checkPathQM (d q m : ℕ) : Point → List Point → Bool
  | _, [] => true
  | s, t :: ts => decide (s.1 ≤ t.1) && decide (s.2.1 < d) && decide (t.2.2 < 2) &&
    (checkSegQM d q m s.2.1 (t.1 - s.1) == (t.2.1, (s.2.2 + t.2.2) % 2)) && checkPathQM d q m t ts
private theorem checkPathQM_sound {d : ℕ} : ∀ {s : Point} {ts : List Point},
    checkPathQM d (twoPow22 / d) (twoPow22 % d) s ts = true → Path d s ts
  | s, [], _ => Path.nil s
  | s, t :: ts, h => by
    simp only [checkPathQM, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact Path.cons ⟨h1, h2, h3, h4⟩ (checkPathQM_sound h5)
private theorem locate {d a : ℕ} (hd : 0 < d) {s : Point} {ts : List Point} (h : Path d s ts)
    (hs : run d a s.1 = s.2) (z : Point) (hz : z ∈ s :: ts) : run d a z.1 = z.2 := by
  induction h with
  | nil s => obtain rfl := List.mem_singleton.mp hz; exact hs
  | @cons s t ts hh _ ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hs
    rcases hh with ⟨hle, hlt, hpar, he⟩
    apply ih _ hz
    obtain ⟨u, b, p⟩ := s; obtain ⟨v, c, q⟩ := t; dsimp only at hs hle hlt hpar he ⊢
    have hj := chain hd hs (segmentQM hd hlt he); rw [Nat.add_sub_of_le hle] at hj; rw [hj]; congr 1; omega
private def pick (a : ℕ) (xs : List Point) (i : ℕ) : Point := ((0, a, 0) :: xs).getD i (0, a, 0)
private theorem pick_mem (a : ℕ) (xs : List Point) (i : ℕ) : pick a xs i ∈ (0, a, 0) :: xs := by
  unfold pick
  by_cases hi : i < ((0, a, 0) :: xs : List Point).length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : ((0, a, 0) :: xs : List Point).length ≤ i)]
private theorem arc {d a : ℕ} {xs : List Point} (h : Path d (0, a, 0) xs) (i j k e p : ℕ)
    (hd : 0 < d) (ha : a < d) (endOk : (pick a xs xs.length).2.1 = a)
    (width : (pick a xs i).1 + e = k * (pick a xs xs.length).1 + (pick a xs j).1)
    (par : (k * (pick a xs xs.length).2.2 + (pick a xs j).2.2 + (pick a xs i).2.2) % 2 = p) :
    run d (pick a xs i).2.1 e = ((pick a xs j).2.1, p) := by
  have initial : run d a 0 = (a, 0) := by simp [run, state, Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha, wt]
  have atIndex (v : ℕ) := locate hd h initial _ (pick_mem a xs v)
  have cyc := atIndex xs.length
  rw [show (pick a xs xs.length).2 = (a, (pick a xs xs.length).2.2) from
    congrArg (fun n => (n, (pick a xs xs.length).2.2)) endOk] at cyc
  exact interval hd cyc (atIndex i) (atIndex j) width par
private def word (w : ℕ) (xs : List (Bool × ℕ)) : ℕ :=
  xs.foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0
private theorem readWord {d w c r p z v s t : ℕ} {xs : List (Bool × ℕ)} {b : Bool}
    (hd : 0 < d) (hc : c < 2 ^ 90) (prev : state d (word w xs) = (r, p))
    (bits : run d (r + b.toNat) w = (z, v)) (hz : b.toNat ≤ z)
    (last : state d ((z - b.toNat) * 2 ^ 90 + c) = (s, t)) :
    state d (word w ((b, c) :: xs)) = (s, (p + v + t) % 2) := by
  let B := 2 ^ w; let pad := if b then B - 1 else 0
  have hB : 0 < B := Nat.two_pow_pos _
  have hpad : pad < 2 ^ w := by cases b <;> simp [pad, B]
  have he : r * B + pad = (r + b.toNat) * B - b.toNat := by cases b <;> simp [pad, Nat.add_mul]; omega
  let N := (r + b.toNat) * B
  have hr : N % d = z := congrArg Prod.fst bits
  have hp : wt (N / d) % 2 = v := congrArg Prod.snd bits
  have hh : N - b.toNat = (z - b.toNat) + (N / d) * d := by have h := Nat.div_add_mod' N d; rw [hr] at h; omega
  have hlt : z - b.toNat < d := by have := Nat.mod_lt N hd; omega
  have h1 := appendState hd hpad prev
  change state d (word w xs * B + pad) = ((r * B + pad) % d, (p + wt ((r * B + pad) / d)) % 2) at h1
  rw [he, hh, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hlt, Nat.zero_add] at h1
  have h2 := appendState hd hc h1
  have hs : ((z - b.toNat) * 2 ^ 90 + c) % d = s := congrArg Prod.fst last
  have ht : wt (((z - b.toNat) * 2 ^ 90 + c) / d) % 2 = t := congrArg Prod.snd last
  change state d ((word w xs * B + pad) * 2 ^ 90 + c) = _
  rw [h2, hs]; congr 1; omega
private abbrev Orbit := ℕ × ℕ × List Point
private def OrbitValid (o : Orbit) : Prop :=
  0 < o.1 ∧ o.2.1 < o.1 ∧ Path o.1 (0, o.2.1, 0) o.2.2 ∧ (pick o.2.1 o.2.2 o.2.2.length).2.1 = o.2.1
private def checkOrbit (o : Orbit) : Bool :=
  decide (0 < o.1) && decide (o.2.1 < o.1) && ((pick o.2.1 o.2.2 o.2.2.length).2.1 == o.2.1) &&
    checkPathQM o.1 (twoPow22 / o.1) (twoPow22 % o.1) (0, o.2.1, 0) o.2.2
private theorem checkOrbit_sound {o : Orbit} (h : checkOrbit o = true) : OrbitValid o := by
  unfold checkOrbit at h; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h1, h2, checkPathQM_sound h4, h3⟩
private abbrev StepRef := ℕ × ℕ × ℕ
private def checkArc (orbs : List Orbit) (d w a : ℕ) (ref : StepRef) : Option (ℕ × ℕ) :=
  if a = 0 then some (0, 0)
  else
    let (oid, i, j) := ref
    if oid < orbs.length then
      let o := orbs.getD oid (0, 0, []); let d' := o.1; let a0 := o.2.1; let pts := o.2.2
      let g := d / d'; let pi := pick a0 pts i; let pj := pick a0 pts j; let pend := pick a0 pts pts.length
      if 0 < pend.1 then
        let k := (pi.1 + w) / pend.1
        if decide (0 < g) && (g * d' == d) && (g * pi.2.1 == a) && (pi.1 + w == k * pend.1 + pj.1) then
          some (g * pj.2.1, (k * pend.2.2 + pj.2.2 + pi.2.2) % 2)
        else none
      else none
    else none
private theorem checkArc_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {d w a z v : ℕ} {ref : StepRef} (h : checkArc orbs d w a ref = some (z, v)) : run d a w = (z, v) := by
  unfold checkArc at h
  by_cases ha0 : a = 0
  · subst ha0; rw [if_pos rfl] at h; injection h with hEq; rw [← hEq]; exact zeroRun d w
  · rw [if_neg ha0] at h; rcases ref with ⟨oid, i, j⟩; dsimp only at h
    by_cases hoid : oid < orbs.length
    · rw [if_pos hoid] at h
      have hmem : orbs.getD oid (0, 0, []) ∈ orbs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoid]; exact List.getElem_mem hoid
      obtain ⟨hd', ha', hpath, hcyc⟩ := horbs _ hmem
      set o := orbs.getD oid (0, 0, []); set pend := pick o.2.1 o.2.2 o.2.2.length
      by_cases hpend : 0 < pend.1
      · rw [if_pos hpend] at h
        set pi := pick o.2.1 o.2.2 i; set pj := pick o.2.1 o.2.2 j; set g := d / o.1; set k := (pi.1 + w) / pend.1
        by_cases hcond : (decide (0 < g) && (g * o.1 == d) && (g * pi.2.1 == a) && (pi.1 + w == k * pend.1 + pj.1)) = true
        · rw [if_pos hcond] at h; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          rcases hcond with ⟨⟨⟨hg, hgd⟩, hga⟩, hwidth⟩; injection h with hEq
          have hz : g * pj.2.1 = z := congrArg Prod.fst hEq
          have hv : (k * pend.2.2 + pj.2.2 + pi.2.2) % 2 = v := congrArg Prod.snd hEq
          have harc := arc hpath i j k w v hd' ha' hcyc hwidth hv
          have hsc := scaleRun g hg harc; rw [hgd, hga, hz] at hsc; exact hsc
        · rw [if_neg hcond] at h; cases h
      · rw [if_neg hpend] at h; cases h
    · rw [if_neg hoid] at h; cases h
private def checkStep (orbs : List Orbit) (d w r : ℕ) (b : Bool) (c : ℕ) (ref : StepRef) : Option (ℕ × ℕ) :=
  match checkArc orbs d w (r + b.toNat) ref with
  | none => none
  | some (z, v) =>
    if decide (b.toNat ≤ z) && decide (c < 2 ^ 90) then
      let n := (z - b.toNat) * 2 ^ 90 + c; some (n % d, (v + folded 7 (n / d)) % 2)
    else none
private theorem checkStep_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {d w r c s vt : ℕ} {b : Bool} {ref : StepRef} (h : checkStep orbs d w r b c ref = some (s, vt)) :
    ∃ z v t, run d (r + b.toNat) w = (z, v) ∧ b.toNat ≤ z ∧ c < 2 ^ 90 ∧
      state d ((z - b.toNat) * 2 ^ 90 + c) = (s, t) ∧ (v + t) % 2 = vt := by
  unfold checkStep at h
  cases harc : checkArc orbs d w (r + b.toNat) ref with
  | none => rw [harc] at h; cases h
  | some zv =>
    rcases zv with ⟨z, v⟩; rw [harc] at h; dsimp only at h
    by_cases hcond : (decide (b.toNat ≤ z) && decide (c < 2 ^ 90)) = true
    · rw [if_pos hcond] at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection h with hEq
      have hs1 : ((z - b.toNat) * 2 ^ 90 + c) % d = s := congrArg Prod.fst hEq
      have hs2 : (v + folded 7 (((z - b.toNat) * 2 ^ 90 + c) / d)) % 2 = vt := congrArg Prod.snd hEq
      refine ⟨z, v, wt (((z - b.toNat) * 2 ^ 90 + c) / d) % 2, checkArc_sound horbs harc, hcond.1, hcond.2,
        Prod.ext hs1 rfl, ?_⟩
      rw [← folded_spec 7]; exact hs2
    · rw [if_neg hcond] at h; cases h
private def checkSteps (orbs : List Orbit) (d w : ℕ) : List (Bool × ℕ) → List StepRef → Option (ℕ × ℕ)
  | [], [] => some (0, 0)
  | (b, c) :: xs, ref :: ws =>
    match checkSteps orbs d w xs ws with
    | none => none
    | some (r, p) => match checkStep orbs d w r b c ref with | none => none | some (s, vt) => some (s, (p + vt) % 2)
  | _, _ => none
private theorem checkSteps_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) {d w : ℕ} (hd : 0 < d) :
    ∀ {xs : List (Bool × ℕ)} {ws : List StepRef} {s p : ℕ}, checkSteps orbs d w xs ws = some (s, p) → state d (word w xs) = (s, p)
  | [], [], s, p, h => by simp only [checkSteps, Option.some.injEq] at h; rw [← h]; simp [word, state, wt]
  | (b, c) :: xs, ref :: ws, s, p, h => by
    unfold checkSteps at h
    cases hrec : checkSteps orbs d w xs ws with
    | none => rw [hrec] at h; cases h
    | some rp =>
      rcases rp with ⟨r, p0⟩; rw [hrec] at h; dsimp only at h
      cases hst : checkStep orbs d w r b c ref with
      | none => rw [hst] at h; cases h
      | some svt =>
        rcases svt with ⟨s1, vt⟩; rw [hst] at h; dsimp only at h; injection h with hEq
        have hs : s1 = s := congrArg Prod.fst hEq; have hp : (p0 + vt) % 2 = p := congrArg Prod.snd hEq; subst hs
        have hprev := checkSteps_sound horbs hd hrec
        obtain ⟨z, v, t, hbits, hbz, hc, hlast, hvt⟩ := checkStep_sound horbs hst
        have hrw := readWord hd hc hprev hbits hbz hlast; rw [hrw, ← hp, ← hvt]; congr 1; omega
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
private lemma valid_cons {o : Orbit} {os : List Orbit} (ho : OrbitValid o) (hos : ∀ x ∈ os, OrbitValid x) :
    ∀ x ∈ o :: os, OrbitValid x := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact ho; exact hos x hx'
private def checkOrbits : List Orbit → Bool
  | [] => true
  | o :: os => checkOrbit o && checkOrbits os
private theorem checkOrbits_sound : ∀ {os : List Orbit}, checkOrbits os = true → ∀ o ∈ os, OrbitValid o
  | [], _, _, h => by cases h
  | o :: os, h, x, hx => by
    simp only [checkOrbits, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact checkOrbit_sound h.1
    · exact checkOrbits_sound h.2 x hx'
private lemma forall_append {α : Type} {xs ys : List α} {P : α → Prop} (hx : ∀ j ∈ xs, P j) (hy : ∀ j ∈ ys, P j) :
    ∀ j ∈ xs ++ ys, P j := by
  intro j h; rcases List.mem_append.mp h with h | h; exact hx j h; exact hy j h

private def columnSpec : List (Bool × ℕ) :=
  [(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma fallingCol (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    columnSpec.foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 = (x * B).descFactorial 22 := by
  let low (n c : ℕ) := (n * x + 0) * B + c; let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899123993) 25024) 1237940039285380274897434459) 79721795) 1237940039285380272106956538) 75289668849) 1237940039285378675180735494) 27188611869880) 1237940039285007173899321693) 4154823851430524) 1237940039247779739812264479) 276019109275035345) 1237940037650399577652540768) 7744654310169576799) 1237940010345796877563676464) 83637381699544802975) 1237939857620400754202048128) 284093315901811468799) 1237939740653477411682740224) 186244810780170239999) 1237939988194438103189684224) 0) := rfl
    _ = _ := by
      dsimp only [low, high]; cases x with | zero => omega | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 1237940039285380274899124224) :
            y.succ * 1237940039285380274899124224 - j = y * 1237940039285380274899124224 + (1237940039285380274899124224 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 1237940039285380274899124224).descFactorial j = r)
            (hj : j ≤ 1237940039285380274899124224) :
            (y.succ * 1237940039285380274899124224).descFactorial (j+1) = (y * 1237940039285380274899124224 + (1237940039285380274899124224 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 1237940039285380274899124224).descFactorial 0 = 1 := rfl
        have f1 := lift 0 _ f0 (by decide); have f2 := lift 1 _ f1 (by decide); have f3 := lift 2 _ f2 (by decide)
        have f4 := lift 3 _ f3 (by decide); have f5 := lift 4 _ f4 (by decide); have f6 := lift 5 _ f5 (by decide)
        have f7 := lift 6 _ f6 (by decide); have f8 := lift 7 _ f7 (by decide); have f9 := lift 8 _ f8 (by decide)
        have f10 := lift 9 _ f9 (by decide); have f11 := lift 10 _ f10 (by decide); have f12 := lift 11 _ f11 (by decide)
        have f13 := lift 12 _ f12 (by decide); have f14 := lift 13 _ f13 (by decide); have f15 := lift 14 _ f14 (by decide)
        have f16 := lift 15 _ f15 (by decide); have f17 := lift 16 _ f16 (by decide); have f18 := lift 17 _ f17 (by decide)
        have f19 := lift 18 _ f18 (by decide); have f20 := lift 19 _ f19 (by decide); have f21 := lift 20 _ f20 (by decide)
        have f22 := lift 21 _ f21 (by decide)
        rw [f22]; simp only [Nat.succ_sub_one]; ring

private theorem expandCol (w : ℕ) : word w columnSpec = (2 ^ (w + 90)).descFactorial 22 := by
  rw [pow_add]; exact fallingCol (2 ^ w) (2 ^ 90) (by positivity) (by decide)

private def checkRow (orbs : List Orbit) (w : ℕ) (ws : List StepRef) : Bool :=
  match checkSteps orbs 2143861251406875 w columnSpec ws with | some (_, 0) => true | _ => false

private theorem checkRow_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {w : ℕ} {ws : List StepRef} (h : checkRow orbs w ws = true) :
    (Nat.digits 2 ((2 ^ (w + 90)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
  unfold checkRow at h
  cases hcs : checkSteps orbs 2143861251406875 w columnSpec ws with
  | none => rw [hcs] at h; cases h
  | some sp => rcases sp with ⟨s, p⟩; rw [hcs] at h; cases p with
    | zero => have hst := checkSteps_sound horbs (by decide : 0 < 2143861251406875) hcs;
              have hpar : wt (word w columnSpec / 2143861251406875) % 2 = 0 := congrArg Prod.snd hst;
              rw [expandCol] at hpar; exact hpar
    | succ _ => cases h

private def checkRows (orbs : List Orbit) : List ℕ → List (List StepRef) → Bool
  | [], [] => true
  | r :: rs, ws :: wss => checkRow orbs (3240 * r + 2705 - 90) ws && checkRows orbs rs wss
  | _, _ => false

private theorem checkRows_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)}, checkRows orbs rs wss = true →
      ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0
  | [], [], _, _, hr => by cases hr
  | r0 :: rs, ws :: wss, h, r, hr => by
    simp only [checkRows, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have h1 := checkRow_sound horbs h.1
      rwa [show 3240 * r + 2705 - 90 + 90 = 3240 * r + 2705 by omega] at h1
    · exact checkRows_sound horbs h.2 r hr'
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h

set_option maxRecDepth 4096 in
private def orb0 : Orbit := (11, 8, [
  (5,3,0), (10,8,1)
])

set_option maxRecDepth 4096 in
private def orb1 : Orbit := (3556553, 2582121, [
  (360,2905444,1), (720,3228767,0), (1080,3552090,0), (1440,318860,0), (1800,642183,0), (2160,965506,0), 
  (2520,1288829,0), (2880,1612152,1), (3240,1935475,0), (3600,2258798,0), (3695,35670,0), (3960,2582121,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 3399623291, [
  (3695,557812378,1), (7560,4316243996,0), (11255,9724019428,0), (15120,5232864701,1), (18815,8807398723,0), (22680,6149485406,1), 
  (26375,7890778018,0), (30240,7066106111,1), (33935,6974157313,1), (37800,7982726816,0), (41495,6057536608,0), (45360,8899347521,0), 
  (49055,5140915903,0), (52920,9815968226,1), (56615,4224295198,1), (60480,649761176,0), (64175,3307674493,0), (68040,1566381881,1), 
  (71735,2391053788,0), (75600,2483002586,1), (79295,1474433083,1), (83160,3399623291,0)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (1058696914275, 331387774334, [
  (22680,193894668584,1), (41495,172186738987,0), (45360,56401562834,0), (68040,977605371359,1), (113400,702619159859,0), (136080,565126054109,1), 
  (158760,427632948359,0), (181440,290139842609,0), (200255,75941564962,0), (204120,152646736859,0), (226800,15153631109,1), (249480,936357439634,0), 
  (272160,798864333884,0), (294840,661371228134,1), (317520,523878122384,0), (340200,386385016634,1), (359015,1038393305212,1), (362880,248891910884,1), 
  (408240,1032602613659,1), (430920,895109507909,1), (453600,757616402159,0), (476280,620123296409,0), (498960,482630190659,0), (517775,942148131187,0), 
  (521640,345137084909,0), (567000,70150873409,1), (589680,991354681934,1), (612360,853861576184,1), (635040,716368470434,0), (657720,578875364684,1), 
  (676535,845902957162,0), (680400,441382258934,0), (703080,303889153184,0), (725760,166396047434,0), (771120,950106750209,0), (793800,812613644459,1), 
  (816480,675120538709,0), (835295,749657783137,0), (839160,537627432959,1), (861840,400134327209,1), (907200,125148115709,0), (929880,1046351924234,0), 
  (952560,908858818484,0), (975240,771365712734,0), (994055,653412609112,1), (997920,633872606984,1), (1020600,496379501234,1), (1065960,221393289734,0), 
  (1088640,83900183984,1), (1111320,1005103992509,0), (1134000,867610886759,0), (1152815,557167435087,0), (1156680,730117781009,1), (1179360,592624675259,1), 
  (1202040,455131569509,1), (1224720,317638463759,1), (1247400,180145358009,0), (1270080,42652252259,1), (1292760,963856060784,1), (1311575,460922261062,0), 
  (1315440,826362955034,0), (1338120,688869849284,1), (1360800,551376743534,1), (1383480,413883637784,1), (1406160,276390532034,1), (1428840,138897426284,1), 
  (1451520,1404320534,0), (1470335,364677087037,0), (1474200,922608129059,0), (1519560,647621917559,0), (1542240,510128811809,0), (1564920,372635706059,0), 
  (1587600,235142600309,0), (1610280,97649494559,1), (1629095,268431913012,0), (1632960,1018853303084,1), (1701000,606373985834,1), (1723680,468880880084,1), 
  (1746360,331387774334,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (1077858849375, 961276752199, [
  (177575,696241625657,0), (850500,998605197199,0), (1198175,620651524532,1), (1701000,1035933642199,0), (2729075,1046195797532,0), (3402000,32731682824,0), 
  (4252500,70060127824,0), (5103000,107388572824,1), (7832075,668245291907,0), (8505000,256702352824,0), (10383575,1018199463782,0), (11056500,368687687824,1), 
  (11907000,406016132824,1), (12424775,867019261532,0), (12757500,443344577824,0), (12935075,290294786282,0), (14458500,518001467824,0), (14976275,139114584032,1), 
  (15309000,555329912824,1), (15486575,640248958157,0), (16507175,564658857032,1), (18711000,704643692824,1), (19058675,914613028907,0), (20412000,779300582824,0), 
  (20589575,262298452532,1), (21262500,816629027824,1), (21610175,186708351407,1), (22630775,111118250282,1), (26365500,1040599697824,0), (26713175,886616695157,0), 
  (27216000,69293449,0), (28917000,74726183449,0), (30618000,149383073449,0), (32836775,433076088407,1), (33169500,261368408449,0), (33347075,934210462532,0), 
  (34020000,298696853449,0), (34367675,858620361407,0), (35388275,783030260282,0), (35898575,206305785032,1), (36571500,410682188449,0), (38450075,556259956907,0), 
  (39123000,522667523449,1), (39470675,480669855782,0), (40491275,405079754657,0), (43375500,709309748449,0), (44226000,746638193449,1), (44573675,102719350157,0), 
  (45076500,783966638449,1), (46104575,528263623157,0), (48145775,377083420907,0), (48478500,933280418449,1), (48656075,878217795032,1), (49676675,802627693907,0), 
  (50697275,727037592782,0), (51207575,150313117532,0), (51880500,4735349074,0), (52228175,74723016407,1), (53248775,1076991764657,0), (53759075,500267289407,1), 
  (54432000,116720684074,1), (55282500,154049129074,1), (55800275,349087087157,0), (56133000,191377574074,1), (57331175,774631360157,0), (58351775,699041259032,0), 
  (58862075,122316783782,1), (59535000,340691354074,0), (61236000,415348244074,0), (62086500,452676689074,0), (62434175,396680854532,1), (64638000,564662024074,1), 
  (66006275,671044925282,0), (66339000,639318914074,0), (66516575,94320450032,1), (67537175,18730348907,1), (68557775,1020999097157,1), (68890500,751304249074,1), 
  (69741000,788632694074,1), (70088675,368684520782,0), (71109275,293094419657,0), (72292500,900618029074,1), (74171075,66324116282,1), (74844000,1012603364074,1), 
  (75191675,1068592864532,0), (76545000,9401404699,1), (76722575,416278288157,1), (78763775,265098085907,0), (79274075,766232460032,0), (79947000,158715184699,1), 
  (82498500,270700519699,0), (82846175,1040596530782,1), (84199500,345357409699,0), (84377075,388281954407,1), (86418275,237101752157,1), (87949175,662646025157,0), 
  (89302500,569328079699,0), (89480075,10331448782,1), (90153000,606656524699,1), (90500675,1012600197032,1), (91521275,937010095907,0), (92031575,360285620657,1), 
  (94583075,710239792532,0), (95603675,634649691407,0), (96624275,559059590282,0), (97134575,1060193964407,1), (97807500,942612529699,1), (98658000,979940974699,1), 
  (100359000,1054597864699,0), (100706675,256699185782,0), (101727275,181109084657,1), (102060000,51395905324,1), (102237575,682243458782,0), (103258175,606653357657,1), 
  (104278775,531063256532,0), (104611500,163381240324,1), (106312500,238038130324,0), (106830275,881017428407,0), (107163000,275366575324,1), (108013500,312695020324,0), 
  (108361175,228702852032,0), (109381775,153112750907,0), (109714500,387351910324,1), (109892075,654247125032,1), (110565000,424680355324,0), (111933275,503066922782,1), 
  (112443575,1004201296907,1), (113116500,536665690324,1), (113464175,928611195782,1), (114817500,611322580324,0), (115668000,648651025324,0), (116518500,685979470324,1), 
  (117369000,723307915324,1), (118219500,760636360324,0), (119587775,475070589032,1), (119920500,835293250324,1), (120098075,976204963157,1), (120771000,872621695324,1), 
  (121621500,909950140324,0), (122139275,825024760907,0), (122649575,248300285657,1), (123322500,984607030324,1), (125023500,1059263920324,0), (127575000,93390405949,0), 
  (128425500,130718850949,1), (129793775,797028427157,0), (131324675,144713850782,0), (133528500,354689520949,1), (134896775,419077921532,0), (136080000,466674855949,1), 
  (136427675,844622194532,1), (136930500,504003300949,1), (137781000,541331745949,0), (137958575,192307618157,1), (138631500,578660190949,1), (139999775,41127415907,1), 
  (140332500,653317080949,0), (140510075,542261790032,0), (141530675,466671688907,1), (143734500,802630860949,1), (144082175,816625860782,1), (145435500,877287750949,1), 
  (145613075,164311284407,1), (147136500,951944640949,1), (147654275,13131082157,0), (147987000,989273085949,0), (148837500,1026601530949,0), (149688000,1063929975949,0), 
  (151389000,60728016574,0), (152757275,713039425907,0), (153940500,172713351574,0), (154288175,60724849532,1), (154791000,210041796574,0), (155819075,486269122532,1), 
  (157342500,322027131574,0), (157860275,335088920282,1), (158370575,836223294407,1), (159391175,760633193282,0), (160744500,471340911574,0), (162963275,1034997264032,1), 
  (163473575,458272788782,1), (164146500,620654691574,0), (165514775,307092586532,1), (166698000,732640026574,1), (167045675,732636859532,1), (168399000,807296916574,0), 
  (168576575,80322283157,1), (169249500,844625361574,0), (170100000,881953806574,1), (170617775,1007000930282,0), (173502000,1031267586574,0), (175720775,629050424657,0), 
  (176053500,65394072199,0), (176231075,52325949407,0), (176904000,102722517199,1), (177251675,1054594697657,1), (178605000,177379407199,1), (179455500,214707852199,0), 
  (179803175,326690020157,1), (180306000,252036297199,0), (180823775,251099919032,0), (182354675,676644192032,1), (184558500,438678522199,0), (186437075,374283787532,0), 
  (187110000,550663857199,1), (187457675,298693686407,1), (187960500,587992302199,1), (188811000,625320747199,0), (188988575,724237959407,1), (189661500,662649192199,1), 
  (190009175,648647858282,1), (191029775,573057757157,1), (191362500,737306082199,1), (191540075,1074192131282,0), (192213000,774634527199,0), (193914000,849291417199,1), 
  (194091575,346287453782,1), (194764500,886619862199,1), (195615000,923948307199,1), (196465500,961276752199,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1077858849375, 345460389158, [
  (2135700,284075835158,1), (3326400,192621144908,0), (3402000,238141109783,0), (3836700,769345620158,0), (6735875,966046225744,1), (6822900,950595958658,1), 
  (8089200,904661233283,0), (8172275,402283016119,1), (9022775,621587630494,1), (9279900,813206543033,0), (9551975,470614808494,1), (9873275,840892244869,0), 
  (11056500,266137443533,0), (11574275,201642624244,0), (12424775,420947238619,1), (13539875,564765441994,1), (13626900,735957399908,1), (13709975,824198134744,1), 
  (14042700,447387782033,0), (14893200,690022674533,1), (15233400,355933091783,1), (15240875,1003374670744,0), (15410975,184948514119,1), (16091375,144820435744,0), 
  (16159500,644087949158,0), (16677275,439611461119,1), (16941875,364125050119,1), (17111975,623557742869,0), (17792375,583429664494,1), (19228775,19666454869,0), 
  (19580400,278683948658,0), (21697200,475384115783,0), (22044875,602093886994,1), (23065475,2972344744,0), (23745875,1040703115744,1), (25616975,660886187869,1), 
  (29018975,460245795994,0), (29767500,214810831658,1), (31570475,40300789744,1), (32753700,396061170158,0), (37422000,242807165408,0), (37440900,1062581293658,0), 
  (39141900,469992229283,0), (39557700,181422611408,1), (42192275,551596796119,1), (42525000,620757671033,1), (43299900,817872598658,0), (44743775,131651789869,0), 
  (46701900,710553319283,0), (47212200,209418945158,1), (47295275,789565632994,0), (49253400,360599147408,0), (49329000,406119112283,0), (50961875,513438830119,1), 
  (51812375,732743444494,0), (51899400,875939068658,1), (52315200,587369450783,1), (52398275,1027534469869,0), (52832975,133621902244,0), (53165700,830004343283,1), 
  (53248775,168980234869,0), (54356400,738549653033,0), (54949775,607589463619,1), (55206900,981184545533,1), (55282500,1026704510408,0), (55384475,791535745369,0), 
  (56064875,751407666994,0), (56151900,1011254681783,1), (56329475,675921255994,0), (56650775,1046198692369,0), (57002400,176030724908,0), (57765875,112158046369,1), 
  (58030475,36671635369,0), (59202275,626253686119,1), (59466875,550767275119,1), (60317375,770071889494,1), (62010900,766545986783,1), (62868875,350126883244,0), 
  (62937000,1054700844158,1), (62955900,796616123033,0), (63133475,274640472244,0), (64834475,713249700994,1), (65072700,993316290158,1), (65590475,189614569744,0), 
  (66440975,408919184119,0), (66535475,74000080369,0), (67113900,66637643033,0), (67189500,112157607908,1), (67291475,628223798494,0), (68040000,354792500408,0), 
  (70693475,427583406619,1), (71876700,778677731408,1), (74844000,140153941658,0), (79531200,806674065158,0), (79871400,472584482408,1), (80464775,719574798619,0), 
  (80721900,715219374908,0), (80797500,760739339783,0), (83016275,299629792369,1), (83367900,152700446783,1), (83866775,518934406744,1), (84974400,850534988033,0), 
  (84981875,662752610119,1), (85900500,60830996033,1), (86335200,592035506408,1), (86751000,303465888533,1), (87533375,242807603869,0), (87620400,288016059908,1), 
  (88119275,537598629244,1), (88383875,462112218244,1), (88969775,756903243619,0), (89234375,681416832619,0), (90670775,117653622994,0), (91199975,1044539650369,1), 
  (91438200,969986012033,1), (91785875,261471826369,0), (92371775,556262851744,1), (92806475,740209133494,1), (93555000,88827329783,0), (94507475,100959512869,1), 
  (95274900,316012393658,0), (96541200,270077668283,1), (97058975,758873355994,1), (97391700,512712560783,1), (98582400,421257870533,1), (98589875,938049891994,1), 
  (98854475,862563480994,1), (99432900,663892763033,1), (99440375,79495656994,0), (100359000,952047620408,0), (100555475,223313860369,1), (101209500,116823663533,1), 
  (102161975,996842192869,0), (102256475,661923089119,0), (102494700,890663066408,0), (102929400,344008727408,1), (103012475,138287957869,1), (103345200,55439109533,0), 
  (104195700,298074002033,0), (107163000,737409061658,1), (108965975,595561409119,1), (109298700,676024507658,1), (110999700,83435443283,0), (113135400,22050889283,1), 
  (113967000,522770502908,0), (116442900,127296366158,0), (117293400,369931258658,1), (119070000,900721008533,1), (119587775,28998566119,0), (122989775,906217023619,1), 
  (123757200,489382282658,0), (125023500,443447557283,1), (126724500,928717342283,1), (127506875,849394835119,1), (127593900,913267513658,0), (127771475,773908424119,1), 
  (128092775,66327011119,1), (128444400,78043556783,0), (128943275,285631625494,1), (130644275,724240854244,0), (130908875,648754443244,0), (131494775,943545468619,0), 
  (131759375,868059057619,1), (131827500,228808998533,0), (132023975,792572646619,1), (134575475,372627640369,0), (135161375,667418665744,0), (136181975,68297123494,1), 
  (137032475,287601737869,1), (138563375,466778273869,1), (138733475,726210966619,0), (140434475,86961345994,1), (140528975,829901091619,1), (141617700,195420778283,0), 
  (142135475,525570574744,1), (142468200,438055670783,0), (143080475,409956085369,0), (143318700,680690563283,0), (144509400,589235873033,1), (144585000,634755837908,1), 
  (144603900,376671116783,1), (144781475,848565314119,0), (145454400,619306009283,0), (146304900,861940901783,0), (148088975,982844025994,1), (149688000,1012706343533,0), 
  (150462900,131962421783,0), (152258400,404667450533,0), (156492000,798067784783,0), (157266900,995182712408,0), (158193000,205478720408,0), (159561275,635585797369,0), 
  (160328700,144094166408,0), (160411775,854890411744,0), (161179200,386729058908,0), (161519400,52639476158,0), (163227875,359458994494,0), (164165400,567979397408,1), 
  (164664275,873554634244,0), (166365275,234305013619,0), (167215775,453609627994,0), (167480375,378123216994,0), (167744975,302636805994,1), (167983200,172090500158,1), 
  (168323400,915859766783,1), (168399000,961379731658,1), (168916775,892218856744,0), (169173900,80635809908,1), (169767275,33664621744,0), (170024400,323270702408,0), 
  (170031875,1036037060119,0), (170100000,368790667283,0), (170296475,960550649119,1), (170882375,177482825119,1), (171146975,101996414119,0), (171902975,656220132244,1), 
  (171997475,321301028494,0), (172235700,307406113283,1), (172318775,691578464869,0), (172753475,875524746619,0), (173698475,759910257244,1), (173936700,792675898283,1), 
  (174276900,458586315533,1), (174284375,1054701282619,1), (174454475,236275125994,1), (175203000,746741172908,0), (175720775,490938072994,0), (175977900,943856100533,0), 
  (175985375,415451661994,0), (176053500,989376065408,1), (176155475,674884354744,1), (176249975,339965250994,0), (176571275,710242687369,1), (176835875,634756276369,0), 
  (176904000,154152108533,1), (177686375,854060890744,0), (178536875,1073365505119,0), (179039700,92767554533,1), (180230400,1312864283,0), (180407975,693548577244,1), 
  (181088375,653420498869,0), (181931400,486582649283,0), (182007000,532102614158,1), (182857500,774737506658,0), (183053975,1016543316619,0), (183809975,492908185369,1), 
  (185427900,166698613658,1), (185843700,955987845158,0), (186183900,621898262408,0), (186694200,120763888283,0), (187884900,29309198033,1), (187960500,74829162908,0), 
  (188735400,271944090533,0), (188811000,317464055408,0), (188912975,730877022244,0), (191797200,498714393908,0), (193498200,983984178908,1), (193838400,649894596158,1), 
  (195633900,922599624908,0), (196465500,345460389158,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 189160039459, [
  (725675,710291015087,0), (850500,870404160709,0), (1398600,1021999123459,1), (2249100,625384395334,1), (3787475,721489548587,0), (3919775,375994052087,0), 
  (4637975,964124441087,0), (5488475,128900484212,1), (6501600,798028453459,1), (6804000,249818762584,1), (7057175,959665765712,1), (7730100,1063475173459,0), 
  (7907675,124441808837,0), (9022775,753944557712,0), (9355500,137833427584,1), (9393300,742968997084,0), (9873275,996579450212,0), (9903600,289428390334,1), 
  (10591475,506850989837,1), (11982600,158260382209,0), (12292475,992120774837,1), (12455100,177443055334,1), (13645800,915613055209,0), (16677275,781940891462,0), 
  (17735675,173694618212,1), (17898300,10398263959,1), (18408600,634716506584,1), (18586175,416329510712,1), (19259100,238101778459,0), (19561500,767750936959,1), 
  (20449800,976271778334,1), (22113000,655765601959,0), (22150800,183042322084,0), (23481275,567302332712,0), (24067175,423069368837,1), (24331775,809937225212,0), 
  (24702300,71056987084,0), (24917675,665704261337,0), (25049975,320208764837,1), (25768175,908339153837,1), (26403300,355686380209,1), (28954800,243701045209,0), 
  (30285275,352663773962,1), (31166100,74789831584,1), (31721675,451065702587,1), (33245100,1021480672834,1), (36269100,928678010959,0), (37089275,138025215212,1), 
  (37497600,116265881584,1), (42192275,515975720837,1), (42910475,26247260462,1), (43375500,441127043209,1), (43628675,614377649462,0), (43760975,268882152962,1), 
  (44611475,511517045462,0), (45802175,635634125087,0), (45964800,934277277709,1), (47628000,613771101334,1), (48145775,58702269587,0), (48554100,349568662834,1), 
  (49026600,368751335959,0), (49846775,543972054587,1), (50217300,29062486459,0), (51755675,178360673837,1), (53581500,1071044552584,0), (54949775,921922560212,0), 
  (58559675,1041580964462,1), (58722300,374350602709,0), (60385500,53844426334,1), (60423300,658979995834,0), (61311600,867500837209,1), (61621475,1052779497962,1), 
  (62471975,217555541087,1), (62812175,99037728212,1), (63485100,93454054084,0), (64891175,213096865712,1), (66036600,1059327568459,1), (67189500,114503149459,0), 
  (67227300,719638718959,0), (67707275,250010550212,0), (69275975,2916982337,0), (69616175,962258018837,0), (69816600,134930104084,0), (70289100,154112777209,0), 
  (70466675,127034061962,0), (71317175,369668954462,0), (71479800,892282777084,1), (71517600,419559497209,1), (71990100,438742170334,1), (72810275,627961055837,1), 
  (73143000,571776600709,1), (73528475,138232595462,1), (75097175,968997876962,0), (75229475,623502380462,1), (75569675,504984567587,1), (75694500,459791265709,0), 
  (77270675,990254352587,0), (78794100,499400893459,1), (79096500,1029050051959,1), (79614275,413322497087,0), (79984800,159712043959,0), (80332475,1001452886087,0), 
  (81315275,898592282087,0), (81523175,47711116337,0), (82536300,47726708959,1), (82751675,996994210712,0), (83224175,532980901337,0), (83349000,123835260709,1), 
  (84199500,805079381959,0), (84747600,956674344709,0), (87136475,786814327337,0), (87476675,668296514462,0), (87986975,1029449219837,0), (88527600,32276880334,0), 
  (89177675,75707450087,1), (89555675,782355651962,0), (90028175,318342342587,0), (90153000,184493983834,0), (91079100,998150394709,1), (91521275,576634443962,1), 
  (93089975,329540876087,1), (93222275,1061904228962,1), (94405500,357138041959,1), (94790975,814810661087,1), (95131175,696292848212,0), (95509175,325082200712,1), 
  (95804100,112118276584,1), (96106500,641767435084,0), (98325275,361995885212,1), (98658000,529782100084,0), (98695800,57058820209,1), (99175775,604630777712,1), 
  (99893975,114902317337,0), (100026275,847265670212,1), (101084675,239019396962,0), (101594975,600172102337,1), (101757600,569391727834,1), (102135600,153594326584,1), 
  (102608100,172776999709,0), (102910500,702426158209,0), (102948300,229702878334,0), (103798800,910946999584,0), (104309100,457406392834,0), (105129275,147357326462,0), 
  (105847475,735487715462,1), (105979775,389992218962,1), (106010100,742035785959,0), (106388100,326238384709,0), (107038175,859604795087,0), (107200800,402346936459,0), 
  (108561600,630050450959,0), (109752300,290361601459,1), (111082775,767942724587,1), (111800975,278214264212,0), (111933275,1010577617087,0), (112303800,178376266459,0), 
  (112651475,520849156712,1), (112991675,402331343837,0), (113369675,31120696337,1), (114042600,1068141229084,0), (115070675,516390481337,0), (115668000,142499483209,1), 
  (116556300,351020324584,0), (117066600,975338567209,1), (118257300,635649717709,0), (119145600,844170559084,0), (119455475,306210597962,0), (119587775,1038573950837,1), 
  (119618100,863353232209,1), (120808800,523664382709,1), (122547600,335570495959,0), (122989775,931254671462,0), (123020100,354753169084,1), (123398100,1016814617209,0), 
  (124173000,487787599459,0), (126724500,375802264459,0), (126800100,508214554084,1), (127650600,111599825959,1), (127828175,922337320712,1), (129313800,868952498959,1), 
  (130511975,226887652337,0), (130644275,959251005212,0), (131525100,700041285334,0), (132080675,1057652933837,0), (132931175,222428976962,1), (133566300,1041596557084,0), 
  (135267300,248367100834,1), (135747275,259342661462,0), (137315975,12249093587,0), (137856600,741517335334,0), (138329100,760700008459,1), (138884675,843014375087,0), 
  (141058175,864270850712,1), (143734500,1066378496959,0), (144460175,756951571337,1), (144660600,802176058459,0), (144970475,40245427337,1), (147011675,406997399462,1), 
  (148024800,766299275209,0), (149355275,907924393337,1), (149688000,445793098834,0), (150073475,418195932962,1), (150923975,660830825462,0), (152114675,784947905087,0), 
  (152239500,333807763834,1), (152277300,938943333334,0), (152965175,1027582797587,0), (153940500,618437156959,1), (156492000,506451821959,1), (157009775,935920727087,1), 
  (157890600,261432056584,1), (159119100,526878776584,0), (159296675,199098698837,0), (159591600,546061449709,0), (159769175,812944238837,1), (160744500,679095880084,0), 
  (160782300,206372600209,0), (162112775,236012383337,0), (162445500,963725273209,0), (162830975,824142772337,0), (163333800,94387265209,0), (163549175,334414311962,0), 
  (164872175,113035895087,1), (164997000,851739938209,0), (167586300,267031323334,0), (167624100,872166892834,0), (168096600,891349565959,0), (168916775,21373824587,0), 
  (169249500,1024383996334,1), (169287300,551660716459,1), (169634975,609504213587,0), (171203675,362410645712,1), (171801000,912398661334,0), (174870275,641959222712,1), 
  (177289475,637500547337,0), (177629675,518982734462,0), (177754500,291813263209,0), (178480175,761617626962,1), (178642800,500334104584,1), (178858175,390406979462,0), 
  (180381600,312240217834,1), (182524775,669955556462,0), (182732675,896933240087,0), (182895300,672978162709,0), (184093475,422861988587,0), (185106600,504066949084,1), 
  (186259500,637101379459,0), (186777275,805271169587,0), (187627775,1047906062087,0), (187960500,921730772584,1), (188848800,52392764584,1), (189064175,68449141337,0), 
  (189196475,800812494212,1), (190512000,809745437584,0), (191910600,564725672209,1), (194299475,100904150462,0), (194431775,833267503337,0), (195149975,343539042962,0), 
  (196340675,467656122587,1), (196465500,189160039459,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (3233576548125, 2103964708336, [
  (2778300,2983671728836,0), (7208375,1216430694098,1), (7321775,2682194301098,0), (12700800,120268926961,1), (17860500,830131522711,1), (20079275,2668196134223,0), 
  (20638800,1709838543211,1), (22630775,78535262348,1), (24210900,1455071906086,0), (25182275,722450938598,0), (32213075,1059651225098,1), (34764575,1703566901348,0), 
  (35721000,2789874885211,1), (38499300,436005357586,1), (42071400,181238720461,1), (42929375,530520517223,1), (48421800,806179103836,0), (50073575,2333484410723,1), 
  (53581500,1516041699586,1), (56359800,2395748720086,1), (58238375,1160438026598,1), (59655875,81023825348,1), (59931900,2140982082961,1), (60789875,1804353702848,0), 
  (60903275,36540761723,0), (65892875,3092185055348,0), (66006275,1324372114223,1), (66282300,2765922466336,1), (72413375,67025658473,0), (73660775,22542594848,0), 
  (76212275,666458271098,0), (78763775,1310373947348,1), (84142800,1492089280711,0), (89302500,2201951876461,0), (92080800,3081658896961,1), (95652900,2826892259836,0), 
  (98552075,1633576066973,0), (99062375,1762359202223,0), (101613875,2406274878473,1), (103655075,2921407419473,1), (108758075,975662223848,0), (109941300,1807825711336,0), 
  (113237375,668946834098,0), (113513400,1553059074211,1), (114371375,2392276711598,1), (118340375,1956778186598,0), (119587775,1912295122973,0), (124690775,3200126475473,0), 
  (125023500,2887862053336,0), (125994875,654948667223,0), (127801800,533992525711,1), (131373900,279225888586,0), (132345275,1898296956098,1), (136200875,3230611372223,1), 
  (137448275,3186128308598,0), (137724300,904166271961,0), (142884000,1614028867711,1), (149234400,2238969251086,1), (152133575,2221499075723,1), (155584800,2863909634461,1), 
  (157236575,275753880098,0), (160744500,340195682086,0), (162339575,1563585232598,1), (163522800,1219902702586,1), (164891075,2207500908848,1), (165401375,2336284044098,1), 
  (167094900,965136065461,1), (167442575,2851416585098,0), (167952875,2980199720348,1), (170504375,390538848473,0), (172545575,905671389473,0), (173055875,1034454524723,0), 
  (178605000,2299939044586,0), (180823775,1198388612348,1), (181383300,3179646065086,0), (184955400,2924879427961,0), (191029775,540474769223,0), (191305800,316243263211,1), 
  (193581275,1184390445473,1), (196465500,1026105858961,1), (198684275,2472221797973,1), (199243800,1905812879461,1), (202815900,1651046242336,0), (203787275,526476602348,0), 
  (205715075,2809422084473,0), (215921075,2151508241348,0), (217104300,631979693836,1), (218472575,2795423917598,0), (218982875,2924207052848,1), (220676400,377213056711,0), 
  (221024075,205763045723,1), (221534375,334546180973,1), (224085875,978461857223,1), (227026800,1002153440086,0), (228678575,2137510074473,1), (231230075,2781425750723,1), 
  (232186500,1712016035836,0), (234964800,2591723056336,1), (238536900,2336956419211,1), (240812375,528965165348,0), (243363875,1172880841598,0), (244887300,2961896802586,0), 
  (247162775,1772313454223,1), (249714275,2416229130473,0), (250047000,438182850211,1), (251018375,3104627870348,1), (252265775,3060144806723,1), (252825300,1317889870711,1), 
  (253569875,514966998473,1), (256121375,1158882674723,1), (256397400,1063123233586,1), (259920275,1758315287348,0), (267907500,2397926212711,0), (270685800,44056685086,0), 
  (272054075,149770378223,0), (274257900,3022866596086,0), (275115875,922469189723,0), (277667375,1566384865973,1), (279708575,2081517406973,1), (280218875,2210300542223,1), 
  (282260075,2725433083223,0), (284811575,135772211348,1), (285768000,1124093027086,1), (289914575,1423603563848,0), (292118400,1749033410461,0), (292976375,2196302375348,1), 
  (298079375,250557179723,0), (298192775,1716320786723,0), (304599875,458974330973,0), (305847275,414491267348,1), (306406800,729966861961,1), (307151375,1102890007223,0), 
  (309702875,1746805683473,0), (309978900,475200224836,1), (313501775,2346238296098,0), (323084075,93777710723,1), (323707775,1688324452973,1), (324267300,2689710224461,0), 
  (328187075,1381609063223,0), (333290075,2669440415723,0), (333800375,2798223550973,1), (334189800,3059883970711,0), (339349500,536170018336,1), (342127800,1415877038836,0), 
  (343496075,2011526572598,1), (345699900,1161110401711,0), (347975375,1704811182848,1), (352050300,1786050785086,1), (354212375,1482395864723,0), (358181375,1046897339723,0), 
  (359428775,1002414276098,0), (359988300,142043853211,1), (363560400,3120853764211,0), (367083275,2934161304848,1), (369910800,512217599461,1), (370938875,1032899172848,0), 
  (373490375,1676814849098,1), (375070500,1222080195211,1), (381420900,1847020578586,1), (386871575,23786876348,1), (387771300,2471960961961,0), (391974575,1311618228848,0), 
  (392931000,3181823557711,1), (395709300,827954030086,0), (399281400,573187392961,0), (400139375,138571844723,1), (407793875,2070318873473,1), (411762875,1634820348473,0), 
  (413569800,2787697392586,1), (414314375,2278736024723,1), (416865875,2922651700973,1), (417141900,2532930755461,1), (417999875,1412405030348,1), (428319275,2220254794223,1), 
  (428652000,634157186461,1), (430870775,2864170470473,0), (431430300,1513864206961,0), (435002400,1259097569836,0), (440453075,611709885098,1), (441352800,1884037953211,0), 
  (446512500,2593900548961,1), (450659075,3187372590098,1), (458823875,2014326205973,0), (459213300,610204767586,1), (460865075,2529458746973,1), (463416575,3173374423223,1), 
  (464373000,1320067363336,0), (465344375,2222743357223,0), (474246275,876430774223,0), (476684375,54582843473,1), (481900775,2808177802973,0), (482233500,46234177711,1), 
  (484452275,218516931098,1), (485011800,925941198211,1), (488583900,671174561086,0), (489555275,1506348283598,1), (494934300,1296114944461,1), (499761275,848434440473,0), 
  (500094000,2005977540211,0), (502872300,2885684560711,0), (506444400,2630917923586,1), (512405375,2602249214723,1), (512794800,22281758836,0), (514446575,3117381755723,1), 
  (516998075,527720883848,1), (520732800,1611851375086,0), (525162875,2588251047848,1), (530265875,642505852223,1), (537920375,2574252880973,0), (542165400,83251552336,0), 
  (543136775,2094271292348,0), (548239775,148526096723,1), (553675500,1418054531461,0), (556453800,2297761551961,1), (558445775,2724188801723,0), (560025900,2042994914836,0), 
  (566376300,2667935298211,1), (568028075,471728216348,0), (571536000,144221345836,1), (574314300,1023928366336,0), (577886400,769161729211,1), (580785575,457730049473,0), 
  (583847375,1230428860973,1), (587816375,794930335973,1), (589396500,2103964708336,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 1540805069764, [
  (1311575,843205083827,1), (1927800,1130814315514,0), (8618400,1419798693889,0), (12027875,1372335791702,1), (12424775,2589554169077,1), (19172075,647230747577,1), 
  (20355300,255151209889,1), (20412000,1764775739764,0), (21375900,1559780362639,1), (28009800,339140211139,1), (29888375,1176361455452,0), (31581900,1671765697639,0), 
  (37648800,1522762988014,0), (39236400,1755754698889,0), (43779875,1742509537952,1), (47748875,980387119202,0), (48145775,2197605496577,1), (51993900,1895736367639,0), 
  (54893075,255282075077,0), (63787500,2240713413514,0), (65609375,784412782952,0), (68266800,1858718993014,0), (72753575,59307738827,1), (76488300,871070552389,1), 
  (81648000,2436687749764,0), (82611900,2231692372639,1), (83469875,588438446702,1), (88678800,2082689663014,0), (90614075,3096909950702,1), (94348800,1067044888639,0), 
  (94405500,2576669418514,1), (95369400,2371674041389,0), (96900300,1095041222389,1), (99508500,2632662086014,0), (100472400,2427666708889,1), (101330375,392464110452,1), 
  (101727275,1609682487827,0), (102060000,2660658419764,1), (105575400,2483659376389,1), (107163000,2716651087264,0), (108474575,2900935614452,0), (112266000,2772643754764,0), 
  (114760800,1291015558639,0), (115221875,958612192952,1), (118332900,2623641045139,1), (119587775,1413708151577,1), (126335075,2704961278202,0), (132621300,1486989894889,1), 
  (133082375,762637856702,0), (137051375,515437952,0), (137781000,3052607092264,1), (142884000,3108599759764,0), (144195575,2508986941952,1), (144811800,2698609005514,0), 
  (145378800,1626971563639,1), (148950900,2959597050139,1), (150481800,1682964231139,1), (150538500,3192588761014,0), (150942875,566663520452,1), (154911875,3038117649827,1), 
  (155017800,2810594340514,0), (155308775,1021759479077,1), (155641500,15004880389,1), (162056075,2313012605702,1), (162672300,2894583341764,0), (163239300,1822945899889,1), 
  (169362900,3183567720139,1), (172772375,2842143313577,1), (173169275,825785142827,1), (181099800,2018920236139,1), (181156500,294968217889,0), (182120400,89972840764,1), 
  (187223400,145965508264,1), (190632875,2646168977327,1), (191029775,629810806577,0), (192326400,201958175764,0), (193290300,3230539346764,0), (193914000,434949886639,1), 
  (197777075,1921063933202,1), (198393300,52955466139,0), (199980900,285947177014,0), (204524375,3212317059827,0), (206047800,136944467389,1), (206671500,574931555389,1), 
  (208890275,433836470327,0), (214269300,2382872574889,0), (215637575,1725089596952,0), (222384875,3016342723577,0), (223908300,332918803639,1), (224532000,770905891639,1), 
  (225495900,565910514514,0), (226353875,2254220304827,0), (233498075,1529115260702,1), (237232800,2634839578639,1), (239784300,2662835912389,0), (240245375,2820368387327,0), 
  (242392500,966880227889,0), (250047000,1050869229139,0), (251358575,1333140924452,0), (256113900,901866519514,0), (258105875,2624394051077,0), (262074875,1862271632327,1), 
  (262471775,3079490009702,0), (269219075,1137166588202,1), (270402300,2998791917389,1), (273010500,1302836232889,0), (275966375,2428419714827,1), (279935375,1666297296077,0), 
  (280332275,2883515673452,1), (280665000,1386825234139,1), (287079575,941192251952,1), (288262800,3194766253639,1), (293365800,17182373014,0), (294386400,1321811525764,1), 
  (297795875,1470322959827,0), (298192775,2687541337202,1), (299489400,1377804193264,0), (300453300,1172808816139,1), (304592400,1433796860764,1), (305556300,1228801483639,0), 
  (315656375,1274348623577,0), (316053275,2491567000952,0), (322800575,549243579452,0), (323983800,353138378014,0), (329547875,1840496706077,0), (331695000,1946751909139,1), 
  (340661075,353269243202,1), (343828800,1648746489889,0), (349498800,633101715514,1), (349555500,2142726245389,0), (351377375,882399951077,1), (351774275,2099618328452,0), 
  (354658500,2198718912889,1), (358521575,157294906952,0), (360725400,2049716203264,0), (362313000,2282707914139,1), (365268875,1448548033577,0), (367416000,2338700581639,0), 
  (368379900,2133705204514,0), (369237875,686425614827,0), (369634775,1903643992202,0), (373482900,2189697872014,0), (375013800,913065053014,1), (380173500,2478682250389,0), 
  (383129375,1252573697327,0), (386240400,2329679540764,1), (387098375,490451278577,0), (387495275,1707669655952,0), (394242575,2998922782577,0), (397410300,2236669498639,0), 
  (400528800,1193028390514,1), (405355775,1511695319702,1), (410167800,2376651167389,0), (410791500,2814638255389,1), (411755400,2609642878264,0), (412103075,2802948446327,1), 
  (413286300,1333010059264,0), (416858400,2665635545764,1), (418389300,1389002726764,1), (418446000,2898627256639,0), (418850375,860625024827,1), (422819375,98502606077,1), 
  (422925300,2516632836139,1), (423216275,1315720983452,1), (428652000,3010612591639,1), (436249800,1584977063014,1), (440679875,3136104817952,0), (441409500,3150594260389,1), 
  (447824075,2410999773827,1), (449064000,1006713514,0), (454110300,1780951399264,1), (454571375,468676352327,0), (455130900,3085580552014,1), (458540375,2940130481702,0), 
  (458937275,923772310952,0), (460233900,3141573219514,0), (461197800,2936577842389,1), (465684575,2215025437577,1), (466300800,2992570509889,0), (466867800,1920933068014,0), 
  (472431875,272702016077,1), (473955300,3076559511139,1), (476400875,2744156145452,1), (476797775,727797974702,0), (483545075,2019051101327,1), (490292375,76727679827,0), 
  (490851900,243952676389,0), (494261375,2548181809202,0), (494658275,531823638452,0), (496918800,94949966764,0), (501405575,1823076765077,0), (502645500,588929722264,1), 
  (503609400,383934345139,1), (505140300,2340878074264,1), (505197000,616926056014,1), (510243300,2396870741764,0), (510300000,672918723514,0), (511263900,467923346389,1), 
  (512121875,2352207472952,0), (512518775,335849302202,1), (512794800,2424867075514,1), (517330800,318920636764,0), (519266075,1627102428827,0), (523057500,812900392264,0), 
  (526013375,2918355555452,1), (529124400,663897682639,1), (530379275,139874965952,0), (534227400,719890350139,1), (537126575,1431128092577,0), (540918000,1008874728514,1), 
  (543873875,2722381219202,1), (546984900,859872018889,0), (548239775,3177477177827,1), (556170300,2900804749264,1), (560706300,794858310514,1), (561273300,2956797416764,0), 
  (565703375,1764284464202,0), (566100275,2981502841577,1), (567396900,1083842688889,0), (572499900,1139835356389,1), (572847575,1039179420077,1), (574030800,3096779085514,1), 
  (579190500,1428819734764,1), (583563875,1568310127952,1), (589396500,1540805069764,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (14012165041875, 13664095782734, [
  (2313275,9140384387287,0), (2551500,10206548564609,0), (3069275,3344106399787,1), (3541775,6727515178537,0), (4252500,3230795405234,0), (4770275,4314645969787,0), 
  (5715275,11081463527287,0), (6943775,8668594318537,0), (8089200,9448988511359,1), (8297100,8129324290484,1), (8644775,9639133888537,1), (9117275,13022542667287,1), 
  (9998100,1153571131109,0), (10345775,10609673458537,0), (11869200,3288758185109,1), (12046775,11580213028537,1), (12549600,11708188954859,1), (13275275,9167343819787,0), 
  (14042700,6052100016359,1), (15070775,2407266120412,1), (15101100,8250641736734,1), (15743700,13088511898859,0), (16677275,11108422959787,0), (17822700,13904034731984,0), 
  (17860500,3473430297734,0), (18295200,9630964680734,1), (18378275,12078962529787,1), (18503100,8311300459859,1), (19145700,13149170621984,0), (20173775,5318884830412,1), 
  (20412000,15883079609,0), (20551775,2420745836662,1), (21697200,9691623403859,0), (21780275,7876627912,0), (21874775,6289424400412,1), (22075200,3470734354484,0), 
  (23481275,978416197912,0), (23575775,7259963970412,0), (23814000,76541802734,0), (23953775,4361824976662,0), (26157600,11950823847359,1), (26365500,10631159626484,1), 
  (26977775,9201043110412,1), (28028700,73845859484,1), (28066500,3655406467109,0), (28584275,3890034907912,0), (29056775,7273443686662,0), (29351700,13331146791359,1), 
  (29559600,12011482570484,1), (30757775,8243983256662,1), (31260600,5035729411109,0), (31468500,3716065190234,0), (31903200,9873599573234,1), (32080775,12112661820412,1), 
  (32458775,9214522826662,0), (34020000,258517972109,0), (35010275,10670332181662,1), (35388275,7772193187912,0), (37089275,8742732757912,1), (37214100,1638840916109,1), 
  (39123000,7355588577734,1), (39262775,13096681106662,1), (41341775,11169081682912,1), (41636700,316480751984,1), (41674500,3898041359609,1), (41814275,540325419787,1), 
  (42317100,8735911521734,0), (43515275,1510864989787,0), (44226000,440494141484,1), (44868600,5278364303609,1), (45216275,2481404559787,0), (45688775,5864813338537,0), 
  (45889200,3895345416359,1), (46444775,68535351037,1), (46739700,7413551357609,0), (46777500,10995111965234,1), (46917275,3451944129787,1), (47420100,1820817085484,1), 
  (48145775,1039074921037,1), (50319275,5393023269787,1), (53721275,7334102409787,1), (54394200,11053074745109,1), (55074600,5460340472984,1), (56650775,5891772771037,1), 
  (57123275,9275181549787,1), (57834000,683129033984,1), (58351775,6862312341037,1), (58446275,13143860113537,1), (58476600,5520999196109,0), (59497200,4137980308859,0), 
  (60385500,11237746857734,0), (61753775,8803391481037,0), (62226275,12186800259787,0), (62899200,4198639031984,0), (65155775,10744470621037,1), (65450700,741091813859,0), 
  (69030275,2056793497912,1), (69325200,10540845527609,0), (71442000,925763926484,0), (73143000,7962175808984,1), (73755275,7866551201662,1), (75656700,923067983234,0), 
  (76337100,9342498752984,1), (77157275,9807630341662,1), (78385775,7394761132912,0), (79096500,4565287313984,1), (79236275,7880030917912,0), (79531200,10722821696984,0), 
  (80086775,8365300702912,1), (80559275,11748709481662,0), (80759700,8020138588859,0), (81610200,11538344530109,1), (83488775,10306379842912,0), (84842100,2488063039859,0), 
  (85484700,7325933201984,1), (86890775,12247458982912,1), (87185700,350180042609,1), (87601500,11723016642734,0), (88591775,13217998552912,1), (89264700,1165702875734,1), 
  (89945100,9585133645484,1), (91615775,4045051644787,1), (91993775,1146912651037,1), (93222275,12746208484162,1), (94923275,13716748054162,0), (95395775,3087991791037,1), 
  (96624275,675122582287,0), (97096775,4058531361037,0), (97599600,13224657032984,0), (97807500,11904992812109,0), (99470700,1347679045109,0), (100026275,2616201722287,1), 
  (100359000,8447445593984,0), (101001600,13285315756109,0), (101727275,3586741292287,0), (102199775,6970150071037,1), (102702600,6309562596734,0), (102910500,4989898375859,1), 
  (103345200,11147432758859,0), (103900775,7940689641037,1), (105462000,1532351157734,0), (106452275,9396498996037,1), (107125200,4987202432609,1), (108448200,4232338322609,1), 
  (110232275,8439439142287,1), (110565000,8629421763359,1), (113759100,10009744707359,0), (114957275,237031804162,1), (115335275,11351057852287,1), (115807775,722301589162,0), 
  (116310600,6552197489234,0), (118181700,8687384543234,0), (119587775,13777406777287,0), (120060275,3148650514162,0), (121621500,12329603873984,0), (121761275,4119190084162,1), 
  (122056200,4474973215109,1), (123284700,1772290106984,0), (125163275,6060269224162,1), (125836200,12326907930734,0), (126391775,3647400015412,1), (128565275,8001348364162,0), 
  (129238200,12387566653859,1), (129276000,1956962219609,0), (129918600,6794832381734,1), (130561200,11632702543859,0), (130939200,5411813494484,1), (131589275,12840566497912,0), 
  (131967275,9942427504162,1), (133490700,1954266276359,0), (133668275,10912967074162,1), (134341200,5472472217609,1), (135021600,13891902987359,1), (135369275,11883506644162,1), 
  (135664200,4717608107609,1), (136597775,9470637435412,1), (137070275,12854046214162,1), (137573100,10434355769234,1), (138298775,10441177005412,1), (139482000,2138938388984,1), 
  (140094275,3681099306037,1), (140124600,6976808551109,0), (140472275,782960312287,1), (141700775,12382256145412,1), (142173275,1753499882287,0), (143401775,13352795715412,1), 
  (143526600,7037467274234,1), (145197275,6592718016037,1), (145435500,12754214935859,0), (145575275,3694579022287,0), (146425775,4179848807287,0), (146720700,8417790218234,0), 
  (147949200,5715107110109,0), (151181100,10676990661734,1), (151528775,7091467517287,1), (152379275,7576737302287,1), (153052200,12812177715734,1), (153229775,8062007087287,0), 
  (153940500,5899779222734,0), (154753200,5836424556359,0), (154930775,9032546657287,0), (156926700,8599766387609,1), (157104275,13386495006037,1), (157482275,10488356012287,0), 
  (159043500,12996849828359,1), (160033775,11944165367287,1), (161262275,9531296158537,0), (161387100,10858966831109,0), (162207275,2285948674162,0), (165609275,4227027814162,1), 
  (166365275,12442914868537,0), (166698000,2624208173984,0), (169249500,13178825997734,1), (169892100,4004531117984,1), (170239775,3755237745412,1), (170912700,2621512230734,1), 
  (171468275,1342368536662,1), (171763200,6139718171984,0), (171801000,9721278779609,0), (171940775,4725777315412,0), (172235700,1866648120734,0), (172443600,546983899859,1), 
  (173641775,5696316885412,1), (175342775,6666856455412,1), (175637700,1927306843859,1), (176866200,13236788777609,1), (178744775,8607935595412,0), (180098100,4186507287359,0), 
  (180306000,2866843066484,1), (181674275,7165605956662,0), (182007000,9903254948984,1), (182146775,10549014735412,1), (183375275,8136145526662,1), (183500100,4247166010484,0), 
  (184520700,2864147123234,1), (185170775,1376067827287,1), (185201100,11283577892984,0), (185409000,9963913672109,1), (186399275,12975363660412,1), (186777275,10077224666662,0), 
  (188572775,3317146967287,0), (188603100,11344236616109,0), (189245700,2169941736359,1), (190179275,12018303806662,0), (190304100,4368483456734,0), (190474200,13479423670109,1), 
  (193063500,13603437059609,1), (193498200,5748806400734,0), (193706100,4429142179859,0), (194053775,3330626683537,0), (195282275,917757474787,1), (196465500,13664095782734,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (14012165041875, 11937434367253, [
  (472500,419016831628,1), (2173500,9396507854128,0), (2218775,11087227112204,1), (3874500,4361833834753,1), (4052075,9640853558579,0), (4252500,6356831839753,1), 
  (5197500,11344326852253,0), (5923175,11776040612579,1), (5953500,1322157820378,0), (6804000,5810903331628,1), (8127000,12793396349128,1), (8304575,13219718222954,0), 
  (9155075,2725759122329,1), (10723775,4232791399079,0), (11529000,2724048310378,1), (12379500,7212793821628,0), (12852000,9706541327878,0), (13702500,183121797253,0), 
  (14080500,2178119802253,0), (14428175,4921604899454,1), (15781500,11155610824753,0), (16809575,6365282509829,1), (16979675,1464057681329,1), (17860500,8115934810378,1), 
  (20034000,5575008297253,0), (20929775,4414767568454,0), (21735000,540334277878,1), (21912575,13462353115454,1), (22113000,2535332282878,1), (23481275,957220350329,1), 
  (24286500,14006570811628,1), (24634175,5103581068829,0), (25137000,4483151281003,0), (25314575,13523011838579,0), (25987500,8971896792253,0), (26032775,11511838174079,0), 
  (27688500,3937222772878,0), (27866075,10065464620454,0), (28036175,5164239791954,1), (28584275,8054290955954,1), (29011500,10919715790378,1), (29389500,12914713795378,0), 
  (29737175,12200651674454,0), (30240000,3391294264753,0), (31468500,9875037781003,1), (31740575,5853053292329,0), (32319000,351618250378,1), (33139175,12261310397579,0), 
  (33264000,5339113262878,0), (33642000,7334111267878,0), (33687275,1139196519704,1), (34840175,5285557238204,1), (36193500,6788182759753,0), (38072075,10247440789829,0), 
  (38242175,5346215961329,0), (39595500,10730999762878,1), (41296500,5696325743503,1), (41674500,7691323748503,1), (41946575,6035029461704,0), (42997500,661651724128,0), 
  (43175075,3332346353579,1), (44025575,6850552294829,1), (44320500,7644144741628,0), (44743775,4839378630329,0), (45549000,115723216003,0), (47250000,9093214238503,0), 
  (47900075,2638140966704,0), (48573000,2063542214128,1), (49298675,9046398071954,1), (49601075,9674552849204,0), (50999675,2070644912579,0), (51502500,3512611711003,0), 
  (51680075,10490075682329,1), (52398275,8478902017829,1), (53551175,12625262736329,0), (53581500,472935696628,0), (56102675,9167715518204,0), (56983500,4415752699753,1), 
  (57456000,6909500206003,0), (59157000,1874826186628,0), (59504675,9228374241329,0), (59535000,3869824191628,1), (60858000,10852317209128,1), (61886075,10672051851704,0), 
  (62181000,3822645184753,0), (62604275,8660878187204,1), (63409500,10306388701003,1), (64732500,3276716676628,0), (65760575,6459640523579,0), (67159175,12867897628829,1), 
  (67189500,2232038667253,0), (68512500,9214531684753,0), (68557775,5263989692204,0), (69540575,299410197329,1), (70561175,12928556351954,1), (70863575,13556711129204,1), 
  (72262175,5952803192579,1), (74088000,10616422174753,0), (74844000,594253142878,0), (75316500,3088000649128,0), (77062775,12421719020954,0), (78215675,2555914697579,1), 
  (80597075,3999592307954,0), (82165775,5506624584704,1), (82971000,1450215124753,1), (83318675,9652985303204,1), (84471575,13799346021704,1), (85050000,12422704152253,0), 
  (85700075,11096662913579,0), (85870175,6195438085079,0), (87223500,9881777639128,1), (88251575,7639115695454,1), (88421675,2737890866954,0), (89820275,9146147972204,1), 
  (91653575,7699774418579,1), (92371775,5688600754079,1), (92704500,10784918627878,1), (92976575,6944910308579,1), (93177000,13278666134128,1), (93354575,724021259204,0), 
  (93649500,1760248598503,0), (94878000,8243992114753,1), (94923275,2231053535954,0), (95350500,10737739621003,1), (95906075,11278639082954,1), (96076175,6377414254454,0), 
  (96579000,3209318095378,1), (96756575,784679982329,1), (98079575,29815872329,0), (98658000,169642081003,1), (99478175,6438072977579,0), (102910500,8601204595378,1), 
  (103428275,9388782864704,1), (104233500,1571532571003,0), (105129275,2413029705329,0), (105934500,10549023593503,1), (107635500,5514349574128,0), (108531275,2473688428454,0), 
  (109136075,3729997982954,1), (109809000,2973423061003,0), (110364575,1027314874829,0), (110565000,6963419071003,0), (111888000,13945912088503,1), (113211000,6916240064128,0), 
  (115467575,8124385480454,0), (116185775,6113211815954,0), (116518500,10360307566003,1), (117168575,1148632321079,1), (117338675,10259572534454,0), (119342075,3911974152329,0), 
  (119587775,6173870539079,1), (119920500,290959527253,1), (122094000,11762198056003,0), (122139275,2716323320954,0), (123795000,6727524036628,1), (123840275,9752735203454,1), 
  (125843675,3405136821329,1), (125874000,3687848022253,1), (127669500,13164088546003,0), (129370500,8129414526628,1), (130946675,10502207426954,1), (131071500,3094740507253,1), 
  (133328075,11945885037329,0), (134178575,1451925936704,0), (134379000,6538808009128,1), (134651075,11191020927329,1), (136080000,1504133989753,1), (137448275,9995370095954,0), 
  (138053075,11251679650454,0), (138601175,129565772579,1), (138726000,1456954982878,0), (139281575,8548996542329,1), (139999775,6537822877829,0), (140332500,9935696504128,1), 
  (141655500,2906024479753,1), (142003175,190224495704,1), (142978500,9888517497253,1), (143356500,11883515502253,1), (143401775,6598481600954,1), (143704175,7226636378204,1), 
  (143734500,13878513507253,1), (145953275,3140934382829,0), (146936075,12188519929829,1), (147231000,4307914969753,0), (147609000,6302912974753,0), (147654275,10177346265329,1), 
  (148932000,13285405992253,1), (149310000,1268238955378,1), (149688000,3263236960378,1), (150160500,5756984466628,1), (151056275,10238004988454,1), (151661075,11494314542954,0), 
  (152889575,8791631434829,1), (153607775,6780457770329,0), (153940500,11694799474753,1), (154760675,10926818488829,1), (155263500,4665127450378,1), (155641500,6660125455378,0), 
  (155913575,1061014165454,1), (156964500,13642618472878,1), (157312175,7469271270704,0), (157342500,1625451436003,1), (158710775,13877528375954,0), (160839000,6067017940378,0), 
  (161217000,8062015945378,1), (161262275,10419981157829,0), (161595000,10057013950378,0), (163813775,6962433939704,0), (165469500,2481413417878,1), (166365275,3504886721579,0), 
  (166792500,9463906435378,1), (166970075,4761196276079,1), (167170500,11458904440378,0), (167548500,13453902445378,0), (168871500,6424230421003,0), (169249500,8419228426003,1), 
  (170750075,12613130991704,1), (170920175,7711906163204,1), (171801000,7873299917878,0), (172923575,1364307781079,1), (173502000,2838625898503,0), (174624575,8400719663579,0), 
  (174825000,9821118916003,0), (176023175,796811726954,1), (176526000,4786444896628,0), (176703575,9216242496704,0), (177176075,4943172445454,1), (177421775,7205068832204,1), 
  (178026575,8461378386704,1), (178574675,11351429550704,1), (179077500,4240516388503,0), (179455500,6235514393503,1), (179973275,3747521614079,1), (180578075,5003831168579,1), 
  (180778500,13218007411003,1), (180956075,12795107161079,1), (181126175,7893882332579,0), (181156500,1200840374128,1), (183330000,12672078902878,0), (184528175,7954541055704,1), 
  (186909575,9398218666079,0), (187110000,4597728869128,1), (188232575,8643354556079,0), (190134000,6545547867253,1), (190784075,5185807337954,0), (190984500,11034293378503,0), 
  (191029775,7447703724704,0), (192182675,11594064443204,0), (192685500,5999619359128,0), (192730775,471950565329,1), (194386500,964945339753,0), (196465500,11937434367253,0)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (25221897075375, 23881434206953, [
  (1530900,19186449037078,0), (3239375,16536755810054,0), (4396055,13998794834504,1), (7083635,12552690875204,1), (8607060,22707081327253,1), (10893875,21996040891304,0), 
  (12356735,24720830734079,1), (12723480,10082787870478,0), (14738135,18011975956454,1), (18370800,17985406319203,0), (19705055,24917364997004,0), (20011235,4958218739954,1), 
  (20684160,10890762062503,1), (20854260,10369097043628,0), (21432600,8595435979453,1), (22385160,5674111873753,0), (22766855,1879181954129,1), (26202875,7692713978429,0), 
  (29264675,9876428010929,1), (29563380,8881745152603,1), (30727535,12601217853704,0), (31400460,3247762948753,1), (33857375,13151999059679,1), (34156080,20018686718353,1), 
  (35014055,10614038084129,0), (36919175,15335713092179,0), (38272500,7394393261578,1), (39054960,4994734174753,0), (39803400,2699408091703,1), (41443835,20244216967454,1), 
  (42668555,16073323165379,0), (44505635,22427930999954,1), (45730355,18257037197879,0), (46887035,15719076222329,0), (52160135,2665319005829,1), (52228175,1032386179304,1), 
  (52833060,13183661796628,1), (53581500,10888335713578,0), (55289975,3216100211804,1), (56446655,678139236254,1), (58174200,22025277279328,0), (58351775,5399814244304,0), 
  (59882675,6491671260554,1), (61039355,3953710285004,0), (61236000,12635306939578,0), (62944475,8675385293054,0), (64774080,1784674546978,0), (66304980,22311586452478,1), 
  (67469135,13583889168329,1), (67835880,17616601282603,1), (68693855,9412995366254,0), (69366780,12921616112728,0), (69850535,6875034390704,0), (70598975,14134670374304,1), 
  (70897680,8226630942853,1), (71952300,4992307825828,0), (72734760,2592648739003,0), (72912335,9058748423204,1), (74265660,23119560644503,0), (81315275,21777669488054,1), 
  (82778135,24502459330829,0), (84675780,16415558564728,1), (84981960,15476561530753,0), (87064655,22515279561254,1), (87737580,7025588224978,1), (90126455,24698993593754,1), 
  (93384900,14928206673703,0), (95868360,7311897398128,1), (98087135,10199132417954,1), (103046580,10519530676978,1), (104577480,5824545507103,0), (104883660,4885548473128,1), 
  (106108380,1129560337228,0), (106414560,190563303253,0), (107340575,15117341688929,1), (108115560,20195810189878,1), (108693900,18422149125703,0), (109646460,15500825020003,0), 
  (113089955,15854951762129,1), (116151755,18038665794629,1), (116457935,23301416612954,0), (118839335,16592561835329,0), (119519735,263233570079,1), (119587775,23852197818929,1), 
  (120192660,8379490925128,0), (121723560,3684505755253,0), (125711375,2997728808554,0), (127064700,12526121237953,1), (128595600,7831136068078,1), (129555635,24235560949079,1), 
  (130236035,7906232683829,0), (131460755,3735338881754,0), (131657400,23663062803703,0), (134148335,2289234922454,0), (135195480,12812430411103,0), (136726380,8117445241228,0), 
  (137032560,7178448207253,1), (137210135,4472948954954,0), (138563460,2483463037378,0), (139115255,9194623963004,0), (142177055,11378337995504,1), (146388060,3708769244503,1), 
  (146769755,14653909044254,0), (146966400,1935108180328,0), (148497300,22462020085828,1), (148606835,21008516878829,1), (148674875,19375584052304,0), (149449860,19540695980128,1), 
  (150137735,22100373895079,1), (150980760,14845710810253,1), (155580935,17575233149954,0), (158158980,18053344089103,0), (159213600,14819020972078,0), (159391175,1796686090679,0), 
  (160173635,20850804198704,1), (160744500,10124035802203,1), (163806300,734065462453,0), (163915835,6705189965954,1), (166289760,18339653262253,1), (166297235,25218232263704,0), 
  (167045675,7255971171929,1), (170107475,9439685204429,0), (171638375,10531542220679,0), (173467980,21547286541103,0), (176835960,11218319167378,0), (178536960,6001668978628,0), 
  (179897760,1828348827628,1), (180449555,13452866326379,1), (180646200,24754919819953,1), (181598760,21833595714253,0), (182177100,20059934650078,1), (183511355,15636580358879,0), 
  (183817535,20899331177204,1), (186191460,7748640204628,0), (186573155,17820294391379,0), (192144960,14712261619378,1), (193369680,10956273483478,0), (194533835,3320433215579,1), 
  (198438660,20632552996378,0), (199017000,18858891932203,1), (199977035,24017189545829,0), (200547900,14163906762328,0), (202078800,9468921592453,0), (202188335,8779718296829,0), 
  (203787275,8238642486554,1), (205250135,10963432329329,0), (205616880,23840186275228,1), (208379975,11514213535304,0), (209536655,8976252559754,0), (212046660,4121248561753,1), 
  (212224235,7530148600454,0), (212904635,16422717410579,1), (213577560,24648160467253,1), (213747660,24126495448378,1), (215856900,17657849214328,0), (216034475,16973498616554,0), 
  (218918700,8267878874578,0), (222158075,21340926681554,1), (223620935,24065716524329,1), (225518580,13249173217603,1), (226750775,24616497730304,0), (227049480,8554188047728,1), 
  (227907455,22078536754754,1), (228580380,3859202877853,1), (230595035,20632432795454,0), (232696800,16456806496453,1), (233479260,14057147409628,0), (234337235,6486818562704,0), 
  (235868135,7578675578954,1), (243216455,7775209841879,0), (244195560,6414148295878,1), (245121575,12496884849929,0), (245420280,2658160159978,1), (246584435,15221674692704,1), 
  (247809155,11050780890629,1), (248788260,17551089861628,0), (250489260,12334439672878,1), (250870955,13234494923129,0), (251067600,10560778608703,1), (252027635,10696533947579,1), 
  (252776075,17956169931179,0), (253932755,15418208955629,1), (255837875,20139883963679,1), (257667480,15542072951728,0), (260430575,23415455012429,0), (260729280,6152102611978,0), 
  (261035460,5213105578003,0), (261587255,20877494036879,0), (262260180,1457117442103,0), (263492375,377271969554,0), (265321980,17289044177728,0), (265628160,16350047143753,0), 
  (268860060,6438411785128,0), (269438400,4664750720953,0), (270398435,23798818142579,1), (273834455,4390453091504,1), (274208675,8020271083304,0), (275671535,10745060926079,0), 
  (277569180,4951059894103,1), (280264235,14020631974829,1), (280630980,20782986629728,1), (280937160,19843989595753,1), (282468060,15149004425878,0), (283216500,12853678342828,1), 
  (286278300,3463708003078,1), (287809200,23990619908578,1), (288761760,21069295802878,0), (290871000,14600649568828,1), (291823560,11679325463128,1), (292205255,17492737286504,1), 
  (292878180,8445002346103,1), (294409080,3750017176228,0), (295939980,24276929081728,1), (296423735,17138490343454,1), (297777060,18642946877878,1), (299001780,14886958741978,0), 
  (299859755,22952022367754,0), (301696835,4084733126954,0), (302921555,25135736400254,0), (304826675,4635514332929,1), (305983355,2097553357379,1), (308670935,651449398079,1), 
  (309351335,9544018208204,1), (309419375,7911085381679,0), (312413135,11727732240704,0), (313637855,7556838438629,0), (314616960,17441904160003,1), (319209660,3356948650378,1), 
  (319958100,1061622567328,0), (320740560,23883860555878,0), (322449035,10478162544329,0), (323197475,17737798527929,0), (323972460,13972225197253,1), (324550800,12198564133078,0), 
  (327034260,4582254857503,1), (327041735,13753733593079,1), (327790175,21013369576679,1), (328088880,1347931740478,0), (330103535,15937447625579,1), (331150680,17179858476103,0), 
  (331456860,16240861442128,0), (332008655,20659122633629,0), (334212480,7789888136353,0), (337580460,22682817838003,1), (338438435,5067404441579,0), (338506475,3434471615054,0), 
  (339663155,896510639504,0), (339859800,15692506585078,0), (339969335,6159261457829,0), (341390700,10997521415203,1), (342343260,8076197309503,1), (343031135,8342975490329,0), 
  (343874160,3381212139628,0), (344255855,4172081688254,0), (349222775,11077470728804,1), (350379455,8539509753254,0), (351052380,6588845418478,0), (351358560,5649848384503,0), 
  (353067035,7093405793954,1), (353637900,23881434206953,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (42036495125625, 17734219454603, [
  (340200,6075612869978,0), (7321775,25672542960754,0), (7654500,28652789617103,1), (11396700,26517602563103,0), (12424775,20395234048879,1), (14976275,38774827155754,1), 
  (15649200,27912753194978,0), (22630775,9840616225129,0), (22963500,8453434816478,1), (27733775,4563307313254,0), (32489100,18304411451978,1), (43042775,30767875703254,1), 
  (46267200,29550538719353,1), (50697275,1833664772629,1), (53248775,20213257879504,1), (55800275,38592850986379,1), (60903275,33315542074504,0), (61576200,9351183918728,1), 
  (68557775,4381331143879,0), (68890500,31928360665853,1), (70761600,30860767138853,1), (72632700,29793173611853,1), (76545000,810435702728,1), (78416100,41779337301353,0), 
  (86070600,10661412338228,1), (87941700,9593818811228,0), (91854000,22647576027728,0), (92194200,10988969443103,0), (93725100,21579982500728,1), (96624275,38410874817004,0), 
  (99175775,14753972798254,1), (101379600,32498552663228,1), (103250700,31430959136228,1), (106830275,27856256993254,0), (107163000,2448221227103,1), (109034100,1380627700103,0), 
  (109381775,4199354974504,0), (110905200,313034173103,0), (111933275,22578948081379,1), (116688600,12299197862603,0), (119587775,35681232276379,1), (122139275,12024330257629,0), 
  (124343100,23217768025103,1), (130126500,35203931714603,0), (134896775,19849305540754,1), (137448275,38228898647629,1), (145775700,3345970329353,0), (150205775,4017378805129,1), 
  (152757275,22396971912004,0), (153090000,25923147076478,0), (153430200,14264540491853,1), (161084700,25183110654353,0), (162615600,35774123711978,1), (164486700,34706530184978,1), 
  (168066275,6565045176379,0), (170617775,24944638283254,1), (175720775,19667329371379,0), (176053500,16642362438353,0), (177924600,15574768911353,1), (180823775,14390020459504,0), 
  (183375275,32769613566379,1), (183708000,27560932600853,0), (185579100,26493339073853,1), (188478275,27492304654504,1), (191362500,38479502763353,0), (191702700,26820896178728,0), 
  (195104700,36344315709353,1), (196132775,40594588849504,1), (199017000,7361577800228,0), (201235775,35317279937629,0), (203787275,11660377918879,0), (206338775,30039971025754,0), 
  (207011700,6621541378103,1), (208890275,6383069007004,0), (210413700,16144960908728,1), (213993275,1105760095129,1), (214326000,29198718125228,1), (218068200,27063531071228,0), 
  (221647775,14208044290129,0), (222320700,28458681703103,0), (224199275,32587637397004,1), (225722700,37982101233728,0), (226750775,8930735378254,1), (229302275,27310328485129,0), 
  (234405275,22033019573254,1), (236956775,40412612680129,1), (239160600,18850339960103,0), (244611275,11478401749504,0), (244944000,30836503649603,0), (248686200,28701316595603,1), 
  (252598500,41755073812103,1), (254817275,923783925754,1), (256340700,39619886758103,1), (257368775,19303377032629,0), (259920275,37682970139504,1), (260593200,41015037389978,1), 
  (262124100,9569555321978,1), (262471775,14026068120754,1), (265023275,32405661227629,0), (267574775,8748759208879,1), (267907500,21555719011478,0), (275229275,21851043403879,0), 
  (275562000,32474289173978,1), (275902200,20815682589353,1), (277780775,40230636510754,1), (280332275,16573734492004,0), (282883775,34953327598879,0), (283216500,1356364210853,1), 
  (287986775,29676018687004,1), (290871000,12274934373353,1), (295641275,741807756379,0), (298192775,19121400863254,0), (300396600,22125911008853,1), (305847275,32223685058254,1), 
  (310950275,26946376146379,0), (313501775,3289474127629,1), (314174700,33372038276228,1), (321156275,16391758322629,0), (328810775,29494042517629,1), (329483700,13172683475603,1), 
  (331014600,23763696533228,1), (336465275,559831587004,1), (336798000,35749860222728,1), (337138200,24091253638103,1), (344452500,4631935259603,0), (346323600,3564341732603,0), 
  (349222775,8384806870129,0), (351774275,26764399977004,0), (359761500,26469075584603,1), (361632600,25401482057603,1), (364531775,34589375260129,1), (367756200,25729039162478,0), 
  (372186275,5655164329504,1), (374737775,24034757436379,0), (376941600,5202127256978,1), (378812700,4134533729978,1), (382392275,37137041631379,0), (383065200,5529684361853,0), 
  (384596100,16120697419478,1), (390046775,8202830700754,1), (394121700,25971674054978,0), (398034000,39025431271478,1), (399905100,37957837744478,1), (400252775,39684708002629,1), 
  (401776200,36890244217478,0), (407559600,6839912781353,1), (407907275,10750497072004,1), (413343000,18826076470853,0), (415214100,17758482943853,0), (418113275,195879248254,0), 
  (420664775,18575472355129,0), (420997500,29744646633353,0), (421337700,18086040048728,0), (422868600,28677053106353,0), (425767775,13298163443254,0), (428652000,40663216795853,0), 
  (428992200,29004610211228,1), (430870775,8020854531379,0), (432394200,38528029741853,0), (433422275,26400447638254,1), (435973775,2743545619504,0), (436646700,39923180373728,1), 
  (438177600,8477698305728,1), (438525275,21123138726379,0), (441076775,39502731833254,0), (443628275,15845829814504,0), (443961000,20463861995228,0), (445832100,19396268468228,0), 
  (446179775,34225422921379,1), (447703200,18328674941228,0), (451282775,28948114009504,0), (451615500,31382432157728,0), (453486600,30314838630728,0), (455357700,29247245103728,0), 
  (456385775,23670805097629,0), (461141100,41233408793228,1), (461488775,18393496185754,0), (464040275,36773089292629,1), (467264700,41560965898103,1), (468795600,10115483830103,0), 
  (474579000,22101647519603,0), (476450100,21034053992603,1), (481900775,39320755663879,0), (482233500,33020217682103,1), (482573700,21361611097478,1), (485975700,30885030628103,0), 
  (489555275,10386544733254,0), (492106775,28766137840129,0), (494658275,5109235821379,1), (497209775,23488828928254,0), (499413600,11753269354478,0), (504864275,36591113123254,0), 
  (505197000,23739433043978,0), (507068100,22671839516978,0), (509967275,31313804211379,0), (512851500,34658003206478,1), (517621775,2379593280754,1), (520173275,20759186387629,1), 
  (520506000,3540078243353,0), (525276275,15481877475754,1), (528160500,14458648405853,1), (528500700,2800041821228,1), (530031600,13391054878853,0), (532930775,28584161670754,1), 
  (535482275,4927259652004,1), (543809700,24637182146228,1), (545688275,36409136953879,0), (547211700,34160601676853,1), (550791275,31131828042004,0), (553342775,7474926023254,0), 
  (555894275,25854519130129,1), (558445775,2197617111379,1), (558778500,16096433930228,1), (560649600,15028840403228,0), (566100275,15299901306379,1), (568651775,33679494413254,0), 
  (573754775,28402185501379,0), (574087500,37933574255228,1), (578857775,23124876589504,0), (581409275,41504469696379,0), (582082200,37193537833103,1), (583613100,5748055765103,1), 
  (583960775,17847567677629,1), (589063775,12570258765754,1), (589396500,17734219454603,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (54970801318125, 40215060536506, [
  (1084775,16934275940408,0), (5103000,54969128422756,1), (11290775,26690998252283,1), (16783200,52092349594756,0), (21496775,36447720564158,1), (25465775,37188068056658,0), 
  (26989200,26629684049131,1), (30568775,14581028553533,1), (43042775,32613778192283,0), (55339200,16978725664756,0), (56133000,37597403330881,0), (62710200,19966556616631,1), 
  (69627600,3319314428131,1), (81598775,8393838794783,1), (82732775,40017253117283,1), (91804775,18150561106658,0), (92938775,49773975429158,1), (98041775,27166935926033,1), 
  (99175775,3819548930408,0), (101266200,39823734004756,1), (102060000,5471610352756,0), (104278775,36183310745408,0), (112266000,34979746125256,1), (114484775,45940033057283,1), 
  (119587775,23332993554158,0), (121678200,43869204231631,0), (135966600,30209792995006,1), (143968775,43586785670408,0), (146172600,4747127449381,1), (147937775,44327133162908,0), 
  (149461200,50902505410381,0), (154174775,53343507982283,0), (156378600,34255263221881,1), (160411775,7389081483533,0), (164380775,8129428976033,0), (170617775,17145803795408,1), 
  (171687600,23546665562506,0), (174586775,17886151287908,1), (175720775,49509565610408,0), (178555775,18626498780408,0), (178605000,6899423374006,1), (179689775,50249913102908,0), 
  (191029775,36659248419158,0), (224532000,29744431714006,1), (225616775,11698961529158,1), (226006200,52330318431631,0), (228841200,23879821934131,0), (230719775,44062723344158,0), 
  (234738000,4281766168381,0), (235822775,21455683841033,0), (240925775,53819445656033,0), (244150200,13171224274756,1), (246028775,31212406152908,1), (248232600,24974478583756,1), 
  (252265775,40228780972283,0), (255150000,8327236395256,0), (258438600,54482614356256,0), (264562200,17216694501631,0), (265356000,37835372167756,1), (286852775,15268494082283,1), 
  (295924775,48372603389783,1), (304365600,22356821378131,0), (311283000,5709579189631,1), (312367775,12174899202908,0), (314571600,51864957150631,1), (328810775,30947996334158,1), 
  (333913775,8340956831033,1), (351313200,48152643295381,0), (358294775,28594748947283,1), (361519200,22689977749756,1), (365601600,34493232058756,1), (377622000,32600057756506,1), 
  (378706775,48108193571033,0), (379096200,215143156006,0), (384943775,2153767072283,0), (388912775,2894114564783,1), (391116600,53292770171881,1), (392881775,3634462057283,0), 
  (394015775,35257876379783,0), (399118775,12650836876658,1), (400252775,44274251199158,1), (411528600,2367439080631,1), (417652200,20072320544131,1), (423549000,474264778381,1), 
  (443167200,38871858657256,0), (443911775,52418073616658,0), (455251775,38827408932908,0), (455641200,1642956177256,0), (456385775,15480021937283,0), (457455600,25212447420631,1), 
  (459220775,39567756425408,1), (465457775,48584131244783,0), (466591775,25236744249158,1), (467661600,54720583193131,0), (470950200,45905159836006,1), (471694775,2629704746033,0), 
  (477867600,29257917647506,1), (484785000,12610675459006,1), (494197200,21500133565381,0), (504403200,51008269337881,0), (520456775,43137288978533,0), (521590775,19789901982908,1), 
  (523794600,52102925987506,1), (529918200,14837006132881,1), (543136775,15955959611033,0), (547495200,47332972857256,0), (550330200,18882476359756,0), (552208775,49060068918533,0), 
  (564618600,5223065123131,0), (574824600,34731200895631,1), (576639000,3329890820881,0), (586051200,12219348927256,0), (590133600,24022603236256,0), (593032775,33116156847908,0), 
  (600339600,53530739008756,1), (603238775,42872879159783,0), (607207775,43613226652283,1), (608341775,20265839656658,1), (612310775,21006187149158,1), (614578775,29282214476033,1), 
  (618547775,30022561968533,1), (619681775,6675174972908,0), (630957600,32113543690006,0), (634990775,48795659099783,0), (637081200,49818425153506,1), (653184000,4757703842131,1), 
  (654658200,27343590559756,1), (663390000,34265839614631,0), (674680775,1228332706658,1), (675814775,32851747029158,1), (679783775,33592094521658,1), (680173200,46143128672881,1), 
  (680917775,10244707526033,1), (683008200,17692632175381,1), (683802000,38311309841506,1), (686020775,42608469341033,0), (687090600,29495886484381,0), (690379200,20680463127256,1), 
  (697296600,4033220938756,0), (700195775,53105539145408,0), (719523000,31648182409006,0), (720997200,54234069126631,1), (729729000,6185516863381,1), (733017600,52340894824381,1), 
  (734782775,28145252255408,1), (735916775,4797865259783,0), (739141200,15074974969756,1), (739935000,35693652635881,0), (741019775,37161627074783,0), (743223600,26878229278756,0), 
  (750091775,15294935064158,0), (750141000,10230987090256,1), (751225775,46918349386658,0), (757462775,963922887908,0), (760347000,39739122862756,1), (761431775,1704270380408,0), 
  (762565775,33327684702908,0), (766534775,34068032195408,1), (779965200,23165915423506,0), (787336200,26153746375381,1), (789150600,49723237618756,1), (799356600,24260572073131,0), 
  (805480200,41965453536631,0), (806274000,7613329884631,1), (812851200,44953284488506,0), (815686200,16502787991006,1), (819768600,28306042300006,0), (821533775,28621189929158,1), 
  (822667775,5273802933533,1), (826686000,11658800111506,1), (827770775,37637564748533,1), (831739775,38377912241033,0), (832873775,15030525245408,0), (834007775,46653939567908,1), 
  (836098200,20548258217881,1), (841995000,950202452131,1), (844213775,1439860561658,0), (846304200,50056393990381,1), (848182775,2180208054158,1), (849316775,33803622376658,1), 
  (852201000,30458338224631,0), (862407000,4995672679006,0), (871819200,13885130785381,0), (872613000,34503808451506,0), (873697775,54057414492908,1), (874087200,2118893851006,1), 
  (878800775,31450374989783,1), (882769775,32190722482283,1), (883903775,8843335486658,1), (886107600,225719548756,0), (889006775,41207097301658,0), (889396200,46381097509756,0), 
  (894109775,18600057798533,1), (896313600,29733855321256,1), (898078775,19340405291033,0), (904315775,28356780110408,0), (906519600,4271189775631,1), (908334000,27840681019006,1), 
  (910552775,37373154929783,1), (913387775,6490088099783,1), (920014200,24963902191006,1), (922849200,51484207011631,1), (927952200,11267473579756,1), (928746000,31886151245881,1), 
  (950242775,44776629854783,1), (952446600,27116198115631,1), (958570200,44821079579131,0), (964417775,302898341033,1), (965551775,31926312663533,1), (976147200,22346244985381,0), 
  (978982200,48866549806006,0), (980860775,19075995472283,0), (984879000,29268494040256,1), (997303775,37849092603533,1), (998373600,49961206455631,1), (1002406775,15242053100408,0), 
  (1005291000,33313964267131,0), (1008579600,24498540910006,0), (1018785600,54006676682506,0), (1021684775,3132083401658,1), (1022074200,45191253325381,0), (1035859775,13629153206033,0), 
  (1035909000,11896768948381,0), (1036993775,45252567528533,1), (1042096775,22645528025408,1), (1043230775,54268942347908,0), (1047199775,38488522283,0), (1058539775,41418625156658,1), 
  (1062508775,42158972649158,1), (1063642775,18811585653533,0), (1071630000,5233641515881,1), (1081836000,34741777288381,1), (1083310200,2356862687881,1), (1103332775,26215060578533,0), 
  (1105536600,29971824158131,1), (1108435775,3608021075408,1), (1108825200,21156400801006,0), (1111660200,47676705621631,0), (1118641775,13364743387283,1), (1119031200,50664536573506,0), 
  (1121866200,22214040076006,0), (1124878775,22381118206658,0), (1127713775,46468852694783,0), (1128847775,23121465699158,1), (1135084775,32137840518533,1), (1137175200,11505442416631,1), 
  (1140187775,9530801015408,0), (1148175000,6661454537131,1), (1157587200,15550912643506,1), (1158381000,36169590309631,0), (1171875600,1891501406881,0), (1178793000,40215060536506,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (79402268570625, 75554313382264, [
  (517775,51499202064077,1), (1701000,66273528744139,1), (2218775,72123167926577,0), (3742200,55136587178389,0), (3919775,13344865218452,1), (5443200,45855802540264,0), 
  (5620775,33968831080952,1), (7321775,54592796943452,0), (7824600,32862704046889,1), (8845200,27294233264014,1), (9022775,75216762805952,1), (10206000,19869605553514,0), 
  (10546200,18013448625889,0), (10723775,16438460097827,1), (11226600,14301134770639,1), (11907000,10588820915389,1), (12424775,37062425960327,1), (14125775,57686391822827,1), 
  (15309000,71429520209764,0), (15826775,78310357685327,0), (16329600,65861049426889,0), (17010000,62148735571639,1), (17350200,60292578644014,0), (17527775,19532054977202,0), 
  (18030600,56580264788764,0), (19051200,51011794005889,0), (19228775,40156020839702,1), (20412000,43587166295389,0), (20752200,41731009367764,1), (21432600,38018695512514,1), 
  (22630775,2001683994077,0), (23814000,25025597019139,1), (24331775,22625649856577,0), (24834600,19457126236264,0), (25855200,13888655453389,0), (26535600,10176341598139,0), 
  (27556200,4607870815264,1), (27733775,63873581581577,0), (29257200,74729354747764,1), (29434775,5095278873452,1), (29937600,71017040892514,1), (30958200,65448570109639,0), 
  (31135775,25719244735952,1), (32319000,58023942399139,0), (32659200,56167785471514,1), (32836775,46343210598452,0), (34020000,48743157761014,0), (34537775,66967176460952,0), 
  (35040600,43174686978139,0), (36238775,8188873752827,0), (37422000,30181588484764,1), (37762200,28325431557139,0), (37939775,28812839615327,0), (41341775,70060771340327,0), 
  (41844600,6051548425639,1), (42525000,2339234570389,1), (43042775,11282468632202,1), (43545600,76173032358139,1), (44226000,72460718502889,0), (44566200,70604561575264,1), 
  (44743775,31906434494702,0), (45927000,63179933864764,1), (46267200,61323776937139,1), (46444775,52530400357202,1), (46947600,57611463081889,1), (47628000,53899149226639,0), 
  (47968200,52042992299014,1), (48145775,73154366219702,0), (49846775,14376063511577,1), (51030000,35337579950389,1), (51370200,33481423022764,0), (51547775,35000029374077,1), 
  (52731000,26056795312264,1), (53071200,24200638384639,1), (53248775,55623995236577,0), (54949775,76247961099077,0), (56133000,7495226036014,0), (56473200,5639069108389,1), 
  (57834000,77616709968514,0), (58174200,75760553040889,1), (58351775,38093624253452,0), (58854600,72048239185639,0), (59535000,68335925330389,1), (60052775,58717590115952,1), 
  (60555600,62767454547514,1), (61236000,59055140692264,1), (61576200,57198983764639,0), (61753775,79341555978452,1), (62256600,53486669909389,1), (63957600,44205885271264,0), 
  (64638000,40493571416014,1), (64978200,38637414488389,1), (65155775,41187219132827,1), (66679200,29356629850264,0), (66856775,61811184995327,1), (67359600,25644315995014,0), 
  (68040000,21932002139764,0), (68557775,3032882287202,1), (69060600,16363531356889,0), (69741000,12651217501639,1), (70081200,10795060574014,1), (70258775,23656848149702,0), 
  (70761600,7082746718764,0), (71442000,3370432863514,0), (71959775,44280814012202,1), (72462600,77204230651264,1), (73483200,71635759868389,1), (73660775,64904779874702,0), 
  (74163600,67923446013139,0), (75184200,62354975230264,0), (75361775,6126477166577,0), (75864600,58642661375014,1), (77062775,26750443029077,0), (78763775,47374408891577,0), 
  (79947000,36368778243514,1), (80967600,30800307460639,1), (81988200,25231836677764,0), (82165775,9220072045952,0), (83689200,15951052039639,0), (83866775,29844037908452,0), 
  (85567775,50468003770952,1), (87268775,71091969633452,0), (88792200,67510966695889,0), (88969775,12313666925327,0), (90153000,60086338985389,0), (90670775,32937632787827,0), 
  (91173600,54517868202514,1), (91854000,50805554347264,0), (92194200,48949397419639,1), (92371775,53561598650327,0), (93555000,41524769709139,0), (94072775,74185564512827,1), 
  (94575600,35956298926264,1), (95596200,30387828143389,1), (95773775,15407261804702,0), (97474775,36031227667202,0), (98658000,13682415794764,1), (99678600,8113945011889,0), 
  (100699200,2545474229014,0), (100876775,77279159392202,1), (102577775,18500856684077,0), (103080600,68954644306264,1), (103761000,65242330451014,1), (104101200,63386173523389,1), 
  (104278775,39124822546577,0), (105802200,54105388885264,0), (105979775,59748788409077,0), (106482600,50393075030014,0), (107680775,970485700952,1), (108864000,37399976536639,1), 
  (109381775,21594451563452,1), (110905200,26263034970889,0), (111082775,42218417425952,1), (111585600,22550721115639,0), (112266000,18838407260389,1), (112606200,16982250332764,0), 
  (112783775,62842383288452,0), (113286600,13269936477514,0), (114307200,7701465694639,0), (114484775,4064080580327,0), (114987600,3989151839389,1), (115668000,276837984139,1), 
  (116008200,77822949627139,1), (116688600,74110635771889,1), (117369000,70398321916639,1), (117709200,68542164989014,0), (117886775,45312012305327,1), (118389600,64829851133764,0), 
  (119587775,65935978167827,1), (120090600,55549066495639,1), (120771000,51836752640389,1), (121288775,7157675459702,0), (124690775,48405607184702,1), (125193600,27706712581264,1), 
  (126391775,69029573047202,0), (127575000,14713614087889,0), (127915200,12857457160264,1), (128092775,10251270339077,1), (129616200,3576672522139,1), (129793775,30875236201577,1), 
  (130977000,75554313382264,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (79402268570625, 31366331171866, [
  (567000,38240986459366,1), (617400,40616561786491,0), (1084775,20911476037388,0), (3389400,12468667637116,1), (3566975,64672476195263,1), (4700975,28236803171513,1), 
  (5053775,52191157595513,1), (5330975,25639711174013,1), (5947200,73477414060741,1), (6854400,36835501378366,0), (7648200,14699111352616,0), (8492400,74340565224616,0), 
  (9689400,71208777815866,0), (11290775,10599493106138,1), (11681375,59806747952888,0), (12184200,69696353652616,0), (12424775,53566088653013,1), (12751200,76571008940116,0), 
  (12815375,23371074929138,0), (13028400,49935538953991,0), (13041000,30678865643116,0), (13091400,33054440970241,1), (13558775,17130415629263,0), (14339975,36142656752138,1), 
  (14729400,70559504816491,0), (15926400,67427717407741,0), (16430400,11781202108366,1), (16784375,54650756487263,1), (17577000,6273839372491,1), (18421200,65915293244491,1), 
  (18988200,72789948531991,0), (19052375,61181679010388,1), (19278000,26897805234991,1), (19795775,54941019710513,0), (20186375,24746005986638,0), (20576975,73953260833388,0), 
  (21029400,49897346424616,1), (21320375,67712601533513,1), (22680000,68145736959991,0), (22730400,70521312287116,1), (23524200,48384922261366,1), (23764775,6818432698013,0), 
  (23864400,4868354291491,0), (24381000,9367434251866,0), (25175975,23233581823388,1), (26926200,10230585415741,1), (27216000,43740710689366,1), (27557375,26120937044138,1), 
  (28577975,72731099893388,1), (28627200,30854551278241,0), (29144975,54513263381513,0), (29434775,62846873291138,0), (29471400,11093736579616,1), (29825375,32651859567263,1), 
  (30328200,51478517140741,0), (30605400,24843047154616,1), (30668400,7961949170866,1), (30782975,63641277902138,1), (31462200,65227827715741,0), (31526375,57400618602263,0), 
  (31916975,27205604878388,0), (32306400,45467013017116,0), (33403775,14724286278638,0), (33503400,42335225608366,0), (34814975,31139435404013,1), (35318975,76703122948388,1), 
  (35671775,21255208801763,0), (36515975,55888194439013,1), (36565200,47697456732616,1), (36805775,64221804348638,1), (37372775,46003967836763,1), (37422000,8679968723116,0), 
  (38153975,65016208959638,1), (38506775,9568294813013,1), (38606400,24804854625241,1), (39110400,48560607896491,1), (40421975,71547131482763,0), (40774775,16099217336138,0), 
  (41051975,68950039485263,0), (41101200,23292430461991,1), (41165375,65306472182888,0), (42299375,28870799159138,1), (42689975,78078054005888,0), (44743775,47378898894263,0), 
  (45020975,20827452472763,1), (45134375,17183885170388,0), (45360000,25522874177491,1), (47011775,53909821417388,0), (47061000,46146840039991,0), (47288975,27358374995888,0), 
  (48422975,70324970542763,0), (48536375,66681403240388,0), (49896000,1117847906866,0), (49946400,3493423233991,0), (50413775,24005070916763,1), (50740200,60759301778866,0), 
  (51597000,21741813769366,1), (52391975,22202383530263,1), (52441200,1980999070741,0), (52505375,18558816227888,0), (52781400,37866699671491,1), (53248775,12318156928013,1), 
  (53285400,61622452942741,1), (53575200,15730309645741,1), (53639375,61525411774763,1), (54419400,75371763517741,0), (54482400,58490665533991,0), (54773375,25089738751013,0), 
  (55276200,36354275508241,0), (55516775,18849079451138,1), (55907375,68056334297888,0), (56120400,16593460809616,1), (56297975,37861320574013,0), (57431975,1425647550263,0), 
  (57834000,17960753361241,1), (59535000,38584719223741,0), (60619775,13693087985513,1), (60719400,54709605125866,1), (63278375,69431265355388,0), (64021775,63190606055513,1), 
  (64625400,40311021551491,1), (64865975,18421323122138,1), (64915200,73821146825116,1), (64979375,14777755819763,0), (66113375,57744351366638,0), (66616200,15042844116991,1), 
  (67247375,21308678342888,1), (67460400,74684297988991,1), (68267975,67918841192138,0), (68657400,71552510580241,0), (69124775,58034614589888,0), (69174000,76051590540616,0), 
  (70308000,10398632544991,0), (70358400,12774207872116,0), (71719200,76914741704491,0), (72236975,19796254179638,1), (72740975,65359941724013,0), (73710000,51646564269991,1), 
  (73760400,54022139597116,1), (73874975,28924268700263,0), (74227775,52878623124263,1), (74264400,77777892868366,1), (74554200,31885749571366,0), (75008975,71890864247138,1), 
  (75361775,16442950100513,0), (75411000,72270530132491,0), (76595400,8993147463991,1), (76772975,32858099225888,0), (77112000,13492227424366,0), (77339975,14640262714013,0), 
  (77956200,73133681296366,0), (78296400,29617113326491,1), (78813000,34116193286866,0), (79721375,17527617934763,0), (79934400,67122177172741,0), (80111975,66734872781513,1), 
  (80855375,60494213481638,0), (81598775,54253554181763,0), (83009975,70668703307138,0), (83513975,36830122280888,1), (83866775,60784476704888,0), (84193200,69352620888241,1), 
  (84533400,25836052918366,0), (84710975,16015193771513,1), (85844975,58981789318388,0), (86234400,46460018780866,1), (86751000,50959098741241,1), (87092375,18902548992263,0), 
  (87835775,12661889692388,1), (88729200,44947594617616,0), (88969775,55628485239263,0), (89296200,51822249905116,0), (89360375,25433471515388,1), (89586000,5930106608116,1), 
  (90380975,72043634364638,1), (91628375,31964394038513,0), (92018975,1769380314638,0), (92081975,17390124829013,1), (92988000,47178038333116,1), (93038400,49553613660241,0), 
  (94349975,23921047352138,1), (94689000,67802004195616,1), (95533200,48041189496991,1), (96340775,57003416296763,0), (96440400,11399276814616,0), (96617975,30451969875263,0), 
  (98078400,48904340660866,0), (98935200,9886852651366,0), (99275400,45772553252116,0), (100069200,23636163226366,1), (100309775,8880829284263,1), (100586975,61731651433388,1), 
  (100700375,58088084131013,1), (100913400,3875348527741,0), (100926000,64020943787491,1), (101770200,44260129088866,1), (101834375,21652411107263,0), (102110400,743561118991,0), 
  (102627000,5242641079366,0), (102968375,64619006654138,1), (103358975,34423992930263,1), (103988975,31826900932763,0), (104378400,28242182268991,0), (104845775,21942674330513,1), 
  (106029000,46490572804366,1), (106546775,46691433365513,1), (106823975,20139986944013,0), (106873200,26729758105741,0), (106937375,16496419641638,0), (107163000,60239883379366,1), 
  (107730000,67114538666866,1), (107957975,63106582490888,0), (108071375,59463015188513,0), (108814775,53222355888638,1), (109948775,16786682864888,0), (110565000,22085546533741,1), 
  (111926975,14983995478388,0), (112253400,61966185707116,1), (112316400,45085087723366,0), (113110200,22948697697616,0), (113174375,54307023722888,0), (114017400,65709053585866,0), 
  (114308375,17871350699138,1), (114811200,43572663560116,0), (115088400,16937193573991,1), (115655400,23811848861491,1), (115832975,30642932522138,1), (116462975,28045840524638,0), 
  (116966975,73609528069013,1), (117319775,18161613922388,0), (118503000,38928451988116,1), (119234975,738182021513,0), (119587775,24692536445513,0), (120204000,59552417850616,0), 
  (121565975,22889849059013,0), (121955400,3149690469616,1), (122749200,60415569014491,1), (122813375,62212877303513,1), (123039000,14523425717491,1), (123089400,16899001044616,1), 
  (123556775,55972218003638,0), (123593400,40654754315866,0), (123833975,29420771582138,0), (123947375,25777204279763,1), (124450200,1637266306366,1), (124740000,35147391579991,0), 
  (125081375,68743799826638,1), (125294400,61278720178366,0), (125307000,42022046867491,1), (125584200,15386576881366,1), (126151200,22261232168866,0), (126215375,32308126802888,1), 
  (126441000,55771357442491,1), (127172975,63297545137763,1), (128192400,78770898632116,0), (128659775,50816226538013,0), (129843000,17617020596866,1), (130070975,67231375663388,0), 
  (130687200,77258474468866,1), (130977000,31366331171866,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (126109485376875, 16242551401012, [
  (4770275,8165837994191,1), (12587400,80747037572137,0), (21099875,47217923942066,1), (34877975,5290614518066,0), (50697275,78590615542316,1), (58514400,118416104632762,1), 
  (67026875,117642701490191,0), (69570900,101795614496512,1), (76885200,83039937306262,1), (80804975,75715392066191,1), (83356475,30585302061191,0), (84199500,64284260116012,1), 
  (89990375,89800347575816,1), (92194200,11523302741887,1), (99848700,38819728148137,1), (106319975,2742948146816,1), (107163000,20064050957887,1), (112953875,61957993661441,0), 
  (119587775,121173039176066,1), (122812200,120709004366887,0), (142551275,93330685261691,1), (149695475,118297815699941,1), (173331900,23424544219012,1), (188478275,37645977432941,0), 
  (195622475,62613107871191,0), (199357200,15344802298762,0), (207011700,42641227705012,1), (211441775,9803623518566,0), (222320700,97234078517512,0), (227771375,48855709466441,1), 
  (229635000,78478401327262,0), (237289500,105774826733512,1), (237629700,25717443953137,0), (244944000,6961766762887,1), (245284200,53013869359387,1), (250734875,21013355552066,1), 
  (260253000,61554617575387,1), (264512975,105195531504941,1), (267907500,88851042981637,1), (280494900,27246043775887,1), (290027975,32223087585566,0), (295803900,81838894588387,0), 
  (303295775,24543693237941,0), (312991475,4380733671191,1), (319625375,63595779185816,1), (326421900,64915110836512,0), (334076400,92211536242762,1), (337478400,48294620700262,0), 
  (344792700,29538943510012,0), (356366975,119935601224316,1), (359761500,38079691726012,1), (365552375,7911071357066,1), (372186275,67126116871691,1), (382725000,119968967944762,1), 
  (383065200,39911585164387,0), (383405400,85963687760887,0), (388515875,106178202819566,0), (395149775,39283762957316,0), (404845475,19120803390566,0), (405688500,75748758786637,0), 
  (411479375,78335848905191,1), (425257475,36408539481191,1), (433584900,68736610393387,0), (434442875,50493494990816,1), (441239400,96033035799637,0), (457406375,22651141076441,1), 
  (464040275,81866186591066,1), (467604900,7895911099012,1), (471184475,106833317029316,1), (471857400,79109252047762,1), (489888000,123790467501637,1), (497542500,24977407531012,0), 
  (498222900,117081612724012,0), (505537200,98325935533762,1), (517111475,51148609200566,0), (519662975,6018519195566,1), (532930775,124448610224816,0), (543469500,62646474591637,0), 
  (549260375,37391210795816,0), (572223875,9548856881441,1), (597731400,93606686874637,0), (601821275,40921548481691,1), (601983900,38710542446512,0), (611516975,20758588914941,1), 
  (612700200,102147435090637,0), (624784775,13079194567316,0), (642978000,39171548742262,0), (643318200,85223651338762,1), (643658400,5166268558387,0), (647748275,111346326029816,1), 
  (650632500,66467974148512,0), (657443975,91183366463066,0), (658287000,93764399554762,1), (658967400,59759119370887,0), (664077875,24288926600816,0), (687041375,122556058063316,1), 
  (693675275,55661618201066,1), (703370975,35498658634316,0), (709146900,42532042003387,0), (716638775,27819264286691,1), (723782975,52786394724941,1), (732110400,124421318222137,0), 
  (742826700,61748725489387,1), (755931875,39028996320191,1), (757795500,70289473705387,1), (765790200,17528516331262,0), (769709975,123211172273066,1), (785529275,70401687920441,0), 
  (796068000,80662115359762,1), (803722500,107958540766012,1), (804062700,27901157985637,1), (823964400,73649966966512,1), (838600475,39684110529941,1), (841151975,120663505901816,0), 
  (869891400,111319034027137,1), (888262200,75942866700637,0), (895916700,103239292106887,1), (900346775,57299403725441,0), (907490975,82266534163691,0), (910885500,111780040322887,0), 
  (923310275,29457049811066,1), (926194500,40263405758512,0), (933005975,9294090244316,0), (939639875,68509135758941,0), (962603375,40666781844566,1), (969399900,87844108177762,1), 
  (985566875,12824427930191,1), (992200775,72039473444816,0), (999344975,97006603883066,0), (1022981400,26700115267762,0), (1026043200,62840582505637,1), (1031493875,83249205478316,0), 
  (1034037900,10079625131512,1), (1041352200,117433433318137,0), (1045271975,41321896054316,1), (1047823475,122301291426191,0), (1048666500,98677756127887,1), (1049006700,18620373347512,0), 
  (1054457375,55406851563941,0), (1056661200,45916798753762,0), (1077420875,27564497649566,1), (1107018275,58937189249816,0), (1114835400,102038249389012,1), (1129981775,31094835335441,0), 
  (1139677475,10931875768691,1), (1148855400,41197550094637,0), (1152945275,3252481421066,1), (1160089475,28219611859316,0), (1163484000,3686195714137,1), (1163824200,49738298310637,1), 
  (1171478700,77034723716887,1), (1183052975,377257944941,0), (1186447500,85575471932887,0), (1187127900,51570191749012,1), (1194102000,112871897339137,1), (1201756500,14058837368512,1), 
  (1202096700,60110939965012,1), (1209751200,87407365371262,0), (1221835775,45834905054816,0), (1228979975,70802035493066,1), (1231531475,25671945488066,0), (1237307400,34343114381512,0), 
  (1238165375,84886991002691,0), (1244961900,61639539787762,1), (1254494975,123939076950566,0), (1260270900,116232390600262,0), (1261128875,57044637088316,0), (1267762775,116259682602941,0), 
  (1275579900,44715756035887,0), (1278981900,798840493387,1), (1284092375,29202283173941,1), (1286296200,108152648680012,0), (1290888900,99308606848387,0), (1301945400,82688116712137,0), 
  (1309259700,63932439521887,0), (1320833975,85542105212441,1), (1324228500,72473187737887,1), (1324568700,118525290334387,0), (1330019375,99627060722066,0), (1331883000,99769613144137,0), 
  (1332223200,19712230363762,1), (1347192000,28252978579762,0), (1352982875,71784706807691,0), (1354846500,55549403986012,1), (1389724475,2015043469316,1), (1398051900,103130106405262,1), 
  (1405543775,75315044493566,1), (1405706400,4317046434637,1), (1415239475,55152084926816,1), (1428507275,47472690579191,0), (1428669900,86206322653387,0), (1432071900,42289407110887,0), 
  (1438202975,27309731012441,0), (1447040700,50830155326887,1), (1451470775,19630336664816,1), (1454355000,32074478136637,0), (1462009500,59370903542887,0), (1462689900,25365623359012,1), 
  (1467800375,58682422612691,0), (1474434275,117897468127316,1), (1481578475,16755113188691,0), (1484129975,97734508560566,1), (1497397775,90055114212941,1), (1504541975,115022244651191,0), 
  (1505214900,106951605962137,1), (1513727375,2997714783941,1), (1535832900,90027822210262,1), (1543324775,34370406384191,0), (1550468975,59337536822441,1), (1554543900,100703757480262,0), 
  (1558796400,45807613052137,0), (1562198400,1890697509637,1), (1566288275,6528052469816,0), (1566450900,73104038458387,1), (1569172500,63192403099762,0), (1569512700,109244505696262,1), 
  (1577167200,10431445725637,1), (1582617875,45580138417691,1), (1585161900,83779973728387,1), (1589251775,104795183932316,1), (1592816400,111076399134637,0), (1596395975,3652828993691,1), 
  (1599790500,46268619347887,0), (1600470900,12263339164012,0), (1605581375,17737784503316,0), (1607785200,119617147350637,1), (1622754000,2048410189762,1), (1628544875,116004915965816,0), 
  (1635178775,49110476103566,1), (1658142275,21268122189191,0), (1665959400,49629112609012,0), (1674471875,60320208137066,1), (1696577400,32705328857137,1), (1697435375,32477854222691,1), 
  (1706953500,50090118904762,0), (1707293700,96142221501262,1), (1711213475,116660030175566,0), (1713764975,71529940170566,1), (1715288400,43381264127137,1), (1722942900,70677689533387,0), 
  (1727032775,63850545822941,0), (1729917000,5869909746637,0), (1730257200,51922012343137,1), (1736728475,43687586256191,1), (1745906400,26457480375262,1), (1749996275,36008191908566,0), 
  (1757140475,60975322346816,0), (1768189500,16242551401012,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (126109485376875, 71962512193504, [
  (35388275,112735960427147,1), (38782800,10127009839879,0), (40151075,66198588045647,1), (45927000,88340367437254,0), (58521875,48838061487272,1), (88969775,93628462642772,1), 
  (91854000,104718222681004,0), (97467300,31054269318004,0), (104278775,16106614489022,1), (111245400,10745728815754,0), (112103375,29730563702897,1), (119587775,64694251712147,0), 
  (121458875,10380431026022,0), (130636800,42882720327379,0), (134208900,18934656437629,1), (143394300,47432124561754,0), (152076875,107555705472272,1), (153600300,51071647949254,0), 
  (173169275,45586753927772,1), (180135900,35312511681379,0), (183708000,11364447791629,1), (196132775,55413467074022,0), (199527300,67449503193004,0), (200895575,8876094692522,1), 
  (206671500,19553375413504,0), (229635000,27742303035379,1), (249714275,36305969289647,1), (252598500,35931230657254,0), (254477075,115878082285022,1), (257368775,123654530589647,0), 
  (262131575,77117158208147,0), (274548875,117928347126647,0), (281175300,96565690293004,1), (288156875,20995707572897,0), (294953400,76257149790754,1), (305166875,88994136196022,0), 
  (317916900,84446077412629,1), (321489000,60498013522879,1), (326259275,27025184651522,1), (327102300,112943545536754,1), (331022075,106597297646897,1), (333913775,114373745951522,0), 
  (340880400,92635005034504,1), (344452500,68686941144754,1), (357047375,50475847011647,0), (363843900,100823932656379,1), (374057375,118474275634772,0), (386807400,109012860278254,0), 
  (407567075,97316513008772,1), (409770900,117201787900129,1), (410458775,105092961313397,0), (410628875,31368349227272,1), (413343000,93253724010379,1), (415221575,58555588931897,0), 
  (418283375,118716910527272,0), (418956300,19589770647379,1), (422876075,19794664855022,0), (425767775,27571113159647,1), (427638875,99366777850397,0), (432734400,125390715522004,0), 
  (433592375,41195062373522,0), (435293375,60605853773522,1), (436306500,101442651632254,0), (441919800,27778698269254,1), (450602375,109193490996647,1), (455697900,7470157767004,0), 
  (464883300,35967625891129,0), (482233500,117820506876004,1), (487003775,95812176675272,0), (487173875,22087564589147,1), (491766575,49274804293772,0), (502482875,70675201812272,1), 
  (505197000,126009434497879,0), (517791875,119262839035397,0), (528160500,8088876742879,0), (566943300,72362859766129,0), (570515400,48414795876379,0), (571373375,100155341251022,1), 
  (574087500,24466731986629,0), (579700800,76912264000504,1), (583620575,88581656878772,0), (589906800,80551787388004,0), (611346875,51870997643522,1), (624784775,28662970175897,1), 
  (625627800,93290119244254,1), (644856575,30713235017522,0), (655402775,125838244622147,1), (658797300,105118570253629,0), (663227375,13352708459147,0), (681760800,113307497875504,0), 
  (685332900,89359433985754,0), (688905000,65411370096004,0), (704724300,121496425497379,1), (717481800,126045829731754,0), (721401575,21432450379397,1), (729056075,108781011679397,1), 
  (732117875,42832847897897,1), (734832000,81789225339754,0), (736710575,70020087602522,1), (739772375,4071923821022,1), (740445300,8125271976754,0), (741473375,23482715221022,1), 
  (744365075,31259163525647,1), (749127875,110831276521022,1), (750651300,11764795364254,0), (754223400,113926216851379,0), (756782375,72070352444147,0), (757795500,89978152961629,0), 
  (786372300,24503127220504,1), (793183775,58689038122772,1), (797946575,12151665741272,0), (801008375,72312987336647,1), (805601075,99500227041272,0), (808492775,107276675345897,0), 
  (808662875,33552063259772,0), (813255575,60739302964397,0), (823971875,82139700482897,1), (842505300,44520505851754,1), (846077400,20572441962004,1), (862074275,88169177561522,1), 
  (874491575,2870881103147,1), (882146075,90219442403147,0), (886908875,43682070021647,1), (889800575,51458518326272,0), (895576500,13002233316004,0), (900516875,72858915844772,0), 
  (901189800,65447765329879,0), (902217875,92269707244772,0), (914967900,45139224827629,1), (918540000,21191160937879,1), (930964775,117649317000272,1), (937931400,53328152449504,1), 
  (941503500,29380088559754,1), (946443875,92512342137272,1), (947116800,81825620573629,0), (953928275,1366544769647,0), (958691075,80938657765022,1), (961752875,14990493983522,1), 
  (964467000,37569016181629,1), (1003249800,101842999204879,1), (1006821900,77894935315129,1), (1007509775,108368532362147,0), (1010394000,53946871425379,0), (1022818775,30846684208397,1), 
  (1022988875,83231557499147,0), (1026213300,110031926826754,0), (1027581575,110418797203772,1), (1029785400,86083862937004,0), (1033357500,62135799047254,0), (1039998875,25120500745397,1), 
  (1042890575,32896949050022,0), (1050545075,120245510350022,0), (1052748900,94272790558879,0), (1053606875,54297346568522,0), (1061934300,122770258683004,0), (1072140300,300296693629,0), 
  (1075712400,102461718180754,0), (1091709275,60326823647147,1), (1098675900,110650645802629,1), (1099363775,21565899570272,1), (1099533875,73950772861022,1), (1107861300,13038628549879,0), 
  (1118067300,16678151937379,1), (1119435575,23616164411897,1), (1121639400,118839573424504,0), (1125211500,94891509534754,0), (1127090075,110964725711897,0), (1130151875,45016561930397,1), 
  (1153788300,29416483793629,1), (1167566400,9107943291379,1), (1171138500,111269364778504,0), (1183563275,99633676232147,1), (1183733375,25909064146022,1), (1188326075,53096303850647,1), 
  (1190529900,17296870913254,1), (1194102000,119458292400379,1), (1195980575,14335379773772,0), (1200743375,93907492769147,0), (1211289575,62923016996897,1), (1213493400,25485798535129,1), 
  (1217065500,1537734645379,1), (1236456900,33674726157004,1), (1237144775,80526178447772,1), (1240029000,9726662267254,0), (1245642300,62172194281129,1), (1252453775,3004330294022,1), 
  (1260108275,90352891594022,0), (1267932875,103976840807897,1), (1268605800,70361121903004,0), (1277288375,84626708131022,0), (1282383900,50052581400754,0), (1291569300,78550049524879,0), 
  (1301775300,82189572912379,0), (1305347400,58241509022629,0), (1308919500,34293445132879,0), (1333761575,73295658651272,0), (1344307775,42311182879022,1), (1344477875,94696056169772,1), 
  (1351274400,74619364266379,1), (1356725075,83122371797522,0), (1364379575,44361447720647,1), (1377810000,58860227998504,1), (1397201400,90997219510129,0), (1405543775,110552246394647,1), 
  (1438032875,27304214777897,0), (1443128400,107375074753879,0), (1446700500,83427010864129,0), (1452313800,9763057501129,0), (1462519800,13402580888629,0), (1482088775,101271461756522,1), 
  (1492627500,99804866107879,0), (1494506075,15973165298147,1), (1505222375,37373562816647,1), (1509815075,64560802521272,1), (1517469575,25799878444397,1), (1522232375,105371991439772,1), 
  (1529886875,66611067362897,0), (1534982400,14021299864504,1), (1538554500,116182721351629,0), (1544167800,42518767988629,1), (1550979275,4642115818397,0), (1558633775,91990677118397,1), 
  (1561518000,124371648973504,1), (1589421875,115441339478522,0), (1590094800,58896623232379,1), (1598777375,96091206801647,0), (1642833275,43948968403397,1), (1643003375,96333841694147,0), 
  (1646227800,78914001863629,0), (1647596075,123521081398772,0), (1649799900,54965937973879,0), (1650487775,5188044326522,1), (1665966875,106160554840397,1), (1681948800,91652333719879,0), 
  (1699299000,47395729327879,0), (1711723775,73429107842147,0), (1718690400,79532720839504,0), (1719378275,34668183765272,1), (1727032775,122016745065272,1), (1727875800,108030188963629,1), 
  (1738081800,111669712351129,0), (1745226000,63773584571629,1), (1750166375,58118846125397,0), (1750839300,116219116585504,0), (1751867375,77529637525397,0), (1759521875,38768713448522,1), 
  (1761045300,119858639973004,0), (1768189500,71962512193504,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (126109485376875, 13905640999142, [
  (2729075,40665917593156,1), (11056500,45994105532267,1), (15309000,116540200526642,0), (16507175,70801171241656,1), (18711000,97311385296017,0), (26365500,22519179682892,1), 
  (39470675,78990098863531,0), (48656075,57043772836906,0), (50697275,66178976539531,0), (61236000,46115422978517,0), (62434175,87179026485406,0), (94583075,73421628080656,0), 
  (96624275,82556831783281,0), (97134575,116368004053156,0), (98658000,86817426195392,0), (107163000,101800130807267,0), (108361175,103556881729156,0), (110565000,82571315576642,1), 
  (118219500,7779109963517,1), (119587775,90745759405156,0), (120098075,124556931675031,1), (131324675,111745809351031,0), (133528500,110413669491017,1), (137781000,54850279108517,0), 
  (148837500,86938743641642,0), (154288175,119934736972906,1), (165514775,107123614648906,1), (177251675,2014179217906,1), (186437075,106177338568156,1), (187110000,91306171706642,1), 
  (188988575,23014229163781,1), (209400575,114366266190031,1), (211441775,123501469892656,1), (211952075,31203156785656,0), (217728000,44356320007892,1), (223178675,18392034461656,0), 
  (232364075,122555193811906,0), (233037000,20881394158517,1), (234915575,39392084407531,0), (244944000,16635283539767,0), (246142175,26580962083531,0), (248346000,123515953686017,1), 
  (251748000,104287138455392,1), (278964000,76566101987267,0), (280842575,55769939651281,1), (292069175,42958817327281,0), (294273000,53091176137892,1), (303295775,30147695003281,1), 
  (306180000,48845065519142,0), (309582000,29616250288517,0), (312984000,10387435057892,1), (321489000,25370139669767,1), (326259275,38336622625156,0), (336798000,1895213820392,0), 
  (337996175,59336672571031,0), (340200000,108775883966642,0), (349222775,46525550247031,0), (372186275,54714477868906,1), (372696575,88525650138781,0), (383923175,75714527814781,1), 
  (386127000,38351106418517,0), (393108575,53768201788156,1), (404838000,121756850715392,1), (420147000,98281924866017,1), (432054000,94035814247267,1), (441076775,79281260734531,1), 
  (447363000,70560888397892,1), (462672000,47085962548517,0), (464040275,87470188356406,1), (475777175,108470238302281,0), (484962575,86523912275656,1), (493290000,136110849767,1), 
  (508599000,102770670377267,1), (520506000,98524559758517,1), (530889575,102901767519406,0), (532930775,112036971222031,0), (533441075,19738658115031,1), (542619000,36592003447892,1), 
  (555894275,120225898843906,1), (556404575,27927585736906,0), (566433000,28099782210392,1), (569835000,8870966979767,1), (573237000,115751637126017,0), (581742000,4624856361017,0), 
  (585144000,111505526507267,1), (590594675,23305391034781,0), (600453000,88030600657892,0), (601821275,10494268710781,1), (602331575,44305440980656,1), (603855000,68801785427267,0), 
  (615762000,64555674808517,1), (622743575,9547992630031,1), (624784775,18683196332656,1), (647748275,26872123954531,1), (648258575,60683296224406,0), (658287000,13359712491017,0), 
  (659485175,47872173900406,0), (661689000,120240382637267,0), (668670575,25925847873781,1), (673596000,115994272018517,0), (691634075,34114775495656,0), (693675275,43249979198281,0), 
  (695709000,54061715707892,0), (704214000,69044420319767,0), (707616000,49815605089142,1), (722925000,26340679239767,0), (726327000,7111864009142,0), (734832000,22094568621017,1), 
  (750141000,124729128148517,1), (753543000,105500312917892,1), (765450000,101254202299142,1), (768852000,82025387068517,0), (780759000,77779276449767,1), (784161000,58550461219142,0), 
  (806451575,75059413605031,0), (808492775,84194617307656,0), (820229675,105194667253531,0), (830088000,114235169047892,0), (831966575,85231822531,0), (841995000,109989058429142,1), 
  (843193175,113383594875406,1), (852378575,91437268848781,1), (854419775,100572472551406,1), (860706000,67285317349142,0), (876015000,43810391499767,1), (877383275,108761400173281,0), 
  (887922000,39564280881017,0), (889120175,3651964742281,0), (902380500,52423930183517,1), (903231000,16089355031642,0), (906633000,122970025177892,1), (921942000,99495099328517,0), 
  (932998500,5474078484767,1), (933849000,95248988709767,0), (937251000,76020173479142,1), (952560000,52545247629767,0), (964467000,48299137011017,0), (979776000,24824211161642,0), 
  (983178000,5595395931017,0), (990159575,14461349203156,0), (992711075,57407725175656,1), (994234500,37683860464142,1), (995085000,1349285312267,1), (1003937675,44596602851656,1), 
  (1015164275,31785480527656,1), (1025703000,80508918990392,0), (1026901175,52785530473531,0), (1036086575,30839204446906,0), (1038127775,39974408149531,1), (1044414000,37805177910392,0), 
  (1049864675,60974458095406,0), (1061091275,48163335771406,1), (1071630000,10084141442267,0), (1072828175,69163385717281,1), (1084054775,56352263393281,0), (1086939000,112718700969767,0), 
  (1090341000,93489885739142,1), (1095791675,77352313339156,1), (1102248000,89243775120392,1), (1118755175,85541240961031,1), (1127940575,63594914934406,1), (1129981775,72730118637031,0), 
  (1136268000,23065108191017,0), (1141718675,93730168582906,0), (1150904075,71783842556281,0), (1151577000,125699667718517,0), (1152945275,80919046258906,1), (1164682175,101919096204781,0), 
  (1173867575,79972770178156,0), (1176419075,122919146150656,0), (1177942500,8203721025392,1), (1182195000,78749816019767,0), (1197504000,55274890170392,1), (1209411000,51028779551642,0), 
  (1212813000,31799964321017,0), (1223869500,63888428854142,1), (1243431000,110959597999142,1), (1244799275,113674756746406,0), (1255338000,106713487380392,1), (1258740000,87484672149767,1), 
  (1268273075,29565371261281,0), (1279499675,16754248937281,0), (1288685075,120917408287531,0), (1290726275,3943126613281,0), (1291236575,37754298883156,0), (1300414500,72623284984142,0), 
  (1313689775,12132054235156,1), (1315723500,49148359134767,0), (1334612075,11185778154406,1), (1336653275,20320981857031,0), (1337163575,54132154126906,0), (1347192000,91973417661017,1), 
  (1359616775,28509909478906,1), (1365903000,49269676581017,0), (1373557500,100586956344767,0), (1376959500,81358141114142,1), (1394317175,57698887046656,0), (1404175500,53637104646017,1), 
  (1408428000,124183199640392,0), (1426466075,43941488641906,1), (1427139000,81479458560392,1), (1428507275,53076692344531,0), (1429017575,86887864614406,1), (1434793500,6687252947267,1), 
  (1449429575,52130416263781,0), (1451981075,95076792236281,1), (1457757000,34529606861642,1), (1463207675,82265669912281,0), (1495356575,68508271507531,1), (1497397775,77643475210156,1), 
  (1497908075,111454647480031,1), (1503684000,90214314690392,0), (1515591000,85968204071642,1), (1530049500,98827853374142,0), (1545358500,75352927524767,1), (1555061675,115021380399781,1), 
  (1566288275,102210258075781,0), (1575976500,28403075826017,1), (1576827000,118177986051017,0), (1580229000,98949170820392,1), (1592136000,94703060201642,0), (1610174075,109452909616906,0), 
  (1612215275,118588113319531,1), (1623952175,13478677888531,1), (1633810500,79841673036017,0), (1638063000,24278282653517,1), (1646915675,21667605510406,0), (1656101075,125830764860656,0), 
  (1658142275,8856483186406,0), (1672083000,84209101101017,0), (1681105775,17045410808281,0), (1695046500,112051455015392,0), (1710355500,88576529166017,1), (1715806175,46234388376031,1), 
  (1729066500,45872788086017,1), (1738769675,54423315997906,0), (1756282500,18151751617892,0), (1759684500,125032421764142,0), (1761733175,62612243619781,0), (1768189500,13905640999142,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (2143861251406875, 638565431704001, [
  (12764975,209223457940443,1), (30618000,1130447017524626,0), (45586800,179888430922001,1), (75864600,547201262933126,1), (79266600,1792888801028126,0), (89650175,1097497667638318,1), 
  (101557175,1263520592831443,1), (109884600,140909135441876,0), (119587775,1576179915306943,1), (122472000,462230523579626,0), (134896775,870840282809443,0), (135236975,998090152181068,1), 
  (162793175,586023314248318,0), (180823775,898682636723818,0), (196132775,193343004226318,1), (196472975,320592873597943,1), (201738600,1616553892903751,0), (211781975,1759114492507318,1), 
  (212122175,1886364361878943,1), (214326000,1937875281041501,1), (232356600,2108435478724376,0), (239338175,1347047654574568,0), (257708975,1786956846421693,0), (259572600,1354629526450001,1), 
  (273017975,1081617213924193,1), (275562000,777777201275876,0), (285265175,1374890008488943,1), (290190600,1846511112270626,0), (318604775,982209698466943,1), (321148800,319100200493876,1), 
  (334253975,404119935341068,0), (334594175,531369804712693,0), (346501175,697392729905818,0), (351766800,810981786314501,0), (364531775,1010052052381318,0), (382384800,1302863372135126,0), 
  (441076775,1771076392707568,0), (484282175,780919791648943,1), (489888000,2077087050613376,1), (502312775,1093579114124443,1), (502993175,1348078852867693,1), (535134600,1493841296021876,1), 
  (538536600,595667582710001,1), (548239775,1121421468038818,1), (563548775,416081835541318,0), (564229175,670581574284568,1), (596370600,333743216256251,0), (606754175,1569786485889568,0), 
  (612360000,1900752142489001,1), (642978000,248772476902751,0), (657606600,1317506387897501,1), (670711775,1910288162279443,0), (673596000,740654062723376,1), (686020775,1204948529781943,0), 
  (686701175,1459448268525193,1), (702010175,754108636027693,0), (703873800,1107966894734501,1), (713917175,920131561220818,0), (747596975,654701120570443,1), (765109800,2091730066375751,0), 
  (775153175,242634282637693,1), (790462175,1681155901547068,1), (824482175,1542975330268318,1), (826345800,931631986610126,1), (841314600,2124934651414376,0), (844716600,1226760938102501,0), 
  (869728775,1316317945439443,0), (902550600,964836571648751,0), (930964775,638820666856318,1), (936570600,558544444157501,1), (967188600,1050426029978126,1), (977231975,793912890142318,0), 
  (992200775,2105184639680068,0), (1028424600,2034189201619376,0), (1041012000,211649338350251,0), (1053776975,1554937230468568,1), (1096642175,437530760038318,1), (1099363775,1455529715011318,1), 
  (1099703975,1582779584382943,0), (1132866000,1687294095812126,0), (1142569175,465373113952693,0), (1150896600,1857854293495001,0), (1163484000,35314430225876,1), (1181514600,205874627908751,1), 
  (1203805175,1931737086776443,0), (1222175975,227785027216693,0), (1224379800,894508848057626,0), (1254657600,1261821680068751,0), (1298720975,988809367542943,1), (1299061175,1116059236914568,0), 
  (1315893600,101723600303126,0), (1316574000,350861107922126,0), (1344307775,889401852085693,1), (1346851800,718173939933251,1), (1347192000,842742693742751,0), (1359956975,311312088959818,0), 
  (1377469800,1210055525753876,1), (1387513175,2043106502433943,0), (1395840600,1505184477246251,1), (1405543775,211904573502568,0), (1408428000,1826505865384001,0), (1420852775,1650426192411943,0), 
  (1421192975,1777676061783568,1), (1421533175,1904925931155193,1), (1438365600,2069249943585626,0), (1448749175,1365609223850818,0), (1464058175,660269591353318,1), (1466779775,1678268546326318,1), 
  (1469323800,541839031808876,1), (1469664000,666407785618376,1), (1482428975,1100178783200443,1), (1500282000,1158289371439001,0), (1518312600,1328849569121876,0), (1528696175,1255271006486443,0), 
  (1530559800,1525602203450126,0), (1530900000,1650170957259626,1), (1561518000,2142052543080251,1), (1579548600,168751489356251,1), (1604560775,1761795608069443,0), (1651168175,2044137700727068,1), 
  (1666136975,1211548198857943,1), (1671402600,1644396246818126,0), (1683990000,1965717634955876,1), (1714267800,189169215560126,0), (1775844000,1297501141010876,0), (1805781600,1540245219212501,1), 
  (1806462000,1789382726831501,1), (1824492600,1959942924514376,1), (1850185175,1450167483887068,1), (1867357800,504715893256376,1), (1867698000,629284647065876,0), (1892710175,205511144085193,0), 
  (1896112175,1478009837801443,0), (1897635600,872028725267501,0), (1911080975,645420335932318,1), (1928593800,1488479064897626,1), (1928934000,1613047818707126,1), (1953946175,1671875116908943,0), 
  (1959211800,1980360650718251,0), (1959552000,2104929404527751,1), (1971976775,1984534439384443,0), (1989829800,328380985132001,1), (1990170000,452949738941501,0), (2008200600,623509936624376,1), 
  (2018243975,2139626662670443,0), (2033552975,1434287030172943,1), (2050725600,1187575402963751,1), (2051065800,1312144156773251,0), (2051406000,1436712910582751,1), (2061109175,1022220192240193,1), 
  (2081343600,1679456988784376,0), (2081683800,1804025742593876,1), (2112301800,152046077007626,0), (2143260000,768496416637751,0), (2173878000,1260378002458376,0), (2201611775,2123746208956318,0), 
  (2203815600,1503122080660001,0), (2204496000,1752259588279001,1), (2216920775,1418406576458818,1), (2222526600,1922819785961876,1), (2253144600,270840120375626,1), (2263187975,1573498799744818,1), 
  (2321362175,1894613948223943,0), (2324423975,896001521161693,0), (2339732975,190661888664193,1), (2357245800,1943237512165751,0), (2382598175,1217116669640818,0), (2385319775,91254373206943,1), 
  (2418822000,907708186209626,1), (2436852600,1078268383892501,1), (2443834175,539619391057693,0), (2446555775,1557618346030693,1), (2462204975,979528582904818,0), (2462545175,1106778452276443,0), 
  (2467470600,1570149969713126,1), (2498088600,2062031555533751,1), (2508131975,1007370936819193,1), (2509995600,2134215436052501,0), (2510335800,114922938455126,0), (2510676000,239491692264626,0), 
  (2523440975,302031304321693,0), (2540613600,482235770466251,0), (2601849600,1465998942107501,1), (2630603975,1796237631059818,1), (2630944175,1923487500431443,1), (2632807800,2082449281737626,1), 
  (2645572775,963648129190693,0), (2645912975,1090897998562318,1), (2663425800,430469616151376,0), (2673469175,678831160629568,1), (2694043800,922351201972001,0), (2694384000,1046919955781501,0), 
  (2707148975,413400719979193,1), (2707489175,540650589350818,1), (2724661800,1414232787792626,1), (2752735775,313993204521943,0), (2758341600,883371906491876,1), (2768384975,1879764692802943,0), 
  (2788959600,1375253492312501,0), (2813971775,1780357177345693,1), (2814652175,2034856916088943,1), (2816515800,746016293847626,0), (2816856000,870585047657126,1), (2829620975,1202267414219818,0), 
  (2857177175,790200576287068,0), (2880813600,707036998367501,0), (2890516775,397520266265068,1), (2908029600,2097092297500001,1), (2918413175,112703297703943,1), (2936443775,425362620179443,1), 
  (2938987800,569681385723251,0), (2951752775,1863884239088818,0), (2952092975,1991134108460443,1), (2964340175,140545651618318,1), (2969265600,936994217734376,0), (2972667600,38820504422501,0), 
  (2998019975,2018976462374818,1), (3000223800,1553444557364501,1), (3025576175,1606909624442068,0), (3031182000,26033645587751,1), (3040885175,901569991944568,1), (3058915775,1214229314420068,0), 
  (3074905175,763389420665818,0), (3095139600,2006346847705001,0), (3120151775,536732035836943,1), (3120832175,791231774580193,1), (3125757600,354367182118751,0), (3135460775,1975253654746318,1), 
  (3136141175,85892142082693,1), (3153313800,1868991235060751,0), (3153654000,1993559988870251,0), (3181387775,2003096008660693,0), (3182068175,113734495997068,1), (3183591600,92442815665001,1), 
  (3184272000,341580323284001,1), (3186993600,1338130353760001,0), (3197036975,1425006245534818,0), (3209284175,1718279040099568,1), (3214549800,708893155295126,1), (3217611600,1830011939580626,0), 
  (3242623775,1325598730077568,0), (3245167800,1200774741115751,0), (3276126000,1817225080745876,0), (3285829175,335442129018943,0), (3304199975,775351320866068,1), (3306403800,40676661350126,1), 
  (3337021800,532558247170751,0), (3347065175,1801806101842693,1), (3367639800,1024439832991376,0), (3392992175,1829648455757068,1), (3398257800,1516321418812001,0), (3401319600,493578951690626,0), 
  (3426671975,1564218015106693,0), (3427012175,1691467884478318,0), (3431937600,985460537511251,1), (3459493800,356223339046376,0), (3487567775,759470867151943,1), (3487907975,886720736523568,0), 
  (3489771600,723536171057501,1), (3536379000,638565431704001,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (2143861251406875, 1, [
  (119587775,1674741318363068,1), (150205775,22761652776818,0), (205998575,1490775542869568,1), (236616575,1982657128690193,1), (242059775,1498406410238693,0), (273358175,857826030549443,0), 
  (274038575,1869225316446443,1), (328470575,1314440634745193,1), (333913775,830189916293693,0), (334594175,1841589202190693,0), (335274575,709127236680818,0), (395149775,1813953087934943,1), 
  (395830175,681491122425068,1), (420324575,646224140800193,1), (457746575,532792328556443,1), (542796575,469889232675818,0), (573414575,961770818496443,1), (609475775,969401685865568,1), 
  (634650575,1945533990137693,0), (665268575,293554324551443,0), (731947775,793066777741193,1), (762565775,1284948363561818,0), (793183775,1776829949382443,0), (793864175,644367983872568,1), 
  (825162575,3787604183318,0), (848976575,1100982588068318,1), (879594575,1592864173888943,1), (916336175,468033075748193,0), (917016575,1479432361645193,1), (946954175,959914661568818,0), 
  (1038808175,291698167623818,0), (1063302575,256431185998943,1), (1070106575,1794979039341443,0), (1093920575,748312771819568,1), (1100044175,1275461339265068,1), (1100724575,142999373755193,1), 
  (1160599775,1247825225009318,0), (1185774575,80096277874568,1), (1216392575,571977863695193,1), (1223196575,2110525717037693,0), (1252453775,579608731064318,1), (1283071775,1071490316884943,0), 
  (1283752175,2082889602781943,1), (1436161775,1387036994581193,0), (1436842175,254575029071318,1), (1466779775,1878918580401818,1), (1498078175,1238338200712568,0), (1522572575,1203071219087693,1), 
  (1528015775,718820500636193,0), (1528696175,1730219786533193,0), (1529376575,597757821023318,1), (1559314175,78240120946943,1), (1559994575,1089639406843943,1), (1589251775,1702583672277443,1), 
  (1619869775,50604006691193,1), (1620550175,1062003292588193,1), (1621230575,2073402578485193,0), (1650487775,542485592511818,0), (1651168175,1553884878408818,0), (1681105775,1034367178332443,1), 
  (1681786175,2045766464229443,0), (1803577775,858032270208068,1), (1828752575,1834164574480193,0), (1895431775,189815776263068,1), (1920606575,1165948080535193,1), (1926049775,681697362083693,1), 
  (1926730175,1693096647980693,1), (1927410575,560634682470818,0), (1951224575,1657829666355818,0), (1987285775,1665460533724943,1), (1988646575,1544397854112068,1), (2012460575,497731586590193,0), 
  (2048521775,505362453959318,0), (2079139775,997244039779943,0), (2079820175,2008643325676943,0), (2109757775,1489125625600568,1), (2134932575,321396678465818,0), (2165550575,813278264286443,1), 
  (2170993775,329027545834943,0), (2202292175,1832308417552568,1), (2202972575,699846452042693,0), (2232910175,180328751966318,1), (2262847775,1804672303296818,0), (2263528175,672210337786943,1), 
  (2293465775,152692637710568,1), (2294146175,1164091923607568,0), (2324083775,644574223531193,1), (2379876575,2112588113623943,1), (2386000175,495875429662568,0), (2502348575,1936253205499568,0), 
  (2508472175,319540521538193,0), (2509152575,1330939807435193,1), (2538409775,1943884072868693,1), (2563584575,776155125733943,1), (2569708175,1303303693179443,1), (2630263775,1275667578923693,0), 
  (2631624575,1154604899310818,1), (2655438575,107938631788943,1), (2722798175,1618850370875693,1), (2784034175,458752291110068,0), (2808528575,423485309485193,0), (2813971775,2083095842440568,1), 
  (2814652175,950633876930693,1), (2815332575,1962033162827693,0), (2845950575,310053497241443,1), (2875888175,1934397048571943,0), (2906506175,282417382985693,0), (2936443775,1906760934316193,0), 
  (2937124175,774298968806318,0), (2967742175,1266180554626943,0), (2992236575,1230913573002068,0), (3028978175,106082474861318,0), (3090894575,2101244932399568,0), (3150769775,1062209532246818,0), 
  (3151450175,2073608818143818,1), (3152130575,941146852633943,0), (3206562575,386362170932693,0), (3213366575,1924910024275193,0), (3237180575,878243756753318,1), (3273241775,885874624122443,0), 
  (3303859775,1377756209943068,0), (3395713775,709539715998068,0), (3397074575,588477036385193,1), (3420888575,1685672020270193,0), (3427012175,68959336308818,1), (3451506575,33692354683943,0), 
  (3457630175,560840922129443,0), (3458310575,1572240208026443,1), (3482124575,525573940504568,1), (3488248175,1052722507950068,1), (3536379000,1,1)
])

private def orbList_0 : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12]
private lemma orbList_0_ok : ∀ o ∈ orbList_0, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_1 : List Orbit := [orb13, orb14, orb15, orb16, orb17, orb18]
private lemma orbList_1_ok : ∀ o ∈ orbList_1, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_2 : List Orbit := [orb19, orb20]
private lemma orbList_2_ok : ∀ o ∈ orbList_2, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2))

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok (forall_append orbList_1_ok (orbList_2_ok))

private lemma rowChunk_0 : checkRows orbitTable [1128384, 1137834, 1155054, 1164504, 1166184, 1175844, 1176054, 1192854, 1194534, 1194744, 1194954, 1213434, 1213644, 1221204, 1232754, 1259004, 1268454, 1279584, 1287354, 1296804, 1317384, 1326834, 1336284, 1336494, 1346154, 1353504, 1362954, 1374294, 1374504, 1383744, 1412094, 1419654] [
  [(0,0,0),(0,0,1),(1,0,11),(2,0,1),(3,0,38),(14,0,169),(4,0,135),(12,0,41),(16,0,19),(11,0,84),(5,0,149),(6,0,168),(7,0,47),(8,0,46),(17,0,12),(18,0,20),(9,0,153),(10,0,151),(13,0,25),(15,0,233),(19,0,9),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,14,19),(3,67,68),(14,62,93),(4,19,183),(12,218,45),(16,78,97),(11,113,224),(5,153,96),(6,128,62),(7,199,25),(8,106,164),(17,4,22),(18,3,27),(9,118,63),(10,78,14),(13,98,124),(15,29,70),(19,2,14),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,21),(3,56,52),(14,179,108),(4,91,102),(12,18,100),(16,130,160),(11,241,133),(5,47,59),(6,183,193),(7,51,141),(8,70,147),(17,220,243),(18,44,71),(9,246,4),(10,178,193),(13,202,244),(15,163,49),(19,197,214),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,10,17),(3,42,2),(14,60,27),(4,107,154),(12,13,107),(16,214,4),(11,97,12),(5,210,18),(6,44,86),(7,14,117),(8,171,36),(17,225,5),(18,47,75),(9,112,156),(10,4,62),(13,47,92),(15,198,148),(19,199,219),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,7),(3,26,75),(14,73,46),(4,69,118),(12,201,60),(16,60,90),(11,204,123),(5,145,192),(6,250,48),(7,97,189),(8,192,62),(17,21,58),(18,10,48),(9,199,3),(10,45,101),(13,155,216),(15,133,95),(19,10,35),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,21),(3,11,52),(14,138,153),(4,218,85),(12,191,61),(16,111,141),(11,238,175),(5,105,197),(6,150,245),(7,67,179),(8,76,178),(17,132,179),(18,195,227),(9,49,142),(10,244,95),(13,110,179),(15,30,54),(19,57,72),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,10,17),(3,8,2),(14,139,157),(4,132,217),(12,186,56),(16,94,123),(11,154,94),(5,158,11),(6,177,13),(7,78,188),(8,80,181),(17,229,17),(18,129,170),(9,19,122),(10,124,220),(13,233,40),(15,155,177),(19,88,114),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,8,5),(3,3,9),(14,71,167),(4,160,89),(12,1,119),(16,191,247),(11,187,169),(5,190,118),(6,173,67),(7,152,38),(8,30,162),(17,240,34),(18,56,99),(9,193,113),(10,223,141),(13,100,173),(15,43,175),(19,206,238),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,10,17),(3,66,2),(14,83,1),(4,119,51),(12,184,83),(16,39,82),(11,38,23),(5,132,45),(6,108,36),(7,213,128),(8,52,184),(17,38,87),(18,16,66),(9,39,207),(10,9,179),(13,223,43),(15,239,120),(19,20,44),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,2,13),(3,64,31),(14,85,3),(4,32,185),(12,180,76),(16,20,66),(11,211,196),(5,178,103),(6,141,55),(7,221,136),(8,56,185),(17,148,201),(18,198,236),(9,10,191),(10,137,69),(13,71,140),(15,104,252),(19,60,79),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,9),(3,62,60),(14,87,5),(4,164,98),(12,174,70),(16,245,44),(11,126,115),(5,247,156),(6,171,76),(7,4,147),(8,61,186),(17,241,36),(18,133,181),(9,243,168),(10,17,192),(13,186,8),(15,225,114),(19,91,120),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,9),(3,39,60),(14,28,31),(4,153,156),(12,172,94),(16,184,246),(11,10,43),(5,191,194),(6,99,103),(7,158,74),(8,34,189),(17,53,114),(18,24,76),(9,2,6),(10,152,154),(13,170,9),(15,47,52),(19,26,52),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,8,5),(3,36,9),(14,30,33),(4,68,71),(12,163,88),(16,158,225),(11,184,217),(5,4,5),(6,131,136),(7,165,85),(8,39,191),(17,165,215),(18,204,11),(9,234,239),(10,33,39),(13,33,108),(15,170,176),(19,64,86),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,6,15),(3,41,17),(14,80,121),(4,210,25),(12,206,134),(16,173,237),(11,22,69),(5,179,216),(6,27,56),(7,35,202),(8,124,60),(17,8,74),(18,61,115),(9,24,71),(10,188,226),(13,159,5),(15,147,202),(19,216,250),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,6,15),(3,7,17),(14,159,68),(4,13,87),(12,141,98),(16,56,114),(11,76,151),(5,136,203),(6,160,240),(7,102,43),(8,22,205),(17,18,83),(18,142,206),(9,192,20),(10,63,139),(13,88,200),(15,106,232),(19,105,133),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,21),(3,69,52),(14,152,180),(4,61,9),(12,185,161),(16,233,69),(11,227,109),(5,77,23),(6,18,215),(7,138,118),(8,94,74),(17,33,117),(18,67,140),(9,218,159),(10,235,164),(13,70,196),(15,26,65),(19,224,7),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,10,17),(3,54,2),(14,35,111),(4,79,60),(12,179,171),(16,70,135),(11,85,249),(5,253,220),(6,147,117),(7,98,89),(8,196,188),(17,40,126),(18,68,148),(9,94,77),(10,57,34),(13,178,51),(15,64,159),(19,227,13),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,3),(3,25,24),(14,115,48),(4,52,77),(12,125,131),(16,227,67),(11,56,237),(5,79,99),(6,219,242),(7,143,151),(8,97,103),(17,98,197),(18,40,123),(9,42,74),(10,158,182),(13,135,24),(15,33,204),(19,39,78),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,9),(3,27,60),(14,166,136),(4,109,163),(12,162,183),(16,211,62),(11,63,7),(5,52,120),(6,137,198),(7,20,39),(8,180,199),(17,56,154),(18,72,161),(9,64,116),(10,197,5),(13,125,17),(15,130,91),(19,236,27),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,8,5),(3,14,9),(14,45,57),(4,131,214),(12,153,190),(16,47,129),(11,171,144),(5,228,66),(6,3,97),(7,214,16),(8,57,92),(17,67,168),(18,73,169),(9,163,11),(10,21,115),(13,241,118),(15,166,186),(19,240,33),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,9),(3,49,60),(14,2,114),(4,123,63),(12,108,155),(16,37,128),(11,1,18),(5,235,150),(6,208,134),(7,219,48),(8,63,116),(17,130,232),(18,49,149),(9,229,161),(10,202,133),(13,59,214),(15,174,67),(19,49,93),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,8,5),(3,36,9),(14,66,33),(4,143,111),(12,101,165),(16,110,213),(11,116,156),(5,140,101),(6,65,43),(7,192,27),(8,165,5),(17,139,239),(18,52,155),(9,99,79),(10,24,247),(13,152,67),(15,210,161),(19,50,100),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,1),(3,23,38),(14,131,140),(4,157,165),(12,91,175),(16,182,53),(11,229,36),(5,41,48),(6,201,210),(7,163,3),(8,42,122),(17,143,1),(18,54,162),(9,205,211),(10,99,104),(13,11,180),(15,246,3),(19,53,108),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,14,19),(3,21,68),(14,133,141),(4,70,80),(12,87,166),(16,157,30),(11,147,210),(5,94,107),(6,230,235),(7,172,11),(8,45,123),(17,237,103),(18,225,97),(9,187,195),(10,225,240),(13,109,42),(15,109,119),(19,87,145),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,20,11),(3,5,45),(14,13,69),(4,219,42),(12,75,169),(16,224,92),(11,177,9),(5,56,114),(6,114,179),(7,148,224),(8,150,15),(17,93,217),(18,171,39),(9,29,88),(10,171,229),(13,74,6),(15,4,83),(19,126,185),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,3),(3,13,24),(14,63,151),(4,12,83),(12,120,224),(16,6,119),(11,99,200),(5,187,28),(6,246,64),(7,7,120),(8,7,108),(17,101,224),(18,87,205),(9,96,162),(10,205,38),(13,99,35),(15,118,243),(19,252,58),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,21),(3,78,52),(14,129,76),(4,29,137),(12,117,6),(16,83,201),(11,215,81),(5,97,225),(6,110,238),(7,206,92),(8,113,224),(17,109,233),(18,91,209),(9,197,80),(10,27,145),(13,211,131),(15,152,79),(19,255,61),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,3),(3,47,24),(14,21,20),(4,142,65),(12,59,192),(16,226,104),(11,95,254),(5,257,154),(6,217,124),(7,23,160),(8,12,134),(17,15,152),(18,232,121),(9,134,57),(10,15,176),(13,29,229),(15,250,247),(19,94,162),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,21),(3,44,52),(14,23,24),(4,49,194),(12,54,188),(16,198,84),(11,14,165),(5,43,213),(6,241,161),(7,33,168),(8,13,137),(17,118,246),(18,176,59),(9,115,30),(10,144,67),(13,127,78),(15,112,113),(19,134,201),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,21),(3,34,52),(14,89,130),(4,155,114),(12,53,198),(16,55,179),(11,212,128),(5,151,110),(6,70,39),(7,216,139),(8,119,23),(17,20,167),(18,233,128),(9,242,198),(10,92,48),(13,123,80),(15,16,82),(19,97,164),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,9),(3,73,60),(14,99,84),(4,203,48),(12,40,215),(16,35,171),(11,47,31),(5,143,202),(6,206,21),(7,125,59),(8,208,149),(17,37,200),(18,237,147),(9,89,148),(10,60,131),(13,197,158),(15,123,111),(19,109,177),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,14,19),(3,77,68),(14,146,172),(4,134,5),(12,80,34),(16,46,185),(11,136,138),(5,64,168),(6,89,207),(7,220,183),(8,66,16),(17,155,45),(18,105,1),(9,120,215),(10,213,73),(13,68,50),(15,101,129),(19,5,81),(20,0,32),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [1421754, 1429104, 1430994, 1431204, 1449684, 1457454, 1466904, 1469004, 1478034, 1487484, 1487694, 1534734, 1534944, 1544184, 1553844, 1561404, 1563084, 1563294, 1563504, 1572744, 1572954, 1581984, 1591434, 1591644, 1591854, 1600884, 1601094, 1610334, 1610544, 1648134, 1655904, 1676484] [
  [(0,0,0),(0,0,1),(1,0,11),(2,0,1),(3,57,38),(14,163,8),(4,139,16),(12,26,216),(16,89,238),(11,78,82),(5,100,215),(6,88,213),(7,94,46),(8,89,44),(17,156,47),(18,186,89),(9,166,35),(10,7,118),(13,142,119),(15,20,66),(19,147,226),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,6,15),(3,65,17),(14,29,95),(4,148,53),(12,73,42),(16,115,25),(11,258,21),(5,242,123),(6,227,107),(7,194,166),(8,166,131),(17,162,61),(18,106,8),(9,226,123),(10,37,172),(13,175,153),(15,134,228),(19,8,85),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,1),(3,46,38),(14,41,118),(4,22,151),(12,25,2),(16,181,95),(11,20,51),(5,204,112),(6,199,81),(7,44,12),(8,187,156),(17,50,214),(18,5,160),(9,60,201),(10,200,102),(13,139,121),(15,190,38),(19,115,184),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,14,19),(3,43,68),(14,42,120),(4,152,67),(12,22,223),(16,154,76),(11,193,222),(5,17,165),(6,226,116),(7,56,22),(8,190,161),(17,163,65),(18,188,95),(9,33,181),(10,85,234),(13,7,243),(15,56,160),(19,151,233),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,14,19),(3,21,68),(14,171,141),(4,144,122),(12,20,14),(16,109,24),(11,77,148),(5,244,199),(6,175,146),(7,199,191),(8,168,164),(17,223,136),(18,74,231),(9,52,18),(10,216,191),(13,250,247),(15,138,110),(19,75,156),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,3),(3,25,24),(14,37,48),(4,198,204),(12,52,55),(16,102,22),(11,86,174),(5,208,231),(6,75,85),(7,87,93),(8,24,27),(17,185,89),(18,112,29),(9,75,81),(10,2,13),(13,238,239),(15,240,258),(19,17,98),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,21),(3,11,52),(14,107,153),(4,218,40),(12,47,61),(16,169,101),(11,202,61),(5,128,169),(6,214,1),(7,51,66),(8,129,147),(17,192,100),(18,114,37),(9,172,220),(10,80,128),(13,83,87),(15,13,90),(19,21,106),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,3),(3,70,24),(14,119,178),(4,4,50),(12,4,16),(16,221,136),(11,139,4),(5,155,217),(6,212,11),(7,155,170),(8,153,172),(17,193,107),(18,196,119),(9,225,38),(10,121,169),(13,160,172),(15,194,24),(19,157,254),(20,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,7),(3,61,75),(14,176,102),(4,191,55),(12,9,30),(16,93,21),(11,166,54),(5,212,51),(6,30,122),(7,97,130),(8,25,62),(17,235,172),(18,81,9),(9,130,217),(10,181,26),(13,56,66),(15,253,131),(19,80,168),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,3),(3,47,24),(14,56,20),(4,208,105),(12,3,39),(16,156,100),(11,27,185),(5,130,8),(6,162,34),(7,57,103),(8,133,175),(17,242,187),(18,84,13),(9,238,124),(10,6,138),(13,148,177),(15,21,230),(19,83,172),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,21),(3,44,52),(14,58,24),(4,125,23),(12,222,31),(16,140,80),(11,199,103),(5,176,54),(6,187,54),(7,67,115),(8,135,178),(17,91,24),(18,18,197),(9,214,105),(10,136,20),(13,13,38),(15,143,92),(19,124,217),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,8,5),(3,59,9),(14,12,7),(4,78,146),(12,199,64),(16,54,5),(11,88,107),(5,180,9),(6,10,80),(7,123,211),(8,210,85),(17,25,227),(18,96,53),(9,56,125),(10,117,194),(13,164,230),(15,195,184),(19,92,196),(20,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,1),(3,57,38),(14,15,8),(4,205,58),(12,194,57),(16,33,232),(11,8,25),(5,250,55),(6,41,113),(7,134,218),(8,212,87),(17,129,81),(18,30,224),(9,28,109),(10,251,81),(13,27,79),(15,59,48),(19,130,245),(20,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,1),(3,46,38),(14,77,118),(4,93,192),(12,193,71),(16,122,86),(11,205,246),(5,93,200),(6,140,257),(7,80,193),(8,90,200),(17,28,238),(18,100,58),(9,155,23),(10,189,64),(13,23,81),(15,231,23),(19,95,200),(20,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,6,15),(3,30,17),(14,142,40),(4,26,161),(12,182,72),(16,178,139),(11,240,44),(5,50,211),(6,33,197),(7,52,182),(8,193,93),(17,141,99),(18,35,234),(9,249,154),(10,143,55),(13,235,53),(15,126,244),(19,136,253),(20,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,3),(3,35,24),(14,10,126),(4,169,113),(12,221,122),(16,188,148),(11,72,152),(5,251,171),(6,191,115),(7,169,69),(8,48,183),(17,244,213),(18,135,101),(9,44,224),(10,56,241),(13,107,193),(15,107,8),(19,43,150),(20,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,6,15),(3,19,17),(14,22,145),(4,130,81),(12,181,85),(16,34,1),(11,179,6),(5,164,109),(6,130,66),(7,5,154),(8,71,207),(17,44,9),(18,104,69),(9,133,84),(10,91,30),(13,232,55),(15,39,215),(19,101,210),(20,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,20,11),(3,18,45),(14,25,147),(4,41,211),(12,176,79),(16,15,228),(11,96,178),(5,222,161),(6,165,94),(7,15,162),(8,73,209),(17,153,116),(18,38,239),(9,114,66),(10,215,157),(13,82,156),(15,162,81),(19,139,258),(20,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,7),(3,15,75),(14,26,149),(4,173,127),(12,170,74),(16,240,202),(11,16,98),(5,31,221),(6,190,126),(7,28,171),(8,77,211),(17,247,216),(18,214,185),(9,98,43),(10,98,46),(13,201,16),(15,25,201),(19,178,41),(20,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,7),(3,4,75),(14,90,72),(4,57,44),(12,168,86),(16,88,64),(11,213,64),(5,139,116),(6,26,8),(7,210,140),(8,176,99),(17,159,124),(18,42,7),(9,222,206),(10,42,23),(13,194,18),(15,196,173),(19,142,1),(20,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,3),(3,1,24),(14,92,75),(4,189,177),(12,159,81),(16,73,41),(11,130,236),(5,184,166),(6,49,40),(7,217,150),(8,179,101),(17,2,226),(18,215,191),(9,202,188),(10,162,150),(13,46,117),(15,62,36),(19,182,46),(20,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,7),(3,72,75),(14,150,175),(4,162,180),(12,167,99),(16,180,147),(11,155,26),(5,254,12),(6,123,155),(7,175,104),(8,51,213),(17,63,30),(18,108,79),(9,106,127),(10,238,3),(13,184,22),(15,115,145),(19,110,222),(20,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,3),(3,58,24),(14,32,105),(4,179,14),(12,156,106),(16,17,241),(11,15,161),(5,148,201),(6,254,50),(7,143,77),(8,154,103),(17,68,42),(18,109,88),(9,212,27),(10,58,114),(13,41,122),(15,146,241),(19,112,225),(20,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,21),(3,56,52),(14,34,108),(4,91,147),(12,149,100),(16,243,218),(11,186,79),(5,195,16),(6,23,73),(7,153,86),(8,158,104),(17,175,151),(18,44,22),(9,194,4),(10,178,248),(13,137,244),(15,9,108),(19,148,12),(20,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,10,17),(3,54,2),(14,35,111),(4,7,60),(12,145,92),(16,219,193),(11,102,259),(5,6,69),(6,46,106),(7,161,100),(8,163,107),(17,14,245),(18,218,203),(9,175,236),(10,68,129),(13,4,91),(15,128,229),(19,183,55),(20,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,21),(3,44,52),(14,100,24),(4,193,66),(12,148,111),(16,91,77),(11,129,46),(5,53,157),(6,118,228),(7,105,53),(8,31,218),(17,75,51),(18,111,94),(9,86,176),(10,130,228),(13,128,245),(15,179,78),(19,116,232),(20,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,10,17),(3,42,2),(14,103,27),(4,107,196),(12,143,107),(16,74,57),(11,48,219),(5,115,214),(6,152,253),(7,116,61),(8,35,221),(17,182,164),(18,47,28),(9,67,156),(10,4,106),(13,251,92),(15,41,200),(19,152,16),(20,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,10,17),(3,32,2),(14,162,132),(4,213,115),(12,142,115),(16,155,142),(11,248,181),(5,230,111),(6,247,132),(7,62,30),(8,138,109),(17,79,69),(18,113,102),(9,189,87),(10,198,93),(13,248,96),(15,216,171),(19,117,241),(20,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,2,13),(3,29,31),(14,164,135),(4,128,30),(12,139,112),(16,138,125),(11,160,100),(5,32,163),(6,16,167),(7,76,37),(8,142,111),(17,191,177),(18,50,36),(9,165,68),(10,83,218),(13,97,212),(15,80,35),(19,153,23),(20,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,1),(3,57,38),(14,51,8),(4,64,101),(12,123,133),(16,223,229),(11,194,220),(5,119,159),(6,237,24),(7,163,174),(8,110,122),(17,108,110),(18,120,126),(9,138,179),(10,242,36),(13,143,39),(15,93,34),(19,123,257),(20,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,7),(3,61,75),(14,110,102),(4,120,187),(12,157,187),(16,207,222),(11,203,252),(5,95,172),(6,164,236),(7,42,70),(8,194,217),(17,64,72),(18,157,165),(9,152,227),(10,25,103),(13,134,32),(15,189,181),(19,66,190),(20,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,20,11),(3,18,45),(14,59,147),(4,112,34),(12,110,150),(16,197,220),(11,29,121),(5,98,14),(6,91,6),(7,49,107),(8,197,17),(17,125,144),(18,127,145),(9,213,132),(10,207,116),(13,217,105),(15,199,63),(19,125,11),(20,0,64),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [1684254, 1685934, 1686144, 1686354, 1693704, 1704834, 1705254, 1712604, 1723734, 1733184, 1733394, 1742634, 1750404, 1759854, 1761534, 1771194, 1771404, 1780644, 1789884, 1790094, 1799334, 1799544, 1808784, 1826004, 1827894, 1863804, 1865694, 1865904, 1874934, 1882704, 1884594, 1903284] [
  [(0,0,0),(0,0,1),(1,3,11),(2,10,17),(3,20,2),(14,117,53),(4,171,124),(12,138,205),(16,186,209),(11,37,146),(5,87,34),(6,22,223),(7,177,223),(8,55,115),(17,80,97),(18,163,183),(9,235,183),(10,246,183),(13,207,102),(15,37,212),(19,70,205),(20,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,7),(3,4,75),(14,125,72),(4,133,88),(12,103,160),(16,32,58),(11,140,2),(5,13,207),(6,229,182),(7,13,79),(8,78,132),(17,133,160),(18,130,152),(9,91,34),(10,29,233),(13,63,228),(15,234,158),(19,127,15),(20,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,3),(3,1,24),(14,127,75),(4,43,3),(12,97,151),(16,14,36),(11,62,170),(5,60,22),(6,251,203),(7,23,88),(8,81,134),(17,231,3),(18,65,86),(9,70,8),(10,155,110),(13,167,76),(15,96,19),(19,166,59),(20,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,21),(3,78,52),(14,129,76),(4,175,137),(12,90,147),(16,239,16),(11,233,90),(5,121,73),(6,20,232),(7,33,101),(8,83,137),(17,82,104),(18,235,21),(9,48,241),(10,41,243),(13,31,195),(15,218,144),(19,208,90),(20,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,2,13),(3,6,31),(14,177,160),(4,188,174),(12,132,209),(16,23,50),(11,150,30),(5,258,240),(6,151,125),(7,144,207),(8,159,4),(17,85,115),(18,166,189),(9,102,93),(10,72,54),(13,58,224),(15,75,45),(19,71,209),(20,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,21),(3,56,52),(14,70,108),(4,166,190),(12,89,178),(16,177,208),(11,117,19),(5,90,113),(6,224,249),(7,181,31),(8,58,141),(17,149,186),(18,134,167),(9,61,92),(10,167,203),(13,21,199),(15,44,88),(19,131,29),(20,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,2,13),(3,51,31),(14,74,113),(4,207,20),(12,78,164),(16,133,165),(11,207,111),(5,188,232),(6,12,45),(7,197,50),(8,65,145),(17,90,128),(18,238,34),(9,9,54),(10,177,212),(13,240,151),(15,27,77),(19,215,104),(20,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,8,5),(3,59,9),(14,123,7),(4,6,56),(12,124,220),(16,166,204),(11,125,49),(5,62,133),(6,143,204),(7,64,167),(8,143,11),(17,94,138),(18,172,200),(9,82,136),(10,209,22),(13,10,191),(15,139,235),(19,74,221),(20,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,2,13),(3,29,31),(14,16,135),(4,197,73),(12,77,189),(16,87,121),(11,89,39),(5,152,15),(6,216,59),(7,113,212),(8,40,148),(17,166,204),(18,137,178),(9,25,135),(10,76,168),(13,231,157),(15,116,17),(19,137,37),(20,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,9),(3,16,60),(14,79,54),(4,216,126),(12,69,195),(16,153,203),(11,206,172),(5,65,209),(6,69,234),(7,73,196),(8,144,37),(17,171,210),(18,138,184),(9,141,37),(10,142,40),(13,72,19),(15,149,117),(19,140,40),(20,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,8,5),(3,14,9),(14,82,57),(4,131,38),(12,63,190),(16,134,183),(11,124,92),(5,124,24),(6,101,258),(7,83,204),(8,146,41),(17,10,57),(18,73,117),(9,121,11),(10,21,161),(13,190,118),(15,11,238),(19,179,76),(20,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,8,5),(3,3,9),(14,143,167),(4,15,176),(12,62,200),(16,242,43),(11,67,60),(5,243,160),(6,209,144),(7,34,176),(8,20,152),(17,181,222),(18,143,190),(9,247,184),(10,214,146),(13,182,120),(15,182,214),(19,143,45),(20,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,20,11),(3,5,45),(14,13,69),(4,72,42),(12,104,15),(16,231,38),(11,74,83),(5,205,175),(6,127,82),(7,164,72),(8,112,21),(17,127,188),(18,177,222),(9,15,232),(10,1,217),(13,166,114),(15,22,98),(19,82,244),(20,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,7),(3,72,75),(14,78,175),(4,90,94),(12,96,19),(16,65,113),(11,192,223),(5,125,137),(6,255,259),(7,131,45),(8,216,140),(17,135,198),(18,180,228),(9,131,140),(10,79,84),(13,26,236),(15,57,192),(19,84,248),(20,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,14,19),(3,55,68),(14,91,11),(4,46,59),(12,50,211),(16,137,195),(11,41,75),(5,46,58),(6,205,218),(7,199,135),(8,8,164),(17,195,236),(18,146,202),(9,219,230),(10,108,123),(13,126,93),(15,257,141),(19,149,54),(20,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,20,11),(3,40,45),(14,154,122),(4,195,27),(12,43,212),(16,194,18),(11,70,132),(5,20,67),(6,87,157),(7,178,119),(8,117,53),(17,35,96),(18,82,144),(9,78,119),(10,66,113),(13,94,64),(15,151,105),(19,186,89),(20,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,7),(3,37,75),(14,156,124),(4,108,158),(12,38,207),(16,174,244),(11,251,53),(5,71,127),(6,119,185),(7,184,129),(8,120,59),(17,140,205),(18,15,77),(9,53,101),(10,187,245),(13,210,168),(15,12,227),(19,234,129),(20,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,7),(3,26,75),(14,36,46),(4,215,76),(12,36,217),(16,29,96),(11,189,11),(5,174,27),(6,225,51),(7,146,91),(8,220,169),(17,43,113),(18,85,151),(9,173,14),(10,134,224),(13,206,171),(15,183,197),(19,189,96),(20,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,7),(3,15,75),(14,104,149),(4,97,212),(12,35,5),(16,120,187),(11,131,232),(5,38,162),(6,58,200),(7,97,55),(8,98,62),(17,207,19),(18,153,217),(9,65,186),(10,82,206),(13,204,174),(15,97,169),(19,154,67),(20,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,3),(3,13,24),(14,106,151),(4,12,129),(12,29,224),(16,106,167),(11,50,149),(5,92,224),(6,79,231),(7,111,63),(8,100,64),(17,48,122),(18,87,158),(9,41,162),(10,205,90),(13,57,35),(15,220,32),(19,191,103),(20,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,3),(3,1,24),(14,165,75),(4,116,45),(12,27,10),(16,196,28),(11,250,114),(5,189,117),(6,194,100),(7,57,32),(8,204,175),(17,211,27),(18,156,223),(9,164,95),(10,147,74),(13,49,36),(15,132,7),(19,155,69),(20,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,21),(3,78,52),(14,168,76),(4,29,178),(12,24,6),(16,175,7),(11,162,33),(5,1,167),(6,221,133),(7,67,40),(8,206,178),(17,60,137),(18,91,164),(9,147,80),(10,27,196),(13,150,131),(15,259,127),(19,195,111),(20,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,21),(3,69,52),(14,44,180),(4,136,95),(12,23,12),(16,31,108),(11,104,255),(5,106,61),(6,52,17),(7,19,6),(8,84,69),(17,219,39),(18,159,229),(9,31,233),(10,221,173),(13,141,136),(15,167,102),(19,158,73),(20,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,1),(3,57,38),(14,163,8),(4,205,16),(12,51,57),(16,99,176),(11,228,159),(5,2,36),(6,98,135),(7,114,126),(8,43,50),(17,189,11),(18,194,32),(9,158,190),(10,87,109),(13,249,1),(15,40,85),(19,99,22),(20,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,9),(3,39,60),(14,174,31),(4,82,110),(12,11,17),(16,151,3),(11,257,188),(5,248,29),(6,68,111),(7,195,205),(8,67,79),(17,77,174),(18,98,182),(9,228,16),(10,249,32),(13,219,227),(15,99,157),(19,202,121),(20,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,7),(3,4,75),(14,52,72),(4,57,1),(12,28,86),(16,143,10),(11,176,198),(5,147,84),(6,84,28),(7,200,21),(8,10,68),(17,208,55),(18,201,62),(9,111,47),(10,122,61),(13,147,189),(15,180,207),(19,113,38),(20,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,6,15),(3,65,17),(14,65,95),(4,148,96),(12,214,42),(16,217,79),(11,201,226),(5,138,72),(6,63,7),(7,52,121),(8,26,93),(17,106,212),(18,106,208),(9,178,123),(10,37,230),(13,115,153),(15,237,15),(19,211,135),(20,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,20,11),(3,63,45),(14,67,98),(4,62,11),(12,208,37),(16,192,59),(11,119,141),(5,183,131),(6,83,38),(7,60,132),(8,28,96),(17,209,62),(18,43,141),(9,157,104),(10,160,107),(13,237,14),(15,103,140),(19,259,174),(20,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,6,15),(3,53,17),(14,128,14),(4,33,18),(12,213,48),(16,72,168),(11,142,190),(5,252,219),(6,176,153),(7,5,81),(8,130,207),(17,7,120),(18,174,33),(9,69,46),(10,232,208),(13,111,154),(15,153,256),(19,169,102),(20,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,21),(3,56,52),(14,179,108),(4,91,102),(12,18,100),(16,63,160),(11,153,218),(5,223,246),(6,77,95),(7,138,208),(8,222,74),(17,220,78),(18,207,71),(9,90,97),(10,16,28),(13,104,146),(15,255,136),(19,118,48),(20,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,7),(3,37,75),(14,9,124),(4,182,199),(12,203,49),(16,117,234),(11,173,247),(5,193,229),(6,57,72),(7,210,65),(8,14,99),(17,119,230),(18,110,216),(9,151,169),(10,175,201),(13,77,116),(15,46,213),(19,218,146),(20,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,3),(3,13,24),(14,137,151),(4,86,170),(12,196,68),(16,51,159),(11,234,87),(5,226,63),(6,32,129),(7,143,8),(8,223,103),(17,26,158),(18,179,57),(9,146,240),(10,195,51),(13,181,242),(15,1,14),(19,180,119),(20,0,96),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [1903704, 1911054, 1931844, 1950744, 1958304, 1959984, 1960194, 1960404, 1969854, 1979094, 1988544, 1997784, 1997994, 2007444, 2015004, 2026344, 2045454, 2063934, 2064144, 2064354, 2081154, 2083254, 2090604, 2101734, 2111184, 2139534, 2139954, 2147304, 2149194, 2156754, 2158644, 2158854] [
  [(0,0,0),(0,0,1),(1,3,11),(2,10,17),(3,8,2),(14,139,157),(4,132,217),(12,186,56),(16,8,123),(11,68,180),(5,80,173),(6,71,192),(7,161,29),(8,2,107),(17,229,102),(18,51,170),(9,108,203),(10,204,59),(13,138,208),(15,242,6),(19,4,194),(20,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,9),(3,16,60),(14,6,54),(4,145,36),(12,7,116),(16,42,152),(11,244,118),(5,196,85),(6,211,74),(7,20,149),(8,86,199),(17,234,112),(18,212,92),(9,160,50),(10,239,112),(13,163,234),(15,94,165),(19,122,62),(20,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,9),(3,49,60),(14,148,114),(4,47,21),(12,173,84),(16,9,132),(11,243,163),(5,7,234),(6,186,145),(7,36,185),(8,91,1),(17,157,31),(18,118,4),(9,208,171),(10,50,8),(13,90,169),(15,224,168),(19,230,165),(20,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,1),(3,23,38),(14,96,140),(4,84,121),(12,154,95),(16,150,61),(11,216,182),(5,83,126),(6,180,220),(7,201,145),(8,72,6),(17,170,54),(18,124,17),(9,182,223),(10,185,237),(13,54,129),(15,31,100),(19,239,173),(20,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,20,11),(3,28,45),(14,144,43),(4,10,75),(12,202,140),(16,164,75),(11,57,35),(5,10,89),(6,61,149),(7,82,24),(8,151,102),(17,16,173),(18,220,122),(9,216,55),(10,100,163),(13,183,28),(15,10,122),(19,128,77),(20,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,1),(3,12,38),(14,155,61),(4,186,39),(12,152,109),(16,12,144),(11,157,145),(5,186,26),(6,15,90),(7,163,112),(8,170,122),(17,73,221),(18,192,93),(9,76,145),(10,132,210),(13,44,133),(15,205,74),(19,192,141),(20,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,14,19),(3,10,68),(14,158,64),(4,99,172),(12,146,102),(16,236,127),(11,71,66),(5,256,75),(6,42,121),(7,172,122),(8,173,123),(17,180,71),(18,125,26),(9,51,126),(10,11,97),(13,144,3),(15,69,193),(19,242,181),(20,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,6,15),(3,7,17),(14,159,68),(4,13,87),(12,141,98),(16,212,114),(11,253,239),(5,42,134),(6,60,159),(7,180,133),(8,177,125),(17,18,178),(18,63,206),(9,22,110),(10,140,222),(13,12,101),(15,187,61),(19,24,223),(20,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,20,11),(3,74,45),(14,39,173),(4,31,141),(12,136,105),(16,48,189),(11,108,120),(5,198,81),(6,196,53),(7,148,106),(8,54,15),(17,23,190),(18,64,211),(9,139,1),(10,211,89),(13,106,222),(15,226,156),(19,28,229),(20,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,20,11),(3,63,45),(14,109,98),(4,138,54),(12,135,114),(16,131,52),(11,52,80),(5,57,236),(6,37,202),(7,99,68),(8,155,127),(17,194,86),(18,131,41),(9,13,174),(10,153,71),(13,103,225),(15,135,125),(19,246,188),(20,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,7),(3,48,75),(14,170,18),(4,150,104),(12,130,118),(16,216,124),(11,164,221),(5,238,170),(6,170,102),(7,58,41),(8,32,19),(17,199,95),(18,132,46),(9,129,85),(10,231,170),(13,218,73),(15,172,223),(19,247,193),(20,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,7),(3,37,75),(14,47,124),(4,35,28),(12,129,127),(16,71,230),(11,105,183),(5,88,70),(6,2,248),(7,13,10),(8,136,132),(17,92,6),(18,199,116),(9,5,244),(10,165,156),(13,213,75),(15,87,191),(19,203,159),(20,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,3),(3,35,24),(14,49,126),(4,169,159),(12,126,122),(16,49,206),(11,24,101),(5,142,129),(6,31,19),(7,23,18),(8,139,134),(17,203,111),(18,135,55),(9,237,224),(10,56,43),(13,65,193),(15,208,60),(19,249,198),(20,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,21),(3,22,52),(14,116,50),(4,184,206),(12,121,128),(16,116,45),(11,137,242),(5,44,76),(6,163,189),(7,216,222),(8,18,23),(17,206,121),(18,136,60),(9,103,128),(10,127,149),(13,162,48),(15,245,154),(19,251,204),(20,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,9),(3,27,60),(14,166,136),(4,109,163),(12,162,183),(16,126,62),(11,230,91),(5,239,37),(6,47,104),(7,108,127),(8,105,121),(17,56,228),(18,230,161),(9,143,196),(10,31,94),(13,52,187),(15,219,178),(19,144,107),(20,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,2,13),(3,76,31),(14,55,81),(4,2,92),(12,113,137),(16,27,199),(11,112,3),(5,122,237),(6,156,256),(7,159,186),(8,3,29),(17,218,147),(18,139,70),(9,83,177),(10,19,126),(13,113,15),(15,50,86),(19,256,213),(20,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,1),(3,46,38),(14,4,118),(4,168,106),(12,93,144),(16,146,98),(11,5,195),(5,259,177),(6,178,93),(7,94,156),(8,215,44),(17,76,13),(18,78,14),(9,26,209),(10,49,227),(13,192,86),(15,248,137),(19,42,6),(20,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,1),(3,23,38),(14,131,140),(4,157,165),(12,91,175),(16,105,53),(11,143,122),(5,206,227),(6,109,120),(7,0,84),(8,195,46),(17,143,84),(18,213,162),(9,45,58),(10,174,186),(13,176,89),(15,72,84),(19,220,187),(20,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,14,19),(3,21,68),(14,133,141),(4,70,80),(12,87,166),(16,85,30),(11,65,40),(5,19,33),(6,142,154),(7,9,95),(8,198,47),(17,237,196),(18,150,97),(9,17,32),(10,65,75),(13,37,209),(15,188,209),(19,3,237),(20,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,6,15),(3,19,17),(14,134,145),(4,200,209),(12,82,158),(16,68,11),(11,235,214),(5,68,82),(6,174,184),(7,17,109),(8,202,49),(17,88,32),(18,83,31),(9,248,7),(10,184,199),(13,132,61),(15,53,73),(19,47,19),(20,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,3),(3,13,24),(14,63,151),(4,12,83),(12,120,224),(16,162,119),(11,13,32),(5,102,185),(6,169,243),(7,87,190),(8,157,27),(17,101,52),(18,2,205),(9,167,250),(10,44,120),(13,20,205),(15,203,68),(19,160,132),(20,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,7),(3,72,75),(14,78,175),(4,17,94),(12,67,177),(16,210,161),(11,209,231),(5,144,245),(6,166,252),(7,184,54),(8,182,59),(17,105,59),(18,90,45),(9,221,72),(10,88,166),(13,95,30),(15,121,5),(19,51,32),(20,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,21),(3,78,52),(14,129,76),(4,29,137),(12,117,6),(16,2,201),(11,127,168),(5,21,141),(6,29,158),(7,51,173),(8,33,147),(17,109,70),(18,6,209),(9,36,150),(10,111,236),(13,112,60),(15,236,164),(19,161,138),(20,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,7),(3,48,75),(14,19,18),(4,8,149),(12,65,197),(16,149,118),(11,93,158),(5,104,30),(6,96,14),(7,97,215),(8,160,62),(17,176,131),(18,219,187),(9,231,149),(10,219,135),(13,84,34),(15,211,206),(19,231,207),(20,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,3),(3,35,24),(14,86,126),(4,24,201),(12,58,204),(16,235,200),(11,208,42),(5,25,233),(6,233,188),(7,57,198),(8,38,175),(17,184,142),(18,221,193),(9,100,59),(10,47,250),(13,198,130),(15,249,42),(19,235,212),(20,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,2,13),(3,76,31),(14,97,81),(4,74,140),(12,44,219),(16,215,190),(11,45,197),(5,3,74),(6,78,172),(7,187,137),(8,126,75),(17,202,183),(18,226,210),(9,180,251),(10,10,86),(13,2,226),(15,89,71),(19,243,228),(20,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,8,5),(3,71,9),(14,101,88),(4,117,181),(12,33,210),(16,170,145),(11,134,34),(5,108,182),(6,148,222),(7,203,157),(8,128,82),(17,146,123),(18,103,80),(9,144,210),(10,18,96),(13,221,188),(15,76,58),(19,65,56),(20,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,14,19),(3,77,68),(14,146,172),(4,134,5),(12,80,34),(16,205,185),(11,59,225),(5,249,91),(6,9,112),(7,75,26),(8,214,167),(17,155,134),(18,19,1),(9,200,62),(10,53,148),(13,246,220),(15,185,217),(19,170,163),(20,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,8,5),(3,59,9),(14,161,7),(4,6,100),(12,32,220),(16,26,13),(11,73,256),(5,218,78),(6,244,92),(7,165,124),(8,9,191),(17,46,29),(18,172,154),(9,21,136),(10,209,77),(13,215,191),(15,251,28),(19,30,18),(20,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,6,15),(3,65,17),(14,29,95),(4,148,53),(12,73,42),(16,40,25),(11,167,106),(5,146,39),(6,139,25),(7,35,2),(8,95,60),(17,162,145),(18,23,8),(9,73,204),(10,119,12),(13,85,69),(15,222,51),(19,175,167),(20,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,1),(3,46,38),(14,41,118),(4,22,151),(12,25,2),(16,103,95),(11,191,135),(5,135,35),(6,105,5),(7,134,96),(8,114,87),(17,50,41),(18,173,160),(9,137,40),(10,35,180),(13,62,45),(15,18,124),(19,34,25),(20,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,14,19),(3,43,68),(14,42,120),(4,152,67),(12,22,223),(16,81,76),(11,110,58),(5,181,86),(6,138,35),(7,142,110),(8,118,88),(17,163,150),(18,107,95),(9,117,12),(10,159,70),(13,165,145),(15,142,254),(19,68,63),(20,0,128),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_4 : checkRows orbitTable [2166204, 2168094] [
  [(0,0,0),(0,0,1),(1,6,11),(2,20,11),(3,50,45),(14,94,17),(4,167,103),(12,66,46),(16,112,107),(11,28,245),(5,49,255),(6,4,195),(7,1,209),(8,201,174),(17,169,161),(18,25,12),(9,170,107),(10,190,125),(13,203,185),(15,2,150),(19,176,171),(20,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,14,19),(3,33,68),(14,112,38),(4,37,202),(12,21,8),(16,172,163),(11,55,17),(5,40,241),(6,239,181),(7,90,71),(8,219,203),(17,66,49),(18,175,168),(9,245,185),(10,105,52),(13,161,149),(15,55,221),(19,36,31),(20,0,130),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (checkRows_sound orbitTable_ok rowChunk_4))))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 :=
  A249609OrbitProof.all_rows
