import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- Binary long-division shared-orbit parity certificate for column 22 (101 rows, 35 orbits). -/
-- Credit: @para1lel (shared-orbit certificate for a sibling step, PR #390873)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fca6ba2ca185e2bc2c5d1bf159ade2ff9100b0fb/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/392884
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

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
private def orb1 : Orbit := (3556553, 318860, [
  (360,642183,0), (720,965506,0), (1080,1288829,0), (1440,1612152,1), (1800,1935475,0), (2160,2258798,0),
  (2255,35670,0), (2520,2582121,0), (2880,2905444,1), (3240,3228767,0), (3600,3552090,0), (3960,318860,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 518815361, [
  (2615,7890778018,1), (7560,1435436066,1), (10175,6974157313,0), (15120,2352056771,1), (17735,6057536608,1), (22680,3268677476,0),
  (25295,5140915903,1), (30240,4185298181,1), (32855,4224295198,0), (37800,5101918886,1), (40415,3307674493,1), (45360,6018539591,1),
  (47975,2391053788,1), (52920,6935160296,1), (55535,1474433083,0), (60480,7851781001,1), (63095,557812378,0), (68040,8768401706,1),
  (70655,9724019428,1), (75600,9685022411,1), (78215,8807398723,1), (83160,518815361,0)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (1058696914275, 26938754459, [
  (22680,948142562984,1), (45360,810649457234,1), (68040,673156351484,1), (70655,350927776462,0), (90720,535663245734,0), (113400,398170139984,0),
  (136080,260677034234,1), (158760,123183928484,1), (181440,1044387737009,1), (204120,906894631259,1), (226800,769401525509,1), (229415,254682602437,0),
  (294840,356922208259,1), (317520,219429102509,0), (340200,81935996759,0), (385560,865646699534,0), (388175,158437428412,1), (408240,728153593784,1),
  (453600,453167382284,1), (476280,315674276534,0), (498960,178181170784,1), (521640,40688065034,1), (546935,62192254387,0), (567000,824398767809,0),
  (612360,549412556309,1), (635040,411919450559,1), (657720,274426344809,1), (703080,1058137047584,1), (705695,1024643994637,0), (725760,920643941834,1),
  (748440,783150836084,1), (771120,645657730334,1), (816480,370671518834,0), (839160,233178413084,0), (861840,95685307334,0), (864455,928398820612,0),
  (884520,1016889115859,1), (907200,879396010109,0), (929880,741902904359,0), (952560,604409798609,1), (975240,466916692859,0), (997920,329423587109,1),
  (1020600,191930481359,1), (1023215,832153646587,1), (1043280,54437375609,1), (1134000,563161866884,0), (1156680,425668761134,1), (1179360,288175655384,1),
  (1181975,735908472562,0), (1202040,150682549634,0), (1247400,934393252409,0), (1270080,796900146659,0), (1292760,659407040909,0), (1315440,521913935159,0),
  (1338120,384420829409,0), (1340735,639663298537,1), (1406160,1030638426434,1), (1428840,893145320684,0), (1451520,755652214934,1), (1474200,618159109184,1),
  (1496880,480666003434,1), (1499495,543418124512,1), (1519560,343172897684,0), (1564920,68186686184,0), (1587600,989390494709,0), (1610280,851897388959,0),
  (1632960,714404283209,1), (1658255,447172950487,0), (1678320,439418071709,1), (1701000,301924965959,1), (1723680,164431860209,0), (1746360,26938754459,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (1077858849375, 7789053233, [
  (580955,739954352044,1), (751055,999387044794,1), (2381400,902738522108,1), (2452055,360137424169,0), (3061800,234559356608,1), (5683955,977923188919,1),
  (5854055,159497032294,0), (6704555,378801646669,1), (7484400,202830178358,0), (12998255,277081634044,0), (13437900,823415576483,0), (14288400,1066050468983,0),
  (15209555,416130091669,1), (17860500,791686398233,0), (19391400,366142125233,0), (19802255,953659699669,0), (22353755,533714693419,0), (24054755,972323922169,0),
  (28576800,1046453035358,0), (30008255,351738524044,1), (30858755,571043138419,0), (32148900,772088964608,1), (32999400,1014723857108,0), (35721000,497724893858,1),
  (36301955,250018511419,1), (36472055,509451204169,1), (38272500,147770721983,0), (39803400,800085298358,1), (44806955,287346956419,1), (45756900,342811847108,1),
  (45827555,766084263544,1), (47457900,828081632108,0), (52560900,128173288358,0), (54332555,803412708544,1), (55523255,463723859044,1), (56133000,931668066983,1),
  (58074755,43778852794,0), (60045300,323214413483,1), (60626255,701692695919,0), (60895800,565849305983,0), (63177755,281747689669,1), (63617400,48850342733,1),
  (68040000,17121164483,1), (69741000,502390949483,1), (70832255,99771520294,1), (77125955,1075910357044,0), (77296055,257484200419,1), (78075900,940066967108,1),
  (78146555,476788814794,0), (78756300,271887801608,0), (79606800,514522694108,1), (80527955,875269965169,1), (83079455,455324958919,1), (86651555,514117259794,0),
  (86751000,1043653401983,1), (89302500,693699230108,0), (90833400,268154957108,0), (91683900,510789849608,0), (91754555,752086096669,1), (92364300,920469533483,1),
  (93555000,829014843233,1), (93795755,631701861544,1), (95936400,646105462733,0), (96786900,888740355233,1), (100018800,948465867233,0), (102300755,669030306544,1),
  (102740400,431466903983,0), (103590900,674101796483,0), (105462000,992326790108,0), (107163000,399737725733,0), (107403755,906999143419,0), (107743955,348005679544,0),
  (108254255,48444908419,0), (111925800,33918964733,0), (114647400,594778850858,0), (116248955,385334124544,0), (117198900,244824678983,1), (117269555,864071431669,1),
  (120600900,137505399608,1), (120771000,1048319457608,1), (121451400,380140292108,1), (122372555,24181419169,1), (123903455,203357955169,0), (125604455,641967183919,0),
  (129176555,700759484794,1), (129786300,817816309733,0), (130877555,61509864169,1), (131217755,580375249669,1), (132337800,467862137858,0), (134619755,379734857794,0),
  (135059400,1028722023983,1), (135470255,599039472169,0), (137171255,1037648700919,1), (138021755,179094465919,0), (138631500,754357953233,1), (141012900,571448572733,0),
  (143124755,417063302794,0), (144825755,855672531544,0), (147377255,435727525294,1), (149078255,874336754044,1), (149928755,15782519044,0), (150198300,173900633483,1),
  (154620900,142171455233,0), (156492000,460396448858,0), (158093555,612104427919,1), (158193000,945666233858,1), (158873400,277487068358,0), (159043500,110442276983,1),
  (159624455,791280963919,1), (161495555,411464036044,0), (163026455,590640572044,1), (163806300,822482365358,1), (164826900,898072466483,1), (164997000,731027675108,1),
  (167378400,548118294608,0), (167449055,868737487294,1), (170340755,967657866544,1), (171191255,109103631544,1), (172481400,926068800233,1), (174182400,333479735858,0),
  (176904000,894339621983,1), (177584400,226160456483,0), (177995255,785681697169,0), (178845755,1004986311544,1), (179696255,146432076544,1), (181397255,585041305294,0),
  (181666800,528520860983,0), (182857500,437066170733,0), (183098255,1023650534044,1), (184799255,384400913419,0), (186769800,906471366608,1), (187690955,483321292669,1),
  (190242455,63376286419,1), (192893400,282153123983,0), (193814555,122168587294,0), (196465500,7789053233,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1077858849375, 7801614199, [
  (921155,48246483632,0), (2551500,119786949199,1), (3402000,157115394199,1), (3472655,398200655507,1), (5513855,247020453257,1), (6024155,748154827382,1),
  (7654500,343757619199,0), (10206000,455742954199,1), (11056500,493071399199,0), (11127155,370204321757,0), (12757500,567728289199,0), (13168355,219024119507,1),
  (13678655,720158493632,0), (15309000,679713624199,0), (17860500,791698959199,1), (18271355,918932463257,0), (18781655,342207988007,1), (22864055,39847583507,0),
  (23374355,540981957632,0), (23884655,1042116331757,0), (25515000,49796114824,1), (26365500,87124559824,1), (28477355,163031452007,1), (28917000,199109894824,1),
  (28987655,664165826132,1), (30518555,11851249757,1), (30618000,273766784824,1), (31028855,512985623882,1), (31468500,311095229824,1), (31539155,1014119998007,0),
  (33169500,385752119824,1), (33580355,862939795757,0), (34020000,423080564824,1), (35721000,497737454824,0), (36131855,135035118257,0), (36642155,636169492382,0),
  (38173055,1061713765382,0), (38683355,484989290132,0), (41745155,258218986757,0), (43375500,833693459824,1), (44226000,871021904824,1), (45827555,1033717431632,1),
  (45927000,945678794824,1), (48478500,1057664129824,0), (49329000,17133725449,0), (49399655,230222653007,0), (51030000,91790615449,0), (51440855,79042450757,0),
  (51951155,580176824882,0), (53581500,203775950449,1), (54432000,241104395449,0), (56033555,277816420382,0), (56133000,315761285449,1), (56983500,353089730449,1),
  (58585055,627770592257,1), (61236000,539731955449,1), (62157155,902134663007,0), (63787500,651717290449,0), (64708655,174229985507,1), (66239555,599774258507,1),
  (67260155,524184157382,0), (68791055,949728430382,0), (68890500,875687960449,0), (69811655,874138329257,0), (71442000,987673295449,1), (71852855,722958127007,1),
  (72292500,1025001740449,0), (73894055,571777924757,1), (74844000,59128226074,0), (76545000,133785116074,0), (76955855,345007621382,1), (77395500,171113561074,0),
  (77466155,846141995507,0), (79096500,245770451074,0), (80017655,118237318007,1), (81548555,543781591007,1), (81648000,357755786074,0), (82498500,395084231074,0),
  (84100055,893735762882,0), (84199500,469741121074,1), (86751000,581726456074,0), (87161855,666965459507,1), (87601500,619054901074,0), (87672155,90240984257,0),
  (89713355,1016919631382,0), (91754555,865739429132,1), (91854000,805697126074,1), (92264855,289014953882,0), (94306055,137834751632,0), (94816355,638969125757,1),
  (96957000,1029667796074,0), (97807500,1066996241074,1), (97878155,412198822382,0), (101960555,109838417882,0), (102060000,175779616699,0), (102910500,213108061699,0),
  (102981155,34248316757,0), (104611500,287764951699,1), (105022355,960926963882,1), (105462000,325093396699,1), (107163000,399750286699,1), (107573855,233022286382,1),
  (109714500,511735621699,1), (112676855,932930630132,1), (114817500,735706291699,1), (119821055,403799922257,1), (119920500,959676961699,1), (120841655,328209821132,0),
  (122372555,753754094132,0), (122472000,1071662296699,1), (122882855,177029618882,1), (123393155,678163993007,1), (125023500,105788782324,0), (125434355,526983790757,1),
  (127475555,375803588507,0), (127575000,217774117324,0), (130537355,149033285132,1), (133088855,498987457007,1), (133528500,479073232324,1), (133599155,1000121831132,1),
  (136150655,272217153632,1), (137781000,665715457324,0), (138631500,703043902324,0), (140332500,777700792324,1), (140743355,470991123257,1), (141183000,815029237324,1),
  (141253655,972125497382,0), (142884000,889686127324,0), (143294855,820945295132,1), (143805155,244220819882,0), (145435500,1001671462324,1), (146356655,594174991757,1),
  (148397855,442994789507,0), (148837500,73126392949,1), (148908155,944129163632,0), (151389000,185111727949,1), (152990555,641768759132,0), (153940500,297097062949,1),
  (158193000,483739287949,1), (158603855,764952627632,1), (159043500,521067732949,1), (160744500,595724622949,1), (161155355,37047950132,1), (161665655,538182324257,0),
  (163296000,707709957949,1), (164217155,888136496132,0), (166698000,857023737949,0), (166768655,160231818632,0), (168399000,931680627949,1), (168809855,9051616382,1),
  (169249500,969009072949,0), (173502000,77792448574,0), (173912855,708959960132,0), (174423155,132235484882,1), (176053500,189777783574,0), (176464355,1058914132007,1),
  (176974655,482189656757,0), (179015855,331009454507,1), (179455500,339091563574,1), (179526155,832143828632,1), (181057055,179829252257,0), (181156500,413748453574,0),
  (182007000,451076898574,1), (182077655,104239151132,1), (184558500,563062233574,0), (186259500,637719123574,0), (186670355,303013120757,1), (188811000,749704458574,0),
  (191362500,861689793574,0), (192283655,426196989257,1), (193914000,973675128574,1), (196465500,7801614199,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 8952527359, [
  (1020600,179730163234,1), (3402000,578211313609,1), (3572100,67744828234,1), (5003555,363266829887,1), (6123600,1033618342609,1), (7555055,13312658012,1),
  (9085955,18911924762,1), (9936455,261546817262,1), (10206000,638870036734,1), (10376100,128403551359,1), (10616855,24511191512,1), (11807555,148628271137,0),
  (13778100,697662337609,1), (14188955,396862430387,1), (14628600,301047609484,0), (15039455,639497322887,0), (18271355,52507525262,0), (20582100,758321060734,0),
  (20992955,182223871637,1), (21843455,424858764137,1), (22453200,532483968484,1), (23714555,311940218012,0), (25415555,797210003012,0), (30178355,215819472137,1),
  (31638600,991623841984,0), (32899955,345535818512,1), (35451455,1073440496012,1), (35721000,596875536109,0), (38853455,966121216637,1), (39023555,367932885512,1),
  (39293100,655667836984,0), (39463200,145201351609,0), (39703955,130897259762,0), (40143600,259053108859,1), (41844600,543682501984,0), (48038855,999716817137,0),
  (50349600,888970618234,1), (50590355,649762645262,1), (53311955,779478991637,1), (54602100,1061614676359,0), (56884055,73971381137,0), (56983500,382236977359,0),
  (58174200,42548127859,1), (59265455,322205540387,0), (63787500,442895700484,1), (64978200,103206850984,0), (67359600,501688001359,0), (68450855,355801140887,0),
  (71782200,163865574109,0), (72873455,970787272262,0), (73993500,1072813209859,1), (74744555,857868726137,0), (74844000,676198481734,0), (75184200,733124360359,1),
  (76034700,336509632234,1), (76445555,265279661762,1), (77125955,28244036012,1), (77296055,507914554262,0), (80797500,55613083609,0), (82058855,1004382872762,0),
  (82498500,340242476734,0), (83079455,648829434137,1), (83249555,50641103012,0), (85630955,298875262262,1), (88792200,854441806609,1), (90733955,676825767887,1),
  (92434955,84236703512,0), (92874600,459693500734,1), (95156555,213953049887,1), (95836955,1054776273512,1), (97977600,235722830734,0), (99508500,1030818709234,1),
  (99678600,520352223859,1), (99919355,710421368387,1), (100359000,634203981109,1), (101110055,834538448012,0), (103931100,692996281984,0), (105022355,10513024637,1),
  (110565000,186262641109,0), (111145955,32910091637,1), (114307200,812447305984,1), (114718055,405261330512,1), (117099455,653495489762,0), (117779855,416459864012,0),
  (120941100,305713665109,1), (121621500,419565422359,0), (122202455,1031445995387,1), (123492600,193728330109,0), (124513200,364505965984,1), (126894600,762987116359,1),
  (127745100,366372388234,0), (128155955,574172544137,1), (129006455,816807436637,0), (129446100,651001781359,0), (132578555,111299826137,1), (133698600,823645839484,0),
  (134109455,116899092887,0), (134379000,937497596734,0), (135399600,30416383234,1), (139652100,203060441359,1), (143294855,150494693387,0), (146626200,831111528484,0),
  (146866955,522845932262,1), (147717455,765480824762,0), (150439055,895197171137,1), (152990555,545242999262,0), (153090000,834844372984,1), (153260100,324377887609,0),
  (154521455,550842266012,1), (159213600,781651338859,1), (160474955,93568814762,0), (161765100,669666003859,1), (162175955,578838599762,0), (165337200,728458304734,0),
  (167278955,956789105387,0), (167888700,616472969734,1), (170100000,447561756109,0), (170851055,251281494887,0), (170950500,50947027984,1), (172141200,789117027859,1),
  (174522600,109739328859,1), (174763355,505114920887,0), (175613855,747749813387,0), (178335455,877466159762,0), (180476100,567012780109,0), (181156500,680864537359,1),
  (182347200,341175687859,1), (182758055,414593441762,0), (183027600,455027445109,1), (184459055,899863226762,1), (189661500,1026152653609,1), (192793955,690823934762,0),
  (193474355,453788309012,0), (194324855,696423201512,0), (195785100,972959619484,1), (196465500,8952527359,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1077858849375, 59138547859, [
  (1701000,343767940984,1), (2551500,1025012062234,0), (6804000,119797270984,1), (10206000,689056057234,0), (11127155,51470624012,0), (11977655,294105516512,0),
  (18781655,79466957762,0), (19632155,322101850262,0), (25585655,942687248387,0), (29838155,144012137,1), (34020000,362432163484,0), (35791655,620729410262,0),
  (36642155,863364302762,1), (38272500,535076221609,1), (40824000,423090886609,0), (44296655,891360636512,0), (46777500,880364337859,0), (51100655,676722077762,0),
  (53581500,941023060984,1), (61306655,354764239637,1), (63858155,4810067762,1), (73143000,441755109109,1), (74844000,726384502234,0), (81718655,788707412762,1),
  (86821655,88799069012,0), (87601500,166457827234,1), (89302500,451087220359,1), (89373155,816703746512,0), (96106500,511745943484,0), (100429655,737380800887,1),
  (102060000,969019394734,0), (102130655,144791736512,1), (108084155,765377134637,0), (110565000,236448661609,1), (117369000,297107384734,1), (119140655,686054189012,1),
  (119991155,928689081512,0), (125944655,471415630262,0), (128425500,530410165984,1), (130126500,815039559109,0), (132678000,703054224109,0), (139552655,42138512762,0),
  (141183000,1048342340359,0), (142884000,255112884109,1), (145435500,143127549109,0), (145506155,662723910887,0), (149688000,315771607234,1), (150609155,1040674416512,1),
  (158263655,1068670750262,1), (159894000,945689116609,0), (162516155,126127514012,1), (163366655,368762406512,0), (168399000,213118383484,1), (171021155,396758740262,1),
  (171871655,639393632762,1), (173502000,1067006562859,1), (175273655,532074353387,0), (176124155,774709245887,1), (176904000,558406499734,1), (177754500,161791771609,1),
  (181156500,731050557859,0), (185409000,903694615984,1), (186259500,507079887859,0), (188881655,102797235887,0), (190582655,588067020887,0), (196465500,59138547859,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 112205009108, [
  (6804000,975425299733,1), (7654500,140201342858,1), (13608000,760786740983,0), (17860500,896102354108,0), (23814000,438828902858,0), (24664500,681463795358,1),
  (24735155,608786343919,0), (25585655,828090958294,0), (26436155,1047395572669,1), (27286655,188841337669,0), (29838155,846755180794,1), (32319000,709460129108,0),
  (39123000,494821570358,1), (40894655,464138619544,1), (43446155,44193613294,1), (49329000,172863732233,0), (51880500,900768409733,1), (64708655,137514725794,0),
  (67260155,795428568919,0), (69741000,606806905358,0), (69811655,375483562669,0), (74844000,984757410983,1), (76615655,1052061628294,0), (77395500,634803239108,1),
  (77466155,193507393294,1), (78316655,412812007669,1), (82569155,431476230169,1), (88452000,555480293483,0), (90153000,1040750078483,0), (96106500,583476627233,0),
  (105532655,963406571419,0), (107163000,504153681608,1), (107233655,324156950794,0), (108013500,746788574108,1), (110635655,123516558919,1), (112336655,562125787669,1),
  (113967000,289515122858,0), (114037655,1000735016419,0), (115738655,361485395794,1), (116589155,580790010169,0), (120841655,599454232669,1), (127575000,938096854733,1),
  (133528500,480823403483,1), (138631500,858773909108,1), (146286000,886770242858,0), (148908155,291494561419,0), (150538500,1022085855983,0), (151389000,186861899108,1),
  (151459655,949408404544,0), (152310155,90854169544,1), (156562655,109518392044,0), (159043500,214858232858,1), (159114155,767432235169,0), (159894000,457493125358,1),
  (160815155,128182614544,0), (163296000,350173845983,1), (164146500,592808738483,1), (176904000,998755577858,1), (178605000,406166513483,1), (182077655,221503727044,0),
  (183778655,660112955794,1), (187180655,459472563919,0), (188031155,678777178294,1), (194835155,277496394544,0), (195615000,947428965983,0), (196465500,112205009108,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 36217711636, [
  (2622155,67541146523,1), (5173655,711456822773,1), (10276655,1999288175273,1), (17860500,1995961074136,0), (61306655,1943295507773,1), (63858155,2587211184023,1),
  (68961155,641465988398,0), (71442000,1408038065386,0), (89373155,2559214850273,0), (107163000,2093948242261,0), (125094155,1873304673398,0), (140403155,2503222182773,0),
  (142884000,2779858419136,0), (148057655,1201392663398,0), (160744500,1506025233511,0), (178605000,232192047886,0), (196465500,2191935410386,1), (199087655,1145399995898,1),
  (214326000,918102224761,1), (232186500,2877845587261,0), (247566155,445491652148,0), (252669155,1733323004648,0), (262875155,1075409161523,0), (265426655,1719324837773,0),
  (267907500,330179216011,0), (285768000,2289922578511,0), (303628500,1016089392886,0), (306250655,2321246013398,1), (316456655,1663332170273,0), (321489000,2975832755386,1),
  (339349500,1701999569761,1), (357210000,428166384136,0), (357280655,2265253345898,0), (359832155,2909169022148,1), (380244155,1593341335898,1), (415965155,907431159023,1),
  (423619655,2839178187773,0), (428652000,1799986737886,1), (433825655,2181264344648,1), (436377155,2825180020898,1), (464373000,2485896914761,1), (477201155,193524648398,0),
  (479752655,837440324648,1), (484855655,2125271677148,1), (487407155,2769187353398,1), (489958655,179526481523,0), (492510155,823442157773,0), (500094000,3171807091636,1),
  (500164655,2755189186523,1), (546091655,1411365166523,1), (553675500,2583884082886,1), (553746155,109535647148,1), (571536000,1310050897261,1), (589396500,36217711636,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 45107604964, [
  (8065355,2956679425652,0), (11637455,977338629527,0), (12247200,2766351245464,0), (12757500,185089273714,0), (22353755,1506469337402,0), (23473800,949389185089,0),
  (25004700,2906332914214,0), (28576800,1005381852589,0), (33169500,409059943714,0), (36231300,1089370853839,1), (40214255,1310495001152,0), (43786355,2564730753152,1),
  (46437300,1201356188839,1), (58684500,689023281214,0), (65218955,389415620777,0), (65828700,120697706089,0), (77055300,1537312193839,1), (78586200,260679374839,1),
  (83079455,193441284527,1), (86751000,996982952464,0), (89302500,1024979286214,1), (93795755,722571992402,1), (94405500,1080971953714,1), (97367855,1976807744402,1),
  (100939955,3231043496402,1), (119920500,1360935291214,1), (129516755,330623319902,0), (130126500,1472920626214,0), (133088855,1584859071902,1), (142884000,1612902294964,1),
  (153600300,2377202206339,0), (165237755,3172251195527,1), (168809855,1192910399402,1), (172381955,2447146151402,1), (176053500,1976854633714,0), (178094700,1352536391089,0),
  (184218300,2713158211339,1), (193914000,2172828969964,0), (200958755,2780302523027,1), (204530855,800961726902,0), (208102955,2055197478902,0), (211774500,2368803306214,1),
  (222391355,604987390652,1), (229124700,1912463066089,0), (234227700,1968455733589,1), (236679755,2388353850527,1), (237289500,2648766643714,1), (239330700,2024448401089,1),
  (240251855,409013054402,0), (242392500,2704759311214,1), (246985200,2108437402339,1), (250047000,2788748312464,0), (250557300,207486340714,0), (252088200,2164430069839,1),
  (253108800,235482674464,1), (258112355,213038718152,0), (275972855,17064381902,1), (279544955,1271300133902,1), (285257700,2528382408589,1), (290261255,1800430841777,0),
  (293833355,3054666593777,0), (296484300,711420348214,0), (311283000,227083774339,1), (311693855,2858692257527,0), (318937500,311072775589,0), (333126455,683377125152,1),
  (333736200,3060312749839,1), (336798000,507047111839,1), (341390700,3144301751089,1), (343842755,1212507833027,0), (344962800,1243350689464,0), (346493700,3200294418589,1),
  (357720300,1383332358214,0), (359251200,106699539214,1), (362313000,787010449339,1), (365275355,2270769248777,0), (368847455,291428452652,0), (383135855,2074794912527,1),
  (386707955,95454116402,0), (394972200,498648211714,1), (397424255,624584824277,1), (398034000,1178959121839,1), (400996355,1878820576277,0), (403137000,1234951789339,0),
  (410791500,1318940790589,0), (413853300,1999251700714,0), (415284755,428610488027,0), (418446000,1402929791839,1), (418856855,1682846240027,0), (422428955,2937081992027,1),
  (428652000,1514915126839,1), (433145255,232636151777,1), (441409500,1654896795589,0), (451005755,36661815527,1), (461821500,1878867465589,0), (466924500,1934860133089,0),
  (476010455,2349158983277,1), (486726755,2878289691152,0), (490298855,898948895027,1), (493870955,2153184647027,1), (497542500,2270816138089,0), (505197000,2354805139339,0),
  (507238200,1730486896714,1), (508159355,702974558777,0), (510300000,2410797806839,0), (518464800,3147101384464,1), (519995700,1870468565464,1), (522447755,2486341018652,1),
  (526019855,507000222527,0), (540308255,2290366682402,0), (540918000,2746753811839,0), (555716700,2262417237964,1), (568474200,2402398906714,1), (569494800,473451511339,0),
  (571536000,3082709816839,0), (576029255,1898418009902,0), (579601355,3152653761902,0), (583173455,1173312965777,0), (589396500,45107604964,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (3233576548125, 56617208839, [
  (10206000,168602543839,0), (12757500,196598877589,1), (22963500,308584212589,0), (35791655,2066084942027,1), (53652155,1870110605777,1), (61236000,728529218839,1),
  (66339000,784521886339,1), (71512655,1674136269527,0), (86751000,1008492556339,0), (91854000,1064485223839,0), (107233655,1282187597027,1), (117369000,1344448561339,0),
  (130126500,1484430230089,0), (142954655,890238924527,0), (160815155,694264588277,0), (173502000,1960367903839,0), (178675655,498290252027,1), (196465500,2212334907589,0),
  (214396655,106341579527,1), (221980500,2492298245089,1), (232257155,3143943791402,1), (247495500,2772261582589,1), (250117655,2947969455152,0), (283216500,3164210255089,1),
  (285838655,2556020782652,1), (298525500,98611709464,1), (334246500,490560381964,1), (339420155,1968097773902,1), (341901000,574549383214,0), (359761500,770523719464,0),
  (375141155,1576149101402,1), (382725000,1022490723214,0), (393001655,1380174765152,1), (395482500,1162472391964,1), (408240000,1302454060714,1), (410862155,1184200428902,0),
  (428652000,1526424730714,1), (428722655,988226092652,1), (451615500,1778391734464,0), (464443655,596277420152,0), (482233500,2114347739464,0), (482304155,400303083902,1),
  (489888000,2198336740714,0), (500164655,204328747652,1), (512851500,2450303744464,1), (535885655,3045956623277,1), (538366500,2730267081964,0), (546021000,2814256083214,0),
  (551124000,2870248750714,0), (558778500,2954237751964,1), (568984500,3066223086964,0), (571536000,3094219420714,0), (571606655,2654007950777,0), (589396500,56617208839,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (3233576548125, 84122549386, [
  (4493255,563698394648,1), (7555055,1336397206148,0), (17860500,2043865911886,1), (18781655,936049633523,0), (20312555,1322399039273,1), (21432600,1789099274761,0),
  (28576800,1279566000511,0), (28987655,278135790398,1), (31539155,922051466648,0), (34090655,1565967142898,0), (36642155,2209882819148,0), (39193655,2853798495398,1),
  (39293100,515266089136,1), (56033555,636488862398,1), (64297800,1965476177386,1), (65729255,3083368432148,1), (68280755,493707560273,0), (68791055,622490695523,0),
  (71442000,1455942903136,0), (76445555,2554237724273,1), (82158300,691642991761,1), (90223655,2797805827898,1), (92775155,208144956023,1), (100018800,2651386354261,0),
  (102981155,2783807661023,1), (107163000,2141853080011,0), (110735100,1887086442886,1), (114718055,2512243223648,1), (119310755,437714892773,0), (122372555,1210413704273,1),
  (124413755,1725546245273,0), (125023500,868019894386,1), (132578555,552499861148,0), (135130055,1196415537398,0), (142884000,2827763256886,1), (143805155,152152288523,1),
  (146456100,2572996619761,1), (151459655,2083899317273,1), (153600300,2063463345511,0), (160744500,1553930071261,1), (164316600,1299163434136,1), (165237755,2327467420898,0),
  (175443755,1669553577773,1), (175954055,1798336713023,1), (178605000,280096885636,1), (181057055,3086168065523,0), (183098255,367724058398,1), (189321300,2749373522386,0),
  (197386655,740075297273,0), (200037600,1985073611011,0), (210144155,726077130398,1), (214326000,966007062511,0), (217798655,2657824159148,0), (217898100,711240425386,0),
  (225042300,201707151136,0), (229025255,2257476586523,1), (229535555,2386259721773,1), (232186500,2925750425011,1), (234638555,440514526148,0), (237190055,1084430202398,0),
  (241782755,2243478419648,1), (242293055,2372261554898,0), (242902800,2161450513636,1), (253519655,1971913982273,0), (258622655,26168786648,1), (260763300,887617328011,1),
  (263725655,1314000139148,1), (267907500,378084053761,0), (271380155,12170619773,0), (273931655,656086296023,0), (278623800,2847360690511,0), (281586155,2587833324773,0),
  (288220055,1028437534898,0), (290261255,1543570075898,0), (295364255,2831401428398,1), (296484300,1573527504886,1), (307200600,809227593511,1), (312204155,614091795398,0),
  (324961655,600093628523,1), (325061100,2768970956011,1), (332205300,2259437681761,1), (336188255,199746055898,1), (348945755,185747889023,1), (349456055,314531024273,0),
  (350065800,985604496136,1), (367926300,2945347858636,0), (370888655,2489846156648,0), (375070500,2435814584386,1), (381094655,1831932313523,1), (392931000,1161981398761,0),
  (396403655,2461849822898,0), (410791500,3121724761261,1), (414363600,2866958124136,0), (432224100,1593124938511,1), (434676155,2419855322273,0), (439368300,1083591664261,1),
  (442330655,1118025802898,0), (456108755,1361593906523,0), (457228800,3043335026761,0), (457639655,1747943312273,0), (464373000,2533801752511,0), (467945100,2279035115386,1),
  (484685555,2106296384273,1), (500094000,3219711929386,0), (510810300,2455412018011,1), (513772655,2979781997273,0), (517954500,1945878743761,1), (521526600,1691112106636,0),
  (538267055,2694219393023,0), (539387100,417278921011,1), (546531300,3141322194886,1), (551024555,2680221226148,1), (554596655,348126624773,1), (557148155,992042301023,1),
  (564391800,1867489009261,1), (572457155,1621959810398,0), (575008655,2265875486648,1), (582252300,593655823636,1), (589396500,84122549386,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (14012165041875, 60674251034, [
  (850500,3578880192284,0), (2622155,4718844889912,1), (4323155,5689384459912,0), (5103000,7157744856659,1), (5953500,10675950797909,1), (12828155,10542082309912,1),
  (17080655,12968431234912,1), (18781655,13938970804912,1), (20482655,897345333037,1), (22183655,1867884903037,1), (26365500,11039903136659,1), (27286655,4779503613037,1),
  (29767500,11100561859784,0), (37422000,727920205409,1), (43375500,11343196752284,1), (45076500,4367443592909,0), (45927000,7885649534159,0), (48478500,4428102316034,1),
  (49399655,3384352981162,1), (53581500,11525172921659,0), (54502655,6295971691162,1), (63787500,11707149091034,1), (66339000,8249601872909,0), (68961155,533392994287,0),
  (73993500,11889125260409,0), (74064155,3445011704287,0), (75765155,4415551274287,1), (79947000,8492236765409,0), (84270155,9268249124287,0), (89373155,12179867834287,0),
  (91003500,12192418876034,1), (92775155,108781932412,1), (95256000,1759118498534,1), (97027655,2535130857412,1), (102130655,5446749567412,1), (107233655,8358368277412,1),
  (108864000,2001753391034,0), (109714500,5519959332284,0), (112266000,2062412114159,1), (117369000,9159482719784,0), (120841655,2110519795537,1), (122542655,3081059365537,1),
  (124243655,4051598935537,1), (130126500,5883911671034,1), (132748655,8904296785537,0), (133528500,5944570394159,1), (135300155,10360106140537,1), (137781000,9523435058534,1),
  (138702155,12301185280537,0), (145506155,2171178518662,0), (147207155,3141718088662,0), (151389000,9766069951034,0), (152239500,13284275892284,0), (160815155,10906034648662,0),
  (161595000,9948046120409,1), (162445500,13466252061659,0), (170100000,3093610407284,1), (178675655,7084535091787,1), (182077655,9025614231787,0), (183708000,3336245299784,0),
  (186259500,13890863123534,1), (188811000,10433315905409,0), (188881655,12907772511787,1), (192283655,836686609912,0), (195685655,2777765749912,0), (196465500,60674251034,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (14012165041875, 81061088503, [
  (1771655,4879317103904,0), (5173655,4939975827029,1), (9426155,8518840491404,0), (16159500,1294235551003,0), (19561500,5237052554128,0), (23034155,8761475383904,1),
  (23884655,12279681325154,1), (31468500,12030829544128,0), (33240155,8943451553279,0), (34020000,11484901036003,1), (34090655,12461657494529,1), (35721000,6450227016628,0),
  (41745155,2089015840154,1), (49329000,8209329987253,1), (51030000,3174655967878,0), (53581500,2628727459753,1), (55282500,11606218482253,1), (55353155,2331650732654,1),
  (57904655,12886268556404,1), (60456155,9428721338279,0), (62937000,9968432957878,1), (67189500,4387830430378,0), (68110655,13068244725779,0), (68961155,2574285625154,0),
  (71442000,12819392944753,1), (73213655,6153150289529,0), (74064155,9671356230779,0), (83349000,5601004892878,1), (85050000,566330873503,1), (94405500,7906036371628,1),
  (94476155,10035308569529,0), (97878155,10095967292654,1), (100359000,11302924866628,1), (105532655,13735490680154,1), (106312500,687648319753,0), (111486155,10338602185154,1),
  (113187155,3362849025779,0), (113967000,13062027837253,1), (114037655,6881054967029,1), (116518500,12516099329128,0), (116589155,3423507748904,0), (121692155,10520578354529,0),
  (131827500,9240528280378,0), (131898155,10702554523904,0), (134379000,8694599772253,1), (134449655,7245007305779,0), (139482000,7602742756003,1), (140332500,12091488267253,0),
  (142033500,7056814247878,1), (142104155,10884530693279,1), (148057655,7487642198279,1), (157342500,3781243199128,1), (159043500,12758734221628,1), (159114155,11187824308904,1),
  (163366655,754523931404,0), (165847500,6632203186003,1), (167548500,1597529166628,0), (175203000,13971908684128,0), (176974655,997158823904,1), (177825155,4515364765154,0),
  (180376655,1057817547029,0), (185409000,11788194651628,0), (185479655,8154888152654,0), (190512000,10696337635378,0), (193063500,10150409127253,1), (196465500,81061088503,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (14012165041875, 175419102253, [
  (2962355,1614529828154,1), (4252500,8606981616628,1), (5854055,2366697994904,0), (10106555,5945562659279,1), (13678655,1104996553904,0), (20822855,5436029385029,0),
  (21333155,4744519941404,0), (22963500,9274227571003,1), (23714555,6188197551779,1), (23814000,13762973082253,1), (24664500,4239553551628,0), (29668055,2791309056779,1),
  (30618000,7636442046628,1), (31539155,4926496110779,1), (33169500,7090513538503,0), (34090655,1468948892654,0), (34870500,2055839519128,1), (35721000,6544585030378,1),
  (39533855,12775734883154,1), (39973500,963982502878,1), (41674500,9941473525378,0), (42525000,418053994753,0), (45827555,13588561773029,1), (46777500,8849616509128,1),
  (48478500,3814942489753,1), (50080055,3155261395529,0), (51030000,3269013981628,0), (52731000,12246505004128,0), (55353155,5351107172654,1), (55693355,9560822557529,0),
  (59095355,9621481280654,1), (61136555,6855443506154,0), (63347855,13200345945029,1), (63688055,3397896288029,0), (64198355,2706386844404,1), (64638000,5028116952253,0),
  (66339000,14005607974753,0), (69301355,9803457450029,0), (70591500,8425005447253,0), (71442000,12913750958503,1), (71852855,6345910231904,1), (74404355,2888363013779,1),
  (74914655,2196853570154,1), (75694500,7333148431003,1), (76545000,11821893942253,1), (76955855,13442980837529,1), (77395500,2298474411628,0), (79096500,11275965434128,1),
  (80797500,6241291414753,0), (82058855,6527886401279,1), (82498500,1206617395378,0), (84199500,10184108417878,1), (86751000,9638179909753,0), (87161855,13624957006904,1),
  (89713355,10167409788779,0), (92704500,13035068404753,0), (92775155,6018353127029,1), (95256000,12489139896628,1), (96957000,7454465877253,0), (98658000,2419791857878,0),
  (101110055,4065142242404,0), (102060000,6362608861003,1), (103661555,607595024279,0), (103761000,1327934841628,1), (104171855,13928250622529,0), (104611500,5816680352878,0),
  (106383155,6260988019529,0), (108424355,3494950245029,0), (108934655,2803440801404,0), (110975855,37403026904,1), (111415500,13702314359128,0), (114377855,98061750029,0),
  (114718055,4307777134904,0), (116518500,12610457342878,1), (116929355,10652679573779,1), (117269555,850229916779,1), (117369000,3087037812253,0), (118970555,7886641799279,0),
  (119821055,11404847740529,0), (119920500,2541109304128,1), (122472000,1995180796003,1), (123322500,6483926307253,0), (124243655,10082487576404,1), (127985855,340696642529,0),
  (128425500,5392069291003,1), (129276000,9880814802253,1), (130537355,10895314466279,1), (132238355,3919561306904,0), (132678000,13823631805378,1), (135640355,3980220030029,0),
  (137681555,1214182255529,1), (137781000,12731774789128,0), (138191855,522672811904,1), (142884000,11639917772878,1), (142954655,3410028032654,0), (143734500,2116498242253,1),
  (145846355,4162196199404,1), (146286000,1570569734128,0), (146696855,7680402140654,0), (148738055,4914364366154,1), (150538500,10002132248503,1), (154691555,1517475871154,1),
  (155641500,8910275232253,1), (156052355,4344172368779,1), (156392555,8553887753654,0), (157243055,12072093694904,1), (159043500,12853092235378,1), (159114155,195115707029,1),
  (159964655,3713321648279,0), (162005855,947283873779,1), (164217155,7292186312654,1), (164557355,11501901697529,0), (164997000,2237815688503,1), (167959355,11562560420654,0),
  (170100000,1145958672253,0), (170950500,5634704183503,0), (173502000,5088775675378,0), (175613855,1189918766279,1), (176053500,4542847167253,0), (177825155,7534821205154,1),
  (179455500,8485664170378,1), (184558500,7393807154128,0), (185819855,1371894935654,1), (186259500,2359133134753,1), (188371355,11926512759404,1), (188711555,2124063102404,1),
  (189661500,6301950137878,1), (191362500,1267276118503,1), (193914000,721347610378,0), (196465500,175419102253,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (14012165041875, 447542107409, [
  (410855,10232048836162,1), (1261355,10717318621162,1), (2891700,1199710274159,1), (3742200,4717916215409,1), (7994700,8296780879784,1), (8065355,587311859287,1),
  (10616855,2043121214287,1), (11056500,4147724218034,0), (11467355,2528390999287,1), (13608000,690176999909,0), (14018855,3984200354287,1), (14869355,4469470139287,1),
  (15309000,7726588882409,0), (18711000,7787247605534,1), (19121855,6895819064287,0), (19972355,7381088849287,1), (21262500,4329700387409,1), (21602700,8539415772284,1),
  (22523855,8836898204287,1), (23473800,10674602826284,1), (24224855,9807437774287,1), (26025300,7217055608159,1), (28917000,7969223774909,1), (29767500,11487429716159,0),
  (31879355,162700797412,0), (32729855,647970582412,1), (36131855,2589049722412,1), (36982355,3074319507412,1), (37081800,10917237718784,0), (37832855,3559589292412,0),
  (39123000,8151199944284,0), (39633300,7459690500659,1), (41334300,483937341284,0), (42085355,5985938217412,1), (42184800,4002143282534,0), (45076500,4754311449284,1),
  (47188355,8897556927412,1), (47628000,1296764231159,1), (49739855,10353366282412,0), (51030000,1357422954284,1), (53921700,2109591121034,1), (54842855,13264984992412,0),
  (58684500,4996946341784,0), (60045300,7823642839409,0), (61576200,5749114508534,1), (62497355,3620248015537,0), (65048855,5076057370537,0), (66749855,6046596940537,0),
  (68890500,5178922511159,0), (71101800,11523824950034,0), (71442000,1721375293034,1), (71782200,5931090677909,1), (72703355,9443485435537,1), (74333700,2473543459784,0),
  (77055300,8126936455034,0), (78756300,1151183295659,0), (79507355,13325643715537,1), (79606800,4669389236909,0), (80357855,13810913500537,1), (82058855,769288028662,0),
  (82498500,5421557403659,1), (82909355,1254557813662,0), (83759855,1739827598662,1), (87161855,3680906738662,1), (89713355,5136716093662,1), (90563855,5621985878662,1),
  (91414355,6107255663662,1), (93965855,7563065018662,1), (95596200,6355701739784,0), (100359000,9243056960534,0), (108424355,1800486321787,0), (111075300,8733523686284,1),
  (114377855,5197374816787,0), (115157700,3201448137284,0), (116078855,6167914386787,0), (119070000,2570597416784,0), (121181855,9079533096787,0), (124683300,8976158578784,1),
  (125434355,11505882021787,1), (126284855,11991151806787,0), (128935800,12555023243159,1), (133018200,7022947694159,0), (135229500,13367850133034,0), (135640355,3316954399912,0),
  (137341355,4287493969912,0), (138631500,13428508856159,0), (139042355,5258033539912,1), (139892855,5743303324912,1), (142543800,12797658135659,1), (142884000,2995208478659,0),
  (143294855,7684382464912,1), (143734500,6513414419909,0), (144145355,8169652249912,0), (146626200,7265582586659,1), (148497300,9400769640659,0), (148837500,13610485025534,0),
  (149177700,3808035368534,1), (150949355,12051810529912,0), (151389000,10152937807409,1), (153940500,6695390589284,0), (156492000,3237843371159,1), (156902855,1436533983037,0),
  (157753355,1921803768037,0), (161595000,10334913976784,0), (162005855,4348152693037,1), (164486700,11087082143534,0), (164656800,6185857315034,1), (165407855,6289231833037,1),
  (166698000,3419819540534,0), (167959355,7745041188037,1), (168909300,9764721979409,1), (169249500,13974437364284,1), (169660355,8715580758037,0), (175613855,12112469253037,1),
  (177314855,13083008823037,1), (179015855,41383351162,0), (179965800,13464904090034,1), (182517300,10007356871909,0), (183197700,4414622599784,0), (183268355,2467732276162,0),
  (183708000,3723113156159,0), (186670355,4408811416162,1), (187960500,7301977820534,0), (190072355,6349890556162,0), (190512000,3844430602409,0), (191773355,7320430126162,0),
  (192623855,7805699911162,0), (193914000,3905089325534,0), (195175355,9261509266162,1), (196465500,447542107409,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (25221897075375, 180233989258, [
  (10716300,17759131950883,0), (12247200,13064146781008,0), (13778100,8369161611133,0), (14188955,23861764566119,1), (16839900,24201088346758,1), (24905255,6282866604494,1),
  (29497955,9558437653244,1), (32148900,2473133723383,1), (45927000,10662061345258,0), (48988800,1272091005508,1), (53581500,12409032571258,0), (66239555,10541108967869,0),
  (67359600,20597960193133,0), (70832255,13816680016619,1), (71952300,6513004683508,0), (73894055,16000394049119,0), (88792200,5311961965633,1), (89203055,1697067136244,0),
  (99919355,9340066249994,1), (101039400,18195874757383,1), (107163000,24637831153258,1), (110635655,16983065363744,1), (120941100,7604861699758,0), (122472000,2909876529883,0),
  (130537355,5955309499619,0), (138191855,11414594580869,0), (139311900,1708833812008,1), (142373700,17540760547633,1), (144315455,15782022645869,1), (154620900,5202776264008,0),
  (159624455,1478695732994,0), (162686255,3662409765494,1), (164217155,4754266781744,1), (174522600,19833660281758,0), (181057055,16764693960494,1), (192893400,13937632394008,0),
  (195955200,4547662054258,1), (196366055,2461367047619,0), (205140600,1599648110383,1), (208613255,11196223177619,1), (216267755,16655508258869,0), (226984055,24298507372619,1),
  (241882200,15029489410258,0), (245354855,12178894492244,0), (263725655,59281611869,0), (266787455,2242995644369,0), (271380155,5518566693119,0), (278623800,3237433634758,1),
  (283216500,14374375200508,0), (289750955,18620850888119,0), (292812755,20804564920619,1), (293932800,6731376086758,0), (296994600,22563302822383,0), (298525500,17868317652508,1),
  (300056400,13173332482633,0), (305059955,4317523975244,1), (312714455,9776809056494,0), (315365400,16667274934633,0), (318838055,14144237121494,0), (323430755,17419808170244,1),
  (328023455,20695379218994,0), (331085255,22879093251494,1), (333736200,10771247046883,0), (347514300,18960174668758,0), (352517855,12943194403619,0), (353637900,180233989258,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (25221897075375, 202071129583, [
  (6123600,6644027525458,1), (19901700,14832955147333,0), (22963500,5442984807583,0), (52050600,17125854881458,1), (53581500,12430869711583,1), (63177755,14100562840844,1),
  (84610355,4164663992969,0), (92264855,9623949074219,0), (95326655,11807663106719,0), (99919355,15083234155469,0), (128595600,9373670066083,1), (129006455,10606620388844,1),
  (148497300,24004554083833,1), (148908155,24800761600094,1), (151969955,1762578557219,1), (156562655,5038149605969,0), (159624455,7221863638469,1), (162275400,6971584630333,1),
  (162686255,9405577670969,1), (180646200,1075556742583,0), (193304255,6020820920594,1), (194424300,9264484364458,1), (200547900,15706440760333,1), (212795100,3368456476708,0),
  (214326000,23895368382208,1), (231165900,22694325664333,1), (232696800,17999340494458,0), (246474900,966371040958,0), (253009355,23381347478969,1), (260663855,3618735484844,1),
  (264845700,20292240228583,1), (285158255,21088447744844,0), (292812755,1325835750719,1), (312714455,15519976961969,1), (320368955,20979262043219,1), (321489000,23131068470833,0),
  (341801555,11043363195344,0), (342921600,7845070243333,0), (349456055,16502648276594,1), (353637900,202071129583,0)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (25221897075375, 583007910808, [
  (1601555,5914061567894,1), (3132455,7005918584144,0), (5443200,9111624382183,1), (9256055,11373346649144,1), (12247200,13466920702558,0), (13848755,14648917697894,0),
  (16570355,24997295863019,0), (16910555,16832631730394,1), (20752200,12605566834183,0), (21503255,20108202779144,1), (22283100,7910581664308,0), (24224855,5234683868894,1),
  (32148900,2875907644933,0), (34530300,20794494456058,1), (35210700,18707834380558,0), (36812255,5804875866269,0), (37592100,11404524116308,0), (48988800,1674864927058,0),
  (50519700,22201776832558,0), (50590355,15631589012519,0), (52050600,17506791662683,0), (53311955,758070102269,1), (55112400,8116821322933,0), (55183055,18907160061269,1),
  (57493800,813511058683,0), (68890500,16305748944808,0), (73553855,6787547180894,1), (79337255,19319639378519,1), (80868155,20411496394769,1), (82668600,24494676566683,0),
  (87331955,16614260327144,0), (89642700,3106410792808,0), (99579155,127219381769,0), (101039400,18598648678933,1), (102570300,13903663509058,1), (107233655,5586504463019,0),
  (108693900,20345619904933,0), (114888155,11045789544269,1), (119410200,12702620791183,0), (120671555,23577881741894,1), (121791600,5399310526933,1), (124002900,23839562356933,0),
  (128666255,20872502690519,1), (139042355,11458268861519,0), (139382555,3293604728894,1), (143975255,6569175777644,0), (156151800,910565015683,0), (157682700,21437476921183,1),
  (160744500,12047506581433,0), (163125900,4744196317183,1), (165407855,21855174005144,0), (174593255,3184419027269,0), (181496700,24070065504808,0), (184969355,18992082273644,1),
  (189831600,23730376655308,0), (195955200,4950435975808,1), (196025855,18470417254769,1), (203340155,6872469393269,1), (206671500,22529333937433,0), (209463755,11239897458269,1),
  (211334855,4167090341894,0), (212795100,3749393257933,1), (214056455,14515468507019,0), (216707400,16972994899183,0), (217118255,16699182539519,0), (225042300,16633306049683,1),
  (226643855,15085660504394,1), (228104100,7243335709933,1), (229635000,2548350540058,1), (230485500,25161922521058,0), (240421955,24912373650644,1), (243143555,10038854740394,1),
  (248005800,21874219727683,0), (248856300,19265894633308,0), (250387200,14570909463433,1), (260253000,9536235444058,1), (261783900,4841250274183,1), (262634400,2232925179808,0),
  (266447255,18252045851519,1), (273761555,6654097990019,1), (274101755,23711330932769,1), (277092900,8335192726183,1), (289410755,9408004019894,0), (292472555,11591718052394,0),
  (303118200,4186136064433,1), (304719755,20326574182394,1), (307781555,22510288214894,1), (318427200,7680078516433,0), (330745055,13666246383269,1), (336528455,976441505519,0),
  (336868655,18033674448269,1), (338328900,22310962534183,0), (338399555,19125531464519,1), (344523155,23492959529519,1), (350576100,9972978250558,1), (353637900,583007910808,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (42036495125625, 42322957328, [
  (70655,6939396153379,0), (5173655,1662087241504,0), (7654500,10960893119828,1), (12417300,15886381437578,0), (15379655,33143964543379,0), (20071800,26804951600078,1),
  (20482655,27866655631504,1), (22963500,32798033444828,0), (30688655,17312037807754,0), (32319000,27460065809828,0), (35791655,12034728895879,1), (38272500,12598678644203,1),
  (43446155,25137013090879,1), (50689800,28442737124453,1), (51100655,38239297285879,1), (53581500,34435818969203,1), (55282500,18179281171703,0), (58755155,9305086355254,0),
  (61306655,27684679462129,0), (66409655,22407370550254,0), (68890500,14236464168578,0), (68961155,40786963657129,0), (73653300,19161952486328,1), (74064155,35509654745254,1),
  (76615655,11852752726504,0), (89373155,19677728009629,0), (96616800,9881167848203,0), (99678600,31063193963453,0), (104682155,3845801274004,1), (107233655,22225394380879,0),
  (112336655,16948085469004,0), (119580300,600383210078,1), (119991155,30050369664004,1), (127645655,1116158733379,0), (130126500,17512035217328,1), (130296600,32700979487828,0),
  (131827500,1255497419828,0), (134889300,22437523535078,1), (135300155,14218442928379,0), (142954655,27320727123379,0), (145605600,12501624687203,0), (147136500,23092637744828,1),
  (150609155,40423011318379,0), (153090000,8231250579203,0), (153160655,16766109299629,1), (157852800,13156738896953,0), (162445500,2893282944203,0), (165918155,24591084582754,0),
  (168469655,934182564004,0), (173572655,37693368777754,0), (176053500,40986961066703,1), (177754500,24730423269203,0), (180816300,3875954258828,0), (181227155,8759157847129,0),
  (183878100,25057980374078,0), (188470800,14794524421328,0), (196125300,25713094583828,1), (196536155,34963726237129,0), (199087655,11306824218379,0), (204190655,6029515306504,1),
  (206742155,24409108413379,0), (211434300,5513739783203,0), (216027000,37286778956078,1), (219499655,32234083696504,1), (221980500,22425391790453,0), (222051155,8577181677754,0),
  (226743300,27350880108203,1), (227154155,3299872765879,0), (229705655,21679465872754,1), (231336000,17087424155453,1), (234397800,38269450270703,1), (234808655,16402156960879,1),
  (237289500,2226036989828,1), (237459600,17414981260328,1), (244944000,13144607152328,0), (250117655,570230225254,1), (252598500,24063177314828,1), (252768600,39252121585328,1),
  (257772155,13672514420254,0), (265015800,39907235795078,1), (265426655,26774798615254,0), (269608500,29643779842328,1), (273081155,39877082810254,0), (275632655,16220180791504,0),
  (280324800,19707880994453,0), (280735655,10942871879629,1), (283287155,29322464986504,1), (284917500,9444425041703,1), (287979300,30626451156953,0), (288390155,24045156074629,0),
  (290941655,388254055879,1), (298525500,5501608038578,0), (303699155,8213229339004,1), (306180000,16420178201078,0), (306250655,26592822445879,1), (306350100,31609122471578,1),
  (310942800,21345666518828,1), (311353655,21315513534004,1), (314004600,491197508453,0), (319008155,34417797729004,0), (321489000,38257318526078,1), (321659100,11409767670953,1),
  (326662655,5483586798379,1), (329143500,7139393562953,0), (329313600,22328337833453,0), (334317155,18585870993379,0), (341560800,22983452043203,0), (341971655,31688155188379,1),
  (352177655,21133537364629,0), (353808000,23638566252953,0), (357280655,15856228452754,1), (359761500,8777179087328,0), (359931600,23966123357828,0), (364935155,28958512647754,1),
  (372178800,24621237567578,0), (375070500,30614319412328,1), (375141155,18403894824004,0), (375240600,3766768557203,0), (379833300,35539807730078,0), (380244155,13126585912129,0),
  (382895100,14685338719703,0), (387487800,4421882766953,1), (395142300,15340452929453,1), (395553155,39331154302129,0), (398104655,15674252283379,1), (407389500,15995567139203,0),
  (410451300,37177593254453,1), (418516655,36601511761504,1), (420997500,12052750136078,1), (425760300,16978238453828,0), (436476600,7042339605953,0), (441480155,33871869220879,1),
  (448723800,7697453815703,1), (449134655,4937658290254,1), (451615500,13690535660453,1), (453316500,39470492988578,1), (459270000,24609105822953,1), (459340655,36419535592129,0),
  (464032800,29534594140703,1), (464443655,31142226680254,0), (466924500,35527675985453,1), (474649655,20587608856504,0), (479341800,9335239340078,0), (482403600,30517265455328,1),
  (487407155,28412584139629,1), (489958655,4755682120879,0), (494650800,31172379665078,0), (495061655,41514868334629,1), (497542500,37165461509828,1), (499243500,20908923712328,1),
  (502716155,12580657404004,0), (505267655,30960250510879,0), (505367100,21236480817203,1), (509959800,10973024864453,0), (512851500,16966106709203,0), (520576655,15128323775254,1),
  (520676100,1037126016578,0), (528160500,38803247034203,1), (528231155,28230607970254,0), (532923300,1692240226328,1), (533334155,22953299058379,1), (543469500,18603892233578,0),
  (543540155,12398681234629,1), (548232300,23529380551328,1), (548643155,7121372322754,0), (551124000,29522462396078,0), (551194655,25500965429629,0), (555886800,34447950713828,0),
  (556297655,20223656517754,0), (558948600,13593481703453,0), (566433000,9323107595453,1), (566503655,9669038694004,0), (568134000,35103064923578,1), (571606655,4391729782129,1),
  (574087500,20241677757953,0), (574158155,22771322889004,0), (574257600,35430622028453,1), (579261155,17494013977129,1), (589396500,42322957328,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (54970801318125, 654214546456, [
  (3472655,27877065153533,1), (8575655,5270025650408,1), (18781655,15026747962283,0), (21432600,7650498350581,0), (28987655,24783470274158,1), (49399655,44296914897908,0),
  (52050600,41204104349956,1), (54091800,47105731504456,0), (59605655,54053637209783,0), (64297800,21643065958831,1), (69811655,8839558203533,0), (72462600,45249574576831,1),
  (84709800,25688536185706,1), (89812800,40442604071956,0), (97977600,9078311371831,1), (108183600,38586447144331,1), (120430800,19025408753206,1), (122472000,24927035907706,0),
  (125944655,35016130259783,0), (128595600,42631917371206,1), (140842800,23070878980081,1), (141253655,22165813068533,0), (149007600,46677387598081,0), (156151800,12362281320706,0),
  (156562655,9315495877283,0), (176974655,28828940501033,0), (182077655,6221900997908,0), (202489655,25735345621658,1), (205140600,44059730392456,0), (207181800,49961357546956,1),
  (215346600,18597064846831,0), (217798655,12885028430408,0), (232696800,13790094341956,0), (233107655,34711239158,0), (234738000,19691721496456,1), (253108800,17835564568831,0),
  (263314800,47343700341331,0), (263725655,29304878174783,0), (273931655,39061600486658,1), (299035800,40680572908831,1), (309652655,45724727919158,0), (339859800,48771513362581,0),
  (340270655,20024093536658,1), (375580800,42108385930081,0), (385786800,16645720384456,1), (386197655,36443943281033,0), (406198800,20691190611331,0), (411712655,33350348401658,0),
  (441919800,14028063178831,1), (443961000,19929690333331,1), (447433655,40013475834158,1), (462331800,18073533405706,1), (467845655,4556119139783,0), (470496600,41680042023706,1),
  (492949800,51627139405081,0), (498463655,33826286075408,1), (501114600,20262846704956,1), (518464800,15455876200081,0), (529081655,8125651692908,0), (530712000,50865639127081,1),
  (536835600,13599719272456,0), (539287655,17882374004783,1), (554596655,5032056813533,1), (557247600,17645189499331,1), (569494800,53054952426331,1), (575008655,24545501437283,1),
  (605626655,53815668372908,0), (607257000,52293452148331,0), (615421800,20929159448206,0), (631141655,50722073493533,1), (635833800,24974629675081,0), (637875000,30876256829581,0),
  (646450655,37871756302283,0), (659307600,37872540633706,1), (661759655,25021439111033,0), (671965655,34778161422908,1), (677068655,12171121919783,1), (692377655,54291606046658,0),
  (702583655,9077527040408,0), (715440600,35254883428081,1), (717892655,51198011167283,0), (719523000,47058137737081,0), (743407655,48104416287908,1), (748510655,25497376784783,0),
  (753613655,2890337281658,1), (789334655,9553464714158,0), (791985600,36682696449331,0), (804232800,17121658058206,1), (809746655,29066909337908,0), (814438800,46629793830706,1),
  (819952655,38823631649783,1), (822603600,15265501130581,1), (852201000,45868293552706,1), (860776655,22879719579158,0), (872613000,49913763779581,1), (876085655,10029402387908,0),
  (878736600,12647843924956,1), (886291655,19786124699783,1), (906703655,39299569323533,1), (909354600,46201449924331,0), (911806655,16692529820408,0), (916909655,49056291635408,1),
  (927115655,3842212629158,1), (928746000,47296106573956,0), (936910800,15931813873831,0), (947116800,45439949646331,0), (952630655,748617749783,1), (957733655,33112379564783,0),
  (959364000,25878911255206,1), (979776000,29924381482081,1), (983248655,30018784685408,1), (985899600,47629262945581,1), (1003660655,49532229309158,0), (1029175655,46438634429783,1),
  (1044073800,50913232894456,1), (1054279800,25450567348831,1), (1059382800,40204635235081,0), (1071630000,20643596843956,0), (1075102655,7887682856033,0), (1090411655,50008166982908,0),
  (1100617655,4794087976658,1), (1126132655,1700493097283,1), (1135927800,41632448256331,1), (1146544655,21213937721033,0), (1148175000,22071409865206,1), (1156339800,45677918483206,1),
  (1161853655,8363620529783,1), (1166545800,20215252937581,0), (1177162655,50484104656658,0), (1178793000,654214546456,1)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (54970801318125, 1421003020831, [
  (70655,12514854684158,1), (20412000,5466473247706,1), (51100655,6327664925408,1), (117369000,10939756495831,1), (127575000,40447892268331,0), (142884000,29739294608956,0),
  (142954655,39167364414158,0), (173502000,8322099290206,1), (199087655,10373135152283,1), (204120000,41875705289581,0), (219499655,29886579776033,0), (229635000,5704442084581,1),
  (239841000,35212577857081,1), (260253000,39258048083956,0), (265426655,46306429520408,0), (295974000,32594920651456,0), (296044655,20605795137908,1), (336798000,40685861105206,1),
  (362313000,4514597900206,1), (413413655,50351899747283,1), (418516655,27744860244158,0), (423619655,5137820741033,0), (433825655,14894543052908,0), (438928655,47258304867908,0),
  (479682000,14033351375206,1), (525609000,36878359715206,0), (556297655,22033608159158,1), (571536000,4752566737081,1), (586915655,51303775094783,1), (602154000,38306172736456,1),
  (637945655,45116585336033,0), (648151655,54873307647908,1), (653254655,32266268144783,1), (658287000,35688515530831,0), (663460655,42022990456658,0), (668493000,10225849985206,0),
  (678699000,39733985757706,0), (694008000,29025388098331,1), (704284655,26079078386033,0), (724696655,45592523009783,1), (734902655,378444003533,1), (770553000,30453201119581,1),
  (785932655,49162055562908,0), (790965000,34498671346456,1), (801241655,36311738371658,1), (862477655,39881270924783,1), (867580655,17274231421658,0), (877716000,10463818822081,1),
  (898128000,14509289048956,0), (903231000,29263356935206,0), (923643000,33308827162081,1), (959434655,50113930910408,1), (964467000,41399767615831,1), (979776000,30691169956456,1),
  (989982000,5228504410831,1), (1000258655,34170018839783,0), (1025773655,31076423960408,1), (1030806000,13319444864581,0), (1071700655,47496273704783,0), (1081906655,2282194698533,0),
  (1097145000,40209923431456,0), (1097215655,44402678825408,1), (1153278000,37592266225831,1), (1163554655,25365171875408,1), (1168657655,2758132372283,1), (1178793000,1421003020831,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (79402268570625, 223804929064, [
  (340200,77769916572064,1), (680400,75913759644439,0), (751055,38977508504702,0), (2381400,66632975006314,1), (3742200,59208347295814,1), (5854055,21447137521577,0),
  (7484400,38790621091939,1), (7555055,42071103384077,1), (8845200,31365993381439,0), (9185400,29509836453814,0), (9256055,62695069246577,1), (10206000,23941365670939,0),
  (10886400,20229051815689,0), (10957055,3916766538452,1), (12247200,12804424105189,0), (12658055,24540732400952,1), (14288400,1667482539439,0), (15649200,73645123399564,1),
  (16060055,65788664125952,0), (17350200,64364338761439,0), (17761055,7010361417827,1), (19462055,27634327280327,1), (21163055,48258293142827,0), (22864055,68882259005327,1),
  (24565055,10103956297202,0), (25515000,19816572498439,1), (25855200,17960415570814,0), (26266055,30727922159702,1), (27556200,8679630932689,1), (27896400,6823474005064,0),
  (29597400,76944957937564,0), (29668055,71975853884702,1), (31369055,13197551176577,0), (32319000,62095702516564,1), (32999400,58383388661314,0), (33070055,33821517039077,0),
  (35721000,43534133240314,1), (36472055,75069448764077,1), (37762200,32397191674564,1), (38102400,30541034746939,0), (38173055,16291146055952,1), (39803400,21260250108814,0),
  (39874055,36915111918452,0), (41164200,13835622398314,1), (41575055,57539077780952,1), (43276055,78163043643452,1), (44906400,72820164765064,0), (44977055,19384740935327,0),
  (45927000,67251693982189,1), (46678055,40008706797827,1), (47628000,57970909344064,1), (47968200,56114752416439,0), (48308400,54258595488814,1), (48379055,60632672660327,0),
  (50080055,1854369952202,0), (51710400,35697026212564,0), (53071200,28272398502064,1), (53482055,43102301677202,0), (55183055,63726267539702,1), (56884055,4947964831577,0),
  (58514400,77976156230689,1), (59535000,72407685447814,1), (59875200,70551528520189,1), (60286055,46195896556577,0), (61987055,66819862419077,1), (63277200,51989959243939,1),
  (63617400,50133802316314,1), (64978200,42709174605814,0), (65318400,40853017678189,0), (65389055,28665525573452,1), (66339000,35284546895314,0), (66679200,33428389967689,0),
  (67019400,31572233040064,1), (67090055,49289491435952,1), (68040000,26003762257189,0), (70492055,11135154590327,1), (71442000,7442192980939,0), (71782200,5586036053314,1),
  (72122400,3729879125689,0), (72193055,31759120452827,1), (73483200,75707519985814,0), (73823400,73851363058189,1), (73894055,52383086315327,1), (75184200,66426735347689,0),
  (75524400,64570578420064,1), (75595055,73007052177827,0), (77225400,55289793781939,0), (77296055,14228749469702,1), (78246000,49721322999064,0), (78586200,47865166071439,0),
  (78997055,34852715332202,0), (80627400,36728224505689,0), (80698055,55476681194702,1), (82399055,76100647057202,1), (83349000,21878969084689,1), (83689200,20022812157064,0),
  (84029400,18166655229439,1), (85730400,8885870591314,0), (85801055,37946310211577,1), (87091200,1461242880814,0), (90833400,60445785247564,0), (90904055,20415939228452,0),
  (92534400,51165000609439,1), (92605055,41039905090952,0), (93555000,45596529826564,0), (94235400,41884215971314,0), (94306055,61663870953452,0), (95596200,34459588260814,0),
  (96957000,27034960550314,0), (97637400,23322646695064,0), (97708055,23509534107827,1), (99338400,14041862056939,0), (100699200,6617234346439,0), (101110055,64757465832827,0),
  (102811055,5979163124702,0), (103761000,69314090568439,0), (104512055,26603128987202,0), (105462000,60033305930314,0), (106213055,47227094849702,0), (107503200,48896364364564,1),
  (107843400,47040207436939,0), (107914055,67851060712202,0), (109615055,9072758004077,0), (110905200,30334795088314,0), (111245400,28478638160689,1), (111316055,29696723866577,1),
  (112606200,21054010450189,0), (112946400,19197853522564,0), (114307200,11773225812064,0), (114718055,70944655591577,1), (116419055,12166352883452,1), (118120055,32790318745952,1),
  (119410200,63333140468314,0), (119750400,61476983540689,0), (119821055,53414284608452,1), (120771000,55908512757814,0), (121522055,74038250470952,0), (122812200,44771571192064,0),
  (123152400,42915414264439,1), (124513200,35490786553939,1), (124924055,35883913625327,1), (126554400,24353844988189,0), (126625055,56507879487827,0), (127915200,16929217277689,0),
  (128255400,15073060350064,0), (128326055,77131845350327,1), (129276000,9504589567189,0), (129616200,7648432639564,1), (129956400,5792275711939,0), (130027055,18353542642202,0),
  (130977000,223804929064,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (79402268570625, 225452177641, [
  (2452055,34934463365738,0), (2792255,24003761458613,0), (11907000,65190944644516,0), (17690400,40029706292266,1), (19802255,33284546096738,0), (21092400,1875369446641,1),
  (26266055,63808015573238,1), (27216000,12599831695141,1), (31978800,38586028681891,0), (38173055,78244791676988,0), (39803400,69934456792891,0), (41504400,11156154084766,1),
  (41915255,37409339269238,0), (43276055,73088800211363,0), (44906400,52404085809766,0), (50420255,2348597302988,0), (62937000,48691771954516,1), (63617400,41060904585391,1),
  (68720400,23530533602266,0), (69471455,25447439068988,1), (70421400,44154499464766,0), (73894055,42152851417613,1), (74234255,31222149510488,1), (77636255,1317399009863,0),
  (79337255,26066158044863,0), (83349000,57972556592641,0), (87842255,70407684649238,1), (89132400,32811318240391,1), (101039400,18374542136641,1), (102811055,65870412159488,1),
  (107163000,29099004385141,0), (109955255,74532477821738,1), (110565000,70346936110141,1), (114718055,904919692613,0), (115058255,69376486356113,0), (130977000,225452177641,0)
])

set_option maxRecDepth 4096 in
private def orb25 : Orbit := (79402268570625, 775424600641, [
  (4833455,23660028694238,0), (14628600,35217447591016,0), (20752200,45941909839516,1), (23204255,68620274274488,1), (28987655,41602878994613,0), (29937600,62028603212266,0),
  (35451455,72126348471113,0), (40554455,66970357005488,0), (41844600,47591827108516,0), (47628000,22430588756266,1), (50420255,67589075981363,0), (51030000,63678520481266,1),
  (52461455,2004864538613,1), (52801655,70476431202113,0), (54772200,61409884236391,0), (57904655,65320439736488,0), (58925255,32528334015113,1), (62256600,56872611746641,0),
  (65658600,18718274901016,0), (71442000,72959305119391,1), (76275455,30878416746113,0), (80287200,53160297891391,0), (88522655,34384490942738,0), (89472600,69246991264141,0),
  (94986455,64907960419238,0), (98658000,5931416066266,0), (104101200,24286745683891,0), (112336655,63258043150238,0), (119070000,15212200704391,0), (129346655,72538827788363,1),
  (130367255,39746722066988,1), (130977000,775424600641,0)
])

set_option maxRecDepth 4096 in
private def orb26 : Orbit := (79402268570625, 1119157365016, [
  (70655,28884766712738,1), (1431455,64564227654863,1), (7144200,40098452845141,1), (7824600,32467585476016,0), (9525600,53091551338516,1), (11226600,73715517201016,1),
  (12927600,14937214492891,1), (18030600,76809112080391,1), (18441455,73845012292988,1), (22113000,31023907865641,0), (22183655,33009559885238,0), (23204255,217454163863,0),
  (23544455,68689020827363,1), (26946455,38784270326738,0), (27216000,13493536882516,1), (27556200,49379237483266,1), (28307255,74463731268863,0), (30688655,77351086489613,0),
  (32049455,33628278861113,1), (33339600,24217999131016,0), (40554455,77969805465488,0), (42255455,23316295929863,1), (50760455,67657822534238,0), (51030000,64022253245641,0),
  (52121255,23935014905738,0), (54502655,26822370126488,1), (54772200,61753617000766,1), (55863455,62501831068613,0), (58174200,23599280155141,0), (59265455,32597080567988,1),
  (60555600,36592378648516,1), (62256600,57216344511016,1), (64028255,38371791009488,1), (67359600,39685973527891,1), (69060600,60309939390391,0), (69741000,52679072021266,1),
  (70761600,1531636682266,0), (71442000,73303037883766,0), (75184200,71034401638891,1), (76275455,41877865206113,0), (78586200,32880064793266,0), (81718655,25791171833363,1),
  (82739255,72401334682613,0), (84369600,7718826441016,1), (89472600,69590724028516,1), (92874600,31436387182891,1), (93625655,40227947937113,0), (94986455,75907408879238,0),
  (95326655,64976706972113,1), (99749255,2279850750113,0), (100089455,70751417413613,1), (102400200,4006512585766,0), (104852255,76526127855113,0), (105462000,9368743710016,1),
  (108594455,35690675447363,1), (114987600,61341137683516,1), (116688600,2562834975391,1), (117439655,69101500144613,0), (118800455,25378692516113,1), (121791600,64434732562891,0),
  (122202455,74876210586113,0), (123563255,31153402957613,0), (126214200,54535228948891,1), (128666255,25997411491988,0), (129276000,59897460073141,0), (129616200,16380892103266,0),
  (130707455,39815468619863,1), (130977000,1119157365016,0)
])

set_option maxRecDepth 4096 in
private def orb27 : Orbit := (79402268570625, 2303125775641, [
  (1701000,22927091638141,0), (1771655,12118246317113,1), (5103000,64175023363141,1), (6804000,5396720655016,1), (15379655,51303781455863,0), (22113000,32207876276266,0),
  (23884655,16243039489613,1), (25515000,73455808001266,0), (25585655,40991798524613,0), (30618000,55925437018141,0), (37492655,55428574628363,1), (42595655,50272583162738,0),
  (47698655,45116591697113,1), (49329000,44582255793766,1), (52801655,39960600231488,1), (61306655,4899858265238,0), (64708655,54397376335238,1), (74844000,36332669448766,1),
  (74914655,44085393403988,0), (76545000,56956635311266,0), (78246000,77580601173766,0), (80017655,38929401938363,1), (83349000,60050230190641,0), (83419655,9024651437738,0),
  (86751000,21895893345016,0), (88522655,3868659972113,0), (102060000,48707048966266,0), (105462000,10552712120641,1), (108864000,51800643845641,0), (112266000,13646307000016,1),
  (114037655,57490971214613,1), (119140655,52334979748988,0), (127645655,17274237782738,1), (130977000,2303125775641,0)
])

set_option maxRecDepth 4096 in
private def orb28 : Orbit := (79402268570625, 5740453419391, [
  (70655,17961703311488,0), (5173655,12805711845863,0), (23814000,56269169782516,0), (23884655,46835255518988,1), (32389655,11774513552738,1), (47628000,27395617575016,1),
  (68110655,55084841863988,1), (69741000,57300368075641,1), (71442000,77924333938141,1), (73143000,19146031230016,0), (91924655,4556125500863,1), (105462000,13990039764391,1),
  (119140655,3524927207738,1), (127645655,47866453812113,1), (129276000,64518756127516,0), (130977000,5740453419391,0)
])

set_option maxRecDepth 4096 in
private def orb29 : Orbit := (79402268570625, 11240177649391, [
  (3472655,5243591029613,0), (10206000,55581704253766,0), (11907000,76205670116266,1), (22183655,39273134702738,1), (34020000,26708152046266,0), (34090655,53709910806488,1),
  (35791655,78458669841488,1), (39193655,48553919340863,1), (54432000,35988936684391,1), (57834000,77236868409391,0), (83419655,56803505685863,1), (90153000,72080876943766,1),
  (98728655,41335531288988,1), (105462000,19489763994391,0), (110635655,55772307392738,0), (130977000,11240177649391,0)
])

set_option maxRecDepth 4096 in
private def orb30 : Orbit := (126109485376875, 449803103642, [
  (3472655,73706550768706,1), (8065355,125788130443831,1), (13608000,49644027558017,1), (13678655,119382569281831,0), (15309000,103084362631142,1), (22963500,28292157018017,0),
  (31028855,7867572688831,1), (58585055,68138079985831,0), (59605655,9650939148706,0), (74844000,81853809537392,0), (76545000,9184659233642,0), (76955855,24245427932581,1),
  (82569155,17839866770581,1), (105462000,34903957838642,0), (120771000,11429031989267,0), (122882855,40623283176331,0), (128496155,34217722014331,0), (145846355,48812210798206,1),
  (151459655,42406649636206,1), (168399000,120554074891142,1), (168809855,57001138420081,0), (183708000,97079149041767,1), (197386655,58784504879956,1), (204970500,71481167883017,1),
  (210144155,21297413988706,0), (220279500,48006242033642,0), (220350155,66973432501831,0), (237700355,81567921285706,0), (256071155,37675269232456,1), (266206500,103690949862392,0),
  (266277155,83351287745581,1), (275562000,82339079322392,0), (281515500,80216024013017,1), (306590855,106134704151331,1), (312204155,99729142989331,1), (313834500,86706507387392,1),
  (321489000,11914301774267,0), (329143500,63231581538017,1), (344452500,39756655688642,1), (352517855,122512559395081,0), (358060500,88950880143017,0), (358131155,116106998233081,0),
  (370888655,78619907341831,1), (373369500,65475954293642,1), (398034000,20649157904267,0), (403037555,64862508937081,1), (403987500,18526102594892,1), (416815655,94997762585581,0),
  (421408355,20969856883831,1), (434605500,97685736273017,0), (436306500,25016585969267,0), (448964555,81240364180831,0), (449985155,22753223343706,1), (451615500,1541660119892,0),
  (466924500,104176219647392,0), (472948655,30942150965581,0), (490298855,45536639749456,0), (495841500,3786032875517,1), (495912155,39131078587456,1), (505197000,108543647712392,1),
  (528160500,10276516249892,0), (531633155,9832915318081,1), (543469500,112911075777392,0), (551124000,38118870164267,0), (557077500,35995814854892,1), (559189355,70103422615081,0),
  (563782055,122185002290206,1), (577560155,26210770561831,1), (587766155,71886789074956,1), (597051000,93803577993017,0), (609709055,12453372157081,1), (623487155,42588625805581,1),
  (627669000,46853726294267,0), (635323500,98171006058017,0), (650632500,74696080208642,0), (651043355,102859133102581,1), (664240500,123890304663017,1), (665941500,51221154359267,0),
  (669414155,58966481049331,0), (674006855,111048060724456,1), (678599555,37020155022706,0), (679549500,100415378813642,1), (688905000,79063508273642,0), (725476500,29990601265517,0),
  (725547155,121020354806206,1), (734832000,8638730725517,0), (756094500,109150234943642,0), (757795500,36481084639892,1), (765450000,87798364403642,1), (771403500,85675309094267,1),
  (771474155,11288724673081,0), (803722500,92165792468642,0), (811787855,34072141078831,0), (816380555,86153720753956,0), (826686000,120008146383017,1), (834751355,42261068700706,0),
  (841995000,96533220533642,0), (863257500,70935239374892,1), (863328155,44044435160581,1), (880678355,58638923944456,0), (886291655,52233362782456,0), (899049155,14746271891206,1),
  (932218655,68611218026206,1), (949158000,58318224964892,1), (949568855,83205706810081,1), (955182155,76800145648081,0), (964467000,34843299115517,1), (967939655,39313054756831,1),
  (972121500,86160578879267,0), (977125055,17366728730206,0), (979776000,11368373266142,1), (987430500,62685653029892,0), (995085000,114002932793642,0), (995495855,99583562053831,0),
  (1000088555,25555656352081,0), (1001038500,111879877484267,1), (1016347500,88404951634892,1), (1041422855,115961417297581,1), (1046015555,41933511595831,0), (1077583500,120614733614267,0),
  (1079284500,47945583310517,1), (1086939000,99262863074267,0), (1087349855,6229787164456,1), (1092963155,125933711379331,1), (1094593500,24470657461142,0), (1109902500,995731611767,0),
  (1115926655,8013153624331,0), (1125211500,103630291139267,0), (1128684155,96635548109956,1), (1133276855,22607642408206,0), (1137869555,74689222083331,1), (1138890155,16202081246206,1),
  (1148175000,5363159676767,1), (1160833055,82878149705206,1), (1169437500,105874663894892,0), (1171138500,33205513591142,0), (1183796555,91067077327081,1), (1184817155,32579936489956,0),
  (1186447500,9730587741767,0), (1202167355,47174425273831,0), (1206760055,99256004948956,0), (1240029000,116732575334267,1), (1248094355,63552280517581,0), (1278301500,121100003399267,1),
  (1294021355,79930135761331,0), (1301265000,22832871936767,0), (1308919500,74150151700517,1), (1316984855,88119063383206,0), (1322527500,123344376154892,0), (1322598155,81713502221206,0),
  (1335355655,44226411329956,1), (1337836500,99869450305517,1), (1339948355,96307991005081,0), (1362911855,104496918626956,1), (1367504555,30469012925206,0), (1368454500,52919598606767,1),
  (1391488655,106280285086831,0), (1399072500,5969746908017,0), (1408428000,110727361744892,0), (1413431555,46846868168956,1), (1414381500,108604306435517,0), (1439046000,63777510046142,0),
  (1454765855,11143143737581,1), (1460308500,38179528887392,0), (1460379155,4737582575581,0), (1469664000,16827658347392,1), (1473136655,93359977061206,0), (1484973000,119462217874892,1),
  (1490926500,117339162565517,1), (1507936500,21195086412392,0), (1515591000,72512366176142,0), (1546619855,43898854225081,1), (1561518000,2087588628017,0), (1574176055,104169361522081,0),
  (1592136000,81247222306142,1), (1599790500,6455016693017,0), (1610917655,16384057415581,1), (1615510355,68465637090706,0), (1622754000,34297370607392,1), (1638473855,76654564712581,1),
  (1644087155,70249003550581,1), (1653372000,113457004285517,0), (1659325500,111333948976142,1), (1684400855,93032419956331,1), (1688993555,19004514254581,0), (1689943500,64384097277392,0),
  (1690014155,86626858794331,0), (1699299000,43032226737392,1), (1734920555,35382369498331,0), (1735941155,103004714038081,0), (1752880500,23924728953017,0), (1768189500,449803103642,1)
])

set_option maxRecDepth 4096 in
private def orb31 : Orbit := (126109485376875, 810869831704, [
  (13267800,55986044386204,0), (13338455,32949982105097,0), (38683355,19508009060597,0), (44806955,13721166874472,1), (45927000,17188725075454,1), (52461455,101069728174472,1),
  (59194800,72363899629954,1), (68890500,25377652697329,1), (82158300,80552827251829,0), (87261300,82372588945579,0), (91854000,33566580319204,0), (114817500,41755507941079,1),
  (119410200,119058984691579,1), (128085300,96930682495579,0), (151048800,105119610117454,0), (165337200,9327354558454,0), (191773355,946439784347,1), (193304255,94081843270472,1),
  (196975800,121497465361204,0), (199427855,88295001084347,1), (206671500,74511218428579,1), (207082355,49534077007472,1), (213205955,43747234821347,0), (214736855,10773152930597,0),
  (223922255,65147632339847,0), (225042300,5396669299954,1), (242902800,11765835228079,1), (250627955,92456189490722,0), (258282455,53695265413847,0), (269849255,84801058632347,0),
  (277503755,46040134555472,1), (283627355,40253292369347,1), (288829800,28143690471829,1), (298525500,107266928916079,0), (300467255,55866847701722,1), (326081700,66649847911579,0),
  (334827455,44414480775722,1), (360172355,30972507731222,1), (362823300,54530235031204,0), (367416000,5724226404829,1), (367826855,118321069031222,0), (375481355,79560144954347,1),
  (380683800,60899400959329,0), (390379500,13913154026704,0), (403647300,69088328581204,1), (421408355,99213571246847,0), (426610800,77277256203079,0), (436306500,30291009270454,0),
  (436717355,21691723093097,0), (440899200,107594486020954,1), (457299455,54787122430097,1), (486826200,123972341264704,0), (504076955,84145944422597,0), (518464800,110032966690579,1),
  (523567800,111852728384329,1), (527040455,93972657568847,1), (528160500,63046719757954,0), (534694955,55211733491972,1), (541498955,6745413715097,0), (551124000,71235647379829,0),
  (564462455,16572126861347,0), (578680200,30618566375329,1), (580621955,74865159784472,0), (591338255,96265557302972,1), (597051000,87613502623579,1), (605116355,51717791039972,0),
  (610389455,36225553153847,1), (618043955,123574114453847,0), (641007455,7291342223222,0), (642978000,103991357867329,0), (656245800,33057047044954,0), (657166955,65584375146347,1),
  (664821455,26823451069472,1), (665941500,112180285489204,0), (674006855,81197930478722,0), (675537755,48223848587972,1), (688905000,120369213111079,0), (689315855,3676082324972,1),
  (702172800,49434902288704,0), (702243455,75532405738847,0), (730239300,59443591604329,0), (733711955,56303590508222,1), (735242855,23329508617472,0), (752082755,38943063949847,0),
  (757795500,18826510599829,1), (765860855,120504783063722,1), (771133955,105012545177597,1), (776166300,75821446848079,1), (778788455,66251621100722,0), (786442955,27490697023847,0),
  (794026800,82190612776204,1), (816990300,90379540398079,0), (825565955,95610443093222,0), (826686000,43393293465454,1), (836282255,117010840611722,1), (842405855,111223998425597,1),
  (862917300,106757395641829,1), (862987955,18209912385722,1), (872613000,59771148709204,1), (885880800,114946323263704,0), (890983800,116766084957454,1), (894456455,125090582531972,0),
  (895987355,92116500641222,0), (902110955,86329658455097,0), (903641855,53355576564347,1), (912827255,107730055973597,0), (923132700,27342995326579,1), (924223955,86450975901347,1),
  (936910800,7034454824329,0), (941503500,84337931574829,0), (969059700,43720850570329,0), (987841355,5313867849347,1), (997026755,59688347258597,1), (1000768955,77170191263222,1),
  (1010394000,108904714440454,1), (1023661800,37970403618079,1), (1023732455,86996904409472,0), (1041422855,112315855441847,0), (1042953755,79341773551097,1), (1046625300,46159331239954,1),
  (1051728300,47979092933704,0), (1056731855,34794007288097,1), (1069588800,54348258861829,1), (1069659455,106650330701972,0), (1073571755,50407562620472,0), (1079284500,7362011929204,0),
  (1083877200,84665488679704,0), (1084968455,29128482548222,0), (1092622955,116477043848222,1), (1097655300,64356948177454,0), (1100277455,77716119771347,0), (1115515800,70726114105579,0),
  (1117967855,103035070803722,0), (1119498755,70060988912972,0), (1129804200,101043343923454,1), (1143582300,80734803421204,0), (1147054955,107074941763847,1), (1148585855,74100859873097,0),
  (1171138500,40117722416704,1), (1189509300,97112658664954,0), (1194102000,48306650038579,1), (1198694700,125610126789079,0), (1202167355,54993362088722,1), (1230403955,49327837348847,1),
  (1245712955,97915474571972,0), (1253296800,119859679836829,1), (1253367455,59154550495097,1), (1271057855,84473501527472,1), (1322187300,18316977325579,1), (1322257955,88634689933847,1),
  (1331883000,97440215769829,1), (1336475700,48634207143454,1), (1354846500,105629143391704,1), (1362911855,123780354112472,1), (1364442755,90806272221722,0), (1375839455,69527192149472,0),
  (1383493955,30766268072597,0), (1391077800,42883760191204,0), (1400773500,122006998635454,1), (1406457455,40592981218847,1), (1419144300,52892449506829,0), (1439456855,114499569474347,0),
  (1469664000,20464296124204,1), (1488034800,77459232372454,0), (1497220200,105956700496579,0), (1499161955,89605229503847,0), (1515591000,36842151367954,1), (1520183700,114145628118454,1),
  (1523656355,66457860759347,0), (1528929455,50965622873222,0), (1544238455,99553260096347,0), (1561518000,53220006611704,0), (1566110700,4413997985329,1), (1574785800,108395181166204,1),
  (1586423255,101724842384222,0), (1601732255,24202994230472,1), (1605474455,41684838235097,0), (1607445000,69597861855454,0), (1620712800,124773036409954,1), (1648779300,8672240348704,0),
  (1653372000,85975717099204,0), (1653782855,38069578336847,1), (1657964700,37169708472829,1), (1661437355,125418139636847,0), (1666639800,15041406276829,1), (1670622755,53683133669222,0),
  (1680928200,45358636094704,0), (1684400855,9135367406222,1), (1685931755,102270770892347,0), (1703891700,53547563716579,1), (1712566800,31419261520579,0), (1712637455,3469842666347,0),
  (1722262500,110542499964829,0), (1726855200,61736491338454,0), (1747167755,44402349031097,0), (1753291355,38615506844972,1), (1758493800,47797116764329,1), (1768189500,810869831704,0)
])

set_option maxRecDepth 4096 in
private def orb32 : Orbit := (126109485376875, 960712628812, [
  (410855,105737300557766,0), (1530900,82085688936187,0), (15138900,32527512143062,0), (23374355,77894946643391,0), (27967055,21882681709766,0), (46337855,50052592729016,1),
  (61136555,65738938529141,1), (84100055,37896584614766,1), (90323100,121283355819562,1), (92264855,120477370277141,0), (96857555,64465105343516,1), (106992900,107865646264312,0),
  (107063555,10054230700391,0), (107163000,4782212185687,0), (120941100,104359572067687,0), (137610900,90941862512437,1), (152919900,19425227948062,0), (152990555,80479008248516,0),
  (153090000,42451279246312,1), (154620900,123576255553687,0), (162275400,24763195583062,0), (168228900,74018078760562,1), (175954055,52636654334141,1), (179526155,65120219553266,0),
  (207082355,107375086082141,0), (212795100,53588220812062,1), (220449600,80884646218312,1), (225453155,9435511724516,1), (244944000,117789413367562,0), (248416655,107702643187016,0),
  (253009355,51690378253391,1), (275972855,23848024339016,1), (277092900,55881120546187,1), (290771555,39534370139141,0), (290871000,29348995051312,0), (298355400,33619369159312,0),
  (298525500,56645420457562,0), (323019900,93550187606812,1), (344863355,66430447972766,1), (365885100,95078787429562,1), (373539600,122375212835812,1), (375070500,77390703766312,1),
  (381194100,23562152865187,1), (382554900,81661077874312,0), (382625555,54274439858516,0), (386197655,66758005077641,0), (405688500,60466920014437,0), (413343000,87763345420687,0),
  (413753855,109012871606516,0), (428552555,124699217406641,0), (474479555,69014509577891,0), (487237055,95583030306641,1), (497443055,41172155663516,0), (505607855,123752941325891,1),
  (510200555,67740676392266,1), (520406555,13329801749141,1), (528571355,95910587411516,1), (534284100,65052719482687,0), (535644900,123151644491812,1), (535815000,20068210413187,1),
  (541938600,92349144888937,0), (543370055,111596933211641,1), (545000400,2380126749937,0), (551534855,68068233497141,1), (566433000,3144426661312,0), (574087500,30440852067562,0),
  (574498355,40225879582766,1), (589297055,55912225382891,0), (602054555,82480746111641,1), (638796155,12711082773266,0), (643388855,82808303216516,0), (650462400,28160084078062,1),
  (658116900,55456509484312,1), (665771400,82752934890562,1), (666352355,54965949302141,1), (670945055,125063169745391,1), (681250500,34262351624437,1), (689315855,27123595387766,1),
  (704043900,93125576544937,0), (705744900,71167118773687,0), (707686655,55293506407016,1), (735242855,97548372935891,1), (739835555,41536108002266,1), (763919100,1179084032062,1),
  (773005055,85392364821641,1), (776577155,97875930040766,0), (786882600,83068360250812,0), (788243400,15057799883062,1), (788413500,38083851181312,0), (794537100,110364785657062,0),
  (803722500,92676701993812,1), (808726055,84118531636016,0), (818932055,29707656992891,0), (819031500,21160067429437,1), (827096855,112288442655266,1), (828216900,3471983766187,0),
  (841895555,1865303078516,0), (850060355,84446088740891,1), (891394655,84773645845766,0), (918950855,919026997766,0), (933849000,52277992392562,0), (937321655,29088938017016,0),
  (941333400,56548366500562,0), (947627100,25745866897687,1), (949158000,106870843205062,0), (955281600,53042292303937,0), (956642400,111141217313062,1), (960285155,1246584102641,1),
  (964877855,71343804545891,1), (965997900,116479184948062,1), (979605900,66921008154937,1), (979676555,87030150346016,1), (987260400,94217433561187,0), (987841355,43501450631516,0),
  (1010804855,15659096717141,0), (1029175655,43829007736391,1), (1048567055,3503088602891,0), (1056321000,110692342761937,0), (1056731855,86083874265266,0), (1071530555,101770220065391,1),
  (1079284500,66472133603812,1), (1088469900,48784049940562,1), (1094494055,73927866151016,1), (1094593500,121064984416312,0), (1102077900,125335358524312,1), (1102248000,22251924445687,0),
  (1109732400,26522298553687,0), (1117386900,53818723959937,0), (1117457555,46085512236641,1), (1117557000,76844775258187,1), (1119087900,31860266188687,1), (1143993155,30726723541391,0),
  (1163384555,116510289784766,0), (1176142055,16969325136641,1), (1189920155,101151501089516,0), (1209411000,26073424002562,1), (1217065500,53369849408812,0), (1222069055,87394102684766,1),
  (1232374500,107962700221312,1), (1240439855,115564013704016,0), (1279832400,100647258212437,1), (1281774155,115891570808891,0), (1309330355,32036951960891,0), (1313923055,102134172404141,0),
  (1324228500,57191348965687,1), (1330352100,3362798064562,1), (1332293855,4194598046516,1), (1338006600,30659223470812,1), (1339367400,88758148479937,0), (1339537500,111784199778187,1),
  (1347021900,116054573886187,0), (1347092555,19880943846641,1), (1350664655,32364509065766,1), (1355257355,102461729509016,1), (1369985400,71834364728062,0), (1370155500,94860416026312,1),
  (1373628155,4522155151391,0), (1377639900,99130790134312,0), (1392948900,27614155569937,1), (1402304400,32952123204937,0), (1415983055,62463367480391,1), (1419555155,74946932699516,0),
  (1424147855,18934667765891,0), (1437515100,7184297621437,1), (1438946555,34621013566016,1), (1451704055,61189534294766,1), (1462009500,44089064770687,1), (1470074855,89359445314016,0),
  (1484802900,102952289691187,1), (1484873555,105045791114141,1), (1491096600,72149790088312,1), (1493038355,61517091399641,0), (1497631055,5504826466016,1), (1498751100,99446215494562,0),
  (1500111900,31435655126812,0), (1530729900,14511871374937,0), (1530800555,49361083285391,0), (1538965355,5832383570891,1), (1543558055,75929604014141,1), (1576727555,119785860833516,0),
  (1603263155,104427072138266,0), (1607445000,58283205981937,1), (1612448555,118512027647891,0), (1622583900,89850005496187,1), (1622654555,64101153004766,0), (1630238400,117146430902437,1),
  (1631939400,95187973131187,1), (1645547400,45629796338062,0), (1653782855,118839584752766,1), (1660856400,100222647150562,0), (1661026500,123248698448812,1), (1737472055,50998868809766,1),
  (1759004100,18648796292062,0), (1760364900,76747721301187,1), (1760535000,99773772599437,0), (1762065900,54789263529937,1), (1764007655,35640080114516,1), (1768189500,960712628812,1)
])

set_option maxRecDepth 4096 in
private def orb33 : Orbit := (2143861251406875, 1, [
  (61306655,366846006665093,0), (73894055,1926842784504593,0), (91924655,858727592485718,0), (92264855,1364427235434218,1), (104512055,274863118918343,0), (122882855,1856308821254843,0),
  (153500855,204329155668593,0), (171871655,1785774858005093,1), (183778655,190511098540718,1), (214396655,682392684361343,1), (275972855,27994247544218,0), (349456055,2066054554076468,1),
  (367486655,997939362057593,0), (398104655,1489820947878218,0), (416815655,1433105041756343,1), (459340655,329722868112593,0), (471928055,1889719645952093,1), (490298855,1327304096881718,1),
  (502546055,237739980365843,1), (520576655,1313486039753843,1), (643048655,1137151131629468,0), (674006855,2134732360398593,0), (716872055,1537049829703343,0), (747490055,2028931415523968,0),
  (765520655,960816223505093,0), (765860855,1466515866453593,0), (876085655,235883823438218,1), (918950855,1782062544149843,1), (979846655,116264821435718,1), (1010464655,608146407256343,0),
  (1023052055,24281933688968,1), (1102318655,2083791164718218,1), (1133276855,937511142080468,1), (1163554655,923693084952593,1), (1194172655,1415574670773218,1), (1225130855,269294648135468,1),
  (1316984855,1744939405597343,0), (1359850055,1147256874902093,0), (1377880655,79141682883218,0), (1378220855,584841325831718,1), (1390468055,1639138460722718,1), (1457827655,1006188948402593,0),
  (1500692855,408506417707343,0), (1592546855,1884151175169218,1), (1635412055,1286468644473968,1), (1653442655,218353452455093,1), (1653782855,724053095403593,0), (1684060655,710235038275718,0),
  (1702771655,653519132153843,1), (1733389655,1145400717974468,0), (1757884055,1110133736349593,1), (1776254855,547718187279218,0), (1788502055,1602015322170218,0), (1806532655,533900130151343,1),
  (1806872855,1039599773099843,1), (1990240655,1341328393668218,0), (2021198855,195048371030468,0), (2033446055,1249345505921468,0), (2051816855,686929956851093,1), (2082434855,1178811542671718,1),
  (2100805655,616395993601343,0), (2113052855,1670693128492343,1), (2296420655,1972421749060718,1), (2296760855,334260140602343,1), (2327038655,320442083474468,1), (2345749655,263726177352593,1),
  (2388274655,1304205255115718,1), (2419232855,157925232477968,0), (2431480055,1212222367368968,0), (2437603655,1739370934814468,1), (2449510655,144107175350093,0), (2480128655,635988761170718,0),
  (2571982655,2111633518632593,1), (2602940855,965353495994843,1), (2615188055,2019650630885843,1), (2633218655,951535438866968,0), (2725412855,789018587870468,1), (2805019655,1210366210441343,0),
  (2921368055,506882734871468,0), (2939738855,2088328437207968,1), (2951986055,998764320692093,0), (2970016655,2074510380080093,1), (2988727655,2017794473958218,1), (3019345655,365814808371968,0),
  (3031252655,914412300314468,0), (3049963655,857696394192593,0), (3062210855,1911993529083593,0), (3080581655,1349577980013218,1), (3092828855,260013863497343,0), (3154064855,1243777035138593,1),
  (3214960655,1721840563831343,0), (3288784055,2121739261905218,1), (3307154855,1559323712834843,1), (3319402055,469759596318968,1), (3337432655,1545505655706968,0), (3368390855,399225633069218,1),
  (3386761655,1980671335405718,0), (3398668655,385407575941343,0), (3429286655,877289161761968,1), (3429626855,1382988804710468,0), (3521480855,714772310765468,0), (3536379000,1,1)
])

set_option maxRecDepth 4096 in
private def orb34 : Orbit := (2143861251406875, 26811463728851, [
  (39803400,1738188150999101,0), (47628000,315546985803851,1), (48988800,813822001041851,0), (101450255,2020208007764893,0), (107573855,22983153640393,1), (108864000,1299310157445101,0),
  (171460800,637487092917476,1), (171871655,490734699401893,1), (177995255,637371096684268,0), (202078800,1129368678738101,1), (216097655,2026188957865018,0), (244944000,1818002898886976,1),
  (254129400,893636748929726,0), (292572000,2106738420961976,0), (338569655,671194400698768,0), (345983400,225420254984726,0), (384496655,699036754613143,0), (399805655,2137558373522518,1),
  (415044000,1930403512837601,0), (422939255,71243233758643,1), (437837400,1701065012446601,0), (445732655,21539476030018,0), (447022800,776698862489351,0), (459680855,951061617452893,0),
  (468866255,99085587673018,1), (476280000,770305433071976,1), (493360655,685631176802518,0), (499073400,540966932680976,1), (506898000,1262187018892601,1), (621545400,364632024556601,0),
  (652574255,210455003330518,0), (661759655,1502340224957518,0), (675297000,751743863795726,1), (690676655,1599272864511268,1), (704214000,620781680568851,0), (705915000,1243625449616351,1),
  (713399400,1840276782018476,0), (719933855,1823455373436643,1), (736603655,1627115218425643,1), (774635400,680178702252851,0), (781169855,1145958094853518,0), (790355255,293982065073643,1),
  (797769000,575408955671351,0), (797839655,949617939842518,1), (828387000,1067290541491976,0), (845056800,739575723936851,0), (897107400,503843794128476,1), (927725400,995725379949101,0),
  (958754255,1110691113228643,0), (981477000,1382837219188226,0), (981547655,1060987355500018,0), (983248655,1697236702358143,1), (1012095000,1874718805008851,1), (1028764800,1547003987453726,0),
  (1035299255,1871715453554893,1), (1042783655,383490076916893,1), (1058092655,1822011695826268,1), (1073331000,714620725243226,0), (1133276855,2074036558666018,1), (1134567000,1698383896884476,0),
  (1142051400,151173977879726,1), (1166956655,1808606118015643,1), (1172669400,643055563700351,1), (1194512855,1396539280082893,1), (1203287400,1134937149520976,0), (1233905400,1626818735341601,1),
  (1257039000,1522048988760101,1), (1285956000,1391086805533226,0), (1334944800,34236091439351,1), (1348963655,1283726186815018,1), (1365562800,526117677259976,0), (1379511000,1345714080635726,0),
  (1387406255,655932665960518,1), (1410199655,606228908231893,0), (1417613400,290385747451601,1), (1454765855,125071784659768,0), (1463951255,1416957006286768,0), (1516001855,1591435757483518,1),
  (1530900000,1038416989284476,0), (1532671655,1395095602472518,1), (1540085400,114050839327226,1), (1561518000,1530298575105101,1), (1571114255,767302081618018,0), (1580299655,2059187303245018,1),
  (1593837000,501162678566351,1), (1624455000,993044264386976,1), (1655143655,40101045306268,1), (1670452655,1478622664215643,1), (1684400855,264283554231643,0), (1702360800,1649092618473101,1),
  (1708895255,850829143361143,0), (1716309000,324827770441976,1), (1723793400,921479102844101,1), (1731688655,801125385632518,0), (1732978800,2140974204293726,0), (1754822255,878671497275518,1),
  (1770131255,173331864778018,0), (1777545000,1308590942083226,0), (1808163000,1800472527903851,1), (1846265400,745144194719726,0), (1854160655,1589992079873143,1), (1877294255,1667538191516143,0),
  (1892603255,962198559018643,1), (1900087655,1617834433787518,1), (1901788655,110222529238768,1), (1928934000,1001293850731976,0), (1929344855,1842016942712893,0), (1976632655,234997522706893,1),
  (1990580855,1164519664129768,1), (1991871000,464039540013851,0), (2023849800,1454196141072476,1), (2037868655,1701361495530643,1), (2054467800,1946077726893101,0), (2060591400,2044454044057226,1),
  (2097743855,514864739461018,1), (2122238255,1101410328590518,0), (2145031655,1051706570861893,1), (2158979855,1981228712284768,0), (2173878000,648624034483226,0), (2183063400,1868119135932851,0),
  (2198783255,1862434668916768,1), (2213681400,216139470346601,1), (2221576655,1812730911188143,1), (2265732000,2124268791945101,1), (2267433000,603251309585726,0), (2269204655,332961360553768,1),
  (2274917400,1199902641987851,1), (2298051000,1095132895406351,1), (2299411800,1593407910644351,1), (2305946255,1212779744248018,0), (2321255255,507440111750518,0), (2330440655,1799325333377518,1),
  (2344048655,457736354021893,0), (2391676655,1121828054794393,1), (2420523000,918797987281976,1), (2421883800,1417073002519976,0), (2428007400,1515449319684101,0), (2428418255,2001646438488643,0),
  (2443727255,1296306805991143,0), (2452501800,1908954588340601,1), (2452912655,444330776211268,0), (2480468855,32263938278518,1), (2489243400,355351239918476,1), (2550479400,1339114411559726,1),
  (2573683655,596948123593768,0), (2604231000,1726226250798851,1), (2627435255,1407676221648643,0), (2633148000,1595264067571976,1), (2634919655,2063312096417518,0), (2642333400,670897917614726,1),
  (2648867855,848972986433518,1), (2666827800,1064403186271226,0), (2673362255,1435518575563018,1), (2697445800,1556284772091851,0), (2734598255,758021296979893,1), (2743783655,2049906518606893,1),
  (2749496400,1320552842283476,1), (2780114400,1812434428104101,1), (2810732400,160454762517851,1), (2816856000,258831079681976,0), (2818627655,30820260668143,1), (2841761255,108366372311143,0),
  (2847474000,750712665502601,0), (2878092000,1242594251323226,1), (2893811855,282845123507893,0), (2902997255,1574730345134893,1), (2908710000,1734475837143851,1), (2910411000,213458354784476,1),
  (2933204400,2127981105800351,1), (2941029000,705339940605101,1), (2941099655,819686954908768,0), (2955047855,1749209096331643,0), (2964233255,897233066551768,1), (2973007800,1695496541663726,0),
  (3002265000,1689103112246351,0), (3002335655,142189676325643,1), (3017644655,1580711295235018,1), (3063501000,529005032480726,0), (3065272655,100941744600643,0), (3094119000,1020886618301351,1),
  (3140116655,225716738068768,1), (3147530400,1283429703730976,0), (3163250255,303262849711768,1), (3185973000,352670124356351,0), (3209177255,331105203626143,1), (3214890000,221707941129476,1),
  (3224486255,1769626822535518,0), (3233671655,917650792755643,1), (3247209000,1336433295997601,1), (3276536855,1944105573732268,1), (3285722255,1092129543952393,0), (3294907655,240153514172518,0),
  (3309805800,674610231469976,0), (3331238400,2090857967247851,1), (3340423800,1166491817290601,1), (3346958255,414632265369268,1), (3369751655,364928507640643,1), (3383699855,1294450649063518,0),
  (3423092400,1422641473302851,0), (3444935855,616953370480393,0), (3507532655,448455569383768,0), (3536379000,26811463728851,1)
])

private def orbList_0 : List Orbit := [orb0, orb1]
private lemma orbList_0_ok : ∀ o ∈ orbList_0, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_1 : List Orbit := [orb2, orb3]
private lemma orbList_1_ok : ∀ o ∈ orbList_1, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_2 : List Orbit := [orb4, orb5]
private lemma orbList_2_ok : ∀ o ∈ orbList_2, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_3 : List Orbit := [orb6, orb7]
private lemma orbList_3_ok : ∀ o ∈ orbList_3, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_4 : List Orbit := [orb8, orb9]
private lemma orbList_4_ok : ∀ o ∈ orbList_4, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_5 : List Orbit := [orb10, orb11]
private lemma orbList_5_ok : ∀ o ∈ orbList_5, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_6 : List Orbit := [orb12, orb13]
private lemma orbList_6_ok : ∀ o ∈ orbList_6, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_7 : List Orbit := [orb14, orb15]
private lemma orbList_7_ok : ∀ o ∈ orbList_7, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_8 : List Orbit := [orb16, orb17]
private lemma orbList_8_ok : ∀ o ∈ orbList_8, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_9 : List Orbit := [orb18, orb19]
private lemma orbList_9_ok : ∀ o ∈ orbList_9, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_10 : List Orbit := [orb20, orb21]
private lemma orbList_10_ok : ∀ o ∈ orbList_10, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_11 : List Orbit := [orb22, orb23]
private lemma orbList_11_ok : ∀ o ∈ orbList_11, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_12 : List Orbit := [orb24, orb25]
private lemma orbList_12_ok : ∀ o ∈ orbList_12, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_13 : List Orbit := [orb26, orb27]
private lemma orbList_13_ok : ∀ o ∈ orbList_13, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_14 : List Orbit := [orb28, orb29]
private lemma orbList_14_ok : ∀ o ∈ orbList_14, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_15 : List Orbit := [orb30, orb31]
private lemma orbList_15_ok : ∀ o ∈ orbList_15, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_16 : List Orbit := [orb32, orb33]
private lemma orbList_16_ok : ∀ o ∈ orbList_16, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_17 : List Orbit := [orb34]
private lemma orbList_17_ok : ∀ o ∈ orbList_17, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12 ++ (orbList_13 ++ (orbList_14 ++ (orbList_15 ++ (orbList_16 ++ (orbList_17)))))))))))))))))

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok (forall_append orbList_1_ok (forall_append orbList_2_ok (forall_append orbList_3_ok (forall_append orbList_4_ok (forall_append orbList_5_ok (forall_append orbList_6_ok (forall_append orbList_7_ok (forall_append orbList_8_ok (forall_append orbList_9_ok (forall_append orbList_10_ok (forall_append orbList_11_ok (forall_append orbList_12_ok (forall_append orbList_13_ok (forall_append orbList_14_ok (forall_append orbList_15_ok (forall_append orbList_16_ok (orbList_17_ok)))))))))))))))))

private lemma rowChunk_0 : checkRows orbitTable [1110396, 1114281, 1119846, 1119951, 1123731, 1129401, 1138851, 1144521, 1148196, 1157646, 1176651] [
  [(0,0,0),(0,0,1),(1,1,7),(2,2,7),(3,54,62),(23,149,64),(5,67,120),(20,158,1),(32,113,117),(19,82,93),(8,54,7),(7,34,55),(9,0,5),(11,1,8),(31,19,29),(30,24,31),(13,53,7),(14,53,7),(22,49,52),(28,8,1),(34,33,39),(33,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,8,21),(3,20,44),(23,95,28),(5,0,68),(20,177,18),(32,106,116),(18,28,35),(4,108,26),(6,2,58),(12,52,73),(10,112,11),(31,107,113),(30,38,46),(16,55,98),(15,49,102),(21,57,66),(24,0,22),(34,111,115),(33,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,16,3),(3,43,17),(23,47,6),(5,83,160),(20,155,5),(32,176,185),(19,30,52),(8,29,60),(7,4,32),(9,48,1),(11,24,31),(31,27,37),(30,26,35),(13,15,47),(14,5,36),(22,10,17),(27,6,31),(34,36,44),(33,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,12,1),(3,42,29),(23,124,80),(5,44,125),(20,62,93),(32,66,75),(17,9,26),(4,77,10),(6,100,27),(12,71,87),(10,28,43),(31,65,78),(30,191,12),(16,40,91),(15,44,114),(21,13,26),(24,28,16),(34,157,162),(33,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,0,17),(3,9,68),(23,147,115),(5,14,106),(20,170,24),(32,174,181),(18,4,16),(4,56,135),(6,72,6),(12,32,57),(10,48,70),(31,111,125),(30,39,52),(16,107,53),(15,92,23),(21,112,120),(26,63,50),(34,113,118),(33,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,28,56),(23,27,21),(5,58,167),(20,57,100),(32,130,140),(17,39,61),(4,32,117),(6,31,113),(12,48,78),(10,84,109),(31,70,86),(30,0,16),(16,86,47),(15,89,31),(21,65,78),(26,44,40),(34,158,166),(33,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,18,12),(23,78,107),(5,74,35),(20,53,106),(32,191,6),(17,1,33),(4,120,88),(6,99,67),(12,24,64),(10,20,49),(31,77,96),(30,5,21),(16,24,120),(15,127,99),(21,116,5),(25,6,13),(34,159,173),(33,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,0,17),(3,39,68),(23,112,11),(5,116,97),(20,126,178),(32,141,166),(19,78,29),(4,89,72),(6,54,38),(12,41,82),(10,53,90),(31,39,58),(30,162,177),(16,4,114),(15,122,109),(21,72,89),(25,29,5),(34,0,8),(33,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,7,23),(23,56,117),(5,119,108),(20,141,19),(32,159,180),(19,59,16),(8,24,18),(7,31,28),(9,20,36),(11,45,11),(31,43,61),(30,30,53),(13,38,34),(14,64,60),(22,25,35),(27,18,33),(34,43,51),(33,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,6,9),(3,65,49),(23,110,55),(5,134,148),(20,135,25),(32,22,45),(19,5,67),(8,2,8),(7,1,8),(9,13,33),(11,18,36),(31,47,69),(30,33,59),(13,1,8),(14,15,24),(22,53,1),(29,0,11),(34,45,56),(33,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,8,21),(3,41,44),(23,140,8),(5,124,19),(20,32,124),(32,37,67),(17,52,41),(4,58,118),(6,90,8),(12,81,4),(10,0,57),(31,99,138),(30,11,40),(16,121,48),(15,11,65),(21,71,101),(24,18,24),(34,169,185),(33,0,11),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [1199331, 1204896, 1214346, 1220121, 1233246, 1237131, 1242801, 1246581, 1252146, 1289946, 1299501] [
  [(0,0,0),(0,0,1),(1,1,7),(2,2,7),(3,54,62),(23,116,64),(5,122,89),(20,131,58),(32,61,99),(18,31,30),(4,80,47),(6,61,30),(12,0,84),(10,16,87),(31,152,189),(30,55,94),(16,58,27),(15,2,106),(21,23,56),(24,8,34),(34,129,151),(33,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,10,11),(3,6,36),(23,69,43),(5,24,4),(20,116,45),(32,128,170),(19,34,38),(8,17,9),(7,27,21),(9,26,6),(11,32,15),(31,71,117),(30,41,85),(13,17,9),(14,47,39),(22,58,11),(27,14,7),(34,50,70),(33,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,2,7),(3,64,62),(23,125,131),(5,41,46),(20,112,49),(32,190,34),(19,76,86),(8,59,61),(7,62,65),(9,17,2),(11,7,40),(31,79,131),(30,44,91),(13,46,49),(14,0,2),(22,18,41),(29,14,15),(34,53,74),(33,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,2,7),(3,14,62),(23,82,111),(5,50,73),(20,88,31),(32,38,83),(19,41,54),(4,112,132),(6,43,60),(12,13,98),(10,17,100),(31,81,137),(30,173,25),(16,74,87),(15,27,43),(21,110,32),(26,36,47),(34,12,32),(33,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,8,21),(3,41,44),(23,79,8),(5,69,127),(20,104,59),(32,111,165),(19,66,89),(8,13,31),(7,61,18),(9,4,42),(11,3,42),(31,91,147),(30,47,99),(13,39,58),(14,38,61),(22,5,29),(27,27,11),(34,58,80),(33,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,7,23),(23,26,117),(5,2,76),(20,118,79),(32,104,162),(18,22,34),(4,27,78),(6,51,106),(12,58,28),(10,113,94),(31,168,25),(30,61,115),(16,29,75),(15,18,73),(21,100,28),(26,39,12),(34,136,165),(33,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,27,12),(23,57,22),(5,47,133),(20,4,151),(32,65,119),(17,64,25),(4,134,62),(6,13,80),(12,76,49),(10,30,12),(31,141,188),(30,22,80),(16,8,71),(15,13,84),(21,55,111),(26,20,67),(34,182,4),(33,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,6,9),(3,65,49),(23,77,55),(5,15,115),(20,113,83),(32,171,28),(18,0,14),(4,114,49),(6,117,63),(12,35,14),(10,54,32),(31,173,35),(30,63,119),(16,78,30),(15,56,3),(21,31,81),(25,3,31),(34,140,172),(33,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,16,23),(23,35,32),(5,100,36),(20,92,69),(32,36,93),(19,55,2),(8,30,10),(7,59,33),(9,38,34),(11,51,44),(31,100,160),(30,50,106),(13,31,10),(14,8,54),(22,61,24),(28,9,7),(34,60,87),(33,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,40,56),(23,98,83),(5,147,20),(20,73,91),(32,79,152),(19,39,24),(8,3,19),(7,53,9),(9,8,11),(11,41,46),(31,123,192),(30,58,132),(13,18,35),(14,21,41),(22,37,7),(27,20,17),(34,67,104),(33,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,26,23),(23,72,99),(5,128,28),(20,154,2),(32,35,109),(17,43,40),(4,115,35),(6,1,64),(12,85,95),(10,4,24),(31,163,42),(30,32,105),(16,92,25),(15,119,35),(21,115,62),(26,4,14),(34,194,25),(33,0,22),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [1312731, 1322181, 1327746, 1327851, 1361871, 1375101, 1393896, 1403346, 1407231, 1431696, 1441251] [
  [(0,0,0),(0,0,1),(1,3,7),(2,16,3),(3,52,17),(23,0,65),(5,113,52),(20,78,120),(32,193,81),(18,5,6),(4,44,2),(6,42,130),(12,26,59),(10,80,108),(31,13,95),(30,75,155),(16,95,57),(15,60,12),(21,12,86),(24,31,10),(34,152,198),(33,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,8,21),(3,41,44),(23,49,8),(5,124,94),(20,74,124),(32,58,142),(18,24,29),(4,0,105),(6,107,82),(12,3,44),(10,18,46),(31,16,106),(30,78,160),(16,32,2),(15,103,76),(21,64,19),(26,52,33),(34,154,200),(33,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,16,3),(3,63,17),(23,7,132),(5,29,10),(20,51,109),(32,127,13),(19,18,36),(8,42,33),(7,50,42),(9,27,43),(11,34,53),(31,146,28),(30,65,150),(13,5,59),(14,30,27),(22,14,57),(29,9,6),(34,72,117),(33,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,12,1),(3,61,29),(23,81,58),(5,168,150),(20,139,15),(32,19,100),(17,2,14),(4,103,90),(6,68,50),(12,21,65),(10,50,89),(31,178,66),(30,37,123),(16,10,124),(15,101,87),(21,21,99),(26,31,21),(34,199,31),(33,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,46,23),(23,121,74),(5,81,157),(20,17,108),(32,160,55),(19,14,58),(4,65,133),(6,89,17),(12,102,42),(10,13,66),(31,161,56),(30,6,102),(16,41,93),(15,80,5),(21,0,96),(26,38,18),(34,35,84),(33,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,16,3),(3,1,17),(23,44,46),(5,63,5),(20,122,34),(32,126,31),(17,20,57),(4,3,92),(6,125,83),(12,55,113),(10,91,33),(31,8,112),(30,45,148),(16,43,126),(15,22,118),(21,30,122),(24,11,13),(34,1,49),(33,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,50,56),(23,73,150),(5,123,121),(20,21,138),(32,158,68),(19,35,10),(8,12,11),(7,17,16),(9,25,7),(11,47,28),(31,174,90),(30,77,181),(13,13,12),(14,33,32),(22,4,62),(28,10,2),(34,85,145),(33,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,38,12),(23,128,86),(5,138,164),(20,16,142),(32,17,133),(19,77,61),(8,52,62),(7,44,54),(9,16,3),(11,20,5),(31,179,98),(30,82,187),(13,40,50),(14,52,63),(22,30,23),(27,8,32),(34,86,149),(33,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,2,7),(3,3,62),(23,71,45),(5,77,109),(20,28,161),(32,15,132),(18,26,21),(4,106,4),(6,28,56),(12,90,60),(10,36,5),(31,62,176),(30,92,8),(16,35,62),(15,48,79),(21,29,6),(26,66,53),(34,174,24),(33,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,16,3),(3,1,17),(23,134,46),(5,3,112),(20,3,156),(32,3,129),(19,13,27),(8,45,21),(7,14,49),(9,48,37),(11,39,31),(31,197,129),(30,84,9),(13,60,36),(14,43,18),(22,48,45),(27,21,2),(34,92,161),(33,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,59,56),(23,113,59),(5,155,117),(20,85,72),(32,156,82),(17,30,42),(4,68,37),(6,47,20),(12,48,36),(10,115,109),(31,44,169),(30,60,180),(16,61,28),(15,25,1),(21,10,3),(26,5,48),(34,13,73),(33,0,33),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [1450596, 1460046, 1469601, 1497951, 1511181, 1516746, 1516851, 1520631, 1541421, 1554651, 1583001] [
  [(0,0,0),(0,0,1),(1,8,7),(2,0,17),(3,48,68),(23,92,70),(5,33,17),(20,171,167),(32,125,53),(19,95,33),(8,1,63),(7,11,7),(9,30,28),(11,35,33),(31,9,145),(30,87,19),(13,56,51),(14,14,11),(22,36,33),(28,6,5),(34,98,171),(33,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,37,23),(23,142,14),(5,45,59),(20,166,172),(32,188,120),(19,47,83),(8,43,46),(7,40,46),(9,20,21),(11,10,11),(31,14,150),(30,90,23),(13,20,24),(14,35,42),(22,63,65),(27,0,5),(34,99,176),(33,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,2,7),(3,24,62),(23,120,24),(5,21,66),(20,71,86),(32,139,78),(17,48,18),(4,57,93),(6,110,7),(12,105,114),(10,42,56),(31,57,196),(30,64,2),(16,96,129),(15,8,38),(21,42,46),(26,32,55),(34,16,83),(33,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,0,17),(3,58,68),(23,129,137),(5,65,12),(20,56,103),(32,124,71),(17,10,56),(4,48,16),(6,40,132),(12,63,89),(10,93,117),(31,74,24),(30,70,18),(16,14,102),(15,129,90),(21,69,85),(26,56,61),(34,21,96),(33,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,2,7),(3,14,62),(23,51,111),(5,50,37),(20,157,31),(32,90,46),(18,25,17),(4,121,110),(6,79,69),(12,0,46),(10,45,87),(31,127,76),(30,109,67),(16,20,6),(15,74,61),(21,92,113),(24,26,1),(34,193,59),(33,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,10,11),(3,35,36),(23,10,88),(5,126,130),(20,137,22),(32,155,112),(19,19,6),(8,34,35),(7,35,37),(9,26,44),(11,49,15),(31,45,2),(30,98,56),(13,61,63),(14,17,19),(22,26,40),(27,28,12),(34,110,197),(33,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,6,9),(3,34,49),(23,84,16),(5,95,99),(20,46,111),(32,48,4),(17,3,62),(4,91,94),(6,37,39),(12,15,67),(10,82,1),(31,85,41),(30,73,28),(16,128,1),(15,71,72),(21,47,67),(24,12,32),(34,28,102),(33,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,16,3),(3,1,17),(23,105,46),(5,63,79),(20,153,34),(32,148,108),(18,2,39),(4,70,82),(6,9,23),(12,104,30),(10,103,27),(31,135,84),(30,112,71),(16,72,80),(15,117,126),(21,20,43),(26,41,17),(34,195,64),(33,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,16,3),(3,32,17),(23,67,93),(5,162,61),(20,110,13),(32,131,92),(19,70,80),(4,102,25),(6,127,48),(12,110,56),(10,106,41),(31,55,23),(30,36,1),(16,94,26),(15,10,67),(21,109,9),(25,20,23),(34,68,156),(33,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,57,12),(23,144,60),(5,145,88),(20,27,128),(32,94,64),(17,53,7),(4,33,123),(6,35,115),(12,76,8),(10,63,12),(31,110,75),(30,83,49),(16,99,59),(15,94,41),(21,128,41),(26,45,9),(34,30,116),(33,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,16,3),(3,22,17),(23,5,25),(5,11,32),(20,14,140),(32,77,54),(17,13,44),(4,28,39),(6,96,109),(12,7,97),(10,111,76),(31,126,105),(30,86,66),(16,17,34),(15,77,93),(21,37,77),(26,6,19),(34,37,130),(33,0,44),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_4 : checkRows orbitTable [1596231, 1601796, 1601901, 1611246, 1617021, 1626471, 1634031, 1639701, 1643481, 1649046, 1649151] [
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,47,12),(23,75,3),(5,169,55),(20,121,76),(32,43,30),(18,27,10),(4,95,7),(6,131,41),(12,88,62),(10,67,39),(31,165,155),(30,126,110),(16,22,65),(15,20,63),(21,54,103),(24,33,14),(34,3,89),(33,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,70,56),(23,31,126),(5,78,146),(20,101,61),(32,107,97),(19,26,87),(8,20,49),(7,0,24),(9,8,50),(11,6,46),(31,92,80),(30,116,101),(13,62,26),(14,58,20),(22,8,32),(27,1,24),(34,125,17),(33,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,0,17),(3,69,68),(23,108,50),(5,40,114),(20,6,148),(32,0,189),(17,8,47),(4,64,124),(6,94,16),(12,96,79),(10,101,78),(31,139,122),(30,89,76),(16,0,60),(15,17,75),(21,8,59),(24,19,5),(34,40,138),(33,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,57,12),(23,85,60),(5,92,13),(20,94,66),(32,175,161),(19,68,46),(8,0,36),(7,29,6),(9,53,45),(11,27,23),(31,97,89),(30,117,103),(13,28,64),(14,12,51),(22,34,64),(29,10,8),(34,128,22),(33,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,8,12),(23,40,41),(5,101,39),(20,70,48),(32,21,11),(19,32,12),(4,127,76),(6,114,74),(12,93,83),(10,71,58),(31,101,93),(30,51,43),(16,45,127),(15,53,7),(21,18,73),(26,10,11),(34,79,188),(33,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,10,11),(3,66,36),(23,97,130),(5,110,84),(20,63,54),(32,80,76),(19,74,63),(4,74,46),(6,46,24),(12,80,74),(10,8,118),(31,109,104),(30,54,48),(16,97,73),(15,96,69),(21,68,127),(25,26,30),(34,82,192),(33,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,8,21),(3,71,44),(23,136,48),(5,53,42),(20,102,98),(32,87,86),(18,18,15),(4,36,31),(6,126,118),(12,3,2),(10,51,46),(31,187,186),(30,136,134),(16,117,113),(15,40,32),(21,7,70),(26,16,43),(34,7,107),(33,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,12,1),(3,21,29),(23,20,102),(5,98,104),(20,164,169),(32,47,49),(17,58,60),(4,12,17),(6,85,93),(12,21,22),(10,85,89),(31,153,154),(30,95,96),(16,100,105),(15,37,42),(21,90,34),(26,57,30),(34,47,153),(33,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,0,17),(3,58,68),(23,37,137),(5,65,86),(20,96,103),(32,146,153),(18,36,37),(4,128,8),(6,59,76),(12,107,109),(10,107,110),(31,194,195),(30,139,141),(16,50,67),(15,85,100),(21,61,124),(25,27,17),(34,10,109),(33,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,8,21),(3,11,44),(23,145,114),(5,141,1),(20,75,87),(32,16,23),(19,48,57),(8,37,50),(7,26,38),(9,19,22),(11,22,25),(31,120,128),(30,120,127),(13,14,27),(14,22,34),(22,13,47),(28,3,14),(34,135,34),(33,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,10,56),(23,66,38),(5,107,140),(20,160,174),(32,105,114),(17,23,31),(4,96,125),(6,18,44),(12,118,9),(10,23,29),(31,159,162),(30,97,100),(16,36,63),(15,82,110),(21,17,84),(25,18,7),(34,48,155),(33,0,55),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_5 : checkRows orbitTable [1705746, 1715301, 1719081, 1724751, 1734201, 1739871, 1743651, 1800246, 1800351, 1809696, 1815471] [
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,10,56),(23,13,38),(5,51,75),(20,44,117),(32,186,8),(19,21,81),(8,28,38),(7,23,30),(9,25,46),(11,12,28),(31,149,171),(30,135,157),(13,57,65),(14,4,13),(22,44,22),(28,15,4),(34,146,57),(33,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,67,23),(23,138,54),(5,27,82),(20,130,26),(32,137,168),(17,34,16),(4,30,66),(6,77,111),(12,111,51),(10,47,99),(31,193,22),(30,104,140),(16,49,79),(15,86,123),(21,126,91),(24,4,23),(34,61,183),(33,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,2,7),(3,33,62),(23,12,91),(5,171,60),(20,55,134),(32,41,70),(18,20,8),(4,14,54),(6,45,95),(12,90,18),(10,72,5),(31,36,64),(30,147,174),(16,118,42),(15,128,34),(21,97,63),(26,27,62),(34,23,142),(33,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,6,9),(3,55,49),(23,39,141),(5,43,118),(20,127,29),(32,195,32),(17,63,45),(4,119,41),(6,3,66),(12,99,38),(10,105,40),(31,0,32),(30,107,143),(16,101,37),(15,124,46),(21,52,25),(26,7,51),(34,63,187),(33,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,20,5),(3,45,4),(23,96,76),(5,56,158),(20,123,33),(32,60,98),(17,27,19),(4,67,18),(6,73,19),(12,86,23),(10,38,104),(31,5,38),(30,111,145),(16,38,108),(15,24,112),(21,106,76),(25,24,21),(34,65,191),(33,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,2,7),(3,64,62),(23,125,131),(5,103,46),(20,10,114),(32,20,52),(19,17,7),(4,40,1),(6,32,123),(12,94,43),(10,73,25),(31,164,6),(30,74,108),(16,18,103),(15,21,120),(21,60,39),(25,10,14),(34,106,27),(33,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,12,1),(3,31,29),(23,148,19),(5,70,23),(20,119,39),(32,121,163),(17,54,50),(4,23,126),(6,135,104),(12,71,10),(10,96,43),(31,11,49),(30,113,153),(16,83,64),(15,64,30),(21,36,2),(24,21,27),(34,66,196),(33,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,12,1),(3,31,29),(23,87,19),(5,9,132),(20,0,159),(32,194,56),(19,69,20),(8,58,39),(7,19,64),(9,51,47),(11,43,38),(31,1,59),(30,149,13),(13,22,2),(14,65,44),(22,51,46),(27,29,13),(34,168,88),(33,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,8,21),(3,30,44),(23,15,94),(5,149,102),(20,89,68),(32,91,147),(17,36,4),(4,9,97),(6,129,87),(12,81,69),(10,68,57),(31,40,103),(30,122,178),(16,51,7),(15,28,125),(21,88,83),(24,15,35),(34,75,9),(33,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,19,56),(23,139,104),(5,22,170),(20,175,163),(32,59,123),(19,15,71),(8,32,23),(7,47,36),(9,41,39),(11,16,14),(31,7,68),(30,152,17),(13,52,41),(14,16,6),(22,12,9),(29,5,1),(34,170,94),(33,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,40,56),(23,98,83),(5,34,20),(20,150,145),(32,110,179),(19,75,40),(4,60,52),(6,21,11),(12,77,75),(10,37,34),(31,10,73),(30,88,151),(16,82,77),(15,66,57),(21,95,94),(26,65,58),(34,119,52),(33,0,66),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_6 : checkRows orbitTable [1828596, 1838151, 1841931, 1843821, 1847496, 1856946, 1885296, 1894851, 1898631, 1904196, 1932651] [
  [(0,0,0),(0,0,1),(1,11,7),(2,10,11),(3,66,36),(23,97,130),(5,54,84),(20,162,176),(32,184,51),(19,0,79),(8,57,64),(7,45,58),(9,26,29),(11,13,15),(31,15,87),(30,156,27),(13,44,54),(14,57,1),(22,2,3),(27,10,16),(34,175,101),(33,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,20,5),(3,53,4),(23,68,143),(5,31,90),(20,67,90),(32,136,10),(17,24,12),(4,81,129),(6,121,33),(12,115,11),(10,52,64),(31,60,143),(30,133,7),(16,23,66),(15,52,97),(21,45,51),(26,46,13),(34,81,20),(33,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,8,21),(3,20,44),(23,95,28),(5,0,68),(20,177,18),(32,40,116),(18,11,7),(4,61,116),(6,98,12),(12,92,103),(10,74,92),(31,107,175),(30,170,46),(16,89,16),(15,98,9),(21,16,27),(25,22,4),(34,46,190),(33,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,2,7),(3,3,62),(23,103,45),(5,77,144),(20,136,161),(32,96,173),(19,9,90),(4,51,109),(6,81,134),(12,13,29),(10,86,100),(31,26,102),(30,92,167),(16,3,62),(15,48,108),(21,125,6),(26,24,1),(34,124,62),(33,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,16,3),(3,43,17),(23,47,6),(5,83,160),(20,155,5),(32,103,185),(19,88,84),(8,6,40),(7,43,13),(9,10,18),(11,9,17),(31,27,108),(30,158,35),(13,37,3),(14,29,59),(22,55,60),(28,0,11),(34,178,108),(33,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,8,21),(3,30,44),(23,101,94),(5,96,25),(20,149,9),(32,169,50),(19,42,43),(8,48,25),(7,15,52),(9,4,12),(11,30,42),(31,33,114),(30,161,42),(13,0,42),(14,49,23),(22,16,21),(27,23,19),(34,180,112),(33,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,6,9),(3,65,49),(23,110,55),(5,134,148),(20,135,25),(32,151,45),(19,73,94),(8,44,51),(7,41,48),(9,31,52),(11,0,19),(31,47,144),(30,164,59),(13,23,29),(14,40,46),(22,28,43),(27,3,26),(34,184,123),(33,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,16,3),(3,52,17),(23,90,65),(5,113,153),(20,38,120),(32,101,1),(17,5,29),(4,63,98),(6,112,14),(12,7,70),(10,26,76),(31,94,184),(30,142,34),(16,104,11),(15,15,50),(21,105,1),(26,34,23),(34,93,42),(33,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,19,56),(23,109,104),(5,87,137),(20,144,43),(32,9,102),(18,3,19),(4,43,85),(6,86,128),(12,101,33),(10,44,98),(31,142,31),(30,176,81),(16,56,88),(15,58,105),(21,74,102),(25,15,11),(34,54,5),(33,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,12,1),(3,42,29),(23,61,80),(5,159,57),(20,129,30),(32,74,177),(19,62,8),(8,65,26),(7,39,5),(9,15,40),(11,48,21),(31,54,157),(30,169,69),(13,16,43),(14,10,37),(22,19,31),(28,12,13),(34,189,133),(33,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,6,9),(3,5,49),(23,1,119),(5,166,143),(20,23,132),(32,150,57),(17,55,38),(4,11,130),(6,108,92),(12,66,12),(10,9,83),(31,115,20),(30,146,57),(16,76,68),(15,36,19),(21,58,98),(25,19,8),(34,100,55),(33,0,77),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_7 : checkRows orbitTable [1957221, 1993131, 1998801, 2002581, 2008146, 2013921, 2023371, 2027046, 2032821, 2036601, 2042271] [
  [(0,0,0),(0,0,1),(1,3,7),(2,16,3),(3,1,17),(23,134,46),(5,63,112),(20,82,34),(32,33,144),(19,50,44),(4,19,53),(6,65,101),(12,37,1),(10,31,2),(31,88,4),(30,112,29),(16,52,80),(15,117,14),(21,118,43),(26,0,26),(34,148,105),(33,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,12,1),(3,42,29),(23,34,80),(5,44,18),(20,105,93),(32,27,157),(18,23,33),(4,104,87),(6,75,52),(12,40,34),(10,3,116),(31,183,119),(30,191,131),(16,111,91),(15,44,26),(21,87,26),(24,17,30),(34,69,38),(33,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,16,3),(3,63,17),(23,63,132),(5,91,85),(20,168,165),(32,182,115),(17,0,22),(4,75,71),(6,34,26),(12,55,53),(10,35,33),(31,151,83),(30,159,93),(16,90,84),(15,39,33),(21,44,108),(24,6,25),(34,114,77),(33,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,28,56),(23,89,21),(5,58,62),(20,99,100),(32,84,24),(18,1,12),(4,55,59),(6,0,4),(12,19,20),(10,59,60),(31,190,134),(30,0,137),(16,44,47),(15,89,91),(21,15,78),(26,29,64),(34,71,41),(33,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,12,1),(3,51,29),(23,42,146),(5,136,154),(20,77,84),(32,149,85),(19,56,91),(8,4,14),(7,3,10),(9,32,35),(11,2,4),(31,116,51),(30,183,124),(13,11,19),(14,25,31),(22,54,20),(29,2,13),(34,2,177),(33,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,12,1),(3,0,29),(23,4,123),(5,142,6),(20,52,64),(32,2,138),(19,25,65),(4,5,29),(6,55,84),(12,50,61),(10,6,15),(31,121,53),(30,121,62),(16,5,39),(15,81,111),(21,50,119),(26,54,42),(34,160,126),(33,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,59,56),(23,53,59),(5,155,49),(20,47,72),(32,63,5),(19,64,22),(4,86,6),(6,120,36),(12,27,47),(10,62,77),(31,130,63),(30,125,68),(16,69,110),(15,121,29),(21,104,48),(25,12,16),(34,163,132),(33,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,27,12),(23,2,22),(5,163,64),(20,65,95),(32,73,18),(19,49,4),(8,22,53),(7,2,25),(9,16,23),(11,50,5),(31,132,67),(30,186,138),(13,4,30),(14,62,26),(22,42,15),(27,4,9),(34,6,181),(33,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,47,12),(23,106,3),(5,169,93),(20,42,76),(32,122,69),(19,11,72),(4,38,111),(6,49,122),(12,6,31),(10,114,19),(31,136,72),(30,126,72),(16,119,65),(15,20,95),(21,35,103),(24,9,20),(34,164,134),(33,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,6,9),(3,15,49),(23,127,33),(5,139,71),(20,147,7),(32,29,178),(17,49,32),(4,22,99),(6,25,103),(12,99,116),(10,21,40),(31,167,118),(30,166,114),(16,70,15),(15,62,6),(21,123,75),(26,35,59),(34,120,91),(33,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,10,11),(3,35,36),(23,10,88),(5,8,130),(20,37,81),(32,187,134),(19,53,28),(4,131,83),(6,116,78),(12,108,16),(10,55,79),(31,140,82),(30,128,79),(16,54,9),(15,59,16),(21,82,38),(26,15,49),(34,167,141),(33,0,88),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_8 : checkRows orbitTable [2046051, 2064951, 2083746, 2106531, 2112201, 2115981, 2121546, 2131101, 2136771, 2140446, 2149896] [
  [(0,0,0),(0,0,1),(1,2,7),(2,20,5),(3,2,4),(23,29,122),(5,152,111),(20,143,11),(32,89,39),(17,17,65),(4,107,73),(6,91,57),(12,86,106),(10,75,104),(31,172,133),(30,168,118),(16,123,85),(15,107,68),(21,49,129),(25,2,25),(34,122,97),(33,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,50,56),(23,133,150),(5,7,16),(20,133,20),(32,14,172),(17,11,6),(4,15,20),(6,88,97),(12,48,91),(10,65,109),(31,181,148),(30,171,130),(16,109,115),(15,45,54),(21,33,114),(26,60,2),(34,127,103),(33,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,26,23),(23,17,99),(5,72,135),(20,35,125),(32,44,7),(19,23,31),(8,16,41),(7,63,20),(9,20,49),(11,37,11),(31,158,124),(30,3,165),(13,48,6),(14,45,3),(22,6,56),(27,30,15),(34,14,201),(33,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,40,56),(23,62,83),(5,34,161),(20,41,145),(32,164,135),(18,38,9),(4,69,34),(6,53,22),(12,68,5),(10,69,22),(31,50,18),(30,20,185),(16,33,122),(15,115,78),(21,80,53),(24,3,7),(34,90,76),(33,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,8,21),(3,60,44),(23,100,135),(5,80,48),(20,115,40),(32,118,95),(17,28,46),(4,42,21),(6,15,124),(12,81,25),(10,102,57),(31,12,182),(30,175,154),(16,13,116),(15,113,88),(21,40,11),(24,29,2),(34,137,121),(33,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,27,12),(23,118,22),(5,47,26),(20,36,151),(32,26,197),(18,13,32),(4,24,13),(6,119,105),(12,45,112),(10,7,81),(31,52,30),(30,22,189),(16,81,71),(15,13,4),(21,4,111),(26,3,25),(34,95,78),(33,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,50,56),(23,73,150),(5,123,121),(20,21,138),(32,88,68),(19,92,45),(8,56,55),(7,60,57),(9,41,24),(11,29,14),(31,174,156),(30,10,181),(13,33,32),(14,56,55),(22,50,39),(29,12,4),(34,19,11),(33,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,37,23),(23,52,14),(5,105,129),(20,107,50),(32,42,25),(17,21,51),(4,79,100),(6,10,29),(12,39,117),(10,95,61),(31,21,3),(30,179,163),(16,125,19),(15,51,70),(21,14,121),(25,9,1),(34,143,131),(33,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,57,12),(23,85,60),(5,145,13),(20,173,128),(32,196,183),(19,3,60),(4,50,84),(6,102,133),(12,54,17),(10,10,97),(31,180,166),(30,144,129),(16,106,12),(15,47,83),(21,93,79),(25,0,28),(34,186,179),(33,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,10,11),(3,25,36),(23,30,23),(5,151,30),(20,12,146),(32,12,192),(19,85,51),(8,5,27),(7,56,12),(9,26,14),(11,26,15),(31,185,170),(30,14,190),(13,25,45),(14,28,50),(22,38,27),(27,25,22),(34,26,15),(33,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,2,7),(3,14,62),(23,82,111),(5,165,73),(20,8,152),(32,72,62),(19,37,1),(8,47,15),(7,22,51),(9,17,9),(11,52,40),(31,191,177),(30,15,4),(13,55,21),(14,48,9),(22,0,59),(29,3,7),(34,29,18),(33,0,99),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_9 : checkRows orbitTable [2150001, 2178351] [
  [(0,0,0),(0,0,1),(1,2,7),(2,20,5),(3,13,4),(23,9,36),(5,131,38),(20,97,60),(32,167,154),(17,15,59),(4,122,45),(6,5,70),(12,115,100),(10,88,64),(31,34,17),(30,182,172),(16,112,46),(15,0,55),(21,117,107),(26,8,22),(34,144,139),(33,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,47,12),(23,18,3),(5,169,156),(20,80,76),(32,145,143),(17,37,35),(4,113,101),(6,71,62),(12,76,72),(10,14,12),(31,48,46),(30,188,184),(16,31,21),(15,116,104),(21,24,22),(26,37,28),(34,150,147),(33,0,101),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (forall_append (checkRows_sound orbitTable_ok rowChunk_4) (forall_append (checkRows_sound orbitTable_ok rowChunk_5) (forall_append (checkRows_sound orbitTable_ok rowChunk_6) (forall_append (checkRows_sound orbitTable_ok rowChunk_7) (forall_append (checkRows_sound orbitTable_ok rowChunk_8) (checkRows_sound orbitTable_ok rowChunk_9)))))))))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 :=
  A249609OrbitProof.all_rows
