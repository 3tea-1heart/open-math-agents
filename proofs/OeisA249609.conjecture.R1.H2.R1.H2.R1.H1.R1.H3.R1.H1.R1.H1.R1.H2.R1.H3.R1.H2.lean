import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib.Tactic

/- Binary long-division shared-orbit parity certificate for column 22 (161 rows, 34 orbits). -/
-- Credit: @para1lel (shared-orbit certificate for a sibling step, PR #390873)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c25ab67410327219021602339776e81bc91c4f7/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.lean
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
private def orb3 : Orbit := (1058696914275, 13189443884, [
  (22680,934393252409,0), (45360,796900146659,0), (68040,659407040909,0), (90720,521913935159,0), (113400,384420829409,0), (116015,639663298537,1),
  (136080,246927723659,1), (158760,109434617909,1), (181440,1030638426434,1), (204120,893145320684,0), (226800,755652214934,1), (249480,618159109184,1),
  (272160,480666003434,1), (274775,543418124512,1), (317520,205679791934,0), (340200,68186686184,0), (362880,989390494709,0), (385560,851897388959,0),
  (430920,576911177459,1), (433535,447172950487,0), (453600,439418071709,1), (476280,301924965959,1), (498960,164431860209,0), (521640,26938754459,1),
  (544320,948142562984,0), (567000,810649457234,0), (589680,673156351484,0), (592295,350927776462,1), (612360,535663245734,1), (635040,398170139984,1),
  (657720,260677034234,0), (680400,123183928484,0), (703080,1044387737009,0), (725760,906894631259,0), (748440,769401525509,0), (751055,254682602437,1),
  (771120,631908419759,0), (816480,356922208259,0), (839160,219429102509,1), (861840,81935996759,1), (884520,1003139805284,0), (907200,865646699534,1),
  (909815,158437428412,0), (929880,728153593784,0), (952560,590660488034,0), (975240,453167382284,0), (997920,315674276534,1), (1020600,178181170784,0),
  (1043280,40688065034,0), (1065960,961891873559,1), (1068575,62192254387,1), (1088640,824398767809,1), (1134000,549412556309,0), (1156680,411919450559,0),
  (1179360,274426344809,0), (1202040,136933239059,1), (1224720,1058137047584,0), (1227335,1024643994637,1), (1247400,920643941834,0), (1270080,783150836084,0),
  (1292760,645657730334,0), (1338120,370671518834,1), (1360800,233178413084,1), (1383480,95685307334,1), (1386095,928398820612,1), (1406160,1016889115859,0),
  (1428840,879396010109,1), (1451520,741902904359,1), (1474200,604409798609,0), (1542240,191930481359,0), (1544855,832153646587,0), (1564920,54437375609,0),
  (1587600,975641184134,0), (1610280,838148078384,1), (1632960,700654972634,0), (1655640,563161866884,1), (1701000,288175655384,0), (1703615,735908472562,1),
  (1723680,150682549634,1), (1746360,13189443884,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (1077858849375, 3664330984, [
  (1701000,288293724109,0), (1871100,855686088109,1), (1941755,398417782262,1), (2381400,402145481359,0), (2792255,641052674762,0), (3472655,404017049012,1),
  (3742200,629848995859,0), (4252500,176308389109,0), (4932900,290160146359,0), (5443200,914478388984,1), (6804000,64323054109,0), (7895255,1019003180387,0),
  (11127155,432013382762,1), (12927600,11130019984,0), (13948200,181907655859,1), (14359055,922882434512,1), (14699255,804364621637,1), (16329600,580388806234,0),
  (17931155,217374824012,0), (18200700,354551713984,0), (18881100,468403471234,0), (19561500,582255228484,0), (20241900,696106985734,0), (20312555,465608983262,1),
  (20582100,753032864359,0), (21262500,866884621609,0), (21432600,356418136234,1), (21843455,471208250012,1), (23133600,641047529359,0), (23814000,754899286609,0),
  (25004700,415210437109,0), (25415555,843559488887,0), (25515000,1039528679734,1), (25685100,529062194359,0), (27116555,250970424512,0), (27796955,13934798762,0),
  (28987655,138051878387,1), (29838155,380686770887,1), (32219555,628920930137,0), (32999400,136180310734,0), (33070055,871555822637,1), (34700400,420809703859,1),
  (34941155,758637276512,0), (35791655,1001272169012,1), (36061200,648513218359,1), (36401400,705439096984,0), (37322555,1006871435762,0), (37762200,933142611484,1),
  (38442600,1046994368734,0), (38513255,53129666012,0), (40653900,878083155109,0), (40824000,367616669734,0), (43205400,766097820109,1), (43446155,1029268502762,0),
  (45076500,540260727859,0), (45827555,199643812637,1), (47358455,205243079387,0), (47868755,566395784762,1), (48208955,447877971887,0), (48818700,88586543359,0),
  (49158900,145512421984,0), (50080055,334959425762,0), (51781055,820229210762,0), (54502655,949945557137,1), (57663900,490800538234,1), (57734555,362955759512,1),
  (57834000,1058192902234,1), (59024700,718504052734,0), (59535000,264963445984,1), (60725700,1003133445859,1), (61306655,735306998387,0), (62157155,977941890887,1),
  (62837555,740906265137,1), (63688055,983541157637,0), (63957600,1004999868109,0), (64028255,865023344762,0), (65389055,390952093262,0), (66339000,325622169109,0),
  (68720400,724103319484,1), (68791055,283632813887,1), (69911100,384414469984,1), (70492055,768902598887,1), (73143000,386280892234,1), (73723955,181912801262,1),
  (74064155,63394988387,1), (74844000,670910285359,1), (75524400,784762042609,1), (75595055,68994255137,0), (76545000,955539678484,1), (77395500,558924950359,0),
  (79096500,843554343484,1), (79337255,921016012262,0), (80017655,683980386512,0), (81548555,689579653262,0), (83589755,1056331625387,0), (84440255,221107668512,0),
  (85220100,790361309359,1), (85630955,345224748137,1), (87771600,678375974359,0), (88281900,224835367609,1), (88352555,474941094512,1), (91244255,6469109762,1),
  (91924655,847292333387,0), (92094755,249104002262,1), (92775155,12068376512,1), (93285455,373221081887,0), (94405500,171642333484,0), (98658000,344286391609,1),
  (99678600,515064027484,0), (101110055,880887933887,0), (101549700,289226935234,1), (102230100,403078692484,0), (102300755,1005005013512,1), (104781600,291093357484,0),
  (106383155,660650108387,1), (107163000,689574507859,0), (108764555,908884267637,1), (108864000,974203900984,1), (109034100,463737415609,0), (109104755,790366454762,1),
  (109444955,671848641887,1), (110295455,914483534387,0), (110635655,795965721512,0), (113116500,68989109734,0), (114987600,921010866859,1), (116688600,127781410609,1),
  (117099455,699844975637,1), (117539100,809025531859,0), (117609755,1060997681012,1), (119140655,1066596947762,0), (119920500,129647832859,0), (119991155,231372990887,0),
  (121111200,867817832734,0), (121862255,118454444762,1), (122372555,479607150137,1), (124243655,366688604012,0), (125094155,609323496512,1), (125944655,851958389012,0),
  (126044100,76454798734,1), (127475555,857557655762,0), (128425500,474935949109,1), (129105900,588787706359,0), (130296600,249098856859,0), (130707455,270567858137,0),
  (132578555,157649312012,0), (132678000,647580007234,0), (134279555,642919097012,1), (134379000,932209400359,0), (134959955,405883471262,1), (135470255,767036176637,1),
  (136320755,1009671069137,0), (136420200,195905822734,0), (137001155,772635443387,1), (137511455,55929299387,0), (138121200,480535215859,0), (139311900,140846366359,1),
  (139382555,1020869602637,1), (140502600,879016366234,1), (142954655,315361992137,1), (143564400,313490424484,0), (143805155,557996884637,1), (144755100,1051660424359,1),
  (145265400,598119817609,1), (145336055,563596151387,1), (145506155,1043266669637,1), (147136500,372282725359,1), (147987000,1053526846609,1), (148327200,32593875859,0),
  (148567955,1054465203137,1), (150368400,374149147609,0), (150609155,343358325887,0), (151459655,585993218387,0), (152140055,348957592637,1), (153260100,319089691234,1),
  (154181255,715709564762,0), (155131200,93252598984,1), (155371955,839826644387,0), (155641500,717570841609,1), (155712155,721308831512,1), (155811600,207104356234,0),
  (156321900,831422598859,0), (158022900,38193142609,1), (158944055,134319033887,1), (159794555,376953926387,0), (161665655,264035380262,1), (161765100,664377807484,1),
  (161835755,743705898512,1), (162445500,778229564734,1), (163366655,749305165262,1), (164217155,991940057762,0), (164316600,552392472484,1), (164897555,754904432012,0),
  (166017600,837021865609,0), (166187700,326555380234,0), (168399000,157644166609,1), (168569100,725036530609,1), (169320155,292031714012,0), (173232455,545865140012,1),
  (173502000,1011532345984,0), (173742755,907017845387,0), (174522600,104451132484,1), (174933455,1031134925012,1), (176804555,918216378887,1), (177584400,616784040109,1),
  (178845755,207109501637,1), (179185955,88591688762,1), (179696255,449744394137,1), (181227155,455343660887,1), (185409000,848220399109,1), (186089400,962072156359,1),
  (187960500,736235064109,1), (188640900,850086821359,1), (190752755,370421448512,1), (191532600,795027364984,1), (191702700,284560879609,0), (192113555,974209046387,1),
  (192383100,398412636859,0), (192893400,1022730879484,0), (195685655,268701435887,1), (196465500,3664330984,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1077858849375, 7801614199, [
  (2452055,473790756632,0), (2551500,119786949199,1), (2962355,974925130757,0), (3472655,398200655507,1), (5103000,231772284199,0), (7044755,672564726257,0),
  (7555055,95840251007,1), (7654500,343757619199,0), (10206000,455742954199,1), (11637455,871338695882,0), (12757500,567728289199,0), (15209555,67843917257,1),
  (15309000,679713624199,0), (16230155,1070112665507,1), (16740455,493388190257,0), (17250755,994522564382,1), (17860500,791698959199,1), (18271355,918932463257,0),
  (20312555,767752261007,1), (20412000,903684294199,1), (20822855,191027785757,1), (21333155,692162159882,0), (21843455,115437684632,1), (22963500,1015669629199,0),
  (23884655,1042116331757,0), (25415555,389801755382,1), (25515000,49796114824,1), (28066500,161781449824,0), (28477355,163031452007,1), (30518555,11851249757,1),
  (31539155,1014119998007,0), (32559755,938529896882,0), (33070055,361805421632,1), (33169500,385752119824,1), (33580355,862939795757,0), (35621555,711759593507,1),
  (35721000,497737454824,0), (38272500,609722789824,1), (39703955,409399189007,1), (41745155,258218986757,0), (43375500,833693459824,1), (45927000,945678794824,1),
  (46337855,456992956382,1), (46848155,958127330507,1), (47358455,381402855257,0), (48889355,806947128257,1), (49399655,230222653007,0), (49909955,731357027132,0),
  (51030000,91790615449,0), (51440855,79042450757,0), (52461455,3452349632,0), (52971755,504586723757,0), (53482055,1005721097882,0), (53581500,203775950449,1),
  (53992355,428996622632,0), (54502655,930130996757,0), (56133000,315761285449,1), (57564455,703360693382,0), (58684500,427746620449,1), (59605655,552180491132,1),
  (61136555,977724764132,0), (61236000,539731955449,1), (63177755,826544561882,0), (63787500,651717290449,0), (64198355,750954460757,0), (64708655,174229985507,1),
  (65218955,675364359632,1), (66339000,763702625449,0), (68280755,448594056257,1), (68791055,949728430382,0), (68890500,875687960449,0), (69301355,373003955132,1),
  (69811655,874138329257,0), (70321955,297413854007,1), (70832255,798548228132,0), (71442000,987673295449,1), (72363155,146233651757,0), (73993500,21799781074,0),
  (74914655,496187823632,0), (75424955,997322197757,0), (76445555,921732096632,1), (76545000,133785116074,0), (76955855,345007621382,1), (77976455,269417520257,1),
  (78997055,193827419132,0), (79096500,245770451074,0), (81648000,357755786074,0), (82058855,1044915965132,1), (82569155,468191489882,1), (83589755,392601388757,1),
  (84199500,469741121074,1), (86141255,742555560632,0), (86651555,165831085382,1), (86751000,581726456074,0), (87672155,90240984257,0), (88692755,14650883132,1),
  (89203055,515785257257,0), (90223655,440195156132,0), (91854000,805697126074,1), (92264855,289014953882,0), (93285455,213424852757,0), (94306055,137834751632,0),
  (94405500,917682461074,0), (94816355,638969125757,1), (95326655,62244650507,1), (95836955,563379024632,0), (98898755,336608721257,1), (99508500,63794281699,1),
  (102060000,175779616699,0), (102470855,610972792007,0), (104001755,1036517065007,1), (104611500,287764951699,1), (105022355,960926963882,1), (105532655,384202488632,0),
  (107163000,399750286699,1), (108084155,734156660507,0), (109714500,511735621699,1), (110125355,582976458257,1), (111145955,507386357132,1), (112266000,623720956699,0),
  (112676855,932930630132,1), (114207755,280616053757,1), (114718055,781750427882,1), (114817500,735706291699,1), (115228355,205025952632,1), (116248955,129435851507,1),
  (117369000,847691626699,0), (119821055,403799922257,1), (119920500,959676961699,1), (120331355,904934296382,0), (120841655,328209821132,0), (122472000,1071662296699,1),
  (123393155,678163993007,1), (123903455,101439517757,1), (124924055,25849416632,1), (125023500,105788782324,0), (125944655,1028118164882,0), (127575000,217774117324,0),
  (127985855,876937962632,0), (130027055,725757760382,0), (131557955,73443184007,1), (132068255,574577558132,0), (132578555,1075711932257,0), (132678000,441744787324,0),
  (134619755,924531730007,1), (135229500,553730122324,1), (135640355,848941628882,0), (136660955,773351527757,0), (137681555,697761426632,1), (137781000,665715457324,0),
  (138191855,121036951382,0), (140233055,1047715598507,1), (141763955,395401022132,1), (142884000,889686127324,0), (143805155,244220819882,0), (145435500,1001671462324,1),
  (145846355,93040617632,1), (146866955,17450516507,0), (147987000,35797947949,0), (149418455,367404688382,1), (150538500,147783282949,1), (151969955,717358860257,1),
  (153090000,259768617949,0), (154521455,1067313032132,1), (155542055,991722931007,1), (155641500,371753952949,0), (156052355,414998455757,1), (156562655,916132829882,0),
  (158093555,263818253507,0), (158193000,483739287949,1), (158603855,764952627632,1), (159114155,188228152382,0), (160744500,595724622949,1), (161155355,37047950132,1),
  (161665655,538182324257,0), (163296000,707709957949,1), (163706855,387002122007,1), (165847500,819695292949,1), (166768655,160231818632,0), (167278955,661366192757,1),
  (168399000,931680627949,1), (169830455,1011320364632,0), (170950500,1043665962949,0), (171361355,359005788257,1), (172381955,283415687132,1), (173402555,207825586007,0),
  (173502000,77792448574,0), (173912855,708959960132,0), (174423155,132235484882,1), (174933455,633369859007,1), (176053500,189777783574,0), (176974655,482189656757,0),
  (178605000,301763118574,1), (179015855,331009454507,1), (181156500,413748453574,0), (181567355,680963626382,1), (182077655,104239151132,1), (182587955,605373525257,0),
  (183708000,525733788574,1), (184118855,1030917798257,1), (186160055,879737596007,0), (186259500,637719123574,0), (186670355,303013120757,1), (188811000,749704458574,0),
  (191263055,501787090382,0), (191773355,1002921464507,1), (192283655,426196989257,1), (193814555,851741262257,1), (193914000,973675128574,1), (194835155,776151161132,1),
  (195345455,199426685882,0), (196465500,7801614199,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 10277616233, [
  (1261355,995032059544,1), (2041200,161457818483,1), (2452055,655343210044,1), (2891700,404092710983,0), (3572100,813772394858,0), (5003555,235398203794,1),
  (5613300,964952597108,1), (6704555,674007432544,1), (6804000,873497906858,0), (7144200,539408324108,0), (10106555,473367040669,0), (10376100,599133836108,1),
  (11226600,841768728608,0), (12658055,53422034419,0), (12828155,312854727169,1), (13097700,82134872858,1), (13267800,992948930858,1), (14798700,567404657858,0),
  (15209555,711335877544,1), (15649200,810039550358,1), (16060055,930640491919,0), (16230155,112214335294,1), (16329600,141860384858,1), (17080655,331518949669,0),
  (17761055,291390871294,0), (18611555,510695485669,0), (20482655,130878557794,0), (20752200,110131206608,0), (24664500,579536402483,0), (25174800,78402028358,1),
  (26365500,1064806187483,1), (27456755,1066889316169,0), (28236600,305172331733,0), (30277800,456352533983,1), (30618000,122262951233,1), (31128300,698987426483,0),
  (31709255,7694689294,1), (32659200,273443153483,1), (32729855,486431996419,0), (33580355,705736610794,0), (34260755,665608532419,1), (36982355,505096218919,1),
  (38683355,943705447669,1), (40384355,304455827044,1), (42184800,619664480858,0), (43545600,361164999233,1), (44126555,622680820669,1), (47117700,86800928483,1),
  (48379055,641345043169,0), (49839300,647660814608,0), (50689800,890295707108,0), (51100655,480832729669,1), (51370200,222116541608,1), (52801655,919441958419,0),
  (53652155,60887723419,1), (54502655,280192337794,1), (55792800,190387363358,0), (56033555,459368873794,1), (58755155,298856560294,0), (59024700,250112875358,1),
  (62256600,309838387358,1), (62596800,1053607653983,1), (64028255,796258089919,0), (65828700,35474316608,1), (66579755,376313083669,1), (68210100,930423785483,1),
  (68280755,814922312419,1), (68450855,1074355005169,1), (69301355,215800770169,0), (69741000,504879512483,1), (70151855,435105384544,0), (72533255,833586534919,0),
  (72703355,15160378294,1), (73313100,230515441733,0), (73383755,1052891149294,0), (74404355,453769607044,1), (75014100,715785226733,0), (75254855,673074221419,0),
  (75694500,47606061233,1), (76105355,892378835794,0), (76885200,1034010220358,1), (77735700,198786263483,1), (79847555,132744980044,0), (80117100,15876882983,1),
  (80967600,258511775483,0), (81548555,571354208794,0), (82838700,576736769108,1), (83689200,819371661608,0), (85220100,393827388608,0), (85971155,849451124044,1),
  (86410800,302372698358,1), (86821655,1068755738419,1), (87502055,1028627660044,0), (87672155,210201503419,0), (90053555,608682653794,1), (91343700,847367995358,1),
  (91754555,1047291882544,0), (93725100,664458614858,1), (94306055,627346876294,0), (95156555,846651490669,0), (95256000,238914341858,0), (95766300,815638817108,1),
  (96007055,1065956105044,1), (96106500,481549234358,0), (97708055,426706484419,1), (97977600,799774227983,0), (98728655,905443791544,1), (98898755,87017634919,1),
  (99678600,207185163608,0), (99749255,306322249294,1), (102130655,704803399669,0), (102400200,768045049733,0), (102470855,145809935794,0), (103151255,105681857419,0),
  (103321355,365114550169,0), (103831655,65553779044,0), (104682155,284858393419,1), (104852255,544291086169,0), (105632100,827770561733,1), (108254255,343650694294,1),
  (109204200,553406490983,1), (110054700,796041383483,0), (110125355,1041692615794,0), (110735100,127862217983,1), (110975855,183138380794,1), (111585600,370497110483,1),
  (111925800,36407527733,1), (112676855,621747609544,1), (113286600,855766895483,1), (116688600,748447616108,0), (118389600,155858551733,1), (118970555,520027596919,1),
  (121181855,659076054544,0), (121621500,215584063733,0), (121961700,959353330358,0), (123223055,538691819419,1), (123492600,533809057358,0), (124924055,977301048169,0),
  (125094155,158874891544,1), (125944655,378179505919,1), (127234800,92400195233,1), (127915200,502079879108,1), (129446100,76535606108,1), (130877555,356715650044,0),
  (131487300,227715808358,0), (132337800,470350700858,1), (133528500,378896010608,1), (134449655,415507950919,1), (135130055,375379872544,1), (136250100,939755896733,1),
  (138872255,693604866169,0), (139141800,255712142108,1), (139552655,653476787794,1), (139822200,665391825983,0), (139992300,498347034608,0), (140672700,908026718483,1),
  (140743355,313787938294,1), (141183000,406892344358,1), (142954655,452836395919,1), (143975255,931573703044,0), (144145355,113147546419,0), (145846355,551756775169,1),
  (146696855,771061389544,0), (147547355,990366003919,1), (148397855,131811768919,1), (149007600,267843886733,0), (150198300,176389196483,1), (154280700,478749600983,1),
  (156052355,1027694448919,1), (156662100,295840220483,1), (156902855,169140213919,1), (157002300,1039609487108,0), (157342500,705519904358,0), (158093555,907310213794,0),
  (158193000,948154796858,1), (158533200,614065214108,0), (158603855,607749442669,1), (161495555,706669821919,1), (163196555,67420201294,0), (164997000,733516238108,0),
  (165507300,232381863983,0), (165748055,725334044419,1), (165918155,984766737169,0), (167038200,884696440358,1), (167449055,86084423794,1), (167888700,49472483483,0),
  (169759800,367697477108,0), (170270100,944421952358,0), (170851055,963302881294,0), (172141200,184788096608,0), (172991700,427422989108,1), (173402555,543357875044,0),
  (173572655,802790567794,0), (173742755,1062223260544,1), (173842200,670057881608,1), (174593255,203669025544,1), (175373100,244513608608,1), (177144755,861582868669,0),
  (177825155,821454790294,1), (178605000,304239120608,0), (180476100,622464114233,0), (182177100,29875049858,0), (182417855,281125548919,0), (182857500,439554733733,0),
  (183268355,500430163294,0), (183367800,1016279208983,0), (184118855,719734777669,1), (184218300,181055252108,0), (184898700,590734935983,1), (185409000,89600561858,1),
  (187280100,407825555483,1), (190852200,133461484733,0), (191702700,376096377233,1), (192623855,757063222669,1), (193233600,1028410953608,0), (193403700,861366162233,0),
  (193474355,976367837044,0), (194324855,117813602044,1), (195175355,337118216419,1), (196465500,10277616233,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1077858849375, 10899756983, [
  (14458500,902116381358,0), (15989400,476572108358,1), (22013555,114391827919,0), (29597400,47294990858,0), (32219555,590329501669,1), (33920555,1028938730419,0),
  (34020000,15565812608,0), (37322555,828298338544,0), (38173055,1047602952919,0), (38272500,150881425733,1), (38513255,488609489044,0), (39973500,636151210733,0),
  (42765755,507273711544,0), (49569755,105992927794,0), (50179500,314193372608,0), (52731000,1042098050108,1), (52971755,983211385294,0), (61136555,501674444794,1),
  (62937000,720140211983,0), (65318400,537230831483,0), (66239555,739643281669,1), (67940555,100393661044,1), (69641555,539002889794,0), (69741000,505501653233,0),
  (70591500,748136545733,1), (73043555,338362497919,1), (73894055,557667112294,1), (75595055,996276341044,1), (75694500,48228201983,0), (76445555,137722106044,0),
  (78075900,943177670858,0), (78486755,17337870919,0), (78926400,107953713983,0), (79776900,350588606483,0), (81038255,675251714044,0), (81648000,668813600108,0),
  (85290755,693915936544,0), (86991755,54666315919,1), (87842255,273970930294,1), (88452000,454175041358,1), (88692755,493275544669,1), (92094755,292635152794,1),
  (94405500,1074760439483,1), (96106500,482171375108,1), (97637400,56627102108,0), (99409055,669652447294,0), (102060000,24897923858,0), (102811055,469012055419,0),
  (105291900,84623435858,0), (106213055,268371663544,1), (107163000,402848429483,0), (109714500,52894257608,0), (112095900,947843726483,0), (114207755,605260879669,0),
  (114718055,305700108544,0), (115668000,673479655733,1), (117269555,963613951669,1), (118899900,733205167733,0), (119920500,808795268858,1), (121011755,203980095919,0),
  (121621500,216206204483,0), (123152400,868520780858,1), (123563255,861893939044,0), (132068255,899222384044,0), (135229500,864787936358,1), (136760400,439243663358,1),
  (137681555,837630449794,1), (139382555,198380829169,1), (139482000,1000103549483,0), (144485555,436349666044,1), (145336055,655654280419,0), (145435500,542830098233,0),
  (147816900,359920717733,0), (147887555,235709274169,1), (150439055,893623117294,0), (151389000,85556646983,0), (152239500,328191539483,0), (154620900,145282158983,1),
  (154691555,912287339794,0), (155542055,53733104794,1), (156392555,273037719169,0), (159043500,113552980733,0), (159284255,371958098419,0), (160744500,598822765733,0),
  (162275400,173278492733,1), (165847500,976773271358,0), (167378400,551228998358,1), (167789255,409286543419,1), (176804555,147054217294,0), (176904000,897450325733,1),
  (177754500,62226368858,0), (178605000,304861261358,1), (180206555,1024272674794,0), (183708000,682811766983,0), (186939900,742537278983,0), (190412555,422351499169,0),
  (191263055,641656113544,1), (192964055,2406492919,1), (194594400,770533612733,1), (194665055,441015721669,0), (195005255,959881107169,1), (196465500,10899756983,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 19839990484, [
  (850500,701084111734,0), (1871100,871861747609,1), (4422600,759876412609,0), (5003555,711665649887,0), (6123600,1044505805734,1), (6804000,80498713609,0),
  (7555055,361711478012,0), (11056500,253142771734,1), (12757500,537772164859,0), (13608000,141157436734,0), (17761055,39753639887,0), (17860500,313801494859,1),
  (20142455,287987799137,0), (24565055,902973930512,1), (25415555,67749973637,1), (25685100,545237853859,1), (28066500,943719004234,1), (30518555,445700479262,0),
  (30618000,831733669234,1), (32899955,693934638512,0), (33750455,936569531012,1), (34600955,101345574137,1), (36472055,1066285877387,0), (40824000,383792329234,0),
  (42525000,668421722359,1), (43276055,851647318637,0), (46947600,330599295109,0), (49229555,394373867387,0), (49329000,729080445484,1), (50930555,879643652387,1),
  (51880500,617095110484,1), (52461455,885242919137,1), (53581500,901724503609,1), (56884055,422370201137,1), (58004100,563902076359,1), (59705100,848531469484,1),
  (60115955,913239252887,0), (60385500,962383226734,1), (61987055,800320706762,0), (64538555,450366534887,0), (66919955,698600694137,0), (68890500,229812493609,1),
  (70492055,1070951933012,0), (73723955,483962135387,1), (74744555,128408696762,1), (76445555,613678481762,0), (77395500,575100609859,0), (77976455,619277748512,1),
  (78416100,745878245734,1), (81648000,747744667984,0), (83349000,1032374061109,0), (90053555,184401364262,0), (91584455,190000631012,1), (94306055,319716977387,0),
  (96276600,1039839750109,1), (100259555,940302375512,1), (100529100,134624958859,0), (101209500,248476716109,1), (102640955,110677685387,1), (105462000,421120774234,0),
  (106213055,483028924262,0), (107063555,725663816762,0), (109444955,973897976012,0), (113116500,85164769234,0), (113286600,652557133234,0), (113867555,511025258012,1),
  (113967000,766408890484,0), (115568555,996295043012,1), (117099455,1001894309762,0), (117369000,257808827359,1), (118219500,939052948609,1), (120671555,296386699262,1),
  (122202455,301985966012,1), (122472000,33838157359,0), (125874000,603096943609,0), (130977000,379126273609,0), (131728055,217063753637,0), (131997600,549903909484,0),
  (132578555,459698646137,0), (133429055,702333538637,0), (135229500,551770331734,0), (138532055,2425194887,0), (138631500,43170268609,1), (140502600,895192025734,1),
  (141183000,1009043782984,1), (141763955,493294246637,0), (149007600,162621292609,0), (149418455,521290580387,1), (149858100,843865413859,1), (151289555,408372034262,1),
  (156492000,337131772984,0), (158363100,111294680734,1), (160744500,509775831109,1), (165748055,221729809262,0), (167278955,227329076012,0), (180886955,875910807887,0),
  (185309555,413038089887,1), (185579100,353929573234,1), (189562055,548353703012,0), (189831600,526573631359,1), (191263055,1033623488012,1), (196465500,19839990484,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 6845948839, [
  (7384955,199973762402,0), (7484400,2029114456714,0), (12147755,1872288098402,0), (17860500,202820285089,0), (20241900,2169096125464,0), (20752200,2821410701839,0),
  (22864055,2401418806277,1), (23984100,1563442105339,1), (25245455,3999426152,0), (25515000,286809286339,0), (26025300,939123862714,0), (26436155,422078010152,1),
  (28576800,967120196464,0), (28817555,1258235178152,1), (33679800,1023112863964,0), (36741600,1703423774089,0), (38102400,2365070461714,1), (40724555,2205444470027,1),
  (43375500,482783622589,1), (44296655,226103673902,1), (46678055,1062260841902,1), (47868755,1480339425902,0), (48308400,2477055796714,0), (51370200,3157366706839,1),
  (51440855,2734575177902,1), (53071200,3176030929339,0), (58174200,3232023596839,1), (60966455,2845627301777,0), (61065900,2617037465464,1), (62157155,30129337652,0),
  (62256600,1983387111589,0), (63617400,2645033799214,0), (64127700,63771827464,1), (64538555,866286505652,1), (65729255,1284365089652,1), (68890500,762746960089,1),
  (69301355,2538600841652,1), (73823400,2757019134214,1), (76445555,1813495797527,1), (78826955,2649652965527,0), (79096500,874732295089,1), (80017655,3067731549527,1),
  (81648000,902728628839,0), (82158300,1555043205214,0), (84539700,287742497464,0), (84709800,1583039538964,1), (87161855,2342626505402,1), (94306055,1617521461277,0),
  (97878155,2871757213277,0), (97977600,2375335784089,1), (99338400,3036982471714,1), (100259555,474337833152,1), (101450255,892416417152,1), (105022355,2146652169152,1),
  (109204200,558373723714,0), (114547955,2257704293027,0), (115327800,1918995543964,1), (119310755,696442080902,1), (123492600,2655299121589,1), (125023500,1378666302589,0),
  (132408455,2061729956777,0), (133599155,2479808540777,1), (135229500,1490651637589,1), (138121200,875665506214,0), (138291300,2170962547714,0), (140743355,1754703496652,0),
  (145775700,959654507464,1), (147887555,1029598452527,1), (147987000,1630633306339,1), (150368400,363332598589,0), (151048800,2310944216464,1), (151459655,2283834204527,1),
  (155031755,304493408402,0), (158533200,1099636176214,1), (158603855,1558729160402,1), (158703300,2394933217714,0), (160744500,1770614975089,1), (168129455,1669781284277,0),
  (169320155,2087859868277,1), (172892255,108519072152,1), (176563800,2590907553964,1), (181156500,1994585645089,1), (183608555,637649780027,1), (185989955,1473806948027,1),
  (186259500,2050578312589,1), (187180655,1891885532027,1), (188300700,1426260069964,1), (189321300,2730889222714,0), (190752755,3146121284027,0), (193743900,839270272339,0),
  (194424300,2786881890214,1), (195955200,1510249071214,1), (197486100,233616252214,0), (201469055,441675443777,1), (201908700,1575573849964,0), (204120000,2246552648839,0),
  (205041155,1695911195777,0), (207181800,2926863558964,1), (207422555,2532068363777,0), (208613255,2950146947777,0), (211774500,2330541650089,1), (212114700,1687559184964,0),
  (212185355,970806151652,1), (224361900,1175226277339,0), (224872200,1827540853714,1), (225283055,2336094027527,1), (226473755,2754172611527,0), (229464900,1231218944839,1),
  (230045855,774831815402,1), (233207100,625564924714,1), (234738000,2582508653839,0), (237119400,1315207946089,1), (237190055,49726771277,0), (240762155,1303962523277,0),
  (242392500,2666497655089,1), (244433700,2042179412464,1), (246985200,2070175746214,0), (250557300,169224684589,1), (255050555,3087328983152,1), (257431955,689909603027,0),
  (258211800,253213685839,0), (258722100,905528262214,1), (261004055,1944145355027,1), (262194755,2362223939027,0), (264845700,2266150082464,1), (265766855,382883142902,0),
  (269948700,2322142749964,0), (272911055,2891354646902,1), (275292455,493935266777,1), (276072300,449188022089,0), (281175300,505180689589,0), (285768000,3142435328839,1),
  (287809200,2518117086214,0), (288829800,589169690839,1), (293152955,297960930527,1), (293252400,1931127288589,1), (294343655,716039514527,0), (296725055,1552196682527,0),
  (297915755,1970275266527,1), (299035800,701155025839,1), (301487855,3224511018527,0), (301587300,729151359589,1), (308221200,2742087756214,0), (311013455,101986594277,0),
  (311112900,2127101624839,0), (315776255,1774300930277,1), (316215900,2183094292339,0), (319447800,925125695839,0), (323870400,2267083293589,1), (326492555,2303431638152,0),
  (328873955,3139588806152,0), (332035200,3003386871214,1), (333636755,1578326594027,1), (335267100,1745418274714,1), (340370100,1801410942214,1), (341901000,524778123214,1),
  (342411300,1177092699589,0), (344353055,2107457301902,0), (345473100,1857403609714,1), (346734455,2943614469902,1), (347004000,580770790714,1), (350065800,1261081700839,1),
  (350306555,964273673777,1), (356699700,40441549339,0), (357550200,49773660589,1), (359591400,2659031966089,1), (362653200,105766328089,0), (364594955,2747640133652,0),
  (364694400,2715024633589,1), (364864500,776745126964,1), (365785655,3165718717652,0), (365885100,2081374279714,0), (367245900,2743020967339,1), (367926300,1457056037089,0),
  (368167055,768299337527,1), (369357755,1186377921527,1), (370988100,2137366947214,1), (372929855,2440613673527,0), (374560200,236415885589,1), (377451900,2855006302339,1),
  (382455455,2551665797402,0), (383646155,2969744381402,1), (388338300,1681026707089,0), (388848600,2333341283464,0), (390379500,1056708464464,0), (394972200,460386555589,1),
  (397863900,3078976972339,1), (400315955,2355691461152,1), (401506655,2773770045152,0), (403888055,376350665027,0), (407729700,600368224339,1), (408650855,2048665001027,0),
  (411301800,1932993710839,0), (415795055,1323559956902,1), (415894500,1336671801964,0), (418176455,2159717124902,1), (419367155,2577795708902,1), (419466600,2669297288464,1),
  (420827400,97367427964,0), (422939255,598454912777,0), (423378900,125363761714,1), (428652000,1476653470714,1), (433244700,880331561839,0), (436036955,1963742788652,0),
  (437227655,2381821372652,1), (441919800,2268949715839,1), (444371855,1656716328527,0), (444471300,2296946049589,1), (446512500,1672627806964,1), (451516055,931611284402,0),
  (454167000,1756616808214,1), (456208200,1132298565589,0), (457469555,3022004204402,0), (461311200,1188291233089,1), (462232355,1460741992277,1), (463862700,1216287566839,0),
  (465393600,3173231295964,1), (466754400,601301435464,1), (468965700,1272280234339,0), (470496600,3229223963464,0), (471757955,1571794116152,0), (471857400,657294102964,1),
  (472027500,1952591144464,0), (472948655,1989872700152,1), (475089300,2632902054589,0), (476520755,10531904027,1), (480022200,1393597680589,0), (480192300,2688894722089,0),
  (484614900,797275771714,1), (484785000,2092572813214,0), (486826200,1468254570589,0), (487237055,539662611902,0), (489618455,1375819779902,0), (490809155,1793898363902,1),
  (492779700,1533579349339,1), (494381255,3048134115902,0), (497542500,2232554481964,1), (497953355,1068793319777,1), (498052800,2884869058339,1), (502645500,2288547149464,1),
  (505097555,343688275652,1), (507478955,1179845443652,1), (507578400,1049242775464,1), (510300000,2372536150714,0), (511051055,2434081195652,0), (512341200,1748217908089,0),
  (515232900,1133231776714,0), (518294700,1813542686839,1), (518464800,3108839728339,1), (520335900,1189224444214,0), (522958055,147713939402,1), (523397700,1869535354339,0),
  (526530155,1401949691402,1), (527990400,1273213445464,1), (528911555,2238106859402,1), (530102255,2656185443402,1), (531732600,667559425339,1), (533263500,2624503154464,1),
  (537856200,2028181245589,0), (538366500,2680495821964,1), (540818555,3185316151277,1), (544390655,1205975355152,1), (545850900,1469187781714,0), (546772055,2042132523152,1),
  (547962755,2460211107152,0), (549082800,211219185214,0), (551124000,2820477490714,1), (558679055,2989341815027,0), (561060455,591922434902,0), (562251155,1010001018902,0),
  (563371200,2308144583089,1), (564632555,1846158186902,1), (565823255,2264236770902,0), (576639000,3100440828214,1), (578920955,395948098652,0), (580111655,814026682652,1),
  (582493055,1650183850652,1), (583683755,2068262434652,0), (584123400,1889132787964,0), (587185200,2569443698089,0), (587255855,88921638527,1), (589396500,6845948839,1)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 38395204261, [
  (1190700,3187049540011,1), (1431455,2854731706523,1), (3572100,3017205115261,1), (3982955,265070834648,1), (15209555,3098299810148,0), (16400255,2320934943023,0),
  (17761055,508638938273,0), (17860500,1998138566761,1), (19051200,1913216354386,0), (20822855,1281337749773,0), (22864055,1796470290773,1), (24054755,1019105423648,1),
  (28576800,1233838655386,1), (30518555,494640771398,0), (31709255,2950852452398,0), (35621555,1782472123898,0), (37832855,1262673527273,1), (38683355,2555170935398,1),
  (39193655,2683954070648,0), (39293100,469538744011,0), (44806955,866992010273,0), (46848155,1382124551273,0), (47628000,3108659805511,0), (48038855,604759684148,0),
  (53581500,2684048743636,0), (54772200,2599126531261,1), (55012955,209078167148,1), (57153600,2429282106511,1), (71442000,1410215558011,1), (72632700,1325293345636,0),
  (73894055,1740477623273,1), (82158300,645915646636,0), (83349000,560993434261,0), (85290755,305198913023,0), (85730400,391149009511,0), (87842255,949114589273,1),
  (90393755,1593030265523,0), (90493200,51460160011,1), (91754555,3014310808898,1), (92264855,3143093944148,1), (92775155,38300531273,1), (97367855,1197348748523,1),
  (100018800,2605659009136,0), (100939955,2098830695273,1), (101620355,1192682692898,0), (103590900,2350892372011,0), (106042955,153085499648,0), (107163000,2096125734886,0),
  (108353700,2011203522511,0), (108594455,797001175898,0), (110735100,1841359097761,0), (111145955,1440916852148,0), (114377855,1178684526023,0), (117879300,1331825823511,0),
  (119070000,1246903611136,1), (121451400,1077059186386,1), (123903455,1426918685273,0), (125023500,822292549261,0), (126114755,907120088648,0), (127475555,2328400632023,0),
  (130027055,2972316308273,1), (135739800,57992637886,0), (136930500,3206646973636,1), (139311900,3036802548886,0), (141423755,1537037598023,1), (142784555,2958318141398,0),
  (142884000,2782035911761,0), (143294855,3087101276648,0), (143975255,2180953274273,0), (145336055,368657269523,0), (145846355,497440404773,0), (146456100,2527269274636,0),
  (148397855,1141356081023,1), (149078255,235208078648,1), (150439055,1656488622023,0), (153600300,2017736000386,0), (155201855,1780605701648,0), (157172400,1762969363261,1),
  (164316600,1253436089011,1), (164727455,2028839860898,1), (166768655,2543972401898,1), (167959355,1766607534773,1), (171460800,743902814761,0), (172651500,658980602386,1),
  (176974655,1886058558773,0), (179795700,149447328136,1), (180036455,2658757370273,0), (182177100,3213179451511,1), (182587955,69096498398,0), (184799255,2782874449898,1),
  (186160055,970578445148,1), (190512000,2618723964886,1), (192453755,1481044930523,1), (192893400,2448879540136,0), (195005255,2124960606773,1), (196465500,2194112903011,1),
  (196876355,441447737273,1), (197556755,2768876283023,1), (202659755,823131087398,0), (204020555,2244411630773,0), (207181800,1429812991636,0), (207762755,2110962439898,1),
  (208372500,1344890779261,1), (208783355,2368528710398,0), (214736855,1715280922898,1), (215516700,835357505011,1), (217898100,665513080261,0), (219839855,3003112275398,0),
  (222391355,413451403523,0), (225042300,155979806011,1), (225453155,1186150215023,1), (226233000,71057593636,1), (228004655,1830065891273,1), (232186500,2880023079886,1),
  (233377200,2795100867511,0), (233617955,13103830898,1), (235659155,528236371898,0), (244093500,2030800956136,1), (244844555,2846332806398,0), (246474900,1860956531386,1),
  (249947555,900587610773,0), (252499055,1544503287023,0), (255560855,2317202098523,1), (260763300,841889982886,0), (267808055,2174420796398,1), (267907500,332356708636,0),
  (268318355,2303203931648,0), (268998755,1397055929273,0), (269098200,247434496261,0), (271479600,77590071511,1), (273931655,486241871273,0), (275122355,2942453552273,0),
  (275972855,1001374412273,0), (278623800,2801633345386,0), (279814500,2716711133011,0), (281075855,2289205764773,1), (285328355,2284539709148,1), (285768000,2292100071136,0),
  (286958700,2207177858761,0), (287199455,601026839648,0), (289750955,1244942515898,1), (290431355,338794513523,0), (296484300,1527800159761,0), (297405455,3176689544648,0),
  (297675000,1442877947386,0), (299616755,2656890948023,1), (300056400,1273033522636,0), (302168255,67230076148,1), (306080555,2132426295773,1), (307200600,763500248386,0),
  (309822755,1998977104898,0), (314344800,253966974136,0), (314925755,53231909273,0), (321389555,2762343805148,0), (322679700,2893088035636,0), (325061100,2723243610886,1),
  (325131755,2628894614273,1), (326492555,816598609523,0), (327002855,945381744773,1), (327683255,39233742398,0), (328703855,296800012898,1), (329044055,1460514285773,1),
  (335777400,1958943699511,0), (338229455,545034172148,0), (338909855,2872462717898,1), (340540200,1619254850011,0), (341461355,282801846023,0), (344012855,926717522273,0),
  (349115855,2214548874773,1), (350065800,939877151011,0), (350986955,531036005273,0), (351256500,854954938636,1), (353538455,1174951681523,0), (353637900,685110513886,0),
  (358301255,1299068761148,1), (358400700,345421664386,1), (360782100,175577239636,0), (363404255,2586900113648,0), (366295955,1160953514648,0), (367926300,2899620513511,0),
  (371498400,2644853876386,1), (374971055,116690265773,0), (375070500,2390087239261,1), (376261200,2305165026886,0), (378642600,2135320602136,1), (378713255,3216817623023,1),
  (380584355,1533304753523,1), (382285355,884723021648,0), (385687355,2821136106023,1), (385786800,1625787327886,0), (386197655,2949919241273,1), (386977500,1540865115511,1),
  (389358900,1371020690761,1), (391300655,1004174045648,1), (392491355,226809178523,0), (392931000,1116254053636,1), (394121700,1031331841261,0), (396503100,861487416511,0),
  (403647300,351954142261,1), (404568455,1118959014023,0), (404838000,267031929886,1), (407119955,1762874690273,1), (411982200,2991075203761,1), (414363600,2821230779011,1),
  (419877455,1748876523398,0), (421507800,2311697504761,0), (422428955,2392792199648,0), (425079900,2056930867636,1), (429842700,1717242018136,0), (432224100,1547397593386,1),
  (433655555,1992444627023,1), (440559000,952942106761,1), (441820355,819398242898,0), (443861555,1334530783898,1), (445052255,557165916773,0), (446413055,1978446460148,1),
  (448964555,2622362136398,1), (449474855,2751145271648,0), (457228800,2997607681636,0), (458149955,1706882022773,0), (460701455,2350797699023,0), (460800900,2742841044511,0),
  (465563700,2403152195011,1), (467845655,920185044398,1), (467945100,2233307770261,0), (473458955,2336799532148,0), (476010455,2980715208398,1), (481113455,1034970012773,1),
  (482233500,1214241221761,1), (483424200,1129319009386,0), (485805600,959474584636,0), (487237055,2580367635773,1), (489788555,3224283312023,1), (490298855,119489899148,0),
  (492850355,763405575398,1), (492949800,449941310386,1), (498633755,1145088925523,1), (500094000,3173984584261,1), (501185255,1789004601773,1), (501284700,3089062371886,0),
  (503666100,2919217947136,0), (505097555,620624273273,0), (510810300,2409684672886,0), (516324155,220276700648,1), (517954500,1900151398636,0), (518365355,735409241648,1),
  (519145200,1815229186261,0), (521526600,1645384761511,0), (528670800,1135851487261,1), (529081655,206278533773,0), (529591955,335061669023,0), (529861500,1050929274886,1),
  (534694955,1622893021523,1), (535815000,626318213011,0), (536906255,1103094424898,0), (537246455,2266808697773,0), (539387100,371551575886,0), (539797955,2910724374023,1),
  (542009255,2390925777398,0), (547112255,445180581773,0), (547722000,3010672637386,0), (548983355,1995244260398,1), (550103400,2840828212636,0), (551024555,2510376801398,0),
  (553576055,3154292477648,0), (553675500,2586061575511,0), (554866200,2501139363136,1), (558679055,1208547282023,0), (559869755,431182414898,1), (563441855,1332664361648,1),
  (564391800,1821761664136,0), (569905655,808199709398,1), (571536000,1312228389886,0), (572726700,1227306177511,0), (575008655,2096031061898,0), (575108100,1057461752761,0),
  (577560155,2739946738148,0), (582663155,794201542523,0), (583173455,922984677773,1), (585824400,293161841386,0), (588276455,2210816030273,0), (589396500,38395204261,0)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 74321230378, [
  (850500,4563066741628,1), (1261355,5355151087529,1), (1431455,453926259029,1), (1701000,9051812252878,0), (2111855,8873357028779,0), (3982955,11008544082779,1),
  (4252500,8505883744753,0), (6804000,7959955236628,0), (7214855,1958262592529,1), (7654500,12448700747878,0), (7725155,1266753148904,1), (9355500,7414026728503,1),
  (10206000,11902772239753,0), (10276655,11821370972654,0), (11977655,4845617813279,0), (12998255,3462598926029,0), (17860500,10264986715378,1), (17931155,1448729318279,0),
  (18711000,741567184753,1), (20412000,9719058207253,1), (20482655,12003347142029,1), (20992955,11311837698404,0), (23814000,13661875210378,1), (25585655,5088252705779,1),
  (26095955,4396743262154,0), (26365500,13115946702253,0), (26436155,8606458647029,1), (28066500,8081272682878,0), (28137155,1630705487654,1), (28477355,5840420872529,0),
  (29767500,3046598663503,1), (33169500,6989415666628,1), (33410255,3826551264779,1), (33750455,8036266649654,1), (34020000,11478161177878,1), (36571500,10932232669753,0),
  (36982355,12998150201279,0), (38272500,5897558650378,0), (39193655,5330887598279,0), (39973500,862884631003,1), (41064755,7466074652279,1), (41674500,9840375653503,0),
  (42255455,1181830936529,0), (42525000,316956122878,1), (43375500,4805701634128,1), (44226000,9294447145378,0), (44296655,12427958203904,0), (44636855,2625508546904,1),
  (44806955,11736448760279,1), (45927000,4259773126003,0), (46507955,4760695600904,0), (46848155,8970410985779,0), (47018255,4069186157279,0), (47188355,13180126370654,0),
  (49569755,611638939154,0), (51951155,2055316549529,1), (52461455,1363807105904,1), (54432000,7110733112878,0), (55012955,11918424929654,1), (56133000,2076059093503,1),
  (56983500,6564804604753,0), (57394355,13362102540029,1), (57564455,8460877711529,0), (59535000,6018876096628,1), (62086500,5472947588503,1), (62497355,6447008103779,1),
  (62667455,1545783275279,1), (64638000,4927019080378,1), (65048855,2989460885654,0), (67189500,4381090572253,0), (67770455,8642853880904,0), (68890500,13358581594753,1),
  (70321955,5185306662779,0), (70662155,9395022047654,0), (71442000,12812653086628,0), (73143000,7777979067253,1), (73383755,1036250001029,1), (73553855,10147190214404,0),
  (73723955,5245965385904,0), (73993500,12266724578503,1), (74064155,9455680770779,1), (74844000,2743305047878,0), (75694500,7232050559128,0), (75935255,11590867824779,0),
  (78656855,3232095778154,1), (79096500,11174867562253,0), (81208355,13786713601904,1), (82058855,3292754501279,1), (84199500,10083010546003,0), (84440255,4736432111654,1),
  (88452000,4502408018503,1), (89302500,8991153529753,0), (90153000,13479899041003,1), (91003500,3956479510378,0), (91584455,9067464942779,1), (91854000,8445225021628,1),
  (91924655,13277180327654,1), (92264855,3474730670654,0), (92434955,12585670884029,0), (92704500,12933970532878,0), (93555000,3410551002253,1), (95256000,12388042024753,0),
  (97027655,6362085891404,1), (98658000,2318693986003,1), (99508500,6807439497253,1), (99579155,2904538673279,1), (100429655,6422744614529,1), (100769855,10632459999404,0),
  (102300755,8557931668529,0), (103321355,7174912781279,1), (103761000,1226836969753,0), (104852255,5100384450404,0), (106312500,680908461628,0), (107163000,5169653972878,1),
  (108013500,9658399484128,1), (108424355,259818345029,0), (108864000,134979953503,1), (110565000,9112470976003,1), (110635655,6604720783904,1), (111145955,5913211340279,1),
  (111415500,13601216487253,0), (113967000,13055287979128,1), (114817500,3531868448503,1), (115398455,9492076004654,0), (115738655,13701791389529,1), (116078855,3899341732529,0),
  (116248955,13010281945904,0), (116518500,12509359471003,0), (117369000,2985939940378,1), (118219500,7474685451628,1), (118290155,10244244171404,1), (119140655,13762450112654,0),
  (121181855,10996412338154,0), (121351955,6095187509654,1), (121621500,11417502454753,1), (124173000,10871573946628,0), (124243655,6847355676404,1), (126724500,10325645438503,0),
  (126965255,12500748671654,1), (127575000,802225907878,1), (129006455,9734710897154,1), (129276000,9779716930378,0), (129856955,13252916838404,1), (131557955,6277163679029,1),
  (131827500,9233788422253,0), (132678000,13722533933503,0), (134109455,2819616460904,0), (135229500,13176605425378,1), (137001155,3571784627654,1), (137781000,12630676917253,0),
  (141183000,2561328878503,0), (144585000,6504145881628,1), (144995855,11421023400029,0), (145165955,6519798571529,0), (145435500,10992891392878,0), (145506155,10729513956404,0),
  (145846355,927064299404,0), (148227755,2370741909779,1), (149688000,5412288865378,1), (149928755,9407153792279,0), (150538500,9901034376628,1), (152650355,1048381745654,0),
  (153160655,356872302029,1), (154791000,4320431849128,0), (155882255,6010265297279,1), (157342500,3774503341003,0), (158433755,2552718079154,0), (158773955,6762433464029,0),
  (159114155,10972148848904,1), (160815155,3996395689529,1), (163296000,7171391836003,0), (164146500,11660137347253,1), (164217155,4057054412654,1), (164387255,13167994626029,1),
  (165847500,6625463327878,1), (166698000,11114208839128,0), (168399000,6079534819753,1), (168469655,7635919077029,0), (168979955,6944409633404,0), (169320155,11154125018279,0),
  (170100000,1044860800378,1), (170950500,5533606311628,1), (171531455,3486862415279,1), (171871655,7696577800154,1), (172041755,2795352971654,0), (176634455,10583933020904,0),
  (176904000,8930494806628,0), (178605000,3895820787253,1), (179455500,8384566298503,1), (180036455,10644591744029,1), (181737455,3668838584654,1), (182247755,2977329141029,1),
  (184558500,7292709282253,0), (185409000,11781454793503,0), (186259500,2258035262878,1), (187180655,963459533279,0), (187960500,11235526285378,0), (188371355,8691380859404,0),
  (188811000,1712106754753,1), (190512000,10689597777253,0), (190582655,1024118256404,0), (192793955,7369020695279,0), (193914000,620249738503,0), (195685655,8121188862029,0),
  (196465500,74321230378,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 136160662034, [
  (240755,2973221635537,0), (1360800,2962857159659,1), (1871100,2271347716034,1), (2792255,4429030990537,1), (3642755,4914300775537,0), (4422600,12825965539784,1),
  (6123600,5850212380409,0), (7314300,13578133706534,1), (9865800,10120586488409,0), (10446755,8796459055537,0), (12077100,2453323885409,0), (12417300,6663039270284,1),
  (14628600,13007941709159,1), (15549755,11708077765537,0), (16400255,12193347550537,1), (17250755,12678617335537,1), (17520300,13760109875909,1), (17860500,3957660218909,0),
  (18951755,13649156905537,0), (19731600,6092847272909,0), (19802255,122261648662,1), (20412000,500113000784,0), (20582100,9611053214159,1), (21503255,1092801218662,1),
  (22283100,2635300054784,1), (22623300,6845015439659,0), (23204255,2063340788662,0), (24905255,3033880358662,0), (25174800,3387468221534,1), (25344900,12498408434909,0),
  (28307255,4974959498662,1), (28576800,3448126944659,1), (30008255,5945499068662,1), (31709255,6916038638662,0), (33339600,6335482165409,0), (33410255,7886578208662,1),
  (34260755,8371847993662,1), (34700400,9162178663034,1), (35111255,8857117778662,1), (35550900,12680384604284,0), (38442600,13432552771034,0), (40653900,5765290168034,1),
  (40994100,9975005552909,1), (41064755,12254006273662,0), (41915255,12739276058662,1), (42525000,7900477222034,0), (42765755,13224545843662,0), (46097100,3059911116659,1),
  (46437300,7269626501534,0), (47287800,10787832442784,1), (47868755,2123999511787,1), (48719255,2609269296787,0), (51270755,4065078651787,1), (52121255,4550348436787,0),
  (52971755,5035618221787,0), (54672755,6006157791787,1), (57224255,7461967146787,1), (60626255,9403046286787,1), (61916400,9647448448034,0), (63787500,11782635502034,1),
  (64808100,10399616614784,1), (65488500,4806882342659,1), (65729255,12314664996787,0), (65998800,4115372899034,0), (67430255,13285204566787,0), (68210100,10460275337909,0),
  (70251300,7694237563409,1), (70421400,2793012734909,0), (71101800,11212443504659,0), (71442000,1409993847659,0), (71682755,1699388449912,0), (72533255,2184658234912,0),
  (73383755,2669928019912,0), (73993500,11964611671409,1), (74234255,3155197804912,1), (75084755,3640467589912,0), (76204800,4297349068409,0), (76785755,4611007159912,0),
  (78075900,6432536122409,1), (79947000,8567723176409,1), (80627400,2974988904284,1), (81038255,7037356084912,0), (81888755,7522625869912,0), (83859300,7936872455909,0),
  (84709800,11455078397159,0), (85290755,9463705009912,1), (86070600,269609852909,0), (86410800,4479325237784,0), (87601500,12207246563909,0), (87842255,10919514364912,0),
  (88962300,1021778019659,0), (89543255,11890053934912,1), (90833400,3156965073659,0), (91173600,7366680458534,1), (93725100,3909133240409,1), (93795755,304237818037,1),
  (94575600,7427339181659,0), (94646255,789507603037,1), (95496755,1274777388037,0), (95936400,10254035679284,0), (97197755,2245316958037,0), (97807500,12389222733284,1),
  (98048255,2730586743037,1), (98487900,6796488461159,1), (100018800,4721960130284,1), (102300755,5156935668037,1), (103151255,5642205453037,1), (104781600,7609315351034,0),
  (104852255,6612745023037,1), (105702755,7098014808037,1), (106553255,7583284593037,1), (106992900,13954217789909,1), (108254255,8553824163037,0), (109884600,694220914784,0),
  (110805755,10009633518037,0), (112095900,7039123353659,0), (112436100,11248838738534,1), (112506755,10980173088037,1), (113286600,754879637909,0), (113626800,4964595022784,1),
  (114207755,11950712658037,0), (114647400,3581576135534,1), (115497900,7099782076784,0), (117609755,13891791798037,1), (118389600,7851950243534,0), (119310755,850166326162,0),
  (122712755,2791245466162,0), (123563255,3276515251162,0), (123832800,5146571192159,1), (125023500,12874492518284,0), (125264255,4247054821162,0), (125703900,7281758246159,0),
  (126384300,1689023974034,1), (128666255,6188133961162,1), (129516755,6673403746162,0), (131147100,4576379194784,0), (131487300,8786094579659,1), (132068255,8129213101162,1),
  (134208900,427322533034,0), (134889300,8846753302784,1), (136590300,1871000143409,0), (136760400,10981940356784,0), (138872255,12011371381162,1), (139652100,11734108523534,1),
  (141863400,4066845920534,1), (142274255,13952450521162,1), (143975255,910825049287,1), (144825755,1396094834287,1), (145435500,13238444857034,0), (145676255,1881364619287,0),
  (146526755,2366634404287,1), (147306600,1361466869159,0), (147377255,2851904189287,1), (147646800,5571182254034,0), (149078255,3822443759287,0), (149517900,7706369308034,1),
  (150779255,4792983329287,1), (152749800,12668252859659,1), (153090000,2865803202659,1), (153260100,11976743416034,0), (153330755,6248792684287,1), (154181255,6734062469287,0),
  (154620900,791274871784,1), (154961100,5000990256659,1), (155301300,9210705641534,1), (155882255,7704602039287,0), (156732755,8189871824287,0), (157583255,8675141609287,1),
  (158363100,5061648979784,0), (159043500,13481079749534,0), (159284255,9645681179287,0), (160134755,10130950964287,0), (160985255,10616220749287,1), (161595000,10023532531409,1),
  (162615600,8640513644159,0), (163466100,12158719585409,0), (164387255,12557299889287,0), (166017600,8701172367284,1), (167789255,486213987412,1), (168639755,971483772412,0),
  (171191255,2427293127412,1), (172041755,2912562912412,1), (172311300,9513999257159,1), (174593255,4368372267412,1), (175443755,4853642052412,1), (176294255,5338911837412,1),
  (177414300,2598904820909,1), (177995255,6309451407412,0), (178434900,1215885933659,1), (179285400,4734091874909,1), (179696255,7279990977412,1), (181326600,1968054100409,1),
  (183948755,9706339902412,1), (184728600,2028712823534,1), (185068800,6238428208409,1), (185409000,10448143593284,1), (186089400,4855409321159,1), (187960500,6990596375159,1),
  (189831600,9125783429159,0), (190752755,13588498182412,1), (192453755,546872710537,1), (193573800,13396157537159,0), (195005255,2002682065537,1), (196125300,9938610319034,0),
  (196465500,136160662034,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (14012165041875, 322180746284, [
  (4252500,3901045410659,0), (7555055,4691885457412,1), (7994700,8171419518659,0), (13508555,8088773952412,1), (15209555,9059313522412,0), (15649200,11810942906159,0),
  (17860500,4143680303159,1), (18611555,11000392662412,0), (19051200,11871601629284,0), (20412000,686133085034,1), (21262500,4204339026284,1), (22013555,12941471802412,1),
  (23814000,746791808159,1), (25415555,870385900537,0), (25515000,7783203690659,1), (27967055,2326195255537,1), (28066500,4325656472534,0), (30518555,3782004610537,0),
  (31468500,4386315195659,1), (34360200,5138483362409,0), (34771055,6208353535537,0), (39023555,8634702460537,0), (39123000,8025838583159,0), (39973500,11544044524409,1),
  (41575055,10090511815537,0), (41674500,4568291365034,0), (42425555,10575781600537,0), (44126555,11546321170537,0), (45827555,12516860740537,1), (46777500,11665361970659,0),
  (47628000,1171402870034,0), (47968200,5381118254909,0), (52631555,2386853978662,0), (57834000,1353379039409,0), (58585055,5783742473662,1), (61576200,5623753147409,0),
  (61987055,7724821613662,0), (63688055,8695361183662,1), (63787500,11968655586284,0), (65828700,9202617811784,1), (69230700,9263276534909,0), (69641555,12092249678662,1),
  (73993500,12150631755659,0), (79096500,5235537319409,1), (79436700,9445252704284,1), (86751000,8875060706909,0), (87601500,12393266648159,0), (89302500,5417513488784,1),
  (90053555,9726559476787,0), (91854000,1959966270659,1), (93455555,11667638616787,1), (95256000,2020624993784,1), (96857555,13608717756787,0), (100259555,1537631854912,1),
  (101549700,2833451883659,1), (101960555,2508171424912,1), (104512055,3963980779912,1), (107914055,5905059919912,1), (108353700,2954769329909,0), (110465555,7360869274912,1),
  (110565000,9299671768784,1), (111755700,3015428053034,0), (113116500,5842124550659,1), (115568555,10272487984912,0), (118120055,11728297339912,0), (119821055,12698836909912,0),
  (124513200,13752022046159,1), (124924055,1598290578037,0), (127575000,9602965384409,0), (129276000,2627212225034,0), (130027055,4509909288037,0), (132578555,5965718643037,0),
  (133018200,6897586333034,0), (136930500,6266735612534,0), (138532055,9362607138037,0), (140233055,10333146708037,1), (140332500,6327394335659,0), (140672700,10537109720534,0),
  (141934055,11303686278037,0), (147887555,688409731162,1), (150439055,2144219086162,1), (158093555,6511647151162,1), (158193000,10148893892534,1), (161495555,8452726291162,1),
  (164047055,9908535646162,0), (164146500,6752005397534,1), (164897555,10393805431162,0), (170851055,13790693926162,0), (171701555,263798669287,0), (171801000,10391528785034,1),
  (172991700,4107285069284,0), (173402555,1234338239287,0), (176804555,3175417379287,0), (176904000,3476434348784,0), (178505555,4145956949287,0), (182758055,6572305874287,0),
  (187010555,8998654799287,1), (189562055,10454464154287,1), (190852200,7928784626159,1), (195955200,1013690189909,0), (196465500,322180746284,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (14012165041875, 822445482253, [
  (3402000,4765262485378,1), (4663355,1331455786904,1), (5003555,5541171171779,0), (10106555,12638241777404,0), (16159500,2035619944753,1), (17761055,2265600123029,0),
  (18271355,1574090679404,0), (18611555,5783806064279,1), (20312555,12820217946779,0), (22864055,9362670728654,1), (24664500,4886579931628,0), (26266055,9423329451779,1),
  (30618000,8283468426628,0), (31468500,12772213937878,1), (31879355,1816725571904,1), (33169500,7737539918503,1), (34020000,12226285429753,1), (36131855,5395590236279,0),
  (36571500,11680356921628,0), (39123000,11134428413503,0), (39533855,5456248959404,0), (41575055,2690211184904,0), (44126555,13244829008654,0), (49329000,8950714381003,1),
  (49739855,5638225128779,0), (51030000,3916040361628,0), (56983500,7312928856628,1), (58585055,2993504800529,1), (60286055,10029916683029,0), (62086500,6221071840378,1),
  (62937000,10709817351628,0), (64638000,5675143332253,1), (67189500,5129214824128,0), (67940555,13669440070529,0), (71342555,13730098793654,1), (71852855,13038589350029,0),
  (76545000,12468920322253,1), (78246000,7434246302878,0), (78656855,13159906796279,0), (81648000,11377063306003,0), (82058855,13220565519404,1), (82498500,1853643775378,1),
  (85050000,1307715267253,1), (89203055,3539433308654,1), (91854000,9193349273503,0), (94405500,8647420765378,1), (94816355,9944994470654,1), (95156555,142544813654,1),
  (96106500,3612746746003,0), (97807500,12590237768503,1), (102811055,3782068201154,0), (103321355,3090558757529,1), (107914055,10879138806779,0), (108013500,10406523736003,1),
  (110975855,6730082145029,0), (112266000,4825921208503,0), (113967000,13803412231003,1), (115668000,8768738211628,0), (117369000,3734064192253,0), (119920500,3188135684128,0),
  (127475555,7724885204279,1), (127575000,1550350159753,0), (131728055,11303749868654,1), (133528500,4947238654753,0), (134379000,9435984166003,1), (143294855,300257493779,0),
  (145336055,11546384761154,0), (145435500,11741015644753,0), (147887555,8088837543029,0), (147987000,11195087136628,0), (148738055,11607043484279,1), (148837500,1671667606003,0),
  (151289555,8149496266154,1), (152990555,1173743106779,1), (153090000,10103230120378,1), (155542055,11728360930529,0), (158944055,11789019653654,1), (160744500,8465444596003,1),
  (161155355,4121757050654,1), (163296000,7919516087878,0), (165847500,7373587579753,0), (166258355,11218827656279,1), (166598555,1416377999279,0), (167449055,4934583940529,1),
  (169150055,11970995823029,0), (170950500,6281730563503,0), (173502000,5735802055378,0), (174253055,5055901386779,1), (174763355,4364391943154,0), (175103555,8574107328029,1),
  (176053500,5189873547253,0), (182007000,8586762042253,1), (182417855,8003915330654,0), (185309555,8756083497404,1), (185819855,8064574053779,1), (187960500,11983650537253,1),
  (191263055,5359195002404,0), (191362500,1914302498503,0), (193063500,10891793521003,0), (194764500,5857119501628,0), (196465500,822445482253,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 20094960208, [
  (1530900,20547006865708,1), (19802255,2563273702469,1), (21432600,9955993808083,0), (39803400,4059965920333,1), (41334300,24586877825833,1), (50420255,24400414027469,0),
  (52050600,16943878712083,1), (56643300,2858923202458,0), (65729255,10097087114594,0), (71852855,14464515179594,1), (71952300,6352865654458,1), (73383755,15556372195844,0),
  (73483200,1657880484583,0), (75014100,22184792390083,1), (76545000,17489807220208,1), (81038255,21015657277094,0), (87161855,161188266719,1), (94915800,11593779332458,0),
  (97878155,7804187380469,1), (104101200,8645765388583,0), (105532655,13263472461719,0), (107163000,24477692124208,0), (108693900,19782706954333,1), (111755700,10392736614583,1),
  (113187155,18722757542969,1), (136150655,9878715711344,0), (146866955,17521714825094,1), (151459655,20797285873844,0), (154521455,22980999906344,1), (159114155,1034673879719,0),
  (163806300,2094623291083,0), (172892255,10861387025969,0), (180546755,16320672107219,1), (182177100,21420492478708,1), (183608555,18504386139719,1), (195955200,4387523025208,1),
  (200547900,15524464590958,1), (209633855,11844058340594,1), (211164755,12935915356844,1), (217387800,14323421873083,0), (224942855,22762628503094,1), (234227700,13122379155208,1),
  (235758600,8427393985333,0), (237190055,6275587557719,1), (243313655,10643015622719,1), (244844555,11734872638969,1), (246474900,784394871583,0), (247906355,13918586671469,0),
  (249536700,16616321607208,1), (269338955,3982687823594,0), (273931655,7258258872344,0), (276993455,9441972904844,0), (281685600,18909221341333,1), (287709755,17084972018594,1),
  (289340100,20656192567333,0), (298525500,17708178623458,0), (300056400,13013193453583,1), (304649100,24150135019333,0), (321389555,15883929300719,1), (324550800,13559121961708,1),
  (325982255,19159500349469,0), (329044055,21343214381969,1), (341390700,12358079243833,1), (347414855,9223601501594,0), (352107000,4715080130083,1), (353637900,20094960208,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (25221897075375, 143838755383, [
  (1530900,20670750660883,0), (11637455,20877355388369,1), (12247200,13027751547133,1), (14188955,22697117082119,1), (17250755,24880831114619,1), (18370800,19469707943008,1),
  (19901700,14774722773133,0), (25004700,24346669282258,1), (26946455,6574028475494,1), (32559755,10577504201744,1), (33679800,22963650395008,0), (42255455,17492598637994,1),
  (44906400,13755656224633,1), (57153600,1417671941008,1), (57564455,3189271725119,0), (68280755,10832270838869,0), (70421400,11171594619508,1), (71342555,13015984871369,0),
  (72873455,14107841887619,1), (75935255,16291555920119,0), (77055300,16048555958758,0), (80117100,6658585619008,1), (81648000,1963600449133,1), (82668600,24055507411258,1),
  (89713355,896371990994,1), (96857555,5991704733494,1), (96957000,5457542901133,1), (104512055,11450989814744,0), (105022355,11814942153494,1), (109204200,18341455692883,0),
  (110635655,15818417879744,0), (112266000,8951485353133,1), (112676855,17274227234744,0), (124002900,23400393201508,0), (124924055,787186289369,1), (135640355,8430185403119,0),
  (136660955,9158090080619,0), (144315455,14617375161869,1), (148908155,17892946210619,1), (156151800,471395860258,1), (164727455,3953571636494,0), (171460800,3965338312258,1),
  (176974655,12688427766494,1), (179115300,5712309538258,1), (181057055,15600046476494,0), (182687400,19979241217258,1), (185749200,10589270877508,0), (187690955,20331426880244,0),
  (190752755,22515140912744,0), (192893400,13901237160133,1), (193304255,24334902606494,1), (200958755,4572290612369,1), (201469055,4936242951119,0), (202999955,6028099967369,1),
  (205650900,25220154895258,0), (217898100,12882170611633,1), (219329555,17674574807369,1), (226573200,11499151724383,1), (228104100,6804166554508,1), (232087055,1551486200744,1),
  (233107655,2279390878244,1), (236679755,4827057249494,1), (244944000,5603123836633,1), (260253000,9097066288633,1), (267907500,10844037514633,1), (269948700,4584057288133,1),
  (271380155,4353919209119,0), (273010500,20415984023758,0), (274441955,6537633241619,0), (274541400,15720998853883,1), (276072300,11026013684008,1), (277092900,7896023570758,0),
  (284137655,13452727677869,0), (289750955,17456203404119,1), (295463700,1999995683008,1), (297405455,22915488485369,0), (314755655,10067970927494,0), (316896300,11935894530883,0),
  (317817455,12251684959994,1), (318427200,7240909361008,1), (332205300,15429836982883,1), (333736200,10734851813008,1), (340370100,15611813152258,1), (353637900,143838755383,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (25221897075375, 536907281233, [
  (921155,15723790271669,0), (8575655,21183075352919,1), (16839900,24557761638733,0), (21432600,10472806129108,0), (22353755,5787891423794,1), (22963500,5777820959233,0),
  (40724555,18890175618794,1), (42255455,19982032635044,1), (55112400,8070720693358,0), (58174200,23902647428983,0), (59705100,19207662259108,1), (71342555,15505418868419,0),
  (71952300,6869677975483,0), (74404355,17689132900919,1), (75935255,18780989917169,0), (76545000,18006619541233,0), (90323100,973650087733,0), (107163000,24994504445233,1),
  (108693900,20299519275358,0), (115738655,21947375264294,0), (124002900,23793461727358,0), (134109455,9827762383919,0), (140842800,22592419009483,1), (145435500,8507463499858,0),
  (146356655,18562618513919,0), (146966400,3812478329983,1), (157072955,983720552294,0), (157682700,21391376291608,0), (160134755,3167434584794,0), (177584400,10800363233983,0),
  (178505555,16269718779794,0), (180036455,17361575796044,0), (182177100,21937304799733,0), (198407255,5241962915669,0), (200547900,16041276911983,0), (212185355,15068676061919,0),
  (214326000,24230204533858,1), (224432555,23803532191919,1), (235148855,6224634230294,0), (235758600,8944206306358,0), (239741555,9500205279044,0), (248005800,21828119098108,0),
  (253519655,19326918425294,0), (264235955,1748020463669,0), (265766855,2839877479919,1), (267907500,11237106040483,0), (269438400,6542120870608,0), (271890455,7207305544919,1),
  (276483155,10482876593669,0), (279544955,12666590626169,1), (283216500,14731048492483,1), (287809200,646092982858,1), (289340100,21173004888358,0), (290261255,20309589739919,1),
  (294853955,23585160788669,1), (306180000,19971962170483,1), (316896300,12328963056733,0), (320879255,16924832989544,0), (321489000,23465904622483,1), (328533755,22384118070794,1),
  (331595555,24567832103294,0), (339250055,4805220109169,1), (339859800,17569876734733,1), (349966355,12448219222919,0), (352107000,5231892451108,0), (353637900,536907281233,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (25221897075375, 667930123183, [
  (4592700,11804871688933,0), (7044755,4106431618769,1), (21432600,10603828971058,0), (22353755,15025001781269,1), (22963500,5908843801183,0), (24494400,1213858631308,1),
  (33070055,22668000895019,0), (36131855,24851714927519,0), (39803400,4707801083308,1), (69811655,23650672209644,0), (71952300,7000700817433,0), (76545000,18137642383183,1),
  (88792200,5799658099558,1), (93384900,16936599665308,0), (95836955,16990344410519,0), (100429655,20265915459269,1), (114207755,4870731530144,0), (118800455,8146302578894,1),
  (125533800,19229499399433,1), (128595600,9839529059683,1), (129516755,15789301692644,1), (132578555,17973015725144,0), (140842800,22723441851433,1), (144825755,1485974779769,1),
  (145435500,8638486341808,1), (152480255,6945259861019,1), (160134755,12404544942269,0), (160744500,12132428793808,0), (165337200,23269370359558,1), (166258355,16771973007269,1),
  (177584400,10931386075933,0), (182177100,22068327641683,0), (183708000,17373342471808,1), (192283655,10111645208144,1), (193814555,11203502224394,0), (199938155,15570930289394,0),
  (200547900,16172299753933,1), (214326000,24361227375808,1), (215247155,1267603376519,0), (215856900,19666242205933,0), (217387800,14971257036058,0), (225963455,8910602490269,0),
  (229635000,2633272752433,0), (230556155,12186173539019,1), (232696800,18465199488058,0), (241272455,19829172652769,0), (246474900,1432230034558,0), (248005800,21959141940058,1),
  (248926955,66560658644,0), (249536700,17264156770183,0), (264235955,10985130821144,0), (270969300,1978158542683,0), (271890455,16444415902394,0), (274952255,18628129934894,0),
  (286278300,5472100994683,1), (288730355,3232946005769,1), (293323055,6508517054519,0), (296384855,8692231087019,1), (303118200,4271058276808,1), (304039355,14151516168269,1),
  (311693855,19610801249519,1), (321489000,23596927464433,0), (322410155,2031903287894,0), (326081700,9511971954808,0), (327002855,5307474336644,0), (337719155,12950473450394,0),
  (338328900,22395884746558,1), (342921600,8310929236933,0), (345373655,18409758531644,0), (353637900,667930123183,0)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (25221897075375, 1170184350658, [
  (11637455,13365379116569,0), (26946455,24283949279069,0), (33679800,23989995990283,1), (34600955,4521337284944,0), (35210700,19295010820408,0), (58174200,24535924498408,0),
  (76545000,18639896610658,1), (83589755,14238864729569,1), (88792200,6301912327033,1), (90323100,1606927157158,1), (108693900,20932796344783,1), (120331355,15221536044194,1),
  (122472000,3899826891283,1), (123393155,17405250076694,0), (150949355,11836779293819,0), (162275400,7939697851408,0), (165337200,23771624587033,1), (169320155,24939063488819,0),
  (180036455,7360165527194,1), (183098255,9543879559694,1), (195345455,18278735689694,0), (198407255,20462449722194,1), (201469055,22646163754694,0), (247396055,4958080091444,1),
  (249536700,17766410997658,1), (262705055,15876650253944,1), (267907500,11870383109908,0), (269438400,7175397940033,0), (283216500,15364325561908,0), (284137655,5940751406069,0),
  (321489000,24099181691908,1), (324550800,14709211352158,0), (328533755,12382707801944,0), (339859800,18203153804158,0), (343842755,23301277964444,1), (353637900,1170184350658,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (42036495125625, 18059468078, [
  (1530900,10609072525703,0), (6123600,345616572953,1), (7044755,8759157847129,0), (9185400,21527642688203,0), (10716300,32118655745828,1), (15309000,21855199793078,1),
  (22353755,34963726237129,0), (26025300,11919300945203,0), (29087100,33101327060453,0), (30008255,6029515306504,1), (37662755,19131799501504,1), (41334300,33756441270203,1),
  (45317255,32234083696504,1), (45416700,19962647631578,0), (47457900,34083998375078,0), (50009400,9699191678828,1), (52971755,3299872765879,0), (53071200,30881217794078,0),
  (60626255,16402156960879,1), (62766900,13884643574453,0), (68280755,29504441155879,0), (68380200,10681862993453,0), (71952300,35394226794578,1), (78075900,35721783899453,1),
  (79606800,4276301831453,0), (82668600,25458327946703,0), (83589755,13672514420254,0), (91244255,26774798615254,0), (95936400,33174117528203,1), (98898755,39877082810254,0),
  (98998200,12319648517828,1), (99508500,15849986203703,1), (106553255,10942871879629,1), (110224800,5914087355828,0), (111245400,12974762727578,0), (113286600,27096113471078,1),
  (114207755,24045156074629,0), (117879300,16832657518328,0), (120941100,38014683633578,1), (128595600,6896758670453,0), (131657400,28078784785703,1), (133188300,38669797843328,0),
  (134208900,3693978089453,0), (137171255,21315513534004,1), (137270700,24876004204703,1), (137781000,28406341890578,0), (143904600,28733898995453,1), (144825755,34417797729004,0),
  (144925200,35794574367203,1), (152480255,5483586798379,1), (152579700,4676649404078,0), (153090000,8206987089953,1), (157172400,36449688576953,0), (160134755,18585870993379,0),
  (160234200,15595219566578,0), (162275400,29716570310078,0), (163806300,40307583367703,1), (166868100,19453114357328,1), (167789255,31688155188379,1), (169929900,40635140472578,0),
  (171460800,9189658404578,0), (174522600,30371684519828,0), (175443755,2753944257754,0), (175543200,37432359891578,1), (177584400,9517215509453,1), (182177100,41290254682328,0),
  (183098255,15856228452754,1), (190752755,28958512647754,1), (198407255,24301717129,1), (198506700,28151575253453,1), (206061755,13126585912129,0), (206671500,563987976203,1),
  (208202400,11155001033828,0), (213716255,26228870107129,0), (217387800,32664584253953,1), (218408400,39725259625703,1), (221470200,18870790615328,1), (223511400,32992141358828,0),
  (226062900,8607334662578,1), (229025255,10396943371504,1), (229124700,29789360777828,1), (232696800,12465229453328,1), (235758600,33647255568578,1), (236679755,23499227566504,1),
  (243413100,2529330605453,1), (244334255,36601511761504,1), (246474900,23711356720703,1), (251067600,13447900767953,0), (251988755,7667300830879,0), (252088200,20508576139703,1),
  (259643255,20769585025879,0), (263314800,14103014977703,1), (266376600,35285041092953,1), (267297755,33871869220879,1), (267397200,309221339078,0), (269438400,14430572082578,1),
  (270969300,25021585140203,1), (274031100,4167116129828,1), (274952255,4937658290254,1), (278623800,35940155302703,1), (279644400,964335548828,0), (282606755,18039942485254,1),
  (282706200,22146361664078,0), (283216500,25676699349953,0), (284747400,36267712407578,1), (290261255,31142226680254,0), (293932800,15740800502078,0), (296994600,36922826617328,0),
  (297915755,2208015749629,0), (300056400,16068357606953,1), (305570255,15310299944629,0), (313224755,28412584139629,1), (313324200,23784147188453,1), (315365400,37905497931953,0),
  (320879255,41514868334629,1), (320978700,34702717350953,0), (323019900,6787572968828,1), (324550800,17378586026453,1), (327612600,38560612141703,0), (328533755,12580657404004,0),
  (336188255,25682941599004,1), (336287700,14503362550328,1), (339859800,39215726351453,0), (342921600,18361257341078,1), (343842755,38785225794004,1), (344452500,28952270398703,1),
  (350576100,29279827503578,1), (351497255,9851014863379,0), (358230600,40198397666078,1), (359151755,22953299058379,1), (366905700,16141148074703,1), (368946900,30262498818203,0),
  (371498400,5877692121953,0), (373539600,19999042865453,1), (376601400,41181068980703,0), (378132300,9735586912703,0), (382115255,20223656517754,0), (384255900,10063144017578,1),
  (385786800,20654157075203,1), (389769755,33325940712754,0), (393441300,31572727237703,0), (397424255,4391729782129,1), (401095800,454802274578,1), (402116400,7515477646328,0),
  (405078755,17494013977129,1), (411812100,32555398552328,1), (412733255,30596298172129,0), (412832700,39616073924078,0), (417425400,29352617971328,0), (420387755,1662087241504,1),
  (425079900,40271188133828,1), (428042255,14764371436504,1), (428141700,19416719123453,0), (431713800,2092587798953,1), (434775600,23274613914203,1), (435696755,27866655631504,0),
  (442430100,34193184076703,0), (443351255,40968939826504,1), (443450700,41253859448453,1), (445491900,13338715066328,1), (447022800,23929728123953,0), (450084600,3075259113578,1),
  (451005755,12034728895879,0), (455697900,41908973658203,0), (458660255,25137013090879,0), (458759700,21054504647828,1), (459270000,24584842333703,1), (460800900,35175855391328,1),
  (465393600,24912399438578,0), (466314755,38239297285879,0), (473969255,9305086355254,1), (474579000,4385487533078,1), (476109900,14976500590703,0), (477640800,25567513648328,1),
  (478661400,32628189020078,1), (481623755,22407370550254,1), (481723200,11773720009703,0), (482233500,15304057695578,1), (485295300,36486083810828,0), (488357100,15631614800453,1),
  (489278255,35509654745254,0), (489377700,22692290172203,1), (492949800,5368158847703,0), (493970400,12428834219453,1), (496932755,6575443814629,1), (497542500,37141198020578,1),
  (500604300,16286729010203,1), (511320600,6350830162328,1), (512241755,32780012204629,0), (512341200,13411505534078,0), (516933900,3148049581328,1), (518975100,17269400324828,0),
  (519896255,3845801274004,0), (523567800,7005944372078,0), (527550755,16948085469004,1), (531222300,17924514534578,1), (534284100,39106540649828,1), (535205255,30050369664004,0),
  (535304700,4130720895953,0), (535815000,7661058581828,1), (541938600,7988615686703,0), (542859755,1116158733379,1), (547551900,4785835105703,1), (550514255,14218442928379,1),
  (550613700,25967861220953,1), (551124000,29498198906828,0), (558168755,27320727123379,1), (564902100,40744326174203,1), (565823255,40423011318379,1), (566433000,9298844106203,0),
  (570515400,37541545593203,1), (573477755,11488800387754,0), (581132255,24591084582754,1), (581231700,27605646745328,0), (587865600,31463541536078,1), (588786755,37693368777754,1),
  (589396500,18059468078,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (54970801318125, 1907517087331, [
  (1091255,12567736647908,0), (4493255,52467178297283,0), (8164800,25514025705331,0), (11297255,22324458959783,1), (14288400,43218907168831,0), (19802255,39616861106033,1),
  (24905255,17009821602908,1), (35111255,26766543914783,1), (36812255,19230864080408,1), (39463200,6064039438081,0), (40214255,4159504411658,1), (45317255,36523266226658,1),
  (47018255,28987586392283,1), (50420255,13916226723533,1), (55523255,46279988538533,0), (56133000,54260661199831,0), (60626255,23672949035408,1), (62256600,16994741345206,0),
  (64297800,22896368499706,0), (70421400,40601249963206,1), (70832255,33429671347283,1), (72462600,46502877117706,1), (75935255,10822631844158,0), (77636255,3286952009783,0),
  (81038255,43186393659158,1), (84709800,26941838726581,0), (89812800,41695906612831,0), (90493200,43663115664331,0), (91244255,52943115971033,1), (91854000,47597533767331,0),
  (95936400,4429986758206,0), (97637400,9348009386956,0), (97977600,10331613912706,0), (100018800,16233241067206,1), (108254255,32557118945408,0), (116348400,8475456985081,1),
  (126554400,37983592757581,0), (138461400,17438949840706,1), (138801600,18422554366456,0), (142274255,46755926212283,1), (148667400,46947085613206,0), (154181255,48976968689783,1),
  (158873400,21484420067581,0), (161935200,30336860799331,0), (162275400,31320465325081,1), (167789255,43662331332908,1), (169490255,36126651498533,1), (172141200,4874195253706,1),
  (177995255,53419053644783,1), (179696255,45883373810408,0), (184728600,41267562706456,0), (188201255,8204974638533,0), (192553200,8919665480581,0), (193304255,40568736453533,1),
  (198407255,17961696950408,1), (203510255,50325458765408,0), (205140600,45313032933331,1), (205211255,42789778931033,0), (210314255,20182739427908,1), (212965200,12965135707456,1),
  (223511400,43456876005706,0), (223922255,14868102071033,0), (225552600,49358503160206,0), (225623255,7332422236658,1), (230726255,39696184051658,0), (240932255,49452906363533,1),
  (248686200,6302008274956,0), (249437255,11774507191658,0), (251067600,13187239955206,0), (254540255,44138269006658,1), (255150000,24990494264206,0), (259643255,21531229503533,0),
  (260933400,41711771201956,1), (261273600,42695375727706,0), (264746255,53894991318533,1), (269849255,31287951815408,1), (271479600,17232710182081,1), (290261255,50801396439158,0),
  (291891600,21278180408956,1), (295364255,28194356936033,0), (304819200,3684351069331,0), (305570255,37951079247908,0), (307271255,30415399413533,1), (310673255,15344039744783,1),
  (315025200,33192486841831,0), (317406600,40077718522081,1), (319447800,45979345676581,1), (325982255,2493722553533,0), (329653800,20516680130956,1), (335777400,38221561594456,0),
  (342992255,37078526846033,0), (350065800,24562150357831,1), (355849200,41283427295581,1), (356600255,31763889489158,0), (361703255,9156849986033,1), (362313000,5001111966706,0),
  (368507255,33984931966658,0), (371909255,18913572297908,0), (373199400,36476456790706,0), (375580800,43361688470956,0), (377012255,51277334112908,0), (378713255,43741654278533,1),
  (382115255,28670294609783,0), (383745600,11997395770831,0), (387828000,23800650079831,1), (391570200,34620299863081,1), (392321255,38427016921658,1), (393611400,40521927017581,1),
  (393951600,41505531543331,0), (398034000,53308785852331,1), (402116400,10141238843206,0), (402527255,48183739233533,1), (407630255,25576699730408,1), (412733255,2969660227283,0),
  (417836255,35333422042283,0), (418446000,2383454761081,1), (424640255,5190702704783,1), (428042255,45090144354158,0), (428652000,31891590533581,1), (445052255,24704147328533,0),
  (447703200,32002642657456,0), (453557255,41996549474783,1), (455258255,34460869640408,1), (458660255,19389509971658,1), (459950400,12441604266331,1), (460290600,13425208792081,1),
  (463763255,51753271786658,1), (468866255,29146232283533,1), (472537800,48834971719081,1), (478321200,10585447338706,0), (479072255,38902954595408,1), (480362400,16487074493206,1),
  (482743800,23372306173456,1), (484785000,29273933327956,1), (489278255,48659676907283,0), (494381255,26052637404158,1), (498733200,14630917565581,1), (499484255,3445597901033,0),
  (504587255,35809359716033,1), (506217600,36270217132081,1), (514042200,3922319906206,0), (521597255,15423362690408,1), (524588400,34414060204456,1), (524999255,352003021658,1),
  (526289400,39332082833206,0), (526629600,40315687358956,1), (528670800,46217314513456,1), (535205255,10108725333533,1), (552215255,44693529626033,0), (567113400,47423023286956,1),
  (567453600,48406627812706,1), (569494800,54308254967206,1), (570926255,16771852766033,0), (575278200,16058730586831,1), (575618400,17042335112581,1), (576029255,49135614581033,1),
  (582762600,37698030153331,1), (582833255,18992895243533,0), (591338255,36285297389783,1), (593039255,28749617555408,1), (598142255,6142578052283,1), (600793200,34858268699956,0),
  (616853255,33191702510408,1), (625627800,51690597761581,1), (627059255,42948424822283,0), (627669000,2621423597956,0), (632162255,20341385319158,0), (633792600,20326305061456,1),
  (641957400,43932813679456,0), (644069255,22562427796658,1), (651142800,15519334556581,0), (657677255,17247790439783,1), (662780255,49611552254783,0), (664481255,42075872420408,1),
  (667472400,7761550474456,1), (669584255,19468832917283,0), (671554800,19564804783456,0), (679719600,43171313401456,0), (679790255,29225555229158,1), (681760800,49072940555956,1),
  (684893255,6618515726033,1), (689585400,16725043330081,0), (693398255,23910917872283,1), (698090400,41315156473831,1), (698501255,1303878369158,0), (700131600,47216783628331,0),
  (707956200,14868886402456,0), (719523000,48311440277956,0), (723265200,4160288743081,1), (727687800,16947147577831,1), (729119255,30574045304783,0), (730820255,23038365470408,1),
  (733471200,33668424515581,0), (739325255,40330767616658,0), (739935000,52356910504831,0), (744428255,17723728113533,0), (746058600,15090990650206,0), (750141000,26894244959206,1),
  (754634255,27480450425408,1), (759737255,4873410922283,1), (785862000,20231117526706,1), (789604200,31050767309956,0), (789944400,32034371835706,1), (791645400,36952394464456,0),
  (794026800,43837626144706,1), (800561255,43900300169783,1), (801851400,11489728918831,0), (804232800,18374960599081,1), (805664255,21293260666658,0), (810767255,53657022481658,0),
  (812468255,46121342647283,0), (814438800,47883096371581,0), (820562400,10617176516956,0), (822603600,16518803671456,1), (827777255,33271025456033,0), (830768400,40125312289456,0),
  (841385255,27956388099158,1), (843086255,20420708264783,0), (853221600,50072409670831,0), (855943200,2970444558706,1), (858395255,7570391073533,0), (868530600,39363812011456,1),
  (876695400,7999519311331,1), (882209255,12012476028533,0), (882819000,25704400774831,0), (888602400,42425677712581,1), (888942600,43409282238331,1), (892415255,21769198340408,0),
  (894116255,14233518506033,1), (896767200,11061385012456,1), (897107400,12044989538206,0), (901189800,23848243847206,1), (907724255,8918881149158,1), (909014400,46471147939456,0),
  (911395800,53356379619706,1), (914528255,33746963129783,0), (926704800,42647781960331,0), (928136255,28432325772908,0), (934869600,11283489260206,0), (938342255,38189048084783,0),
  (943445255,15582008581658,1), (945146255,8046328747283,0), (957322800,21230586641581,1), (958754255,2731691390408,1), (960455255,50166812874158,0), (963446400,38935468105081,0),
  (963857255,35095453205408,0), (974063255,44852175517283,0), (980867255,14709456179783,0), (983518200,41997333806206,1), (985970255,47073217994783,0), (991073255,24466178491658,0),
  (993043800,14567459209081,0), (998827200,31288736146831,0), (1003249800,44075594981581,0), (1009784255,51515302949783,1), (1011074400,11727697755706,0), (1011414600,12711302281456,0),
  (1011485255,43979623115408,1), (1021620600,42219438053956,0), (1025093255,38664985758533,1), (1026794255,31129305924158,1), (1029445200,9871540828081,1), (1033867800,22658399662831,1),
  (1037000255,40886028236033,0), (1040402255,25814668567283,1), (1045505255,3207629064158,0), (1050608255,35571390879158,1), (1054279800,26703869889706,0), (1060403400,44408751353206,0),
  (1065166200,3208413395581,0), (1067547600,10093645075831,0), (1069588800,15995272230331,0), (1071630000,21896899384831,1), (1079794800,45503408002831,0), (1101638255,29384201120408,0),
  (1105990200,11299353849331,1), (1106741255,6777161617283,0), (1108031400,17200981003831,0), (1108371600,18184585529581,0), (1108442255,54212283101033,0), (1110412800,24086212684081,1),
  (1118577600,47692721302081,0), (1122050255,48897645744158,1), (1126402200,15344824076206,1), (1126742400,16328428601956,0), (1128854255,18754926406658,1), (1135927800,42885750797206,0),
  (1141711200,4636226416831,1), (1142051400,5619830942581,1), (1142462255,13440289049783,0), (1144092600,11521458097081,1), (1147565255,45804050864783,1), (1148175000,23324712406081,1),
  (1151917200,34144362189331,1), (1152257400,35127966715081,0), (1152668255,23197011361658,1), (1157771255,589971858533,1), (1159472255,48025093342283,0), (1162123200,8681696643706,1),
  (1162874255,32953733673533,1), (1172329200,38189832416206,1), (1173080255,42710455985408,0), (1174710600,45075064096456,0), (1174781255,35174776151033,1), (1178793000,1907517087331,1)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (79402268570625, 636284246314, [
  (70655,12166352883452,0), (680400,76326238961689,1), (1020600,74470082034064,1), (1360800,72613925106439,0), (2041200,68901611251189,0), (3061800,63333140468314,1),
  (3402000,61476983540689,1), (3472655,53414284608452,0), (5103000,52196198902564,1), (5173655,74038250470952,1), (6804000,42915414264439,0), (6874655,15259947762827,0),
  (7824600,37346943481564,1), (8575655,35883913625327,0), (9865800,26210001915814,0), (10206000,24353844988189,1), (10276655,56507879487827,1), (10546200,22497688060564,0),
  (11566800,16929217277689,1), (11977655,77131845350327,0), (12927600,9504589567189,1), (13267800,7648432639564,0), (13678655,18353542642202,1), (14968800,77769916572064,1),
  (15309000,75913759644439,0), (15649200,74057602716814,0), (15989400,72201445789189,0), (17080655,59601474367202,1), (17350200,64776818078689,1), (18030600,61064504223439,1),
  (18370800,59208347295814,1), (18781655,823171659077,1), (19051200,55496033440564,1), (19731600,51783719585314,0), (20412000,48071405730064,0), (20482655,21447137521577,0),
  (21092400,44359091874814,0), (21432600,42502934947189,0), (21772800,40646778019564,0), (22453200,36934464164314,0), (23133600,33222150309064,0), (23814000,29509836453814,0),
  (23884655,62695069246577,1), (24154200,27653679526189,1), (25174800,22085208743314,1), (25585655,3916766538452,1), (26535600,14660581032814,1), (27216000,10948267177564,1),
  (27286655,24540732400952,1), (29257200,79213594182439,1), (30688655,65788664125952,0), (31298400,68076652616689,0), (31638600,66220495689064,0), (31978800,64364338761439,0),
  (32319000,62508181833814,0), (32389655,7010361417827,1), (33339600,56939711050939,1), (33679800,55083554123314,0), (34090655,27634327280327,1), (35040600,47658926412814,1),
  (35380800,45802769485189,0), (35721000,43946612557564,1), (35791655,48258293142827,0), (36061200,42090455629939,0), (36401400,40234298702314,1), (37492655,68882259005327,1),
  (37762200,32809670991814,1), (38782800,27241200208939,1), (39123000,25385043281314,1), (39193655,10103956297202,0), (40483800,17960415570814,0), (40824000,16104258643189,0),
  (40894655,30727922159702,1), (42525000,6823474005064,0), (42595655,51351888022202,1), (42865200,4967317077439,1), (44296655,71975853884702,1), (45246600,71376487154689,1),
  (45586800,69520330227064,1), (45997655,13197551176577,0), (46607400,63951859444189,0), (47287800,60239545588939,0), (47698655,33821517039077,0), (47968200,56527231733689,0),
  (48648600,52814917878439,1), (48988800,50958760950814,0), (49399655,54445482901577,1), (49669200,47246447095564,0), (51030000,39821819385064,0), (51100655,75069448764077,1),
  (52731000,30541034746939,0), (52801655,16291146055952,1), (53071200,28684877819314,0), (54091800,23116407036439,1), (54432000,21260250108814,0), (54502655,36915111918452,0),
  (56203655,57539077780952,1), (57153600,6410994687814,1), (57493800,4554837760189,0), (57834000,2698680832564,1), (57904655,78163043643452,1), (58174200,842523904939,1),
  (59605655,19384740935327,0), (61306655,40008706797827,1), (64708655,1854369952202,0), (64978200,43121653923064,1), (66339000,35697026212564,0), (66409655,22478335814702,1),
  (67019400,31984712357314,0), (68110655,43102301677202,0), (68720400,22703927719189,0), (69811655,63726267539702,1), (70421400,13423143081064,0), (71101800,9710829225814,1),
  (71442000,7854672298189,1), (71512655,4947964831577,0), (73213655,25571930694077,1), (73483200,76119999303064,0), (74844000,68695371592564,0), (74914655,46195896556577,0),
  (76615655,66819862419077,1), (76885200,57558430026814,0), (77565600,53846116171564,1), (77905800,51989959243939,1), (78316655,8041559710952,0), (78586200,48277645388689,1),
  (79266600,44565331533439,0), (79606800,42709174605814,0), (79947000,40853017678189,0), (80017655,28665525573452,1), (80627400,37140703822939,1), (81718655,49289491435952,1),
  (83008800,24147605329564,0), (83349000,22291448401939,0), (83419655,69913457298452,0), (84029400,18579134546689,1), (84369600,16722977619064,0), (85120655,11135154590327,1),
  (87091200,1873722198064,0), (88522655,52383086315327,1), (88792200,71995206130564,1), (89812800,66426735347689,0), (90223655,73007052177827,0), (91173600,59002107637189,0),
  (91924655,14228749469702,1), (92874600,49721322999064,0), (93214800,47865166071439,0), (93555000,46009009143814,1), (93625655,34852715332202,0), (94915800,38584381433314,0),
  (95326655,55476681194702,1), (95596200,34872067578064,0), (95936400,33015910650439,1), (96276600,31159753722814,1), (96616800,29303596795189,0), (97027655,76100647057202,1),
  (98317800,20022812157064,0), (98658000,18166655229439,1), (98728655,17322344349077,1), (100018800,10742027518939,0), (100359000,8885870591314,0), (100429655,37946310211577,1),
  (101719800,1461242880814,0), (102060000,79007354523814,0), (102400200,77151197596189,1), (103080600,73438883740939,1), (103420800,71582726813314,1), (103831655,79194241936577,1),
  (104781600,64158099102814,0), (105121800,62301942175189,0), (105532655,20415939228452,0), (107163000,51165000609439,1), (107233655,41039905090952,0), (107503200,49308843681814,1),
  (108934655,61663870953452,0), (109884600,36315745188439,1), (110635655,2885568245327,1), (112266000,23322646695064,0), (112336655,23509534107827,1), (112606200,21466489767439,1),
  (113286600,17754175912189,0), (114307200,12185705129314,0), (114987600,8473391274064,1), (115738655,64757465832827,0), (116348400,1048763563564,1), (116688600,78594875206564,1),
  (117439655,5979163124702,0), (118389600,69314090568439,0), (118729800,67457933640814,1), (119070000,65601776713189,0), (119140655,26603128987202,0), (119410200,63745619785564,0),
  (120090600,60033305930314,0), (120430800,58177149002689,0), (120841655,47227094849702,0), (121111200,54464835147439,0), (122472000,47040207436939,0), (122542655,67851060712202,0),
  (124243655,9072758004077,0), (124513200,35903265871189,0), (125193600,32190952015939,0), (125874000,28478638160689,1), (125944655,29696723866577,1), (126214200,26622481233064,0),
  (126554400,24766324305439,0), (127234800,21054010450189,0), (127575000,19197853522564,0), (127645655,50320689729077,1), (129346655,70944655591577,1), (129956400,6204755029189,0),
  (130636800,2492441173939,1), (130977000,636284246314,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (79402268570625, 1073326329766, [
  (410855,32367925391738,0), (1771655,68047386333863,0), (6874655,62891394868238,0), (10616855,22055942460488,1), (11977655,57735403402613,1), (16329600,56139315182641,1),
  (17010000,48508447813516,0), (18711000,69132413676016,0), (23814000,51602042692891,0), (24224855,61241477599238,1), (25585655,17518669970738,0), (31638600,3548202233266,0),
  (35040600,44796133958266,1), (36131855,75678253702988,0), (39193655,56704205109488,0), (40143600,27265762975141,0), (40824000,19634895606016,0), (41844600,47889728837641,0),
  (47698655,21643463143238,1), (52731000,5198119502266,0), (57153600,74700884458891,0), (59605655,36080239246988,1), (61306655,60828998281988,0), (67359600,39640142492641,0),
  (68450855,69491063944238,0), (69060600,60264108355141,1), (69811655,25768256315738,1), (76545000,55726835865391,1), (82668600,66451298113891,0), (86821655,35049040953863,1),
  (87771600,48920927130766,1), (89472600,69544892993266,1), (91173600,10766590285141,1), (94575600,52014522010141,0), (95666855,68459865651113,1), (102130655,19581066556988,0),
  (105872855,58147882719863,0), (114037655,34017842660738,1), (118389600,23140969802641,0), (119140655,28861851195113,0), (119480855,17931149287988,1), (124173000,77382000021016,0),
  (129346655,18549868263863,0), (130977000,1073326329766,0)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (79402268570625, 1646214270391, [
  (3061800,7008445394641,0), (5103000,63518111857891,0), (5443200,20001543888016,0), (6534455,12752242304738,1), (7555055,59362405153988,1), (8845200,61249475613016,1),
  (10886400,38356873505641,0), (11297255,18526952746238,0), (14018855,10483606059863,1), (15989400,20826502522516,1), (17420855,59981124129863,0), (18370800,33819601015891,1),
  (18441455,27189018408488,0), (25515000,72798896496016,1), (25925855,24920382163613,0), (27216000,14020593787891,1), (28307255,27807737384363,0), (29257200,70530260251141,0),
  (30618000,55268525512891,0), (30958200,11751957543016,1), (34430855,69261908767988,0), (43276055,23270464894613,1), (47018255,61837281057488,1), (47358455,50906579150363,1),
  (49329000,43925344288516,0), (50689800,28663609550266,0), (53141855,23889183870488,1), (56884055,62456000033363,1), (59535000,8864602322266,1), (61236000,29488568184766,1),
  (61646855,68230710474863,1), (63617400,42481666678141,1), (64978200,27219931939891,0), (66679200,47843897802391,1), (70832255,11308564694363,0), (74503800,79192325913391,1),
  (74574455,49875380857238,0), (74844000,35675757943516,0), (75254855,28013977042988,1), (76955855,52762736077988,1), (77976455,19970630356613,1), (80698055,11927283670238,0),
  (83079455,14814638890988,1), (86481455,64312156960988,1), (86751000,21238981839766,1), (87431400,13608114470641,1), (92194200,39594311457391,0), (92605055,26364059773988,1),
  (93965855,62043520716113,0), (94235400,16701709350016,1), (99068855,56887529250488,0), (102060000,48050137461016,0), (102811055,16052076842738,1), (107163000,30519766477891,1),
  (112606200,48875096095516,0), (113697455,63280958667863,0), (116008200,10720759249891,1), (116419055,55237611981488,1), (117779855,11514804352988,1), (118049400,67230425713141,0),
  (118800455,58124967202238,1), (123152400,49700054730016,1), (126284855,55856330957363,0), (130977000,1646214270391,0)
])

set_option maxRecDepth 4096 in
private def orb25 : Orbit := (79402268570625, 3227384986516, [
  (1701000,23851350849016,0), (3132455,61493548293113,1), (4153055,28701442571738,0), (6123600,13951847235016,1), (9185400,19314078359266,1), (9525600,55199778960016,1),
  (11226600,75823744822516,0), (11637455,26432806326863,0), (11977655,15502104419738,0), (12998255,62112267268988,0), (13338455,51181565361863,1), (16329600,58293373839391,0),
  (17080655,10346112954113,1), (18030600,78917339701891,0), (18101255,56956275803363,1), (18711000,71286472332766,0), (20412000,12508169624641,1), (21843455,16120823395613,0),
  (22453200,69017836087891,1), (23814000,53756101349641,1), (25245455,65618341465613,1), (25515000,74380067212141,0), (26606255,21895533837113,0), (26946455,10964831929988,0),
  (27216000,15601764504016,1), (28917000,36225730366516,0), (31369055,27670244278613,1), (35040600,46950192615016,1), (35451455,55306358534363,1), (36401400,31688457876766,1),
  (36812255,11583550905863,0), (39803400,72936389601766,0), (41844600,50043787494391,1), (42595655,63968424196613,0), (43956455,20245616568113,1), (49059455,15089625102488,0),
  (49329000,45506515004641,1), (53822255,20864335543988,1), (54432000,27976144021516,0), (56813400,40969242514891,1), (57564455,59431151706863,0), (62327255,65205862148363,1),
  (63688055,21483054519863,1), (65658600,21170235286891,1), (69060600,62418167011891,0), (71442000,75411265505266,1), (72533255,54893879217113,0), (78246000,78504860384641,0),
  (79677455,63555944879363,0), (79947000,19726557676516,1), (80287200,55612258277266,0), (84440255,69330655320863,0), (84780455,58399953413738,0), (89472600,71698951650016,0),
  (89543255,64174663855238,0), (89883455,53243961948113,0), (90904055,20451856226738,1), (92874600,33544614804391,1), (99749255,53862680923988,0), (100359000,29007342314641,1),
  (101790455,67680738051863,1), (102130655,56750036144738,1), (103491455,13027228516238,1), (105802200,47362671932266,1), (106893455,62524746586238,1), (107163000,32100937194016,1),
  (108254255,18801938957738,0), (111585600,22201433580016,1), (111656255,68299457027738,0), (113357255,13645947492113,1), (116688600,4671062596891,0), (117099455,52212763654988,1),
  (118389600,25295028459391,1), (121862255,57987474096488,1), (122472000,58912092815266,1), (125874000,20757755969641,1), (127575000,41381721832141,1), (127915200,77267422432891,1),
  (130707455,11996030223113,1), (130977000,3227384986516,0)
])

set_option maxRecDepth 4096 in
private def orb26 : Orbit := (79402268570625, 3983597068141, [
  (1701000,24607562930641,0), (1771655,65893327677113,0), (4082400,37600661424016,1), (7214855,49806634304363,1), (10616855,19901883803738,1), (14628600,38425620058516,1),
  (14968800,74311320659266,1), (18370800,36156983813641,0), (19121855,64243410408113,1), (20822855,9589900872488,1), (21843455,56200063721738,1), (22864055,23407958000363,1),
  (25515000,75136279293766,1), (25585655,15364611313988,1), (26946455,51044072256113,0), (27896400,8727109216516,0), (27967055,18251966534738,0), (31369055,67749484604738,0),
  (32729855,24026676976238,0), (32999400,70599006804016,0), (34090655,59706137918363,1), (34700400,11820704095891,1), (35451455,15983330289863,1), (38102400,53068635820891,1),
  (38442600,9552067851016,1), (39803400,73692601683391,0), (44296655,49394154987113,0), (46337855,63212212114988,1), (47628000,25638761223766,1), (49329000,46262727086266,1),
  (51030000,66886692948766,1), (52801655,14333413020863,1), (55183055,17220768241613,1), (56813400,41725454596516,0), (57564455,20108123462363,0), (61306655,58674939625238,1),
  (61916400,24195083613391,0), (62256600,60080784214141,1), (62667455,14952131996738,0), (64297800,37188182106766,0), (68450855,67337005287488,1), (69741000,55543511724391,1),
  (69811655,23614197658988,0), (70151855,12683495751863,0), (71172455,59293658601113,1), (74574455,29388908100488,1), (74844000,38013140741266,0), (78656855,57025022356238,1),
  (80017655,13302214727738,1), (81648000,41106735620641,1), (82328400,33475868251516,1), (83759855,51869030890613,0), (84369600,10583266144141,0), (91924655,27738990831488,0),
  (92874600,34300826886016,1), (96276600,75548758611016,1), (96957000,67917891241891,1), (98658000,9139588533766,1), (105462000,12233183413141,0), (105532655,66924525970238,1),
  (106893455,23201718341738,0), (115738655,56612543038988,0), (116348400,48943842648391,0), (116688600,5427274678516,1), (118049400,69567808510891,0), (118120055,59499898259738,0),
  (119480855,15777090631238,0), (120090600,46675206403516,1), (120841655,51456551573363,0), (122131800,23782604296141,1), (122472000,59668304896891,1), (123832800,44406570158641,1),
  (124243655,21551801072738,0), (129276000,62761899776266,1), (129346655,16395809607113,0), (130977000,3983597068141,0)
])

set_option maxRecDepth 4096 in
private def orb27 : Orbit := (79402268570625, 5954331583891, [
  (1091255,23774606282363,1), (6194255,18618614816738,0), (13608000,12141521342641,0), (18101255,33055390920488,1), (25515000,77107013809516,1), (26195400,69476146440391,0),
  (43276055,18206135499488,0), (49329000,48233461602016,1), (58514400,64320154974766,1), (61916400,26165818129141,1), (70492055,17174937206363,1), (73143000,19359909394516,0),
  (78997055,61516463810738,1), (82399055,31611713310113,1), (90904055,75953239914488,1), (95256000,49264659895141,1), (114718055,25424523551363,0), (130977000,5954331583891,0)
])

set_option maxRecDepth 4096 in
private def orb28 : Orbit := (79402268570625, 10422857520766, [
  (751055,18893601028238,0), (9185400,26509550893516,1), (9256055,63235127632613,1), (14359055,58079136166988,0), (17010000,57857979004516,1), (17761055,28174385666363,0),
  (23814000,60951573883891,0), (26266055,72515912270738,0), (26606255,61585210363613,1), (27216000,22797237038266,0), (32999400,77038267256641,0), (34700400,18259964548516,1),
  (35111255,26524468397363,1), (36472055,62203929339488,1), (44977055,27143187373238,1), (47628000,32078021676391,0), (50080055,21987195907613,1), (51030000,73325953401391,0),
  (52731000,14547650693266,0), (56813400,48164715049141,0), (58514400,68788680911641,0), (62327255,25493270104238,1), (70832255,69834796708613,0), (73143000,23828435331391,0),
  (82328400,39915128704141,1), (95256000,53733185832016,1), (98048255,68803598415488,0), (98658000,15578848986391,1), (104512055,19924799321363,1), (105462000,18672443865766,1),
  (106142400,11041576496641,1), (106553255,33742856449238,0), (116419055,34361575425113,1), (118120055,59110334460113,0), (121522055,29205583959488,0), (122472000,66107565349516,1),
  (129276000,69201160228891,0), (130027055,73547110563863,0), (130367255,62616408656738,1), (130977000,10422857520766,0)
])

set_option maxRecDepth 4096 in
private def orb29 : Orbit := (126109485376875, 46569920329, [
  (1530900,25814395503829,1), (6123600,103117872254329,1), (11637455,64747284767222,1), (13168355,31773202876472,0), (14699255,124908606362597,1), (19901700,82809331752079,1),
  (22963500,8235497542204,0), (23884655,53173600394972,0), (24494400,34003323125704,0), (30008255,47386758208847,0), (30518555,78431892704222,0), (31539155,14412676318097,1),
  (36131855,41599916022722,0), (37662755,8625834131972,0), (52050600,119495727498079,1), (56643300,70689718871704,0), (65828700,99187186995829,0), (75014100,1575169743079,0),
  (88792200,107376114617704,0), (91244255,115627821724472,0), (91854000,32802280407829,1), (97977600,9764097364954,0), (98898755,76866897647597,1), (105022355,71080055461472,1),
  (108084155,5131891679972,1), (113187155,63364265879972,0), (130027055,78977821212347,0), (134719200,123753969861454,0), (139311900,74947961235079,0), (160744500,57369063273454,1),
  (175443755,67586113009472,1), (176974655,34612031118722,1), (181567355,61799270823347,0), (183608555,59870323427972,0), (184629155,121960592418722,0), (185238900,91325816478829,1),
  (190752755,116173750232597,1), (191263055,21109399351097,1), (196876355,110386908046472,0), (198407255,77412826155722,0), (199938155,44438744264972,1), (202078800,122552927143579,1),
  (206671500,73746918517204,0), (217387800,1902726847954,0), (229635000,81935846139079,1), (251988755,58305328371347,0), (252598500,90124773760954,0), (253519655,25331246480597,1),
  (258622655,83563620680597,0), (258722100,67086590718079,1), (260153555,50589538789847,1), (263314800,18280582091704,1), (268828655,73918883703722,0), (273931655,6041772526847,1),
  (275562000,98313701382829,1), (277092900,124081526966329,1), (281685600,75275518339954,0), (304649100,83464445961829,0), (309241800,34658437335454,0), (323019900,14349896833204,1),
  (335167655,74282836042472,1), (336188255,10263619656347,0), (342311855,4476777470222,1), (344353055,2547830074847,0), (345983400,22538824455079,1), (352007555,89896391374847,1),
  (353028155,25877174988722,0), (362823300,53765935119829,0), (367316555,12374543221097,1), (368946900,30727752076954,0), (373539600,108031228827454,0), (385786800,61954862741704,1),
  (390379500,13148854115329,1), (395893355,111478765062722,1), (409671455,66930998799722,1), (412733255,982835018222,0), (414264155,94118238504347,1), (419466600,124409084071204,0),
  (420387755,88331396318222,1), (424059300,75603075444829,1), (426511355,82544554132097,0), (434676155,74828764550597,1), (442430100,6488526316204,1), (447022800,83792003066704,1),
  (460800900,63483462564454,1), (465393600,14677453938079,0), (475500155,36249816643097,1), (479171700,120478398812704,0), (482233500,45904564602829,1), (486216455,57650214161597,1),
  (489788555,22747184875472,1), (495401855,112024693570847,1), (495912155,16960342689347,1), (506727900,79861317808204,1), (528160500,62282419846579,1), (551124000,70471347468454,0),
  (552045155,26969032004972,1), (557247600,47433164425579,1), (564802655,46440482128097,0), (569494800,1356798339829,0), (572457155,7679558051222,0), (573477755,69769827041972,1),
  (575008655,36795745151222,1), (581132255,31008902965097,1), (587766155,56267195274347,0), (595420655,17506271197472,0), (625528355,83636411148347,1), (631651955,77849568962222,1),
  (633182855,44875487071472,1), (634713755,11901405180722,0), (638385300,25923581205454,1), (642368255,99249966480722,1), (642878555,4185615599222,1), (644508900,2885398162579,1),
  (650533055,91534176899222,1), (654615455,87676282108472,1), (657677255,21728118326972,1), (662879700,59880334410829,0), (667472400,11074325784454,1), (673496555,101360890045472,1),
  (707275800,50490364071079,0), (711258755,2620620542597,1), (711868500,1684355444704,1), (712789655,95756024028722,1), (717382355,122943263733347,0), (717992100,104755657778704,0),
  (719423555,121014316337972,1), (725547155,115227474151847,1), (733201655,76466550074972,1), (753202800,66868219314829,1), (759326400,43830036271954,1), (786882600,3212955267454,0),
  (791475300,80516432017954,0), (795968555,111733531699847,1), (803112755,41927473127597,0), (803722500,34440065932204,0), (805253400,60207891515704,0), (807705455,69114712832222,1),
  (809846100,11401882889329,0), (826586555,82799320769222,1), (828216900,68396819137579,0), (837402300,96894287261704,0), (849649500,50817921175954,0), (862817855,17033133157097,0),
  (872513555,102452747061722,1), (878736600,35968665754954,1), (880168055,63691822984847,0), (883329300,113272142505454,1), (890983800,116001785046079,0), (891904955,21073004117222,1),
  (892514700,15660125252704,0), (893946155,19144056721847,1), (894966755,81234325712597,1), (901600655,106492618021847,0), (903131555,73518536131097,0), (918540000,75384704041579,0),
  (920070900,101152529625079,1), (933239255,13539190705097,0), (934770155,106674594191222,1), (940893755,100887752005097,1), (943034400,109341457246954,1), (947627100,60535448620579,0),
  (953140955,89314067632847,1), (956202755,23365903851347,1), (956713055,54411038346722,1), (957733655,116501307337472,1), (963857255,110714465151347,0), (964367555,15650114269847,0),
  (970590600,68724376242454,0), (987430500,99951486907204,0), (1010394000,108140414529079,0), (1015907855,124581049257722,1), (1016517600,85102231486204,0), (1029685955,80033282994722,1),
  (1033258055,45130253708597,1), (1034888400,15987682357579,1), (1038871355,8298277027097,0), (1039481100,93291159108079,0), (1047036155,582487445597,1), (1053259200,72982618605829,0),
  (1067037300,52674078103579,1), (1079284500,6597712017829,1), (1080815400,32365537601329,0), (1090000800,60863005725454,0), (1092452855,115300264619597,0), (1093983755,82326182728847,1),
  (1097655300,63592648266079,0), (1099186200,89360473849579,1), (1101638255,43565258651972,0), (1102148555,74610393147347,0), (1108371600,117857941973704,0), (1112964300,69051933347329,0),
  (1113885455,31991574279722,1), (1117457555,123198030370472,0), (1125211500,22975567261579,1), (1126742400,48743392845079,0), (1166545800,88159431131704,1), (1171138500,39353422505329,0),
  (1175121455,100232637795347,1), (1177262100,16315239462454,1), (1184306855,28497631827722,1), (1190430455,22710789641597,0), (1201657055,75156321655472,0), (1207780655,69369479469347,0),
  (1214003700,4195626582079,1), (1217065500,55731277749079,0), (1223189100,32693094706204,0), (1245542855,96738695343347,0), (1246152600,40882022328079,1), (1250745300,118185499078579,0),
  (1253197355,57977771266472,0), (1254728255,25003689375722,1), (1255238555,56048823871097,1), (1258399800,120915141619204,1), (1262382755,112352250675722,0), (1262893055,17287899794222,0),
  (1268506355,106565408489597,0), (1269116100,49070949949954,1), (1273708800,264941323579,1), (1274629955,100778566303472,0), (1276160855,67804484412722,0), (1279222655,1856320631222,0),
  (1319635800,16642796567329,0), (1320556955,120431992595972,1), (1322087855,87457910705222,0), (1327290300,19372439107954,0), (1331783555,46768039232972,0), (1333413900,122443741441954,1),
  (1337396855,9936062551472,1), (1338006600,73637732815579,1), (1340458655,70097384146847,0), (1345051355,97284623851472,1), (1352705855,58523699774597,1), (1354236755,25549617883847,1),
  (1354747055,56594752379222,1), (1354846500,104864843480329,0), (1355767655,118685021369972,0), (1356377400,4523183686954,1), (1362401555,17833828302347,0), (1365562800,33020651811079,0),
  (1368525155,12046986116222,0), (1373217300,35750294351704,1), (1406287355,39416201990222,0), (1411489800,49398507054829,1), (1413941855,655277913347,1), (1423127255,55029757322597,1),
  (1425267900,29089966552579,0), (1429250855,49242915136472,1), (1442107800,60317077217329,1), (1446700500,11511068590954,1), (1448231400,37278894174454,1), (1452824100,114582370924954,0),
  (1466602200,94273830422704,1), (1471194900,45467821796329,1), (1480380300,73965289920454,0), (1481301455,63109499242847,1), (1482832355,30135417352097,1), (1484363255,123270820838222,1),
  (1485894155,90296738947472,1), (1492627500,27888923834704,0), (1494158400,53656749418204,0), (1498141355,78723054575222,0), (1498651655,109768189070597,0), (1498751100,4850740791829,0),
  (1512529200,110651685666454,0), (1515591000,36077851456579,1), (1521714600,13039668413704,0), (1533961800,93072787704829,0), (1544678100,21228596035579,1), (1549270800,98532072786079,1),
  (1551722855,59615556790847,1), (1554784655,119776878386222,1), (1556925300,101261715326704,1), (1577748155,3494106155597,1), (1581419700,9108983155204,1), (1584382055,28752398464847,1),
  (1586012400,86412459905704,1), (1590605100,37606451279329,1), (1595197800,114909928029829,0), (1599691055,77340035687972,0), (1602852300,117639570570454,0), (1607445000,68833561944079,0),
  (1627346700,25486838398954,0), (1628267855,50334772152722,0), (1631939400,102790315149454,0), (1637453255,104709251561972,1), (1642045955,5787005889722,0), (1645107755,65948327485097,0),
  (1653372000,85211417187829,1), (1660927055,19471613826722,0), (1661947655,81561882817472,1), (1673273700,41864693642704,1), (1676236055,68059251049847,0), (1682459100,70362161766829,1),
  (1687051800,21556153140454,1), (1694706300,24285795681079,0), (1699299000,101589272431579,1), (1703281955,74028069405347,1), (1706343755,8079905623847,1), (1710015300,29745080762329,1),
  (1712467355,2293063437722,0), (1718590955,122615706628472,0), (1723793400,9436540260079,0), (1732978800,37934008384204,1), (1736961755,105255180070097,0), (1738492655,72281098179347,0),
  (1746756900,17625467881954,0), (1751349600,94928944632454,1), (1768189500,46569920329,0)
])

set_option maxRecDepth 4096 in
private def orb30 : Orbit := (126109485376875, 85850764892, [
  (15309000,102720410292392,0), (22963500,27928204679267,1), (28477355,79384207253206,1), (36131855,82113849793831,1), (42255455,109519460901706,1), (46848155,35491555199956,1),
  (53581500,107087838357392,0), (63688055,16274871713956,0), (65218955,117708388523581,0), (68890500,83612912508017,1), (74404355,95762062496956,0), (76545000,8820706894892,1),
  (82058855,98491705037581,0), (84199500,60137986658642,0), (86751000,77243746579892,0), (102060000,53768820730517,1), (107163000,87980340573017,0), (120331355,112139917740706,0),
  (122472000,64505414723642,0), (132678000,6818969031767,0), (134109455,16165686012331,0), (145435500,92347768638017,1), (147987000,109453528559267,1), (150949355,123058487903206,1),
  (155542055,49030582201456,0), (157072955,24354613634206,1), (160744500,68872842788642,0), (161665655,76436193309331,1), (168399000,120190122552392,1), (175443755,106571446957831,1),
  (180036455,32543541256081,0), (189221855,10597215229456,1), (191362500,21922991089892,0), (193914000,39028751011142,1), (201469055,65408437445206,1), (202999955,40732468877956,0),
  (206671500,124557550617392,1), (207592655,92814048553081,1), (221370755,122949302201581,0), (221980500,101082624768017,1), (224432555,73597365067081,0), (224532000,118188384689267,0),
  (230556155,101002976174956,1), (237289500,77607698918642,1), (239841000,94713458839892,0), (242803355,29704713013831,0), (244944000,2815493305517,0), (253519655,109191903796831,1),
  (255150000,71238532990517,1), (258112355,35163998095081,0), (260253000,105450052833017,0), (265766855,37893640635706,1), (270459000,47763607141142,1), (275562000,81975126983642,0),
  (285768000,24288681291767,0), (290261255,21406599690331,1), (294853955,73488179365456,0), (299446655,125569759040581,1), (304039355,51541853338831,0), (311693855,54271495879456,1),
  (316286555,106353075554581,0), (316386000,103448314969892,1), (321489000,11550349435517,0), (329143500,62867629199267,1), (336188255,37784454934081,0), (340780955,89866034609206,0),
  (344452500,39392703349892,1), (347004000,56498463271142,0), (352107000,90709983113642,1), (362213555,122730930798331,0), (362313000,33023537421767,1), (382115255,54162310177831,0),
  (391300655,32215984151206,1), (395893355,84297563826331,0), (398034000,20285205565517,1), (403547855,87027206366956,0), (408140555,12999300665206,1), (408240000,88708245250517,1),
  (415894500,13916039637392,1), (418856855,92486491448206,0), (428652000,99444839243642,1), (431203500,116550599164892,0), (432634955,122621745096706,1), (441820355,100675419070081,0),
  (451615500,1177707781142,1), (455598455,4701187341706,0), (460191155,56782767016831,1), (477031055,37566083530831,1), (478561955,12890114963581,1), (482233500,80337341459267,0),
  (483154655,64971694638706,0), (489888000,5545135846142,0), (496932755,95106948287206,1), (499994555,45755011152706,1), (501525455,21079042585456,1), (505197000,108179695373642,1),
  (523057500,101810529445517,0), (529081655,81349549882456,0), (533674355,7321644180706,0), (542859755,111484803530956,1), (552045155,89538477504331,1), (558778500,89072197589267,1),
  (565823255,119673731152831,0), (566433000,14279991976142,0), (568885055,70321794018331,1), (574087500,65597271739892,0), (575008655,97727405126206,1), (584293500,7910826048017,1),
  (589396500,42122345890517,0), (597051000,93439625654267,0), (604705500,18647420041142,1), (607257000,35753179962392,0), (611750255,9942101019706,0), (614911500,87070459726142,1),
  (616342955,62023680694831,0), (630220500,63595533876767,0), (635323500,97807053719267,0), (637775555,94888576883956,1), (637875000,114912813640517,0), (642978000,23014848106142,0),
  (650632500,74332127869892,1), (658287000,125649407633642,0), (662269955,78401535938581,1), (673596000,102174481784267,0), (679109855,59184852452581,0), (683702555,111266432127706,0),
  (694418855,64644137533831,0), (699111000,21013110243017,1), (706666055,119455359749581,0), (711868500,106541909849267,0), (719523000,31749704236142,0), (722074500,48855464157392,1),
  (729629555,1534801994581,0), (729729000,100172743921142,0), (734832000,8274778386767,0), (735753155,28940413102456,0), (740345855,81021992777581,0), (752593055,9723729616456,0),
  (754123955,111157246426081,1), (758716655,37129340724331,1), (781680155,45318268346206,1), (786272855,97399848021331,1), (788413500,115276765979267,1), (800050955,1425616292956,1),
  (811377000,17009634516767,0), (823014455,9614543914831,0), (829237500,10640468588642,1), (834340500,44851988431142,1), (839854355,116507345805706,0), (841995000,96169268194892,1),
  (845977955,17803471536706,1), (850570655,69885051211831,1), (862817855,124696273427581,0), (864958500,124011622109267,1), (867410555,50668367725831,0), (880267500,100536696259892,1),
  (887922000,25744490646767,0), (895576500,77061770410517,0), (896497655,86262906455581,0), (901090355,12235000753831,0), (910885500,53586844561142,0), (918540000,104904124324892,0),
  (919461155,94451834077456,0), (924053855,20423928375706,1), (926194500,30111918711767,0), (928746000,47217678633017,1), (937831955,50559182024206,1), (942424655,102640761699331,1),
  (956202755,6666529970956,1), (956812500,109271552389892,1), (959264555,83424078213331,1), (964467000,34479346776767,0), (972121500,85796626540517,1), (979776000,11004420927392,0),
  (983758955,66937037267956,0), (987430500,62321700691142,0), (995085000,113638980454892,0), (1005191555,99801933457081,0), (1018048500,15371848992392,0), (1020600000,32477608913642,0),
  (1028155055,107990861078956,0), (1034278655,9286986809956,1), (1043563500,60319962828017,0), (1046525855,64098209025706,1), (1071630000,122373836584892,0), (1074181500,13370111129267,1),
  (1086939000,98898910735517,0), (1094593500,24106705122392,1), (1115416355,88664991891331,1), (1120108500,69054818958017,0), (1121539955,116070602999206,1), (1132866000,28474133187392,0),
  (1135417500,45579893108642,1), (1139910755,72177950945956,1), (1140520500,79791412951142,0), (1144503455,124259530621081,0), (1163484000,107633766865517,0), (1171138500,32841561252392,1),
  (1173690000,49947321173642,0), (1184306855,113231774756956,1), (1188899555,39203869055206,0), (1195023155,66609480163081,0), (1217065500,88526269081142,0), (1227271500,30839823389267,0),
  (1230233855,3500144623831,0), (1232374500,65051343231767,1), (1236357455,30905755731706,1), (1247683500,41576417382392,1), (1250235000,58682177303642,0), (1262992500,18101491533017,0),
  (1263913655,91176263028706,0), (1268506355,17148357326956,1), (1270647000,69418771296767,1), (1278301500,120736051060517,0), (1280753555,71959579542706,0), (1282284455,47283610975456,0),
  (1285956000,45943845447392,0), (1286877155,99365190650581,0), (1301265000,22468919598017,1), (1305247955,55472538597331,0), (1308919500,73786199361767,1), (1314433355,33526212570706,1),
  (1316574000,125103479125517,0), (1324228500,50311273512392,0), (1326680555,88337434786456,1), (1326780000,67417033433642,0), (1342089000,43942107584267,0), (1349743500,95259387348017,0),
  (1355767655,123931973516206,1), (1360360355,49904067814456,0), (1368014855,52633710355081,0), (1369545755,27957741787831,1), (1370155500,105995981341142,1), (1372707000,123101741262392,0),
  (1380361500,48309535649267,1), (1395571055,112904217652081,1), (1397101955,88228249084831,1), (1408428000,110363409406142,0), (1420065455,96417176706706,1), (1424658155,22389271004956,0),
  (1447621655,30578198626831,0), (1454355000,39938631858017,1), (1464461555,11361515140831,1), (1477318500,67780985772392,0), (1484973000,119098265536142,1), (1487425055,19550442762706,0),
  (1493548655,46956053870581,1), (1511919455,3063401817331,1), (1516512155,55144981492456,1), (1530290255,85280235140956,0), (1538554500,99990767751767,0), (1544068355,115415488789456,0),
  (1548760500,42304322059892,1), (1556315555,44117225628331,0), (1557846455,19441257061081,1), (1567031855,123604416411331,0), (1569172500,53040916053017,1), (1574686355,224573575081,1),
  (1576217255,101658090384706,0), (1576827000,104358195816767,0), (1579378500,121463955738017,1), (1585402655,79711764358081,1), (1589995355,5683858656331,1), (1602242555,60495080872081,0),
  (1603773455,35819112304831,1), (1622754000,33933418268642,1), (1630408500,85250698032392,1), (1632960000,102356457953642,1), (1638063000,10458492419267,0), (1640614500,27564252340517,1),
  (1643576855,24791356440706,0), (1645717500,61775772183017,0), (1648169555,76872936115831,0), (1648269000,78881532104267,1), (1654293155,104278547223706,0), (1668681000,89618126097392,0),
  (1676335500,14825920484267,0), (1686541500,83248960169267,0), (1691034755,16493243117206,0), (1691644500,117460480011767,0), (1694096555,93250791359581,1), (1694196000,8456754556142,1),
  (1700220155,120656402467456,1), (1701850500,59774034319892,0), (1717159500,36299108470517,1), (1723183655,2735844712456,0), (1727776355,54817424387581,0), (1729917000,121827908076767,1),
  (1735430855,57547066928206,1), (1746147155,10924772334331,0), (1750739855,63006352009456,1), (1763086500,91983816299267,0), (1768189500,85850764892,1)
])

set_option maxRecDepth 4096 in
private def orb31 : Orbit := (126109485376875, 1361060201437, [
  (4493255,21118381798391,1), (8164800,97735639502437,0), (9695700,52751130432937,1), (12147755,11837597160266,0), (13678655,35203337308016,1), (14288400,43907088601312,0),
  (15819300,125032064908687,1), (30618000,110546761826437,1), (31128300,53515430344312,0), (38782800,80811855750562,1), (53482055,12165154265141,0), (59605655,105628114856141,1),
  (63277200,117716622899812,0), (64198355,49615849922516,1), (76445555,110432285727641,0), (77976455,7688540498516,0), (96347255,35858451517766,1), (105532655,49943407027391,0),
  (106142400,119245222722562,0), (129105900,75025013564437,1), (130126500,87071835977062,1), (144414900,3508379000062,1), (145336055,26905223984516,0), (147476700,39648846237937,1),
  (151459655,120368184575516,1), (153600300,111929780713687,1), (160744500,70148052225187,0), (165237755,78440875151516,1), (168299555,125172355447016,1), (169830455,22428610217891,0),
  (169929900,52459968561937,1), (176053500,124740903037687,0), (179015855,36513565727516,1), (183708000,25927843067062,0), (185749200,50021487892312,1), (191362500,53224268473312,1),
  (195855755,41317736599016,0), (197386655,64683476746766,0), (201979355,8671211813141,0), (208202400,62832610216312,1), (220350155,36841122832391,1), (237190055,41645293703891,1),
  (238720955,65011033851641,0), (243313655,8998768918016,0), (253108800,88454854864312,1), (259232400,34626303963187,0), (261684455,37168679937266,1), (270869855,51253635446891,0),
  (277603200,125359622013562,1), (283117055,112070071252016,0), (283216500,2452917217687,0), (284647955,9326326022891,1), (287709755,56057806318391,0), (290871000,29749342623937,0),
  (292401900,110874318931312,0), (302097600,36154903785937,1), (307611455,107593457485391,0), (308221200,108435838261687,0), (314344800,54607287360562,0), (315875700,9622778291062,1),
  (321489000,12825558872062,1), (329044055,56385363423266,0), (330674400,121246960585687,0), (333636755,373098489641,0), (335167655,23738838637391,0), (348024600,73823970846562,0),
  (363333600,2307336282187,0), (366395400,38447803520062,1), (371909255,80078660675891,0), (374971055,700655594516,0), (381094655,94163616185516,1), (397934555,98967787057016,1),
  (398034000,33570842180812,0), (408650855,10308997337516,0), (413853300,31132361511187,1), (415384200,112257337818562,0), (419976900,103413295986937,1), (422428955,94491173290391,1),
  (427021655,38478908356766,0), (430182900,97772034736312,1), (436306500,43943483835187,0), (440799755,122661084309641,0), (445491900,26255400171937,1), (466825055,15440725313891,1),
  (472948655,108903685904891,1), (486726755,66976376480891,0), (491319455,10964111547266,0), (496521900,124158579295687,0), (527139900,107234795543812,0), (532653755,11291668652141,1),
  (535815000,20468557985812,1), (541839155,25376624161766,0), (543979800,116843137286812,1), (551124000,75061408798312,0), (553165200,99155053623562,0), (555617255,109558800114641,0),
  (558679055,30180795033266,0), (560209955,53546535181016,0), (574597800,99919353534937,0), (576128700,54934844465437,0), (577659600,9950335395937,0), (578580755,81716446200266,1),
  (583173455,25704181266641,0), (587766155,95801401709891,0), (592358855,39789136776266,1), (604606055,100605572581391,0), (606136955,123971312729141,0), (606236400,95042392195687,1),
  (606746700,38011060713562,1), (613890900,122338817601937,1), (623586600,47619402456562,0), (624507755,26031738371516,1), (633693155,40116693881141,1), (650533055,44920864752641,1),
  (652063955,68286604900391,0), (666451800,49148002279312,1), (673596000,7366273790812,0), (674106300,76444427685562,1), (688905000,61959124603312,1), (689415300,4927793121187,1),
  (690946200,86052769428562,1), (693398255,68614162005266,0), (702583655,82699117514891,1), (704724300,59520643933687,1), (711868500,17738915445187,0), (720954455,110869028534141,1),
  (724016255,31491023452766,0), (736873200,123721836489187,1), (738404100,78737327419687,0), (743917955,83026674619766,0), (785252255,83354231724641,0), (788314055,3976226643266,1),
  (794437655,97439187234266,1), (796578300,8749292678062,1), (811377000,120373474972687,0), (811887300,63342143490562,1), (819541800,90638568896812,0), (825665400,36810017995687,1),
  (828727200,72950485233562,0), (834850800,19121934332437,1), (840364655,41754479405516,0), (844957355,111851699848766,0), (850159800,73714785144937,0), (851690700,28730276075437,1),
  (874654200,110619552294187,1), (891494100,120227894037187,0), (900069755,70251947529641,0), (904662455,14239682596016,0), (907724255,60971162891516,1), (909255155,84336903039266,1),
  (913847855,28324638105641,0), (927625955,112506814058516,1), (930687755,33128808977141,1), (932828400,40631517552562,1), (942013800,22943433889312,0), (945996755,14567239700891,0),
  (949058555,61298719996391,1), (957322800,77536284701812,1), (958853700,32551775632312,0), (963446400,23707733800687,1), (964467000,35754556213312,0), (966508200,59848201038562,1),
  (972121500,63050981619562,1), (972631800,6019650137437,0), (974162700,87144626444812,1), (978145655,809841296141,0), (980286300,33316075543687,0), (987940800,60612500949937,1),
  (989471700,15627991880437,0), (991002600,96752968187812,1), (994985555,5614012167641,0), (999578255,75711232610891,0), (1006311600,25236333623437,1), (1017949055,103881143630141,1),
  (1019479955,1137398401016,0), (1022541755,47868878696516,1), (1040912555,76038789715766,1), (1042443455,99404529863516,1), (1051628855,113489485373141,0), (1060814255,1464955505891,0),
  (1065406955,71562175949141,1), (1069999655,15549911015516,1), (1070609400,27529233357562,0), (1078263900,54825658763812,0), (1086839555,20354081887016,0), (1086939000,94168906582687,0),
  (1088980200,118262551407937,1), (1094593500,121465331988937,0), (1102758300,91730425913062,1), (1106741255,71889733054016,1), (1115926655,85974688563641,0), (1119598200,101338767656062,0),
  (1134297455,114144599582891,1), (1134396900,86853464573812,1), (1136438100,110947109399062,0), (1151747100,39430474834687,0), (1161853655,30289980734891,1), (1193081400,85943583726937,0),
  (1198595255,86629802773391,1), (1206249755,77349018135266,1), (1217575800,122848350876187,0), (1221558755,58787448859016,1), (1226151455,2775183925391,1), (1226761200,105160267212937,1),
  (1229213255,49506664220891,1), (1239008400,123612650787562,1), (1247584055,77676575240141,1), (1249114955,101042315387891,0), (1252176755,21664310306516,1), (1256868900,19158329566312,1),
  (1264523400,46454754972562,0), (1267485755,3102741030266,0), (1270547555,49834221325766,1), (1272078455,73199961473516,1), (1272688200,16719848896687,1), (1276671155,17187696539891,1),
  (1281873600,125141250610312,0), (1287997200,71312699709187,0), (1293511055,21991867411391,0), (1299634655,115454828002391,1), (1312491600,108217466858437,1), (1316474555,120258998873891,0),
  (1321067255,64246733940266,0), (1340968955,115782385107266,1), (1345561655,59770120173641,0), (1347702300,82449641274937,1), (1354846500,40667912786437,0), (1359339755,17842810749641,0),
  (1362401555,64574291045141,1), (1363932455,87940031192891,1), (1373117855,102024986702516,0), (1379851200,20541348453562,0), (1386895955,60097677278516,1), (1387505700,47837773859812,0),
  (1391488655,4085412344891,1), (1394649900,6056045371312,0), (1396081355,74182632788141,1), (1402814700,102430624672312,0), (1408328555,8889583216391,0), (1408428000,105633405253312,1),
  (1409859455,32255323364141,1), (1409958900,60648896183812,1), (1410469200,3617564701687,0), (1416082500,6820345282687,0), (1417613400,87945321590062,0), (1431292055,107156714678891,0),
  (1432822955,4412969449766,0), (1445679900,103959224495062,0), (1460988900,32442589930687,0), (1464971855,116765056421891,1), (1468643400,59739015336937,1), (1470174300,14754506267437,1),
  (1477828800,42050931673687,1), (1485483300,69347357079937,1), (1487935355,88922702507516,0), (1491606900,15518806178812,0), (1492627500,27565628591437,1), (1493137800,96643782486187,0),
  (1497120755,103007658017141,0), (1500282000,54862053997687,0), (1508446800,25127147921812,1), (1517632200,7439064258562,1), (1523146055,121896784398266,1), (1526817600,115860465972187,0),
  (1529269655,89250259612391,0), (1542126600,44343831407812,0), (1548250200,116624765883562,0), (1549781100,71640256814062,0), (1550702255,38042165550266,0), (1566011255,19480596274016,0),
  (1570603955,89577816717266,0), (1570703400,3326402830687,0), (1573665755,10199811635891,0), (1578357900,30622828236937,0), (1598160155,5723197869266,1), (1616530955,33893108888516,1),
  (1621123655,103990329331766,1), (1622754000,113276404367062,0), (1625716355,47978064398141,0), (1630408500,14463344396437,1), (1630918800,83541498291187,1), (1638063000,41759769802687,1),
  (1642556255,52782235269641,0), (1653882300,39321289133062,1), (1654902900,51368111545687,1), (1655413200,120446265440437,1), (1657865255,34220665993391,1), (1661026500,123649046021437,0),
  (1662457955,104317886436641,0), (1665519755,24939881355266,0), (1676335500,52132411457062,1), (1678376700,76226056282312,0), (1683990000,79428836863312,1), (1693175400,61740753200062,0),
  (1694606855,90560488031891,1), (1695216600,85834398025312,1), (1710525600,14317763460937,0), (1721241900,77754656105062,1), (1729817555,123534569922641,0), (1731348455,20790824693516,0),
  (1734410255,67522304989016,0), (1736550900,6238021540687,0), (1751859900,60830872353187,0), (1752781055,95692216008266,1), (1754311955,119057956156016,0), (1758904655,63045691222391,0),
  (1761045300,43142788689937,0), (1767168900,115423723165687,1), (1768189500,1361060201437,1)
])

set_option maxRecDepth 4096 in
private def orb32 : Orbit := (2143861251406875, 1, [
  (112676855,1692348292647968,1), (131047655,1129932743577593,1), (143294855,40368627061718,1), (160645055,104715400552718,1), (229025255,988864817078093,0), (235148855,1516013384523593,1),
  (241272455,2043161951969093,1), (271890455,391182286382843,1), (283117055,2072241743835218,1), (284137655,1445479421273843,1), (296384855,355915304757968,1), (302508455,883063872203468,0),
  (344353055,912143664069593,1), (374971055,1404025249890218,0), (375991655,777262927328843,0), (382115255,1304411494774343,0), (393341855,841609700819843,1), (515813855,665274792695468,1),
  (516834455,38512470134093,1), (529081655,1092809605025093,0), (558679055,67592262000218,1), (559699655,1584691190845718,0), (608688455,1514157227595968,1), (638285855,488939884571093,0),
  (682171655,1408356282721343,1), (773005055,1366902111337718,1), (786272855,1794436923667343,0), (841385255,107190276456218,0), (853632455,1161487411347218,0), (865879655,71923294831343,0),
  (902621255,1090953448097468,1), (945486455,493270917402218,0), (969980855,458003935777343,0), (976104455,985152503222843,0), (1018969655,387469972527593,1), (1025093255,914618539973093,0),
  (1036319855,451816746018593,0), (1037340455,1968915674864093,1), (1055711255,1406500125793718,0), (1080205655,1371233144168843,1), (1092452855,281669027652968,1), (1097555855,1435579917659843,1),
  (1159812455,1792580766739718,0), (1172059655,703016650223843,1), (1201657055,1821660558605843,0), (1220027855,1259245009535468,1), (1233295655,1686779821865093,0), (1245542855,597215705349218,0),
  (1262893055,661562478840218,1), (1281263855,99146929769843,1), (1282284455,1616245858615343,0), (1325149655,1018563327920093,1), (1343520455,456147778849718,1), (1354747055,2137207236302093,0),
  (1385365055,485227570715843,1), (1386385655,2002326499561343,0), (1398632855,912762383045468,1), (1508857655,1825991591436968,0), (1569073055,1292655834232718,0), (1582340855,1720190646562343,1),
  (1612958855,68210980976093,0), (1619082455,595359548421593,0), (1643576855,560092566796718,0), (1661947655,2141538269133218,0), (1668071255,524825585171843,1), (1679297855,62023791217343,0),
  (1680318455,1579122720062843,1), (1698689255,1016707170992468,0), (1710936455,2071004305883468,1), (1723183655,981440189367593,0), (1735430855,2035737324258593,0), (1814017055,939986017983968,0),
  (1845655655,805105281243218,1), (1863005855,869452054734218,0), (1875253055,1923749189625218,1), (1876273655,1296986867063843,1), (1894644455,734571317993468,0), (1925262455,1226452903814093,1),
  (1943633255,664037354743718,0), (1968127655,628770373118843,0), (1974251255,1155918940564343,1), (2139588455,381901501744718,1), (2151835655,1436198636635718,0), (2157959255,1963347204081218,0),
  (2164082855,346634520119843,1), (2169185855,1500545410126718,1), (2188577255,311367538494968,0), (2212051055,902862879431468,1), (2213071655,276100556870093,1), (2273287055,1886626051072718,1),
  (2286554855,170299611995468,1), (2304925655,1751745314331968,1), (2322275855,1816092087822968,0), (2347790855,1154062783636718,1), (2353914455,1681211351082218,0), (2366161655,591647234566343,0),
  (2378408855,1645944369457343,0), (2395759055,1710291142948343,0), (2415150455,521113271316593,1), (2445768455,1012994857137218,0), (2458015655,2067291992028218,0), (2464139255,450579308066843,0),
  (2475365855,2131638765519218,0), (2487613055,1042074649003343,1), (2488633655,415312326441968,1), (2505983855,479659099932968,0), (2518231055,1533956234823968,0), (2519251655,907193912262593,0),
  (2537622455,344778363192218,1), (2548849055,2025837820644593,0), (2562116855,309511381567343,1), (2567219855,1463422271574218,0), (2586611255,274244399942468,0), (2640703055,1357621326699593,1),
  (2672341655,1222740589958843,1), (2702959655,1714622175779468,1), (2794813655,1046405681834468,0), (2813184455,483990132764093,0), (2855029055,513069924630218,1), (2856049655,2030168853475718,0),
  (2898914855,1432486322780468,1), (2905038455,1959634890225968,1), (2916265055,1496833096271468,0), (2946883055,1988714682092093,0), (2954027255,1889100926976218,1), (2966274455,799536810460343,0),
  (2996892455,1291418396280968,1), (3038737055,1320498188147093,0), (3058128455,131320316515343,1), (3087725855,1249964224897343,0), (3088746455,623201902335968,0), (3099973055,160400108381468,1),
  (3100993655,1677499037226968,1), (3118343855,1741845810717968,0), (3130591055,652281694202093,0), (3131611655,25519371640718,1), (3161209055,1144163280022718,1), (3162229655,517400957461343,1),
  (3174476855,1571698092352343,0), (3180600455,2098846659797843,1), (3191827055,1636044865843343,0), (3205094855,2063579678172968,0), (3210197855,1073629316772968,1), (3211218455,446866994211593,0),
  (3229589255,2028312696548093,0), (3272454455,1430630165852843,1), (3283681055,967828371898343,0), (3344917055,1951591543539593,1), (3358184855,235265104462343,0), (3375535055,299611877953343,1),
  (3382679255,199998122837468,0), (3413297255,691879708658093,0), (3425544455,1746176843549093,0), (3482698055,949266802622093,0), (3483718655,322504480060718,1), (3495965855,1376801614951718,1),
  (3499027655,1640375898674468,1), (3513316055,1441148388442718,1), (3517398455,1077960349604093,0), (3526583855,1868683200772343,1), (3531686855,878732839372343,1), (3536379000,1,1)
])

set_option maxRecDepth 4096 in
private def orb33 : Orbit := (2143861251406875, 12580927283726, [
  (15719855,1227010280693143,0), (37762200,976545091696976,0), (53482055,344717021095393,1), (59194800,248931576067976,1), (86141255,1841398223737018,1), (89812800,740813161888601,0),
  (108594455,1664444596636768,0), (111245400,13199646259601,1), (114718055,1811080993919143,0), (123903455,959104964139268,0), (129006455,723991753306768,0), (129616200,308328597751976,1),
  (138191855,2015876974933768,1), (138801600,1527823699201601,1), (141863400,505081232080226,1), (144315455,18652120809268,1), (160234200,800210183572601,0), (160645055,1838923347833518,1),
  (169419600,2019705285022226,0), (175954055,1133583715336018,0), (183708000,820009190800601,1), (190242455,46494474723643,0), (190852200,1292091769393226,0), (251478455,1512858447547393,0),
  (269849255,1952767639394518,0), (273520800,1548241425405476,0), (304138800,2040123011226101,1), (321899855,2127246390591268,1), (322509600,191390711311601,1), (331085255,1275270360811393,0),
  (337208855,1421906758093768,1), (343942200,1607638447089476,1), (353538455,1098316733711143,1), (358230600,407942352867851,1), (359662055,1244953130993518,1), (374560200,2099520032910101,1),
  (398444855,744409479510643,1), (419466600,1391705524509101,0), (419877455,185706244295518,0), (428652000,467339374551851,0), (430083455,1859341074037393,0), (435186455,1624227863204893,0),
  (444371855,772251833425018,0), (453557255,2064137055052018,0), (459680855,66912200927518,1), (460290600,1332927221800976,0), (466414200,1431303538965101,1), (468866255,1358797422554518,0),
  (478051655,506821392774643,1), (481113455,1652070217119268,0), (489888000,1451102546193101,0), (490908600,1824808807621601,1), (518464800,1195571609156726,1), (527650200,271205459199476,1),
  (541938600,1215370616384726,0), (598482455,532188870785518,0), (603174600,55272536619101,0), (613380600,1648473899497226,1), (643998600,2140355485317851,0), (652574255,1470166838212018,0),
  (689315855,206123970499393,1), (698501255,1498009192126393,1), (722995655,2084554781255893,0), (726057455,1085942354193643,1), (732790800,351020207087351,0), (735852600,1472138991372851,1),
  (736263455,615715932528643,0), (754223400,1767267942865226,1), (768922655,2112397135170268,1), (772594200,2062396894357601,0), (775046255,115172281045768,0), (784841400,115288277278976,1),
  (787293455,408445075610518,1), (788314055,790194683725393,1), (794026800,1334783378728601,0), (797088600,312040911607226,1), (797499455,2082079905352393,1), (803212200,410417228771351,1),
  (824644800,1826664964549226,0), (826686000,430216235999351,1), (833830200,902298814591976,0), (836282255,1581536253869518,1), (887922000,1413979407640601,1), (891394655,757402578004018,0),
  (910786055,1579061377966018,1), (916498800,1158448470604226,0), (919971455,727085348186143,1), (943445255,931881329200768,1), (958754255,226541696703268,1), (971001455,519814491268018,1),
  (972022055,901564099382893,1), (995495855,1106360080397518,1), (1001208600,18149398066601,0), (1010394000,1237644499516226,0), (1017949055,929406453297268,1), (1019990255,1692905669527018,1),
  (1029785400,1906479712437101,0), (1060403400,254500046850851,1), (1065917255,1720748023441393,0), (1093473455,1308681185508643,0), (1102248000,569428005571226,1), (1102658855,456705155728768,1),
  (1117967855,1895226774638143,0), (1132866000,1061309591391851,0), (1133276855,1189887142140643,0), (1136338655,191274715078393,1), (1140421055,1718273147537893,0), (1155319200,707402337191351,0),
  (1155730055,1012933515040393,1), (1163484000,1553191177212476,1), (1170628200,2025273755805101,0), (1184916600,825577661583476,0), (1192060800,1297660240176101,1), (1197574655,1657638687902143,0),
  (1203698255,1804275085184518,0), (1244111400,1061928310367726,0), (1255338000,884974683267476,0), (1264934255,1126777806601393,0), (1274729400,1553809896188351,1), (1278202055,1801800209281018,0),
  (1283914800,629443746231101,0), (1286976600,1750562530516601,1), (1292490455,714710968668643,1), (1324129055,1829642563195393,0), (1339027200,1514830600708226,0), (1339438055,1124302930697893,0),
  (1345150800,1613206917872351,0), (1362911855,1329098911712518,1), (1375768800,2105088503692976,0), (1385365055,1152145284612268,0), (1387406255,1915644500842018,1), (1394550455,300169254832393,0),
  (1400674055,446805652114768,1), (1424147855,651601633129393,0), (1437004800,944990423927351,0), (1457827655,386171192479018,1), (1461910055,1913169624938518,1), (1467622800,1436872009747976,1),
  (1469664000,40423281198101,0), (1470074855,679443987043768,0), (1470684600,414129542626601,1), (1491096600,1456671016975976,1), (1492117200,1830377278404476,0), (1517022455,1089035949073018,1),
  (1530900000,1024186452839351,0), (1537434455,148583105743018,1), (1550291400,1693021665760226,1), (1559476800,768655515802976,1), (1561518000,1516068038659976,0), (1583971200,1162160784459476,0),
  (1590094800,1260537101623601,0), (1593156600,237794634502226,1), (1607855855,762971048786893,0), (1617041255,2054856270413893,0), (1644186600,1772217694672226,1), (1645618055,2024539040596018,1),
  (1651330800,100439021857976,0), (1653372000,847851544714976,0), (1659906455,937449799983643,1), (1672763400,1516686757635851,1), (1693586255,672019359333268,1), (1714608000,1831614716356226,0),
  (1721142455,259952521400518,0), (1737061200,1477707462155726,0), (1739513255,699861713247643,1), (1745226000,179635050769976,1), (1746246600,553341312198476,0), (1752781055,1374884115927268,0),
  (1761966455,522908086147393,1), (1767679200,1969589047976351,0), (1768090055,669544483429768,0), (1775844000,671516636590601,1), (1776254855,1579680096941893,0), (1797276600,2087764372368476,1),
  (1800749255,22364434664518,0), (1804420800,415985699554226,1), (1806462000,1163398222411226,0), (1827894600,435784706782226,0), (1829326055,2135908456253518,1), (1877294255,783388774990768,1),
  (1884438455,1311774780388018,0), (1889130600,1419547878423476,0), (1890151200,1793254139851976,0), (1896274800,1891630457016101,0), (1898316000,495181728466226,0), (1899336600,868887989894726,0),
  (1959552000,1478944900107476,0), (1959962855,1691049512599393,1), (1960983455,2072799120714268,1), (1975271855,985709880101893,1), (1990170000,1970826485928101,1), (2008951655,720279439451518,1),
  (2022219455,1395301842131143,0), (2040179400,987682033262726,0), (2043652055,836598606916018,1), (2073249455,1188030985213018,1), (2073859200,456821151961976,0), (2083044600,1676316253411601,1),
  (2088558455,482691352715518,1), (2097333000,476620159189976,1), (2097743855,1774576574342518,1), (2104888055,159101328332893,0), (2113662600,24336587825351,0), (2127951000,968501745010601,1),
  (2144280600,516218173645976,0), (2156527800,712970807974226,1), (2168165255,245103265979518,0), (2187145800,1204852393794851,0), (2205927455,1506671257788643,0), (2217763800,1696733979615476,0),
  (2226949200,772367829658226,1), (2229401255,1711467238803268,1), (2236134600,1991862931107851,0), (2242669055,242628390076018,0), (2266142855,447424371090643,0), (2281451855,1885945990000018,0),
  (2288185200,1756131001299476,0), (2311659000,1775930008527476,0), (2315131655,1620515549349643,1), (2315741400,1126893802834601,0), (2327378855,1913788343914393,0), (2365141055,1031495084316643,1),
  (2376367655,943018270766518,1), (2380039200,1087914507354476,0), (2397800255,384315035551393,1), (2403923855,530951432833768,1), (2409636600,1206089831746601,1), (2422294655,970860624680893,1),
  (2432089800,852182577546101,1), (2434131000,1599595100403101,1), (2440254600,1697971417567226,1), (2440665455,1410769816528018,1), (2441275200,2071677678995726,0), (2459036255,1850679008375143,0),
  (2468831400,1442440480530851,0), (2472304055,381840159647893,1), (2483530655,293363346097768,1), (2495367000,439497020637476,0), (2499449400,1934322066351476,1), (2520272255,1173181729792018,1),
  (2523943800,183966083601101,0), (2525985000,931378606458101,1), (2532108600,1029754923622226,1), (2533129200,1403461185050726,0), (2572322855,1347660480988768,0), (2587631855,642320848491268,1),
  (2594365200,243363105285101,1), (2648867855,2108684821315018,0), (2658053255,1256708791535143,0), (2664786600,302760126969101,0), (2680506455,1079755164434893,0), (2685609455,844641953602393,0),
  (2709693000,1738806869974976,0), (2710103855,1431187542731893,0), (2716837200,67028197160726,1), (2717248055,1959573548129143,1), (2762154455,1605666293928643,0), (2768887800,1975157518759226,1),
  (2787258600,126425218844726,0), (2839720055,604578990962893,0), (2848494600,1110188390485976,0), (2848905455,1896464212589893,1), (2851556400,87445923364601,0), (2853597600,834858446221601,1),
  (2860741800,1306941024814226,1), (2869927200,382574874856976,0), (2879112600,1602069976306601,0), (2891359800,1798822610634851,0), (2900956055,2070942963786643,1), (2924019000,894255467905601,1),
  (2931163200,1366338046498226,0), (2939738855,1570399312303768,0), (2948924255,718423282523893,0), (2952595800,638724530869226,0), (2973418655,1304968871653393,0), (2991789455,1744878063500518,0),
  (3004646400,402992601060851,1), (3016283855,187562401223143,1), (3034654655,627471593070268,0), (3038737055,10608774122893,0), (3047922455,1302493995749893,0), (3053635200,1190003138373851,1),
  (3062820600,265636988416601,1), (3075067800,462389622744851,1), (3077519855,1653926374046893,1), (3080581655,655313946984643,1), (3084253200,1681884724194476,0), (3086705255,801950344267018,1),
  (3132632255,829792698181393,0), (3161209055,799475468363518,1), (3176107200,1013668230249476,0), (3197539800,286054714620476,1), (3209177255,1590817038507643,1), (3245918855,326774170795018,0),
  (3251631600,797735307669101,0), (3258775800,1269817886261726,1), (3261227855,1765295789704393,0), (3268372055,149820543694768,0), (3270413255,913319759924518,1), (3297969455,501252921991768,0),
  (3313278455,1939774540901143,0), (3352671000,1349013915173726,0), (3359815200,1821096493766351,0), (3368390855,1115640865035643,1), (3374103600,621400399544726,1), (3374514455,1262277262318018,0),
  (3383699855,410301232538143,0), (3386761655,1555550056882768,0), (3399618600,1388611929629726,0), (3402070655,850210424385268,1), (3406153055,233347605437893,0), (3413907000,188915835408101,0),
  (3421051200,660998414000726,1), (3454121255,1024689175582018,1), (3463306655,172713145802143,1), (3463916400,1349632634149601,0), (3496575600,445065491420351,1), (3505761000,1664560592869976,0),
  (3512905200,2136643171462601,1), (3525152400,189534554383976,1), (3534337800,1409029655833601,0), (3536379000,12580927283726,1)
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

private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12 ++ (orbList_13 ++ (orbList_14 ++ (orbList_15 ++ (orbList_16))))))))))))))))

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok (forall_append orbList_1_ok (forall_append orbList_2_ok (forall_append orbList_3_ok (forall_append orbList_4_ok (forall_append orbList_5_ok (forall_append orbList_6_ok (forall_append orbList_7_ok (forall_append orbList_8_ok (forall_append orbList_9_ok (forall_append orbList_10_ok (forall_append orbList_11_ok (forall_append orbList_12_ok (forall_append orbList_13_ok (forall_append orbList_14_ok (forall_append orbList_15_ok (orbList_16_ok))))))))))))))))

private lemma rowChunk_0 : checkRows orbitTable [1074906, 1075221, 1079001, 1084356, 1088451, 1090026, 1126251, 1131921, 1135701, 1141056, 1162161] [
  [(0,0,0),(0,0,1),(1,4,7),(2,12,1),(3,37,58),(22,166,87),(5,144,85),(20,95,74),(31,244,229),(15,56,46),(7,7,89),(8,25,97),(10,203,175),(9,169,144),(29,289,280),(30,79,70),(13,24,96),(14,11,84),(21,28,9),(27,3,15),(33,200,195),(32,0,154),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,0,17),(3,33,20),(22,69,187),(5,13,172),(20,201,181),(31,59,47),(18,47,35),(6,216,157),(4,1,165),(10,76,44),(9,41,12),(29,162,153),(30,244,240),(12,23,177),(11,86,27),(21,219,206),(25,4,52),(33,108,102),(32,0,155),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,10,11),(3,75,65),(22,99,28),(5,193,151),(20,110,91),(31,206,199),(16,72,62),(6,181,139),(4,182,129),(10,0,262),(9,87,68),(29,223,222),(30,10,3),(12,139,96),(11,151,108),(21,155,148),(24,38,21),(33,46,39),(32,0,156),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,22,6),(22,30,203),(5,159,135),(20,90,80),(31,36,29),(15,20,16),(7,84,67),(8,83,68),(10,155,146),(9,23,9),(29,297,293),(30,82,77),(13,69,57),(14,40,28),(21,154,149),(23,29,22),(33,204,202),(32,0,158),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,2,7),(3,62,14),(22,167,149),(5,209,200),(20,105,99),(31,6,1),(16,24,19),(6,102,90),(4,65,58),(10,238,234),(9,214,210),(29,240,237),(30,14,11),(12,30,14),(11,4,198),(21,270,268),(26,53,46),(33,52,50),(32,0,160),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,8,21),(3,47,71),(22,79,73),(5,0,206),(20,175,171),(31,274,273),(16,30,28),(7,58,54),(8,49,44),(10,192,188),(9,102,99),(29,242,241),(30,15,13),(13,55,53),(14,37,36),(21,43,42),(23,17,14),(33,264,262),(32,0,161),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,8,51),(22,45,12),(5,59,184),(20,78,121),(31,77,90),(16,3,35),(6,17,140),(4,61,187),(10,67,123),(9,179,232),(29,270,291),(30,22,50),(12,190,99),(11,32,157),(21,169,199),(25,19,3),(33,58,64),(32,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,32,36),(22,91,92),(5,115,40),(20,162,213),(31,10,30),(18,23,53),(6,186,113),(4,209,132),(10,101,164),(9,260,42),(29,207,234),(30,257,283),(12,160,90),(11,28,169),(21,63,94),(25,68,69),(33,125,140),(32,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,6,9),(3,74,78),(22,114,135),(5,78,21),(20,73,128),(31,160,190),(16,42,77),(6,155,92),(4,163,104),(10,25,97),(9,27,94),(29,279,306),(30,27,59),(12,68,16),(11,93,37),(21,286,29),(24,25,31),(33,59,73),(32,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,0,17),(3,21,20),(22,53,104),(5,41,7),(20,55,115),(31,293,15),(15,65,30),(7,65,46),(8,75,52),(10,184,255),(9,243,40),(29,43,69),(30,97,126),(13,39,16),(14,13,97),(21,285,35),(23,21,30),(33,218,236),(32,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,10,11),(3,53,65),(22,111,63),(5,38,75),(20,104,189),(31,67,105),(19,3,26),(6,158,194),(4,70,106),(10,78,191),(9,110,215),(29,118,150),(30,161,194),(12,80,118),(11,145,174),(21,96,159),(26,40,18),(33,263,286),(32,0,5),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [1164051, 1165941, 1175391, 1178856, 1179171, 1182951, 1184841, 1197756, 1207206, 1207521, 1209411] [
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,34,6),(22,124,90),(5,129,171),(20,56,142),(31,138,180),(16,75,43),(6,141,183),(4,51,92),(10,183,10),(9,133,251),(29,304,41),(30,37,84),(12,142,185),(11,68,110),(21,61,124),(24,52,39),(33,66,90),(32,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,20,5),(3,15,28),(22,139,108),(5,5,48),(20,12,102),(31,218,265),(17,65,41),(6,129,174),(4,25,77),(10,3,119),(9,157,278),(29,176,221),(30,213,248),(12,202,45),(11,203,43),(21,26,88),(25,75,61),(33,206,225),(32,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,12,1),(3,1,58),(22,5,20),(5,20,106),(20,8,109),(31,13,65),(17,28,15),(6,46,132),(4,126,216),(10,241,91),(9,11,139),(29,183,233),(30,217,255),(12,85,172),(11,58,143),(21,152,217),(24,12,17),(33,208,234),(32,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,12,1),(3,48,58),(22,137,171),(5,112,205),(20,31,137),(31,61,106),(15,53,39),(7,16,68),(8,70,7),(10,9,148),(9,199,56),(29,73,120),(30,108,155),(13,11,58),(14,30,71),(21,187,252),(28,26,33),(33,230,256),(32,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,0,17),(3,45,20),(22,35,75),(5,199,79),(20,134,21),(31,168,214),(18,43,27),(6,20,115),(4,89,190),(10,170,21),(9,63,197),(29,252,305),(30,272,28),(12,3,92),(11,128,11),(21,79,156),(26,42,54),(33,143,173),(32,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,10,11),(3,7,65),(22,68,117),(5,161,55),(20,41,152),(31,22,82),(16,64,54),(6,208,94),(4,46,151),(10,96,235),(9,116,261),(29,16,67),(30,44,99),(12,123,19),(11,188,88),(21,5,84),(25,78,27),(33,76,100),(32,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,69,6),(22,84,140),(5,37,153),(20,5,112),(31,109,150),(17,57,45),(6,188,83),(4,18,135),(10,204,60),(9,140,3),(29,196,248),(30,219,265),(12,183,83),(11,121,22),(21,269,49),(26,16,41),(33,210,240),(32,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,19,36),(22,78,208),(5,146,93),(20,22,147),(31,240,304),(15,47,44),(7,52,18),(8,64,40),(10,209,90),(9,180,61),(29,89,140),(30,114,171),(13,0,80),(14,91,61),(21,137,218),(23,12,38),(33,238,260),(32,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,10,11),(3,7,65),(22,144,117),(5,161,143),(20,18,152),(31,34,97),(15,7,12),(7,12,3),(8,9,101),(10,166,59),(9,29,204),(29,95,155),(30,116,178),(13,47,42),(14,19,8),(21,250,50),(28,5,38),(33,242,269),(32,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,20,5),(3,3,28),(22,48,17),(5,34,14),(20,119,37),(31,143,203),(18,0,4),(6,4,203),(4,195,172),(10,32,220),(9,170,72),(29,278,40),(30,280,58),(12,66,53),(11,94,81),(21,151,241),(26,71,60),(33,150,188),(32,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,66,51),(22,65,46),(5,124,111),(20,72,216),(31,221,295),(19,13,15),(6,210,196),(4,168,154),(10,147,41),(9,198,103),(29,151,220),(30,176,232),(12,130,121),(11,23,16),(21,119,210),(24,18,13),(33,277,308),(32,0,16),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [1212876, 1250676, 1250991, 1254771, 1263906, 1264221, 1279341, 1288476, 1302021, 1330056, 1334151] [
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,31,51),(22,189,191),(5,2,3),(20,101,27),(31,272,37),(16,14,26),(7,99,101),(8,87,88),(10,201,104),(9,105,14),(29,42,106),(30,55,125),(13,36,37),(14,14,15),(21,150,245),(28,31,32),(33,295,7),(32,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,57,6),(22,71,56),(5,64,203),(20,76,48),(31,40,127),(16,83,39),(7,53,11),(8,84,41),(10,23,270),(9,64,34),(29,72,154),(30,68,153),(13,9,79),(14,31,95),(21,41,174),(27,6,4),(33,305,33),(32,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,54,51),(22,174,162),(5,154,74),(20,183,150),(31,145,235),(17,3,32),(6,77,3),(4,109,35),(10,185,149),(9,206,176),(29,251,39),(30,238,26),(12,204,128),(11,129,49),(21,235,68),(25,16,8),(33,229,273),(32,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,2,7),(3,16,14),(22,202,1),(5,117,47),(20,88,68),(31,9,98),(18,13,51),(6,48,205),(4,69,219),(10,110,80),(9,267,234),(29,15,104),(30,0,98),(12,119,55),(11,189,132),(21,168,301),(24,46,48),(33,164,215),(32,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,6,9),(3,5,78),(22,169,14),(5,42,12),(20,205,193),(31,291,84),(15,57,28),(7,1,93),(8,0,94),(10,197,178),(9,250,233),(29,136,239),(30,132,215),(13,13,98),(14,92,73),(21,93,236),(28,36,8),(33,253,298),(32,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,16,3),(3,2,43),(22,72,121),(5,136,105),(20,83,71),(31,99,193),(18,48,16),(6,195,161),(4,178,138),(10,62,47),(9,111,97),(29,22,117),(30,1,107),(12,6,181),(11,40,14),(21,283,138),(26,57,2),(33,170,221),(32,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,12,1),(3,13,58),(22,182,110),(5,204,10),(20,161,170),(31,128,225),(17,23,8),(6,61,86),(4,214,16),(10,51,61),(9,44,53),(29,277,81),(30,242,57),(12,64,86),(11,96,120),(21,3,163),(25,46,21),(33,241,289),(32,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,16,3),(3,2,43),(22,147,121),(5,136,188),(20,53,71),(31,110,209),(16,66,52),(7,4,32),(8,78,96),(10,135,161),(9,24,52),(29,100,204),(30,78,184),(13,91,14),(14,46,66),(21,234,97),(23,7,1),(33,317,56),(32,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,6,9),(3,29,78),(22,148,195),(5,202,89),(20,62,94),(31,167,289),(18,31,26),(6,96,207),(4,166,54),(10,180,221),(9,69,114),(29,57,167),(30,12,140),(12,169,56),(11,75,173),(21,186,56),(25,28,42),(33,183,245),(32,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,16,3),(3,70,43),(22,57,36),(5,163,152),(20,159,11),(31,32,157),(15,0,9),(7,56,48),(8,51,43),(10,176,259),(9,38,120),(29,195,27),(30,147,264),(13,31,21),(14,96,90),(21,60,251),(27,16,14),(33,270,18),(32,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,31,51),(22,189,191),(5,2,3),(20,173,27),(31,308,131),(16,81,15),(6,51,52),(4,4,5),(10,254,68),(9,231,48),(29,133,274),(30,90,212),(12,145,146),(11,115,116),(21,184,82),(24,14,15),(33,122,196),(32,0,27),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [1351161, 1354941, 1358721, 1370061, 1383291, 1390851, 1392741, 1405971, 1407861, 1411326, 1411641] [
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,22,6),(22,113,203),(5,159,6),(20,210,80),(31,111,250),(19,5,18),(6,134,198),(4,20,84),(10,64,194),(9,184,25),(29,275,116),(30,203,56),(12,60,126),(11,100,158),(21,166,78),(24,20,44),(33,316,69),(32,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,66,51),(22,141,46),(5,124,198),(20,118,216),(31,267,113),(17,0,25),(6,98,178),(4,201,56),(10,276,121),(9,239,80),(29,36,177),(30,260,123),(12,187,52),(11,164,25),(21,92,7),(26,51,9),(33,258,5),(32,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,2,7),(3,27,14),(22,172,97),(5,87,175),(20,26,130),(31,124,271),(18,11,44),(6,64,162),(4,148,19),(10,206,50),(9,4,137),(29,98,246),(30,29,182),(12,97,184),(11,20,107),(21,22,240),(25,6,55),(33,197,272),(32,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,10,11),(3,75,65),(22,52,28),(5,193,107),(20,200,91),(31,297,142),(19,0,21),(6,200,108),(4,15,144),(10,263,131),(9,159,37),(29,292,138),(30,208,72),(12,46,171),(11,13,139),(21,116,40),(25,40,34),(33,320,84),(32,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,12,1),(3,24,58),(22,152,199),(5,173,134),(20,100,13),(31,243,104),(17,21,2),(6,85,47),(4,81,41),(10,150,31),(9,65,236),(29,60,217),(30,266,144),(12,50,10),(11,142,99),(21,164,107),(26,3,19),(33,265,25),(32,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,10,11),(3,30,65),(22,4,96),(5,103,88),(20,138,63),(31,256,122),(16,58,36),(6,30,15),(4,210,200),(10,0,187),(9,164,68),(29,181,53),(30,106,252),(12,79,63),(11,61,48),(21,20,266),(24,0,27),(33,141,232),(32,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,11,6),(22,18,112),(5,191,182),(20,92,19),(31,35,197),(17,51,34),(6,13,6),(4,193,184),(10,107,5),(9,193,100),(29,70,232),(30,269,151),(12,140,134),(11,195,190),(21,282,233),(25,17,49),(33,268,30),(32,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,6,9),(3,40,78),(22,119,80),(5,170,210),(20,2,156),(31,284,148),(18,28,18),(6,122,163),(4,33,72),(10,271,200),(9,96,20),(29,132,14),(30,47,211),(12,144,186),(11,117,156),(21,39,298),(26,58,43),(33,211,294),(32,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,0,17),(3,21,20),(22,136,104),(5,41,92),(20,172,115),(31,66,231),(19,29,24),(6,104,151),(4,10,59),(10,94,19),(9,122,54),(29,19,193),(30,221,103),(12,0,47),(11,42,90),(21,0,261),(24,3,56),(33,8,106),(32,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,0,17),(3,68,20),(22,61,43),(5,138,196),(20,203,145),(31,108,283),(16,56,51),(7,49,83),(8,5,37),(10,145,77),(9,33,245),(29,197,82),(30,112,271),(13,73,97),(14,24,52),(21,38,305),(28,25,23),(33,34,132),(32,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,10,11),(3,64,65),(22,165,145),(5,9,67),(20,82,28),(31,215,92),(17,42,38),(6,66,136),(4,186,24),(10,20,232),(9,174,107),(29,85,262),(30,276,167),(12,120,180),(11,111,168),(21,232,200),(26,34,28),(33,274,44),(32,0,38),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_4 : checkRows orbitTable [1417311, 1424871, 1428651, 1430226, 1449441, 1453221, 1462356, 1468026, 1472121, 1475901, 1481256] [
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,8,51),(22,210,12),(5,59,142),(20,167,121),(31,146,33),(19,9,8),(6,31,110),(4,111,202),(10,46,272),(9,257,192),(29,28,202),(30,224,113),(12,89,173),(11,104,185),(21,134,95),(26,7,12),(33,15,114),(32,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,12,1),(3,13,58),(22,62,110),(5,204,98),(20,208,170),(31,164,52),(18,19,24),(6,184,68),(4,26,130),(10,190,140),(9,77,30),(29,146,37),(30,54,229),(12,125,21),(11,26,137),(21,280,256),(24,7,22),(33,217,304),(32,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,0,17),(3,56,20),(22,94,159),(5,166,72),(20,117,84),(31,20,202),(16,40,48),(6,152,54),(4,204,102),(10,114,71),(9,127,83),(29,210,103),(30,117,287),(12,40,150),(11,91,5),(21,216,196),(26,38,61),(33,152,252),(32,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,6,9),(3,40,78),(22,206,80),(5,170,83),(20,191,156),(31,294,176),(16,46,57),(7,85,35),(8,2,69),(10,55,17),(9,6,255),(29,214,105),(30,119,289),(13,62,18),(14,80,41),(21,279,262),(23,8,25),(33,38,144),(32,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,0,17),(3,10,20),(22,44,10),(5,76,51),(20,61,50),(31,292,182),(17,30,49),(6,202,179),(4,174,147),(10,130,122),(9,131,124),(29,114,13),(30,288,191),(12,69,54),(11,148,127),(21,133,127),(25,76,65),(33,284,62),(32,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,10,11),(3,53,65),(22,74,63),(5,38,31),(20,192,189),(31,140,43),(18,50,2),(6,168,164),(4,124,115),(10,54,52),(9,185,182),(29,173,79),(30,63,247),(12,194,188),(11,1,201),(21,57,55),(24,32,28),(33,224,1),(32,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,42,51),(22,38,77),(5,183,208),(20,81,89),(31,125,23),(15,22,48),(7,61,70),(8,33,46),(10,139,151),(9,166,181),(29,0,203),(30,183,88),(13,52,65),(14,1,12),(21,277,287),(28,28,35),(33,302,95),(32,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,67,36),(22,86,143),(5,24,65),(20,164,185),(31,63,269),(16,32,67),(7,34,60),(8,100,22),(10,172,195),(9,252,272),(29,249,152),(30,128,24),(13,41,60),(14,100,21),(21,182,192),(28,20,27),(33,55,169),(32,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,16,3),(3,25,43),(22,7,101),(5,71,133),(20,180,202),(31,26,233),(18,38,7),(6,18,69),(4,118,189),(10,249,279),(9,161,189),(29,191,102),(30,69,262),(12,176,24),(11,123,180),(21,304,14),(25,54,10),(33,233,13),(32,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,69,6),(22,39,140),(5,37,110),(20,87,112),(31,184,96),(16,63,20),(6,206,55),(4,79,150),(10,183,213),(9,212,251),(29,255,166),(30,130,32),(12,81,153),(11,187,54),(21,231,247),(24,16,49),(33,167,276),(32,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,20,5),(3,15,28),(22,181,108),(5,5,97),(20,70,102),(31,8,219),(15,11,51),(7,92,21),(8,29,80),(10,49,93),(9,147,188),(29,21,235),(30,186,105),(13,43,82),(14,59,3),(21,230,249),(23,13,40),(33,312,107),(32,0,49),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_5 : checkRows orbitTable [1486926, 1487241, 1500471, 1506141, 1509606, 1519056, 1519371, 1523151, 1557171, 1575756, 1579851] [
  [(0,0,0),(0,0,1),(1,1,7),(2,2,7),(3,39,14),(22,15,179),(5,54,167),(20,151,195),(31,245,153),(16,21,76),(7,66,13),(8,98,53),(10,84,132),(9,227,277),(29,268,179),(30,134,46),(13,32,81),(14,56,7),(21,132,158),(23,42,35),(33,57,181),(32,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,12,1),(3,37,58),(22,122,87),(5,144,39),(20,34,74),(31,60,275),(17,18,60),(6,109,8),(4,162,63),(10,241,7),(9,91,139),(29,141,63),(30,2,220),(12,32,138),(11,176,79),(21,19,46),(24,36,23),(33,292,88),(32,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,66,51),(22,16,46),(5,124,66),(20,157,216),(31,7,224),(18,67,49),(6,2,165),(4,8,171),(10,124,202),(9,274,62),(29,209,135),(30,75,286),(12,35,191),(11,92,39),(21,77,115),(25,7,23),(33,244,28),(32,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,9,36),(22,67,116),(5,176,141),(20,25,86),(31,238,166),(17,13,1),(6,170,138),(4,158,117),(10,156,233),(9,71,146),(29,157,92),(30,7,237),(12,8,182),(11,89,57),(21,264,6),(25,60,2),(33,296,99),(32,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,55,36),(22,193,59),(5,49,30),(20,51,120),(31,288,207),(15,36,26),(7,86,71),(8,85,72),(10,209,6),(9,263,61),(29,45,276),(30,190,129),(13,77,66),(14,45,35),(21,302,47),(23,31,2),(33,318,124),(32,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,10,11),(3,41,65),(22,60,177),(5,68,81),(20,45,125),(31,81,11),(15,1,61),(7,44,50),(8,24,30),(10,166,260),(9,108,204),(29,55,290),(30,193,138),(13,19,25),(14,72,77),(21,130,181),(28,24,6),(33,0,130),(32,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,20,5),(3,38,28),(22,164,83),(5,156,168),(20,146,10),(31,189,126),(18,59,54),(6,60,71),(4,0,13),(10,32,141),(9,258,72),(29,230,164),(30,81,6),(12,11,27),(11,8,18),(21,18,76),(26,29,73),(33,247,43),(32,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,8,21),(3,0,71),(22,194,125),(5,120,147),(20,60,140),(31,46,287),(16,82,79),(6,36,56),(4,181,207),(10,245,73),(9,26,128),(29,300,231),(30,143,80),(12,132,155),(11,72,98),(21,246,2),(25,64,43),(33,186,300),(32,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,10,11),(3,64,65),(22,42,145),(5,9,155),(20,127,28),(31,261,208),(18,45,65),(6,191,123),(4,211,137),(10,152,27),(9,209,86),(29,267,215),(30,92,43),(12,178,107),(11,38,184),(21,214,297),(25,71,38),(33,255,61),(32,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,6,9),(3,40,78),(22,85,80),(5,170,165),(20,14,156),(31,27,299),(15,49,6),(7,25,22),(8,17,15),(10,197,95),(9,51,233),(29,96,66),(30,204,181),(13,86,84),(14,50,48),(21,263,66),(28,16,15),(33,21,168),(32,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,79,6),(22,6,23),(5,8,18),(20,24,176),(31,303,270),(16,59,12),(6,7,22),(4,160,175),(10,273,189),(9,246,150),(29,44,12),(30,156,127),(12,59,72),(11,17,30),(21,90,194),(25,51,57),(33,198,11),(32,0,60),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_6 : checkRows orbitTable [1589301, 1591191, 1598751, 1604421, 1606311, 1609776, 1610091, 1615761, 1619541, 1623321, 1627101] [
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,67,36),(22,86,143),(5,24,65),(20,20,185),(31,89,69),(16,11,60),(6,146,193),(4,53,96),(10,229,159),(9,92,18),(29,52,25),(30,158,137),(12,156,200),(11,82,126),(21,213,23),(24,54,11),(33,203,22),(32,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,12,1),(3,48,58),(22,102,171),(5,112,162),(20,196,137),(31,169,141),(17,17,55),(6,131,182),(4,29,82),(10,51,264),(9,118,53),(29,228,201),(30,33,5),(12,9,57),(11,10,59),(21,180,284),(25,77,35),(33,321,154),(32,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,10,11),(3,53,65),(22,150,63),(5,38,118),(20,15,189),(31,183,156),(16,50,16),(6,62,148),(4,156,17),(10,196,127),(9,219,158),(29,59,35),(30,161,142),(12,42,118),(11,145,9),(21,37,159),(26,64,35),(33,205,24),(32,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,76,51),(22,197,132),(5,94,192),(20,98,59),(31,120,103),(18,62,39),(6,28,125),(4,91,197),(10,219,171),(9,19,253),(29,308,288),(30,104,87),(12,13,109),(11,138,21),(21,227,54),(26,47,21),(33,266,92),(32,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,8,21),(3,59,71),(22,2,156),(5,181,69),(20,52,17),(31,196,179),(19,10,35),(6,9,114),(4,68,177),(10,35,275),(9,50,281),(29,180,163),(30,267,250),(12,70,179),(11,64,165),(21,198,17),(24,55,41),(33,68,228),(32,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,8,21),(3,23,71),(22,133,103),(5,57,177),(20,79,44),(31,242,223),(16,8,74),(7,2,63),(8,36,95),(10,92,45),(9,235,190),(29,68,54),(30,166,149),(13,3,64),(14,33,89),(21,226,59),(28,21,13),(33,93,251),(32,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,19,36),(22,33,208),(5,146,45),(20,187,147),(31,58,41),(17,9,58),(6,197,93),(4,21,140),(10,248,211),(9,98,58),(29,247,229),(30,40,21),(12,195,101),(11,135,34),(21,129,248),(26,20,5),(33,4,165),(32,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,0,17),(3,45,20),(22,81,75),(5,199,122),(20,46,21),(31,296,279),(19,25,19),(6,147,63),(4,176,98),(10,280,244),(9,177,141),(29,188,174),(30,272,259),(12,170,92),(11,128,53),(21,16,156),(26,70,66),(33,72,237),(32,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,10,11),(3,7,65),(22,106,117),(5,161,101),(20,179,152),(31,144,133),(17,37,27),(6,119,49),(4,125,66),(10,210,182),(9,228,200),(29,254,245),(30,44,31),(12,77,19),(11,188,134),(21,243,84),(25,37,41),(33,6,175),(32,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,20,5),(3,50,28),(22,134,168),(5,127,77),(20,85,69),(31,2,300),(18,55,46),(6,82,39),(4,86,38),(10,134,116),(9,0,262),(29,18,10),(30,110,101),(12,199,148),(11,46,204),(21,178,12),(24,60,5),(33,271,103),(32,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,8,21),(3,12,71),(22,163,8),(5,91,50),(20,1,207),(31,154,147),(16,78,73),(6,50,24),(4,42,3),(10,58,40),(9,55,39),(29,84,77),(30,170,164),(12,112,75),(11,113,78),(21,111,244),(26,25,45),(33,213,42),(32,0,71),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_7 : checkRows orbitTable [1651356, 1661121, 1666476, 1670256, 1670571, 1676241, 1685691, 1691361, 1698921, 1700811, 1751841] [
  [(0,0,0),(0,0,1),(1,5,7),(2,8,21),(3,12,71),(22,41,8),(5,91,140),(20,190,207),(31,163,174),(15,23,29),(7,47,74),(8,8,34),(10,129,153),(9,247,269),(29,156,168),(30,228,236),(13,44,68),(14,78,4),(21,53,215),(23,32,27),(33,40,214),(32,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,10,11),(3,75,65),(22,9,28),(5,193,60),(20,66,91),(31,75,87),(18,40,57),(6,213,73),(4,78,161),(10,243,281),(9,240,276),(29,50,62),(30,122,136),(12,152,31),(11,83,163),(21,74,238),(26,30,36),(33,282,128),(32,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,22,6),(22,155,203),(5,159,43),(20,43,80),(31,194,205),(16,68,4),(7,95,37),(8,27,86),(10,118,165),(9,167,213),(29,111,129),(30,180,189),(13,78,22),(14,5,55),(21,73,242),(28,11,22),(33,112,281),(32,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,66,51),(22,183,46),(5,124,26),(20,177,216),(31,54,72),(15,13,33),(7,82,23),(8,6,66),(10,38,98),(9,222,275),(29,171,194),(30,235,246),(13,34,87),(14,38,94),(21,300,179),(27,12,17),(33,51,222),(32,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,2,7),(3,62,14),(22,89,149),(5,209,114),(20,58,99),(31,158,181),(18,3,21),(6,135,40),(4,188,85),(10,206,251),(9,85,137),(29,58,76),(30,124,141),(12,41,151),(11,146,47),(21,197,75),(25,44,67),(33,287,134),(32,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,6,9),(3,5,78),(22,126,14),(5,42,185),(20,141,193),(31,100,123),(17,19,39),(6,84,11),(4,112,39),(10,231,11),(9,162,226),(29,307,24),(30,64,86),(12,12,143),(11,140,63),(21,89,267),(25,20,53),(33,26,207),(32,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,20,5),(3,72,28),(22,200,138),(5,62,23),(20,136,198),(31,192,216),(17,46,12),(6,12,185),(4,2,183),(10,198,265),(9,15,89),(29,9,33),(30,67,95),(12,105,58),(11,193,154),(21,212,103),(24,26,8),(33,27,212),(32,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,2,7),(3,16,14),(22,37,1),(5,117,96),(20,6,68),(31,129,151),(19,11,30),(6,180,160),(4,155,127),(10,222,22),(9,93,178),(29,253,287),(30,0,30),(12,74,55),(11,189,167),(21,110,301),(24,6,61),(33,97,275),(32,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,0,17),(3,21,20),(22,100,104),(5,41,44),(20,39,115),(31,137,175),(18,25,69),(6,121,128),(4,67,71),(10,76,173),(9,195,12),(29,83,112),(30,131,163),(12,108,113),(11,114,119),(21,260,167),(25,73,74),(33,291,153),(32,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,16,3),(3,2,43),(22,109,121),(5,136,145),(20,0,71),(31,217,255),(19,27,12),(6,101,118),(4,48,57),(10,181,277),(9,220,47),(29,265,302),(30,1,39),(12,174,181),(11,40,55),(21,225,138),(26,8,17),(33,98,279),(32,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,8,21),(3,59,71),(22,93,156),(5,181,158),(20,97,17),(31,234,306),(17,59,62),(6,126,95),(4,97,74),(10,177,66),(9,81,265),(29,65,125),(30,85,146),(12,129,106),(11,200,179),(21,177,122),(26,22,48),(33,53,249),(32,0,82),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_8 : checkRows orbitTable [1755621, 1757511, 1759401, 1760976, 1766961, 1774206, 1774521, 1793106, 1797201, 1802871, 1808226] [
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,19,36),(22,115,208),(5,146,137),(20,9,147),(31,93,152),(18,9,10),(6,88,76),(4,55,44),(10,101,2),(9,132,42),(29,126,189),(30,145,202),(12,43,34),(11,60,52),(21,109,52),(25,58,15),(33,303,190),(32,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,12,1),(3,1,58),(22,131,20),(5,20,16),(20,186,109),(31,173,237),(19,16,22),(6,70,65),(4,31,28),(10,208,111),(9,155,66),(29,6,75),(30,17,93),(12,102,98),(11,194,192),(21,71,15),(26,72,33),(33,116,310),(32,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,6,9),(3,63,78),(22,142,49),(5,109,113),(20,135,67),(31,251,17),(16,17,33),(6,57,59),(4,9,12),(10,25,218),(9,186,94),(29,184,259),(30,198,256),(12,163,168),(11,130,133),(21,36,276),(24,19,51),(33,250,123),(32,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,12,1),(3,48,58),(22,54,171),(5,112,121),(20,211,137),(31,211,290),(16,27,38),(7,33,38),(8,16,21),(10,252,167),(9,67,264),(29,187,263),(30,199,258),(13,20,27),(14,99,2),(21,108,58),(27,9,1),(33,142,10),(32,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,69,6),(22,205,140),(5,37,63),(20,178,112),(31,268,39),(19,31,4),(6,0,32),(4,133,169),(10,163,81),(9,8,207),(29,17,90),(30,19,100),(12,196,15),(11,50,77),(21,195,153),(25,5,62),(33,119,315),(32,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,76,51),(22,154,132),(5,94,149),(20,113,59),(31,161,239),(15,8,27),(7,91,5),(8,50,79),(10,139,65),(9,254,181),(29,266,38),(30,253,41),(13,23,49),(14,58,83),(21,162,123),(28,7,3),(33,80,280),(32,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,2,7),(3,73,14),(22,55,32),(5,178,22),(20,215,158),(31,281,57),(18,1,15),(6,156,214),(4,52,105),(10,13,226),(9,115,49),(29,139,212),(30,150,218),(12,20,71),(11,181,24),(21,51,11),(26,74,62),(33,313,201),(32,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,20,5),(3,50,28),(22,98,168),(5,127,33),(20,103,69),(31,51,132),(15,3,32),(7,10,75),(8,47,99),(10,49,12),(9,229,188),(29,282,64),(30,261,61),(13,7,71),(14,16,67),(21,106,83),(23,33,3),(33,83,290),(32,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,9,36),(22,19,116),(5,176,100),(20,114,86),(31,19,112),(16,0,41),(6,187,107),(4,218,134),(10,138,105),(9,143,113),(29,219,8),(30,206,291),(12,116,44),(11,159,85),(21,223,209),(26,55,11),(33,259,146),(32,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,0,17),(3,33,20),(22,69,187),(5,13,172),(20,201,181),(31,258,47),(18,20,61),(6,142,78),(4,146,93),(10,170,144),(9,223,197),(29,162,258),(30,157,240),(12,87,36),(11,152,97),(21,126,113),(26,31,75),(33,319,216),(32,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,16,3),(3,61,43),(22,211,151),(5,195,157),(20,184,165),(31,83,172),(16,47,10),(7,62,39),(8,65,48),(10,33,24),(9,152,138),(29,226,26),(30,209,4),(13,45,28),(14,43,25),(21,125,117),(28,12,39),(33,155,41),(32,0,93),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_9 : checkRows orbitTable [1816101, 1817991, 1821771, 1825551, 1830906, 1836891, 1846341, 1850121, 1852011, 1855476, 1859256] [
  [(0,0,0),(0,0,1),(1,1,7),(2,2,7),(3,62,14),(22,167,149),(5,209,200),(20,105,99),(31,198,1),(16,80,49),(6,34,27),(4,212,205),(10,48,42),(9,125,119),(29,240,32),(30,210,11),(12,93,82),(11,70,62),(21,175,172),(24,2,63),(33,261,159),(32,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,44,36),(22,180,175),(5,86,80),(20,57,54),(31,286,85),(17,4,43),(6,23,14),(4,196,192),(10,156,154),(9,148,146),(29,119,211),(30,102,196),(12,154,147),(11,0,202),(21,147,144),(25,22,18),(33,65,288),(32,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,6,9),(3,5,78),(22,0,14),(5,42,56),(20,188,193),(31,136,241),(18,14,66),(6,209,217),(4,141,153),(10,83,87),(9,202,205),(29,178,286),(30,162,249),(12,61,73),(11,65,74),(21,69,72),(24,50,53),(33,2,226),(32,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,16,3),(3,49,43),(22,31,70),(5,11,35),(20,96,106),(31,302,102),(16,34,9),(6,172,199),(4,100,120),(10,8,18),(9,259,268),(29,244,48),(30,214,18),(12,189,4),(11,136,153),(21,296,303),(26,6,23),(33,267,163),(32,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,10,11),(3,75,65),(22,176,28),(5,193,19),(20,77,91),(31,119,222),(15,58,41),(7,77,96),(8,42,62),(10,166,186),(9,187,204),(29,7,115),(30,270,94),(13,90,4),(14,32,51),(21,295,4),(28,37,14),(33,94,311),(32,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,2,7),(3,16,14),(22,118,1),(5,117,180),(20,42,68),(31,165,277),(17,63,50),(6,74,144),(4,191,32),(10,72,100),(9,130,153),(29,131,243),(30,109,207),(12,133,193),(11,122,183),(21,87,101),(26,37,67),(33,75,293),(32,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,16,3),(3,2,43),(22,192,121),(5,136,15),(20,38,71),(31,262,79),(17,24,20),(6,5,97),(4,75,173),(10,28,70),(9,266,22),(29,137,257),(30,111,216),(12,17,110),(11,182,67),(21,208,228),(25,48,29),(33,79,299),(32,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,46,6),(22,11,173),(5,99,207),(20,169,209),(31,118,230),(18,41,36),(6,190,80),(4,30,136),(10,236,4),(9,36,79),(29,200,23),(30,172,275),(12,136,39),(11,36,149),(21,146,165),(24,10,58),(33,12,246),(32,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,20,5),(3,26,28),(22,27,198),(5,187,90),(20,126,163),(31,195,14),(19,34,33),(6,175,67),(4,7,122),(10,56,113),(9,59,109),(29,88,199),(30,51,169),(12,198,103),(11,175,84),(21,105,136),(25,30,9),(33,147,49),(32,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,20,5),(3,72,28),(22,157,138),(5,62,194),(20,149,198),(31,236,64),(16,70,69),(7,87,41),(8,3,73),(10,112,168),(9,248,21),(29,273,93),(30,226,52),(13,67,29),(14,87,47),(21,145,170),(23,9,4),(33,174,67),(32,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,8,21),(3,35,71),(22,186,184),(5,28,169),(20,64,111),(31,94,213),(15,14,17),(7,69,26),(8,93,54),(10,30,99),(9,17,78),(29,30,147),(30,278,118),(13,26,89),(14,20,85),(21,67,102),(28,18,17),(33,101,3),(32,0,104),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_10 : checkRows orbitTable [1859571, 1864926, 1868706, 1869021, 1874691, 1878156, 1882251, 1883826, 1889811, 1906506, 1916271] [
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,32,36),(22,91,92),(5,115,40),(20,162,213),(31,201,30),(18,5,8),(6,112,42),(4,131,64),(10,199,253),(9,156,224),(29,207,31),(30,174,283),(12,25,161),(11,101,29),(21,258,291),(26,13,14),(33,17,248),(32,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,12,1),(3,60,58),(22,22,51),(5,82,29),(20,144,204),(31,31,149),(16,22,31),(7,45,14),(8,57,32),(10,63,137),(9,95,163),(29,281,101),(30,227,60),(13,6,85),(14,17,93),(21,257,299),(28,2,9),(33,178,77),(32,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,0,17),(3,21,20),(22,53,104),(5,41,7),(20,55,115),(31,188,15),(15,42,52),(7,24,6),(8,38,14),(10,274,69),(9,145,221),(29,43,165),(30,284,126),(13,70,51),(14,49,29),(21,193,229),(27,8,13),(33,104,9),(32,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,10,11),(3,18,65),(22,158,209),(5,132,95),(20,155,3),(31,307,130),(18,32,42),(6,38,218),(4,22,208),(10,152,227),(9,10,86),(29,218,46),(30,177,290),(12,114,76),(11,161,125),(21,86,131),(25,33,47),(33,23,254),(32,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,42,51),(22,204,77),(5,183,164),(20,23,89),(31,232,71),(17,47,61),(6,211,189),(4,180,157),(10,185,268),(9,88,176),(29,161,301),(30,121,239),(12,84,65),(11,155,141),(21,275,25),(25,0,36),(33,86,314),(32,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,8,51),(22,123,12),(5,59,53),(20,49,121),(31,282,114),(15,4,25),(7,0,97),(8,91,90),(10,230,34),(9,279,84),(29,47,175),(30,285,133),(13,10,5),(14,75,69),(21,10,65),(23,39,19),(33,110,20),(32,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,12,1),(3,48,58),(22,54,171),(5,112,121),(20,65,137),(31,249,86),(16,6,29),(6,145,153),(4,87,95),(10,29,133),(9,191,7),(29,295,124),(30,233,74),(12,122,127),(11,76,87),(21,143,191),(26,68,39),(33,283,199),(32,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,32,36),(22,170,92),(5,115,130),(20,133,213),(31,210,53),(16,13,37),(7,78,88),(8,55,63),(10,261,82),(9,74,175),(29,296,128),(30,234,76),(13,99,2),(14,70,79),(21,207,259),(23,28,10),(33,182,87),(32,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,10,11),(3,53,65),(22,111,63),(5,38,75),(20,104,189),(31,266,105),(19,28,2),(6,79,120),(4,215,36),(10,174,278),(9,16,126),(29,118,256),(30,63,194),(12,149,188),(11,1,33),(21,294,55),(24,57,43),(33,160,63),(32,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,12,1),(3,48,58),(22,137,171),(5,112,205),(20,31,137),(31,260,106),(15,31,62),(7,94,27),(8,31,82),(10,106,237),(9,104,242),(29,73,216),(30,292,155),(13,46,92),(14,62,6),(21,85,161),(23,16,23),(33,117,35),(32,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,31,51),(22,107,191),(5,2,131),(20,129,27),(31,155,16),(18,52,17),(6,81,219),(4,116,37),(10,219,89),(9,101,253),(29,264,110),(30,185,38),(12,164,78),(11,44,170),(21,104,185),(26,0,32),(33,32,278),(32,0,115),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_11 : checkRows orbitTable [1925721, 1954071, 1959741, 1972656, 1972971, 1986201, 1988091, 1991556, 2001006, 2003211, 2006991] [
  [(0,0,0),(0,0,1),(1,0,7),(2,6,9),(3,17,78),(22,178,105),(5,17,179),(20,124,30),(31,254,115),(18,12,60),(6,10,169),(4,11,179),(10,180,57),(9,230,114),(29,269,122),(30,187,48),(12,48,203),(11,105,56),(21,222,8),(25,12,59),(33,36,285),(32,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,57,6),(22,190,56),(5,64,116),(20,108,48),(31,226,107),(18,37,30),(6,212,43),(4,108,159),(10,43,256),(9,60,270),(29,294,160),(30,192,73),(12,117,167),(11,80,131),(21,292,112),(25,45,70),(33,47,297),(32,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,8,21),(3,0,71),(22,26,125),(5,120,190),(20,194,140),(31,162,44),(17,52,48),(6,166,19),(4,49,110),(10,79,14),(9,134,73),(29,238,109),(30,143,9),(12,88,155),(11,72,144),(21,190,2),(25,25,56),(33,113,48),(32,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,0,17),(3,33,20),(22,21,187),(5,13,128),(20,214,181),(31,0,185),(15,40,45),(7,40,98),(8,81,26),(10,86,36),(9,173,129),(29,123,11),(30,16,201),(13,61,8),(14,64,22),(21,48,176),(28,0,29),(33,139,74),(32,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,10,11),(3,30,65),(22,129,96),(5,103,4),(20,93,63),(31,116,305),(18,29,34),(6,53,171),(4,107,6),(10,243,205),(9,43,276),(29,2,186),(30,197,91),(12,94,1),(11,197,103),(21,239,70),(26,59,49),(33,54,307),(32,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,12,1),(3,60,58),(22,22,51),(5,82,29),(20,4,204),(31,68,259),(16,1,18),(6,167,111),(4,170,113),(10,126,108),(9,216,194),(29,80,272),(30,251,160),(12,100,51),(11,118,66),(21,290,139),(24,29,40),(33,309,257),(32,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,6,9),(3,40,78),(22,40,80),(5,170,126),(20,174,156),(31,139,38),(17,10,22),(6,150,99),(4,143,101),(10,231,214),(9,249,226),(29,261,144),(30,148,36),(12,158,115),(11,45,3),(21,255,98),(25,50,63),(33,121,60),(32,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,6,9),(3,5,78),(22,169,14),(5,42,12),(20,205,193),(31,186,84),(15,34,50),(7,72,55),(8,76,56),(10,1,269),(9,149,135),(29,136,34),(30,20,215),(13,48,35),(14,26,9),(21,289,142),(23,24,36),(33,145,85),(32,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,20,5),(3,72,28),(22,34,138),(5,62,61),(20,199,198),(31,280,177),(15,63,21),(7,29,28),(8,19,18),(10,240,239),(9,2,1),(29,143,51),(30,23,225),(13,94,93),(14,54,53),(21,121,265),(28,19,34),(33,149,91),(32,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,2,7),(3,52,14),(22,153,66),(5,27,32),(20,32,33),(31,170,74),(19,6,20),(6,29,37),(4,194,198),(10,222,224),(9,172,178),(29,205,108),(30,96,279),(12,18,28),(11,102,109),(21,274,135),(24,33,4),(33,194,136),(32,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,12,1),(3,13,58),(22,182,110),(5,204,10),(20,161,170),(31,24,225),(17,6,29),(6,215,21),(4,139,164),(10,150,158),(9,225,236),(29,277,172),(30,154,57),(12,137,157),(11,166,186),(21,205,62),(26,63,44),(33,127,71),(32,0,126),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_12 : checkRows orbitTable [2016441, 2029356, 2035341, 2044476, 2044791, 2048256, 2048571, 2053926, 2057706, 2058021, 2067156] [
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,79,6),(22,50,23),(5,8,58),(20,154,176),(31,121,25),(17,33,64),(6,137,192),(4,34,88),(10,107,125),(9,76,100),(29,285,185),(30,156,66),(12,26,72),(11,17,71),(21,34,194),(25,1,72),(33,129,82),(32,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,32,36),(22,47,92),(5,115,1),(20,182,213),(31,257,171),(15,24,59),(7,19,79),(8,74,11),(10,115,157),(9,112,151),(29,170,91),(30,34,243),(13,30,75),(14,42,88),(21,189,64),(28,30,1),(33,158,109),(32,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,10,11),(3,53,65),(22,196,63),(5,38,160),(20,143,189),(31,3,220),(17,26,5),(6,201,100),(4,27,145),(10,20,75),(9,57,107),(29,303,208),(30,161,83),(12,2,118),(11,145,51),(21,273,159),(26,24,52),(33,135,89),(32,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,42,51),(22,160,77),(5,183,125),(20,35,89),(31,285,200),(16,71,45),(7,73,42),(8,92,59),(10,103,169),(9,45,106),(29,121,49),(30,268,200),(13,59,33),(14,65,39),(21,204,91),(27,10,2),(33,227,189),(32,0,130),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,2,7),(3,39,14),(22,64,179),(5,54,211),(20,139,195),(31,95,18),(17,56,36),(6,124,58),(4,128,73),(10,257,39),(9,183,256),(29,1,225),(30,165,89),(12,91,37),(11,199,147),(21,100,278),(25,39,79),(33,138,96),(32,0,131),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,2,7),(3,4,14),(22,188,120),(5,150,102),(20,166,7),(31,135,70),(15,15,64),(7,59,30),(8,71,45),(10,26,102),(9,90,160),(29,182,113),(30,42,254),(13,15,95),(14,0,74),(21,141,24),(23,18,43),(33,162,120),(32,0,132),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,12,1),(3,1,58),(22,95,20),(5,20,189),(20,47,109),(31,253,178),(18,6,58),(6,87,44),(4,90,43),(10,190,258),(9,237,30),(29,71,299),(30,217,152),(12,7,172),(11,58,15),(21,33,217),(24,62,42),(33,70,31),(32,0,133),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,6,9),(3,29,78),(22,24,195),(5,202,174),(20,29,94),(31,80,4),(16,23,5),(7,31,17),(8,35,20),(10,55,142),(9,165,255),(29,130,61),(30,274,205),(13,100,88),(14,98,82),(21,32,221),(23,0,37),(33,231,193),(32,0,134),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,16,3),(3,70,43),(22,57,36),(5,163,152),(20,159,11),(31,227,157),(15,43,35),(7,15,8),(8,12,4),(10,267,74),(9,218,28),(29,195,127),(30,45,264),(13,63,54),(14,27,23),(21,254,160),(28,10,4),(33,166,126),(32,0,135),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,69,6),(22,161,140),(5,37,25),(20,40,112),(31,45,276),(18,33,22),(6,16,1),(4,199,185),(10,143,228),(9,82,171),(29,78,5),(30,219,159),(12,95,83),(11,121,106),(21,157,49),(26,1,69),(33,78,37),(32,0,136),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,8,21),(3,59,71),(22,127,156),(5,181,201),(20,153,17),(31,21,263),(15,5,2),(7,90,100),(8,67,77),(10,223,37),(9,70,168),(29,198,134),(30,49,273),(13,1,12),(14,57,63),(21,81,281),(27,5,7),(33,172,133),(32,0,137),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_13 : checkRows orbitTable [2067471, 2071251, 2073141, 2076606, 2080701, 2082276, 2082591, 2088261, 2101491, 2104956, 2123856] [
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,55,36),(22,25,59),(5,49,73),(20,36,120),(31,134,78),(18,68,63),(6,154,177),(4,83,103),(10,101,207),(9,211,42),(29,86,20),(30,223,168),(12,192,5),(11,177,196),(21,272,183),(25,14,31),(33,81,45),(32,0,138),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,6,9),(3,17,78),(22,58,105),(5,17,46),(20,168,30),(31,298,228),(16,7,2),(6,127,159),(4,40,76),(10,25,136),(9,271,94),(29,142,87),(30,277,222),(12,104,135),(11,35,69),(21,203,118),(24,45,59),(33,14,301),(32,0,139),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,0,17),(3,77,20),(22,76,130),(5,108,148),(20,123,212),(31,76,12),(17,16,14),(6,106,149),(4,14,62),(10,130,242),(9,13,124),(29,29,271),(30,173,115),(12,165,201),(11,171,6),(21,171,80),(25,66,11),(33,148,115),(32,0,140),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,0,17),(3,45,20),(22,201,75),(5,199,36),(20,148,21),(31,117,62),(15,37,38),(7,51,80),(8,10,39),(10,184,15),(9,201,40),(29,206,145),(30,53,281),(13,50,76),(14,86,10),(21,202,120),(23,34,5),(33,177,137),(32,0,141),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,20,5),(3,3,28),(22,128,17),(5,34,104),(20,160,37),(31,88,28),(16,44,53),(6,45,116),(4,142,213),(10,266,109),(9,117,241),(29,148,97),(30,280,230),(12,197,53),(11,94,162),(21,31,241),(26,56,15),(33,19,306),(32,0,142),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,69,6),(22,39,140),(5,37,110),(20,16,112),(31,55,301),(16,55,61),(7,20,64),(8,89,13),(10,212,53),(9,280,123),(29,149,99),(30,282,231),(13,40,72),(14,81,18),(21,99,13),(23,20,41),(33,243,209),(32,0,143),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,66,51),(22,141,46),(5,124,198),(20,118,216),(31,159,113),(17,40,44),(6,33,103),(4,119,203),(10,88,216),(9,142,273),(29,36,284),(30,176,123),(12,49,121),(11,23,95),(21,288,210),(24,1,35),(33,151,118),(32,0,144),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,9,36),(22,185,116),(5,176,52),(20,206,86),(31,101,48),(19,7,14),(6,204,72),(4,60,149),(10,120,250),(9,217,75),(29,283,224),(30,120,65),(12,22,111),(11,19,112),(21,188,114),(24,47,24),(33,220,192),(32,0,145),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,20,5),(3,38,28),(22,88,83),(5,156,84),(20,107,10),(31,49,5),(17,35,54),(6,89,25),(4,114,47),(10,3,162),(9,121,278),(29,56,4),(30,179,139),(12,29,162),(11,150,73),(21,237,173),(25,26,24),(33,157,131),(32,0,146),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,20,5),(3,3,28),(22,3,17),(5,34,186),(20,131,37),(31,91,50),(15,60,10),(7,43,9),(8,60,28),(10,49,215),(9,32,188),(29,236,190),(30,62,8),(13,83,56),(14,68,44),(21,271,211),(23,6,11),(33,185,156),(32,0,147),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,4,19),(3,57,6),(22,146,56),(5,64,70),(20,122,48),(31,278,246),(15,55,19),(7,76,81),(8,58,61),(10,247,160),(9,5,196),(29,250,213),(30,68,25),(13,74,79),(14,31,34),(21,220,174),(27,0,11),(33,187,171),(32,0,148),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_14 : checkRows orbitTable [2127951, 2133306, 2135511, 2144961, 2148741, 2171421, 2177091] [
  [(0,0,0),(0,0,1),(1,1,7),(2,2,7),(3,16,14),(22,82,1),(5,117,139),(20,132,68),(31,248,212),(16,65,25),(6,91,117),(4,23,50),(10,48,246),(9,203,119),(29,192,159),(30,0,263),(12,38,55),(11,189,2),(21,45,301),(24,30,9),(33,29,16),(32,0,149),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,44,36),(22,13,175),(5,86,123),(20,116,54),(31,73,42),(15,18,54),(7,36,57),(8,1,23),(10,209,128),(9,136,61),(29,260,227),(30,71,35),(13,17,38),(14,60,76),(21,44,1),(23,26,15),(33,191,179),(32,0,150),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,0,17),(3,21,20),(22,136,104),(5,41,92),(20,172,115),(31,264,231),(19,17,1),(6,35,75),(4,152,206),(10,193,117),(9,31,238),(29,19,298),(30,131,103),(12,62,113),(11,114,160),(21,201,167),(25,32,13),(33,235,219),(32,0,151),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,14,13),(3,8,51),(22,210,12),(5,59,142),(20,167,121),(31,56,33),(19,32,23),(6,173,41),(4,45,121),(10,147,85),(9,154,103),(29,28,3),(30,135,113),(12,159,33),(11,172,41),(21,30,293),(24,34,37),(33,239,223),(32,0,152),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,2,7),(3,52,14),(22,29,66),(5,27,119),(20,75,33),(31,204,191),(17,53,31),(6,143,26),(4,217,94),(10,72,16),(9,208,153),(29,94,74),(30,188,175),(12,67,166),(11,31,124),(21,253,224),(26,65,4),(33,176,161),(32,0,153),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,15),(3,67,36),(22,207,143),(5,24,197),(20,197,185),(31,252,247),(18,64,56),(6,176,133),(4,167,123),(10,199,179),(9,244,224),(29,169,158),(30,245,241),(12,175,131),(11,12,178),(21,140,128),(26,50,27),(33,111,105),(32,0,157),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,0,17),(3,10,20),(22,44,10),(5,76,51),(20,61,50),(31,187,182),(17,11,7),(6,130,105),(4,99,80),(10,225,217),(9,46,35),(29,114,107),(30,195,191),(12,141,124),(11,7,191),(21,27,21),(26,26,10),(33,184,180),(32,0,159),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (forall_append (checkRows_sound orbitTable_ok rowChunk_4) (forall_append (checkRows_sound orbitTable_ok rowChunk_5) (forall_append (checkRows_sound orbitTable_ok rowChunk_6) (forall_append (checkRows_sound orbitTable_ok rowChunk_7) (forall_append (checkRows_sound orbitTable_ok rowChunk_8) (forall_append (checkRows_sound orbitTable_ok rowChunk_9) (forall_append (checkRows_sound orbitTable_ok rowChunk_10) (forall_append (checkRows_sound orbitTable_ok rowChunk_11) (forall_append (checkRows_sound orbitTable_ok rowChunk_12) (forall_append (checkRows_sound orbitTable_ok rowChunk_13) (checkRows_sound orbitTable_ok rowChunk_14))))))))))))))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 :=
  A249609OrbitProof.all_rows
