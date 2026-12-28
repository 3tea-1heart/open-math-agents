import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- Binary long-division shared-orbit parity certificate for column 22 (103 rows, 36 orbits). -/
-- Credit: @para1lel (shared-orbit certificate for the sibling step, PR #390873)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fca6ba2ca185e2bc2c5d1bf159ade2ff9100b0fb/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.lean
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
  | r :: rs, ws :: wss => checkRow orbs (3240 * r + 545 - 90) ws && checkRows orbs rs wss
  | _, _ => false

private theorem checkRows_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)}, checkRows orbs rs wss = true →
      ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0
  | [], [], _, _, hr => by cases hr
  | r0 :: rs, ws :: wss, h, r, hr => by
    simp only [checkRows, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have h1 := checkRow_sound horbs h.1
      rwa [show 3240 * r + 545 - 90 + 90 = 3240 * r + 545 by omega] at h1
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
private def orb2 : Orbit := (10082827755, 125977916, [
  (6935,557812378,0), (7560,1042598621,1), (14495,9724019428,1), (15120,1959219326,0), (22055,8807398723,1), (22680,2875840031,0),
  (29615,7890778018,1), (30240,3792460736,0), (37175,6974157313,0), (37800,4709081441,0), (44735,6057536608,1), (45360,5625702146,0),
  (52295,5140915903,1), (52920,6542322851,1), (59855,4224295198,0), (60480,7458943556,0), (67415,3307674493,1), (68040,8375564261,1),
  (74975,2391053788,1), (75600,9292184966,1), (82535,1474433083,0), (83160,125977916,0)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (1058696914275, 2713778684, [
  (6935,694660540837,1), (68040,648931375709,1), (90720,511438269959,1), (136080,236452058459,0), (158760,98958952709,1), (165695,598415366812,1),
  (249480,607683443984,0), (272160,470190338234,0), (294840,332697232484,1), (317520,195204126734,1), (324455,502170192787,0), (340200,57711020984,0),
  (385560,841421723759,0), (408240,703928618009,0), (453600,428942406509,1), (476280,291449300759,1), (483215,405925018762,0), (498960,153956195009,0),
  (544320,937666897784,0), (567000,800173792034,1), (589680,662680686284,1), (635040,387694474784,0), (641975,309679844737,1), (657720,250201369034,1),
  (680400,112708263284,0), (725760,896418966059,0), (748440,758925860309,1), (771120,621432754559,0), (793800,483939648809,1), (800735,213434670712,0),
  (816480,346446543059,0), (884520,992664140084,0), (907200,855171034334,0), (929880,717677928584,1), (952560,580184822834,1), (959495,117189496687,1),
  (975240,442691717084,1), (997920,305198611334,0), (1020600,167705505584,0), (1043280,30212399834,0), (1065960,951416208359,0), (1088640,813923102609,1),
  (1111320,676429996859,0), (1118255,20944322662,1), (1134000,538936891109,0), (1179360,263950679609,0), (1202040,126457573859,1), (1224720,1047661382384,1),
  (1247400,910168276634,1), (1270080,772675170884,0), (1277015,983396062912,0), (1292760,635182065134,1), (1338120,360195853634,0), (1360800,222702747884,0),
  (1383480,85209642134,1), (1406160,1006413450659,1), (1428840,868920344909,1), (1435775,887150888887,0), (1474200,593934133409,1), (1496880,456441027659,1),
  (1519560,318947921909,0), (1542240,181454816159,0), (1564920,43961710409,1), (1587600,965165518934,1), (1594535,790905714862,0), (1632960,690179307434,0),
  (1655640,552686201684,0), (1678320,415193095934,1), (1723680,140206884434,0), (1746360,2713778684,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (1077858849375, 8083058824, [
  (1050215,291210221957,1), (1560515,792344596082,1), (1701000,82739948824,1), (2551500,120068393824,0), (3601715,641164393832,1), (4252500,194725283824,1),
  (5642915,489984191582,1), (7654500,344039063824,0), (8704715,263213888207,0), (9355500,418695953824,1), (9725315,187623787082,0), (10745915,112033685957,1),
  (11907000,530681288824,0), (13297415,461987857832,1), (14318015,386397756707,1), (14458500,642666623824,1), (14828315,887532130832,0), (19561500,866637293824,1),
  (19931315,509581625207,1), (21462215,935125898207,0), (22113000,978622628824,1), (22482815,859535797082,1), (22963500,1015951073824,1), (23503415,783945695957,0),
  (24664500,12749114449,0), (28606415,405995190332,1), (29767500,236719784449,0), (32319000,348705119449,1), (33709415,28044684707,1), (34219715,529179058832,0),
  (35721000,498018899449,1), (37281515,302408755457,1), (37422000,572675789449,1), (37791815,803543129582,0), (39973500,684661124449,0), (40343315,75638452082,1),
  (40824000,721989569449,0), (41363915,48350957,1), (44425715,851136896957,1), (44936015,274412421707,0), (45927000,945960239449,0), (47628000,1020617129449,1),
  (49528715,473186391332,1), (50179500,54743615074,1), (55282500,278714285074,0), (55652315,19645784582,0), (56133000,316042730074,0), (60755315,719554128332,0),
  (61775915,643964027207,1), (62937000,614670290074,1), (65488500,726655625074,0), (65858315,341603622707,1), (68040000,838640960074,0), (68409815,691557794582,1),
  (70591500,950626295074,1), (71442000,987954740074,0), (73143000,1062611630074,1), (73512815,313607288957,1), (74533415,238017187832,0), (77595215,11246884457,0),
  (78615815,1013515632707,0), (79096500,246051895699,0), (80657015,862335430457,1), (83349000,432694120699,0), (83718815,635565127082,1), (84739415,559975025957,1),
  (85760015,484384924832,1), (85900500,544679455699,0), (86751000,582007900699,0), (91003500,768650125699,1), (91373315,607568793332,1), (94945415,881932864082,1),
  (95455715,305208388832,0), (96106500,992620795699,1), (96476315,229618287707,1), (96957000,1029949240699,0), (97496915,154028186582,0), (98517515,78438085457,0),
  (98658000,26747281324,1), (101209500,138732616324,0), (102599915,853936530332,0), (104611500,288046396324,0), (106172015,50441751707,0), (106312500,362703286324,0),
  (107702915,475986024707,1), (108864000,474688621324,0), (110254415,825940196582,1), (111415500,586673956324,1), (113316215,599169893207,0), (113967000,698659291324,0),
  (114336815,523579792082,1), (116518500,810644626324,1), (117369000,847973071324,0), (119070000,922629961324,0), (121481015,1072307933582,0), (121621500,1034615296324,0),
  (123011915,419993357207,1), (123522215,921127731332,0), (124173000,68741781949,1), (125563415,769947529082,0), (126724500,180727116949,1), (127094315,117632952707,0),
  (127575000,218055561949,0), (131176715,893131397582,1), (136279715,515180891957,0), (136930500,628668456949,1), (138320915,364000689707,0), (139341515,288410588582,1),
  (139482000,740653791949,1), (140332500,777982236949,1), (141382715,137230386332,1), (142033500,852639126949,1), (142403315,61640285207,1), (142884000,889967571949,0),
  (143423915,1063909033457,1), (144585000,964624461949,1), (145435500,1001952906949,1), (146485715,837138730082,1), (147136500,1076609796949,1), (148526915,685958527832,0),
  (149037215,109234052582,1), (149688000,110736282574,0), (150538500,148064727574,1), (154791000,334706952574,0), (157202015,582372092957,0), (157342500,446692287574,1),
  (158193000,484020732574,0), (159243215,431191890707,1), (160263815,355601789582,1), (160744500,596006067574,1), (161284415,280011688457,0), (162445500,670662957574,0),
  (164346215,53241385082,1), (164997000,782648292574,0), (165847500,819976737574,1), (166387415,979920032207,0), (166897715,403195556957,0), (167408015,904329931082,0),
  (170100000,1006618962574,0), (170950500,1043947407574,1), (172000715,25245051332,0), (172651500,40745448199,0), (174041915,951923698457,1), (175062515,876333597332,0),
  (175203000,152730783199,1), (177754500,264716118199,0), (178124315,649563293957,1), (179144915,573973192832,0), (180306000,376701453199,0), (182206715,347202889457,1),
  (184247915,196022687207,0), (185268515,120432586082,0), (187309715,1047111233207,1), (188330315,971521132082,1), (188811000,749985903199,0), (189350915,895931030957,0),
  (189861215,319206555707,1), (190371515,820340929832,0), (190512000,824642793199,1), (191902415,168026353457,0), (192412715,669160727582,1), (193063500,936628128199,1),
  (195615000,1048613463199,0), (195984815,943524798332,1), (196465500,8083058824,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1077858849375, 13595041883, [
  (2240915,543496786894,1), (3742200,650045029133,0), (4592700,892679921633,0), (6323315,302728316644,0), (7144200,542725749758,1), (8164800,618315850883,0),
  (13977815,120752147269,0), (14147915,380184840019,0), (14998415,599489454394,1), (15479100,980401767383,1), (17860500,797492386883,0), (19561500,204903322508,0),
  (23163215,117952513894,0), (23333315,377385206644,1), (24664500,582853828133,0), (26395115,735738278644,0), (27585815,396049429144,0), (27726300,809624131508,1),
  (29087100,551124649883,1), (30307415,235537115644,1), (30987815,195409037269,1), (32319000,610850161883,0), (33679800,352350680258,0), (39322715,1051163638894,1),
  (40483800,137712121508,1), (42724715,850523247019,1), (45276215,430578240769,0), (45956615,390450162394,1), (46267200,925342311008,1), (47657615,829059391144,0),
  (48818700,575388139133,0), (49868915,968107848769,0), (50719415,109553613769,1), (51540300,58389175883,0), (52050600,635113651133,0), (56983500,102250098758,1),
  (57863615,227138215519,1), (58344300,921609466508,0), (58884215,705875522644,1), (59024700,253430301008,1), (62286215,505235130769,1), (62456315,764667823519,1),
  (62596800,1056925079633,1), (66679200,281426634758,0), (66708815,783332046019,0), (67189500,858151110008,0), (68210100,933741211133,0), (69911100,341152146758,0),
  (70621115,283130883019,1), (72662315,162746647894,0), (73682915,641483955019,1), (75043715,561227798269,0), (76545000,293558379383,0), (78445715,360587406394,0),
  (80457300,762963575258,1), (83378615,339123550519,1), (84399215,817860857644,0), (85419815,218739315394,0), (86921100,882414599258,0), (87601500,214235433758,1),
  (88821815,18098923519,0), (89302500,699505218758,0), (90182615,1015701616144,1), (93895200,500731249133,0), (94405500,1077455724383,0), (94605215,215939682019,0),
  (96446700,150777077258,0), (98828100,1045726546133,1), (100359000,620182273133,1), (101579315,74091591019,1), (102429815,293396205394,0), (103420800,846952576508,0),
  (104781600,588453094883,0), (105831815,92755813519,1), (107163000,405543714383,0), (108383315,750669656644,0), (109403915,151548114394,0), (111755700,206769744758,1),
  (112635815,769333879144,1), (112776300,282359845883,1), (113967000,190905155633,1), (115327800,1010264523383,1), (116207915,828126180019,1), (116688600,751765041758,1),
  (116718215,528565408894,1), (118389600,159175977383,1), (119609915,627485788144,0), (120970715,547229631394,1), (121140815,806662324144,0), (121281300,552991072133,1),
  (125903615,525765775519,1), (126724500,596851995008,1), (129305615,325125383644,1), (132337800,473668126508,0), (133728215,603222298894,1), (134889300,123713954633,1),
  (135259115,782398834894,1), (137130215,402581907019,0), (138121200,183439466633,1), (140021915,501502286269,0), (141552815,680678822269,0), (143904600,971069656133,0),
  (144954815,480038430394,0), (146286000,788160275633,0), (147646800,529660794008,1), (148356815,279398038519,1), (150198300,179706622133,1), (151418615,637751110519,0),
  (151758815,78757646644,1), (151928915,338190339394,1), (153430200,239432134133,1), (154791000,1058791501883,1), (155841215,915848025769,1), (156691715,57293790769,0),
  (159043500,116248265633,1), (164176115,693743778019,0), (165026615,913048392394,0), (166187700,645378973508,0), (169759800,371014902758,0), (170980115,292462994269,0),
  (171290700,1023329479133,1), (171801000,522195105008,0), (172681115,731072223019,1), (174352500,172240933133,1), (174892415,870120680644,1), (175373100,247831034258,0),
  (176593415,230871060019,1), (179825315,848656824769,0), (180675815,1067961439144,0), (183708000,685507051883,1), (184048200,351417469133,1), (184077815,867321047269,1),
  (187110000,578187772508,1), (188130600,653777873633,0), (188330315,885985269769,1), (189661500,228233600633,0), (190682100,303823701758,1), (191051915,725472956269,0),
  (192213000,956138278133,0), (192412715,645216799519,0), (193233600,1031728379258,0), (196465500,13595041883,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 24963928534, [
  (850500,706208049784,1), (2381400,423445078909,0), (3091415,112501973237,1), (4932900,311459743909,1), (5472815,360736132487,1), (7173815,846005917487,0),
  (11056500,258266709784,1), (11907000,939510831034,1), (12276815,146097573737,1), (14968800,373984889284,0), (15338615,157296107237,1), (16669800,658614282409,0),
  (16699415,761083705112,0), (18200700,375851311534,0), (19931315,174093907487,1), (21292115,777881505362,1), (21602700,945110097784,1), (24324300,322658277409,1),
  (26195400,96821185159,1), (28096115,563242946612,0), (28576800,495302335534,1), (29257200,609154092784,1), (33879515,704157826487,0), (36231300,159346330534,1),
  (36431015,354203654612,0), (38272500,500901602284,0), (38612700,557827480909,1), (39152615,483920000987,0), (39633300,728605116784,1), (39662915,845072706362,0),
  (40653900,899382752659,0), (42525000,673545660409,0), (44595815,743352693737,0), (45076500,561560325409,0), (45416700,618486204034,1), (45956615,269281442237,1),
  (46637015,32245816487,0), (46777500,846189718534,1), (50209115,404597055362,1), (53581500,906848441659,1), (54291515,60242150237,0), (54432000,510233713534,1),
  (54801815,421394855612,1), (55822415,65841416987,0), (55962900,227470742659,0), (57523415,551111201987,1), (62086500,174277708534,0), (64157315,934660974362,1),
  (65318400,176144130784,1), (68069615,110635550987,1), (70251300,462639946159,1), (71782200,179876975284,1), (72632700,861121096534,0), (74533415,14514805112,1),
  (75213815,855338028737,1), (75354300,238669276159,1), (76034700,352521033409,0), (76914815,262748964362,0), (79776900,978705698284,1), (81507515,279546764612,1),
  (82017815,640699469987,1), (82158300,299327999284,0), (84059015,1007451442112,1), (86440415,177826751987,0), (87971315,183426018737,1), (91033115,194624552237,0),
  (91854000,304927266034,1), (92393915,798412150112,0), (94235400,703408416409,1), (94775315,1046646309362,0), (96106500,477571324159,1), (98487900,876052474534,0),
  (99368015,1063444109612,0), (100388615,707890670987,0), (101579315,832007750612,0), (101889900,367452411409,1), (102940115,357936499112,0), (104300915,961724096987,1),
  (106001915,369135032612,1), (107163000,710874105409,1), (108893615,978521897237,1), (111245400,316125799534,1), (114336815,160095740612,1), (115497900,488769857659,0),
  (115668000,1056162221659,1), (118559700,1001102765284,0), (119950115,899198951612,0), (121961700,492502702159,1), (122501615,549244779737,0), (125363700,1061761488409,0),
  (125533800,551295003034,0), (125733515,1040113831487,1), (126214200,665146760284,1), (128935800,42694939909,1), (131487300,1008568454284,0), (131516915,103169861987,1),
  (133898315,351404021237,0), (134719200,1010434876534,1), (135259115,955191619112,0), (137810615,605237447237,0), (138631500,48294206659,1), (141042515,18247649612,0),
  (142403315,622035247487,1), (142884000,220938264784,1), (145435500,108952929784,0), (145775700,165878808409,1), (146655815,757350860612,1), (147136500,393582322909,1),
  (151389000,566226381034,1), (152069400,680078138284,1), (153800015,424194488987,0), (157372115,796545727862,0), (158903015,802144994612,1), (159043500,230270376034,1),
  (159413315,85438850612,1), (161595000,118285041034,1), (161964815,813343528112,0), (162985415,457790089487,1), (163125900,913380919534,0), (164486700,63225584659,1),
  (167208300,518632613659,1), (171320315,248750797487,1), (171660515,130232984612,0), (172481400,862054307659,1), (174722315,141431518112,0), (175543200,296528365909,1),
  (175742915,863736928862,1), (177273815,869336195612,1), (177414300,70691273659,1), (178294415,513782756987,1), (179115300,355320666784,1), (179795700,469172424034,0),
  (179825315,519382023737,0), (180845915,163828585112,1), (184077815,654697636862,1), (187820015,428860544612,0), (187960500,757534661659,1), (188670515,671495437112,0),
  (191222015,321541265237,0), (192213000,930178719784,1), (192242615,1043846675987,1), (196465500,24963928534,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1077858849375, 56485726534, [
  (369815,129196083362,1), (5472815,507146588987,1), (5642915,986817107237,0), (24834600,978498318034,0), (25034315,698454869612,1), (28236600,469898254909,1),
  (30987815,241181418362,0), (32008415,963486829112,1), (32858915,128262872237,0), (41844600,591215701159,1), (43375500,308452730284,1), (44226000,989696851534,1),
  (51880500,653740846534,0), (54432000,541755511534,1), (54971915,1047475830362,0), (59904815,945755817737,0), (62937000,887043627784,0), (63306815,838436538362,1),
  (67359600,549221200534,1), (70280915,25609648487,1), (72832415,753514325987,1), (75383915,403560154112,1), (75864600,894509316784,1), (77395500,611746345909,0),
  (78416100,782523981784,1), (79636415,538875767237,0), (81167315,544475033987,0), (82187915,188921595362,1), (82868315,1029744818987,1), (84369600,161938583659,0),
  (89302500,448434399034,1), (91173600,222597306784,1), (94575600,791856093034,1), (94775315,115197916487,1), (97326815,843102593987,0), (97496915,244914262862,1),
  (97807500,793722515284,1), (98658000,397107787159,1), (103280315,385829142737,0), (104611500,854381238409,1), (110254415,650861102237,1), (114336815,306506197112,1),
  (117539100,861846927409,0), (120941100,353246864284,1), (121310915,571538156612,1), (124343100,922505650534,1), (125193600,525890922409,0), (130977000,415772009659,0),
  (139171415,277576652237,0), (149007600,199267028659,1), (149207315,553807145237,1), (150538500,994362907159,1), (151389000,597748179034,1), (157882415,226250040362,1),
  (162134915,361565653487,0), (164516315,609799812737,1), (167067815,259845640862,1), (167718600,96613804909,0), (171120600,665872591159,0), (184077815,801108093362,0),
  (184247915,202919762237,1), (184558500,219797673409,1), (188811000,392441731534,0), (196465500,56485726534,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 89081452883, [
  (3402000,1059621022883,1), (5813015,215421231394,1), (10065515,234085453894,0), (10376100,677937672758,1), (10405715,752950839394,0), (12927600,327983500883,0),
  (15479100,1055888178383,0), (19731600,113344942133,0), (21262500,765659518508,0), (21462215,370334278144,1), (22283100,841249619633,1), (22963500,173070454133,0),
  (24864215,169693886269,1), (28776515,747351572644,0), (33879515,985320409519,0), (34870500,336382401008,1), (36431015,565375403269,1), (37422000,1064287078508,1),
  (37592100,897242287133,1), (43375500,607013627258,1), (49528715,62374606894,1), (50349600,225330277133,1), (52080215,720288450019,1), (54432000,527690681633,1),
  (55992515,220087287019,0), (61406100,146007331508,1), (61435715,976921509394,0), (65688215,995585731894,0), (68750015,276079954519,0), (69090215,794945340019,1),
  (69600515,495384568894,1), (79266600,929904676508,1), (85249715,650297615644,0), (89302500,774991629758,0), (97977600,878578064633,1), (101409215,505649891269,0),
  (102230100,1013893677758,0), (103620515,644698348894,0), (104611500,830984297258,0), (104811215,305009499394,0), (105321515,5448728269,1), (107163000,481030125383,1),
  (107362715,962923342519,0), (112125515,682026793894,0), (120970715,160361775019,1), (124173000,1022292577883,0), (124343100,855247786508,0), (130836515,117434063269,1),
  (135089015,136098285769,1), (136930500,350380567883,0), (140532215,892932508144,0), (142033500,728331073508,1), (142203600,561286282133,0), (143934215,692292116269,1),
  (149887715,71706718144,0), (161595000,919639354133,0), (166557515,705357072019,1), (167548500,462365902883,0), (168569100,537956004008,1), (169419600,780590896508,1),
  (191532600,621945005258,0), (192923015,1036647021394,1), (193773515,178092786394,1), (196465500,89081452883,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 1011457861, [
  (2921315,962060054498,1), (7144200,2725054731736,1), (14288400,2215521457486,0), (15168515,819278752373,1), (17860500,1960754820361,0), (20271515,2107110104873,0),
  (22312715,2622242645873,0), (25004700,1451221546111,0), (32518715,1964328802748,1), (35721000,686921634736,0), (36090815,2865810749498,0), (39293100,432154997611,1),
  (41704115,1048848689123,1), (42865200,177388360486,1), (44255615,1692764365373,1), (56502815,1549983063248,0), (57153600,2391898360111,0), (61605815,2837814415748,1),
  (67869900,1627598448736,1), (68750015,1407201761123,0), (73853015,2695033113623,0), (77425115,362938512248,1), (78586200,863298537361,1), (85730400,353765263111,1),
  (86100215,2552251811498,1), (91203215,606506615873,0), (92874600,3077808536986,0), (95285615,1636771697873,0), (107163000,2058741988486,0), (115187315,192160876373,1),
  (121451400,1039675439986,0), (124372715,2510257310873,1), (125023500,784908802861,1), (128595600,530142165736,0), (137640515,2625042279248,1), (139311900,2999418802486,1),
  (142884000,2744652165361,1), (143253815,808080218873,1), (144784715,1194429624623,0), (148356815,2095911571373,0), (148867115,2224694706623,1), (164316600,1216052342611,0),
  (168768815,780083885123,1), (173871815,2067915237623,0), (175032900,451752431236,0), (184077815,1410001394498,0), (184588115,1538784529748,1), (191222015,3212965287998,1),
  (192893400,2411495793736,1), (196835315,1396003227623,1), (214326000,882895970986,0), (217898100,628129333861,0), (227453315,2655838246373,1), (228614400,3097405970611,1),
  (231535715,452526780248,1), (232186500,2842639333486,1), (232556315,710093050748,0), (235758600,2587872696361,1), (237659315,1997924403248,0), (238169615,2126707538498,1),
  (239330700,2333106059236,0), (242762315,52179207623,0), (244803515,567311748623,0), (246474900,1823572784986,0), (248375615,1468793695373,0), (250047000,1568806147861,0),
  (253478615,2756625047873,1), (253619100,1314039510736,1), (257191200,1059272873611,0), (264335400,549739599361,0), (275051700,3019016236111,1), (284096615,782883518498,1),
  (285627515,1169232924248,1), (286137815,1298016059498,0), (289340100,1999949687611,1), (291240815,2585847411998,0), (292912200,1745183050486,1), (297874715,1026451622123,1),
  (301957115,2056716704123,0), (303628500,980883139111,1), (307200600,726116501986,0), (318797015,3072983619248,0), (319307315,3201766754498,1), (321489000,2940626501611,1),
  (335777400,1921559953111,0), (339209015,1757155932998,0), (339349500,1666793315986,0), (342921600,1412026678861,1), (344312015,3044987285498,0), (344822315,3173770420748,0),
  (357210000,392960130361,1), (360641615,698894517248,0), (364354200,3117003404236,1), (377481515,1715161432373,0), (382214700,1843170218611,1), (391259615,1958729535998,0),
  (392790515,2345078941748,1), (392931000,1078870307236,0), (394831715,2860211482748,1), (396503100,824103670111,0), (400075200,569337032986,1), (403506815,1815948233873,1),
  (410791500,3038613669736,0), (414223115,1286817525998,1), (414363600,2783847032611,0), (417935700,2529080395486,1), (418815815,2445865743248,0), (425960015,1015253088623,0),
  (428652000,1764780484111,1), (432224100,1510013846986,0), (438207215,872471786498,1), (442940400,745713935611,0), (444841115,2546652544748,1), (448413215,214557943373,1),
  (450964715,858473619623,1), (451475015,987256754873,0), (453656700,3214990572361,0), (456578015,2275088107373,1), (462191315,458126046998,0), (467945100,2195924023861,1),
  (471517200,1941157386736,1), (472397315,3033788751998,1), (482233500,1176857475361,1), (484644515,2891007449873,0), (517954500,1862767652236,0), (535815000,588934466611,1),
  (539387100,334167829486,0), (555576215,1390403960873,1), (558127715,2034319637123,0), (560819700,2039144554861,0), (567963900,1529611280611,0), (571536000,1274844643486,0),
  (573436715,2664237146498,1), (575108100,1020078006361,0), (579560315,976058221373,0), (589396500,1011457861,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 3701669239, [
  (3572100,1336327155739,1), (8024315,2682819980177,1), (9185400,2044634399614,0), (16839900,2128623400864,1), (18740615,3211950688052,1), (20412000,227672339239,1),
  (25515000,283665006739,0), (25884815,2486845643927,0), (34190100,1672283160739,1), (36741600,1700279494489,0), (39293100,1728275828239,1), (43745315,2290871307677,0),
  (52050600,1868257496989,1), (61605815,2094896971427,0), (75894215,644686883177,1), (77565600,2148220834489,0), (80117100,2176217168239,0), (94405500,1039566017989,1),
  (96446700,415247775364,0), (98487900,3024506080864,0), (101039400,3052502414614,1), (104471015,977843254802,1), (107163000,1179547686739,1), (109204200,555229444114,1),
  (109714500,1207544020489,1), (111615215,252738210677,1), (114817500,1263536687989,0), (122331515,781868918552,0), (124002900,70892870239,0), (125903615,2036104670552,0),
  (129475715,56763874427,1), (134719200,835192781614,0), (142884000,1571496359239,1), (147336215,3094366086302,0), (150908315,1115025290177,1), (152579700,1031167117864,0),
  (161624615,1644155998052,0), (168768815,919050953927,1), (175913015,193945909802,0), (181156500,1991441365489,1), (183057215,2702417413802,1), (186259500,2047434032989,1),
  (192383100,174479305114,0), (193773515,3231548121677,0), (194934600,202475638864,1), (197486100,230471972614,1), (200917715,2506443077552,0), (203609700,1591093792864,1),
  (211634015,3035573785427,1), (213305400,1050764551489,1), (221980500,2439382705489,0), (229635000,2523371706739,1), (233066615,860258653052,1), (238310100,678413312614,0),
  (240210815,135153608927,1), (249536700,2095027800364,0), (250927115,664284316802,1), (255150000,2803335044239,1), (258071315,3172755820802,1), (259232400,1554698558989,0),
  (259742700,2207013135364,1), (261783900,1582694892739,1), (262294200,2235009469114,1), (267907500,2943316712989,0), (268787615,468309980552,0), (275931815,2976781484552,0),
  (283076015,2251676440427,0), (295463700,2598961807864,0), (298525500,45696169864,0), (300936515,2055702104177,0), (308080715,1330597060052,1), (311652815,2584832812052,1),
  (313834500,213674172364,1), (318797015,1859727767927,0), (319958100,1574295992614,1), (322369115,3113963519927,1), (325061100,1630288660114,1), (329513315,2388858475802,1),
  (330674400,2338595903989,0), (336657515,1663753431677,0), (336798000,465641176114,1), (341901000,521633843614,1), (343801715,938648387552,0), (347373815,2192884139552,0),
  (354518015,1467779095427,0), (361662215,742674051302,0), (365234315,1996909803302,0), (368946900,2758540910239,0), (374049900,2814533577739,0), (375950615,2526040511177,1),
  (379522715,546699715052,0), (383094815,1800935467052,1), (393811115,2330066174927,0), (399054600,2442182338864,1), (402626700,541231277239,1), (407729700,597223944739,0),
  (408099515,879856086677,1), (410791500,1277534854864,1), (418815815,1408986794552,1), (419976900,84891037114,0), (420487200,737205613489,0), (425960015,683881750427,1),
  (429532115,1938117502427,1), (436676315,1213012458302,1), (443820515,487907414177,1), (445491900,364854374614,1), (447392615,1742143166177,1), (454536815,1017038122052,1),
  (459270000,1809465196114,1), (461681015,291933077927,0), (465393600,3170087016364,1), (467945100,3198083350114,1), (468825215,2800404581927,0), (471006900,644817712114,0),
  (479541515,95958741677,0), (486685715,2604430245677,1), (491418900,868788382114,0), (497402015,3133560953552,0), (500974115,1154220157427,0), (502645500,2285402869864,0),
  (513872100,468440809489,1), (522406715,2212481573177,1), (525098700,1885055297239,0), (525978815,233140777052,1), (543469500,2733344209864,1), (543839315,37166440802,0),
  (546021000,2761340543614,0), (550983515,2545637944802,0), (554555615,566297148677,0), (558127715,1820532900677,1), (561699815,3074768652677,0), (568474200,2360992970989,0),
  (571536000,3041303881114,0), (575988215,1624558564427,0), (583783200,2528970973489,0), (589396500,3701669239,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (3233576548125, 129996241489, [
  (2551500,157992575239,0), (5103000,185988908989,1), (7144200,2795247214489,1), (12247200,2851239881989,1), (12757500,269977910239,0), (12787115,1282692222302,0),
  (16359215,2536927974302,1), (30647615,1086717886052,1), (40313700,3159199553239,0), (66368615,694769213552,0), (78586200,345568011364,1), (84229115,498794877302,1),
  (91854000,1137864256489,1), (102089615,302820541052,1), (111755700,709520350114,1), (114817500,1389831260239,1), (123522215,1361081956802,1), (127064700,877498352614,1),
  (130126500,1557809262739,0), (137810615,3144448416677,0), (141382715,1165107620552,0), (160744500,1893765267739,0), (163296000,1921761601489,0), (177103715,773158948052,0),
  (178605000,2089739603989,0), (191392115,2556525407927,0), (193403700,1605403030114,0), (212824715,381210275552,0), (227113115,2164576735427,0), (248545715,3222838151177,0),
  (266406215,3026863814927,1), (272500200,2473289376364,0), (280694615,1576653726677,1), (284266715,2830889478677,1), (287809200,2641267378864,0), (298555115,1380679390427,0),
  (308221200,2865238048864,1), (319987715,2438940806177,1), (321489000,423957745864,0), (334246500,563939414614,0), (355708715,2046992133677,1), (391429715,1655043461177,0),
  (400585500,1291844092114,0), (405718115,204833372927,1), (423578615,8859036677,1), (427150715,1263094788677,0), (431203500,1627800097114,1), (433755000,1655796430864,0),
  (441439115,3046461248552,0), (477130500,2131734104614,0), (480732215,675171779927,1), (489377700,1619401196989,0), (509789700,1843371866989,1), (512881115,2262563903552,1),
  (514892700,1899364534489,1), (534313715,87248771177,1), (540407700,2179327871989,0), (555716700,2347305874489,1), (583783200,2655265545739,0), (589396500,129996241489,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (3233576548125, 266665558111, [
  (15338615,2464841036123,1), (42865200,443042460736,0), (44425715,104750100998,0), (53581500,2912319097486,1), (66368615,2408848368623,0), (68920115,3052764044873,1),
  (79126115,2394850201748,1), (96446700,3088696000111,0), (103110215,1980504462248,0), (107163000,2324396088736,1), (107192615,3010769544248,0), (114307200,1814862814486,1),
  (120970715,20761099748,1), (125023500,1050562903111,1), (132167700,541029628861,1), (156691715,2568427470998,0), (160774115,365116004873,1), (167888700,1226939805736,0),
  (189861215,1238601617873,1), (196465500,2422383256861,0), (201598115,967037180498,0), (203609700,1912849982611,0), (210273215,3156350479748,0), (214326000,1148550071236,0),
  (214355615,953039013623,0), (232186500,3108293433736,0), (253648715,1168610783498,1), (260282615,2842791541748,1), (267907500,560627062486,0), (303628500,1246537239361,1),
  (308761115,2142883197998,1), (310772700,737003965111,1), (321489000,3206280601861,1), (328633200,2696747327611,0), (339349500,1932447416236,0), (355708715,1056625448498,0),
  (357210000,658614230611,1), (360811715,2344456800998,1), (382214700,2108824318861,0), (400075200,834991133236,1), (401635715,2946377976623,1), (408269615,1386982186748,0),
  (417935700,2794734495736,1), (422047715,1630550290373,1), (427150715,2918381642873,1), (464373000,2716344761236,0), (475629215,2218473299123,0), (480732215,272728103498,0),
  (495020615,645079342373,0), (515432615,2562828204248,1), (525098700,1618888478236,0), (534313715,860651112248,0), (539416715,2148482464748,1), (542959200,345055292611,0),
  (543499115,3178747546748,1), (551153615,1876918027373,0), (571536000,1540498743736,0), (578680200,1030965469486,0), (584323115,547092174248,0), (589396500,266665558111,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (14012165041875, 92571966884, [
  (850500,3610777908134,1), (2211300,6437474405759,0), (12106715,2752774783912,1), (12957215,3238044568912,1), (14658215,4208584138912,0), (15309000,7371618741884,1),
  (15508715,4693853923912,1), (21462215,8090742418912,0), (29116715,12458170483912,1), (31128300,13959156073259,1), (40483800,10622926301384,0), (42525000,7856888526884,0),
  (43035300,7165379083259,1), (46977215,8636670927037,0), (53241300,7347355252634,0), (53781215,12518829207037,1), (54432000,1063111536884,1), (55282500,4581317478134,1),
  (58884215,1418282875162,1), (61435715,2874092230162,0), (66538715,5785710940162,1), (68890500,4823952370634,0), (69090215,7241520295162,0), (71442000,1366405152509,0),
  (73653300,7711307591384,1), (74193215,10153139005162,1), (75043715,10638408790162,0), (77905800,11290172255759,1), (83548715,1478941598287,0), (85050000,1609040045009,1),
  (86100215,2934750953287,0), (88452000,1669698768134,1), (90352715,5361099878287,1), (92704500,5248563432509,1), (95766300,1099506770759,0), (107673300,8317894822634,0),
  (108864000,2033651106884,0), (113316215,4451219031412,1), (114477300,8439212268884,0), (119070000,2215627276259,1), (125223215,11244996021412,1), (125874000,2336944722509,1),
  (132027215,1114989259537,0), (135739800,12321370548884,1), (136080000,2518920891884,1), (137980715,4511877754537,0), (138831215,4997147539537,0), (139681715,5482417324537,1),
  (140532215,5967687109537,0), (140842800,5406276112634,0), (143934215,7908766249537,0), (144784715,8394036034537,0), (145095300,8985140777009,1), (163495715,5057806262662,1),
  (168058800,5891545897634,1), (172000715,9910504112662,1), (174012300,2494657402634,1), (178804715,13792662392662,0), (180306000,3307484292509,0), (190711715,6574274340787,1),
  (192412715,7544813910787,1), (194424300,2858609741384,0), (196465500,92571966884,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (14012165041875, 139580174128, [
  (199715,9564143274929,0), (3941915,13834517382929,1), (9044915,6919422946679,1), (10206000,11968031183503,1), (11907000,6933357164128,1), (13297415,10498287611054,0),
  (16359215,6349230949304,0), (17860500,10330245659128,1), (22963500,9238388642878,1), (25515000,8692460134753,1), (26565215,6531207118679,0), (28066500,8146531626628,0),
  (33369215,6652524564929,1), (34870500,2020000591003,1), (35721000,6508746102253,1), (36260915,7404692731679,1), (42214415,4007804236679,0), (43575215,6834500734304,1),
  (56133000,2141318037253,1), (56983500,6630063548503,0), (62626415,4371756575429,1), (65488500,9481023535378,0), (66878915,7950621239804,1), (73993500,12331983522253,0),
  (74844000,2808563991628,1), (86751000,9602340981628,1), (87801215,7623064134929,1), (91854000,8510483965378,1), (95795915,1460137865429,1), (96957000,7418626949128,0),
  (103960715,4408151809304,0), (104811215,7926357750554,1), (105151415,12136073135429,1), (105462000,10269586936003,0), (107702915,8678525917304,1), (110565000,9177729919753,0),
  (117908915,8860502086679,0), (118219500,7539944395378,1), (119269715,11687198584304,0), (126724500,10390904382253,1), (138320915,9224454425429,1), (141183000,2626587822253,1),
  (142573415,12803319089804,0), (144585000,6569404825378,1), (146485715,12172468369304,1), (151389000,442873789753,0), (153940500,13909110323503,0), (157342500,3839762284753,1),
  (158392715,5378691379304,0), (159243215,8896897320554,0), (160433915,2612653604804,1), (162445500,2747905268503,0), (166698000,11179467782878,0), (172340915,9831041656679,1),
  (172851215,9139532213054,0), (175402715,5681984994929,1), (179144915,9952359102929,0), (187110000,6812039717878,1), (188811000,1777365698503,0), (189010715,5924619887429,0),
  (190512000,10754856721003,0), (192412715,5985278610554,0), (196465500,139580174128,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (14012165041875, 248936675384, [
  (1871100,2384123729384,1), (2921315,13725263811412,1), (3771815,198368554537,0), (4252500,3827801339759,1), (8024315,2624717479537,1), (9725315,3595257049537,0),
  (11056500,3949118786009,0), (12276815,5051066404537,1), (13127315,5536336189537,0), (13437900,5392796396384,0), (16159500,11046189391634,1), (18540900,12489867002009,0),
  (19080815,8933224684537,0), (20412000,612889014134,0), (22283100,2748076068134,0), (24183815,11844843394537,1), (25884815,12815382964537,1), (27585815,13785922534537,1),
  (28436315,259027277662,1), (29427300,7079108899259,1), (31838315,2200106417662,1), (32319000,7831277066009,1), (33539315,3170645987662,0), (34190100,9966464120009,1),
  (35240315,4141185557662,0), (37081800,10718632286759,0), (39293100,3051369683759,1), (43745315,8993883407662,0), (44906400,9456930845759,0), (48478500,4616364740384,0),
  (49698815,12390771902662,0), (50549315,12876041687662,0), (50689800,10961267179259,1), (51399815,13361311472662,0), (51710400,9578248292009,1), (52050600,13787963676884,1),
  (57353315,2746034925787,1), (58684500,4798340909759,1), (58854600,13909281123134,1), (59054315,3716574495787,1), (63306815,6142923420787,1), (64157315,6628193205787,0),
  (66708815,8084002560787,1), (67359600,7054845410009,0), (67869900,6363335966384,1), (68550300,770601694259,1), (69400800,4288807635509,0), (69741000,8498523020384,0),
  (72122400,9942200630759,0), (72662315,11480891055787,1), (74503800,11385878241134,1), (79466315,1350884293912,0), (81167315,2321423863912,0), (82017815,2806693648912,0),
  (82498500,5222951971634,0), (84569315,4262503003912,0), (85220100,10876344966884,1), (87261300,8110307192384,1), (87601500,12320022577259,1), (89132400,10245494246384,1),
  (90522815,7659391498912,1), (91003500,12380681300384,0), (92364300,1195212756134,1), (93725100,4021909253759,0), (97326815,11541549778912,1), (98177315,12026819563912,1),
  (98487900,6909264474509,0), (98658000,2008039646009,1), (102429815,441003447037,1), (103280315,926273232037,1), (104981315,1896812802037,0), (105291900,7030581920759,1),
  (105632100,11240297305634,0), (106682315,2867352372037,1), (110934815,5293701297037,0), (112266000,2250674538509,0), (113486315,6749510652037,1), (114336815,7234780437037,0),
  (117738815,9175859577037,1), (119920500,5890197926009,1), (120290315,10631668932037,1), (121140815,11116938717037,0), (121991315,11602208502037,1), (122301900,7333875536384,0),
  (126243815,16392385162,0), (126894600,1110290543759,0), (127944815,986931955162,1), (128795315,1472201740162,0), (130126500,6072174095384,0), (132507900,7515851705759,0),
  (134748815,4869090235162,0), (135599315,5354360020162,0), (136080000,2675285600384,1), (137300315,6324899590162,0), (138461400,4118963210759,0), (138801600,8328678595634,0),
  (139141800,12538393980509,1), (139311900,7637169152009,0), (140842800,5562640821134,0), (141183000,9772356206009,1), (143564400,11216033816384,1), (145435500,13351220870384,1),
  (145945800,12659711426759,1), (150538500,6436126434134,0), (150908315,77051108287,0), (152609315,1047590678287,0), (153459815,1532860463287,1), (157342500,6557443880384,0),
  (158562815,4444479173287,1), (160263815,5415018743287,0), (161964815,6385558313287,0), (162105300,9444799101134,1), (163296000,3160555385384,0), (164316600,1777536498134,0),
  (165167100,5295742439384,0), (166217315,8811907238287,0), (167067815,9297177023287,1), (168768815,10267716593287,1), (169619315,10752986378287,0), (170100000,3281872831634,0),
  (173871815,13179335303287,0), (174722315,13664605088287,1), (176423315,622979616412,0), (178605000,10439602160384,1), (179115300,9748092716759,0), (181526315,3534598326412,1),
  (182177100,5599036055009,0), (182376815,4019868111412,1), (185778815,5960947251412,0), (186089400,4968185334509,0), (188330315,7416756606412,0), (192582815,9843105531412,0),
  (192723300,9990727609259,1), (192893400,5089502780759,0), (193573800,13508933550509,0), (193743900,8607708722009,0), (196465500,248936675384,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (14012165041875, 658549249753, [
  (1701000,9636040272253,1), (2411015,4491726050054,1), (10206000,12487000259128,1), (15168515,1216155001304,0), (15508715,5425870386179,0), (15678815,524645557679,1),
  (19561500,5814540715378,0), (20271515,8313225606929,0), (20412000,10303286226628,1), (25515000,9211429210378,0), (25884815,706621727054,1), (27415715,12644258438054,1),
  (28066500,8665500702253,0), (30618000,8119572194128,1), (35410415,6481332168554,0), (35721000,7027715177878,1), (36941315,4406803837679,1), (37422000,1993041158503,0),
  (38272500,6481786669753,0), (42214415,6602649614804,1), (43064915,10120855556054,0), (43375500,5389929653503,0), (45927000,4844001145378,1), (49698815,1131232788929,0),
  (52930715,6093116340554,1), (53781215,9611322281804,0), (54801815,8228303394554,0), (55282500,12183706643503,0), (56133000,2660287112878,1), (58203815,8288962117679,1),
  (58684500,2114358604753,1), (59224415,6905943230429,1), (61236000,1568430096628,1), (64327415,14003013836054,0), (65858315,11928485505179,1), (67049015,5644241789429,0),
  (68750015,12680653671929,0), (70791215,9914615897429,1), (71442000,13396881106003,0), (73143000,8362207086628,0), (73853015,5765559235679,1), (73993500,12850952597878,1),
  (76545000,12305024089753,0), (77395500,2781604559128,0), (79096500,11759095581628,0), (79466315,12171120397679,1), (81648000,11213167073503,1), (82498500,1689747542878,1),
  (86950715,6699703571804,0), (87120815,1798478743304,1), (90012515,2550646910054,1), (90692915,10970077679804,1), (91854000,9029453041003,1), (95256000,12972270044128,1),
  (96957000,7937596024753,0), (97326815,1980454912679,0), (97496915,11091395126054,1), (97807500,12426341536003,1), (99508500,7391667516628,0), (100359000,11880413027878,0),
  (102060000,6845739008503,1), (102910500,11334484519753,0), (103280315,12595731459554,1), (107022515,2853940525679,0), (107163000,5753881992253,1), (107362715,7063655910554,1),
  (108383315,5680637023304,0), (109714500,5207953484128,0), (110565000,9696698995378,1), (112266000,4662024976003,1), (112635815,9259501687679,1), (113116500,9150770487253,0),
  (113656415,7876482800429,1), (115668000,8604841979128,0), (117738815,2344407251429,1), (117908915,11455347464804,0), (119269715,269878920554,0), (120630515,3096575418179,1),
  (120771000,7512984962878,1), (121481015,6614781359429,0), (124372715,7366949526179,0), (124542815,2465724697679,0), (125023500,1932382435378,1), (127575000,1386453927253,1),
  (130496315,13081001244554,1), (133528500,4783342422253,0), (134918915,11758641080429,0), (135229500,13760833444753,1), (136930500,8726159425378,1), (137130215,4091378477429,1),
  (137300315,13202318690804,0), (138631500,3691485406003,0), (143934215,4212695923679,0), (144274415,8422411308554,1), (145805315,6347882977679,0), (146286000,2053699881628,1),
  (148837500,1507771373503,1), (149688000,5996516884753,1), (151078415,8543728754804,0), (151389000,961842865378,0), (152239500,5450588376628,0), (152439215,11370425252429,0),
  (153800015,184956708179,0), (154791000,4904659868503,0), (156492000,13882150891003,0), (159894000,3812802852253,0), (161454515,3824480095679,0), (162445500,3266874344128,0),
  (163665815,10169382534554,0), (167548500,2175017327878,1), (167918315,13748247198929,0), (168088415,8847022370429,0), (169249500,11152508350378,0), (170100000,1629088819753,0),
  (170299715,1179759767429,0), (174352500,10060651334128,1), (174722315,13869564645179,1), (175062515,4067114988179,0), (177754500,14003468337253,0), (178294415,9028998539804,1),
  (178605000,4480048806628,1), (178804715,8337489096179,0), (179825315,6954470208929,0), (180306000,13457539829128,0), (182007000,8422865809753,0), (184077815,10533334873304,1),
  (184247915,5632110044804,1), (184558500,7876937301628,1), (185098415,9150315986054,0), (185409000,12365682812878,1), (187110000,7331008793503,1), (189350915,12729180650429,0),
  (190711715,1543712106179,0), (192923015,7888614545054,1), (193773515,11406820486304,0), (195984815,3739557883304,1), (196465500,658549249753,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (25221897075375, 52547818, [
  (12617015,7131618863849,0), (14458500,6102320094193,1), (15678815,9315332896349,1), (15989400,1407334924318,0), (28236600,14291247716068,0), (34360200,20733204111943,1),
  (35891100,16038218942068,1), (37451615,16436666991224,0), (38642315,471291064724,1), (45106115,21895952072474,1), (56643300,2838880790068,1), (68040000,18331118676193,0),
  (69570900,13636133506318,1), (71952300,6332823242068,0), (79976615,4729533428099,1), (81507515,5821390444349,1), (109063715,252919661474,1), (114817500,982723862443,1),
  (115497900,24117960862318,0), (117879300,16814650598068,0), (119410200,12119665428193,0), (128595600,9171651484318,1), (130836515,7374253756349,1), (140021915,13925395853849,0),
  (141523200,19968904200568,0), (141552815,15017252870099,1), (147646800,1188963521068,1), (151559100,14412565162318,1), (159923615,2897639989724,1), (160744500,11464551218443,1),
  (162645215,13246018154849,0), (169109015,9448782087224,1), (176423315,23072731301099,1), (177954215,24164588317349,1), (182887115,19275495233474,0), (226943015,8660218686599,0),
  (227253600,9268705441318,1), (228784500,4573720271443,0), (230345015,2679268586474,1), (231535715,11935789735349,0), (232696800,17797321912693,0), (234937715,5954839635224,0),
  (236468615,7046696651474,1), (237999515,8138553667724,0), (243413100,10154322798943,0), (264845700,20090221646818,0), (274711500,15055547627443,0), (275562000,12447222533068,0),
  (295833515,7349990267099,0), (297675000,20296461305443,0), (305359115,5736468231974,1), (308080715,16084846397099,0), (308391300,12653462191693,1), (310772700,5350151927443,0),
  (323389715,1781519484224,0), (331384415,24298037508224,0), (332915315,167997449099,1), (337478400,24336332265568,0), (338698715,12700089646724,0), (344452500,2948066491693,1),
  (351286115,13270281644099,1), (353637900,52547818,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (25221897075375, 1441303809268, [
  (369815,24339285439949,1), (710015,16174621307324,1), (4592700,12578245375018,1), (20582100,13985527751518,0), (32148900,3734203543393,0), (40513415,19341006654449,0),
  (49698815,670251676574,0), (67729415,21937200004199,1), (69260315,23029057020449,0), (69600515,14864392887824,1), (84199500,20657987295268,0), (84569315,8725730107574,1),
  (85730400,15963002125393,0), (91003500,25013283615643,0), (92223815,14185015188824,1), (92564015,6020351056199,1), (93754715,15276872205074,0), (95285615,16368729221324,1),
  (103250700,12675299332018,1), (109374300,19117255727893,1), (109403915,18030778234949,0), (112465715,20214492267449,1), (113656415,4249116340949,0), (120120215,451880273324,0),
  (120941100,8865931519768,1), (124683300,22611198179893,0), (136930500,10273213896268,1), (136960115,12462307452074,1), (146145515,19013449549574,1), (159213600,17600787649768,1),
  (161114315,12874786769324,1), (161454515,4710122636699,1), (164516315,6893836669199,1), (165337200,24042744045643,0), (166868100,19347758875768,1), (169079400,12566113630393,1),
  (176763515,15628692799199,0), (182857500,20755041252268,0), (188670515,7306315986449,0), (190201415,8398173002699,1), (191362500,19893687383893,1), (199017000,21640658609893,1),
  (200547900,16945673440018,0), (227253600,10709956702768,1), (230004815,11564558349824,0), (244944000,6900588890518,1), (246474900,2205603720643,0), (253278900,6560900041018,1),
  (259402500,13002856436893,1), (270118800,5359857323143,1), (274400915,18006514745699,0), (277462715,20190228778199,0), (281685600,20330430190393,1), (285457415,17484849726824,1),
  (297704615,997808781449,0), (302267700,7652757057268,0), (305329500,23484683792893,0), (306890015,7548950878949,1), (313834500,22623329924518,1), (326081700,10285345640893,0),
  (326451515,4685859147449,1), (329823900,24030612301018,0), (342071100,11692628017393,0), (350945915,22155571407449,0), (352476815,23247428423699,1), (353637900,1441303809268,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (25221897075375, 2249278001293, [
  (1530900,22776189906793,1), (21802415,25125422491649,1), (24864215,2087239448774,0), (35210700,20374104471043,0), (37111415,10822095578774,1), (39803400,6289148961418,1),
  (47827715,18465094692524,0), (63136715,4161767779649,1), (64667615,5253624795899,0), (89162015,22723337055899,0), (91854000,23212932713293,1), (115187315,16063009256774,0),
  (125533800,20810847277543,1), (144274415,11586395490149,1), (150028200,21356775785668,0), (159213600,18408761841793,0), (160744500,13713776671918,0), (162275400,9018791502043,0),
  (163806300,4323806332168,0), (185608715,15844637853524,1), (186769800,9564720010168,1), (188670515,18028351886024,0), (194424300,11311691236168,1), (202448615,2633167956899,1),
  (211634015,9184310054399,1), (229635000,4214620630543,1), (230004815,22286594249399,1), (232696800,20046547366168,1), (237659315,2523982255274,1), (252968315,13442552417774,1),
  (257561015,16718123466524,0), (264845700,22339447100293,0), (278623800,5306477646793,0), (278993615,6782224618649,0), (282055415,8965938651149,1), (284747400,11748434042668,1),
  (286278300,7053448872793,0), (305018915,121896819524,1), (310772700,7599377380918,0), (312303600,2904392211043,0), (318427200,9346348606918,0), (319958100,4651363437043,0),
  (321858815,12132323998274,0), (323019900,20483290172668,1), (324920615,14316038030774,0), (326451515,15407895047024,1), (334106015,20867180128274,0), (353637900,2249278001293,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (25221897075375, 2271115141618, [
  (6123600,8713071537493,1), (29456915,11105978402999,1), (32148900,4564014875743,1), (40173215,18748977516749,0), (52050600,19194898893493,1), (55482215,4445650603874,1),
  (63136715,9904935685124,1), (81137700,5655871891993,1), (97977600,4454829174118,0), (124372715,3135422184374,1), (130126500,6747728908243,0), (133558115,9686564281874,1),
  (134719200,17884670473993,1), (159583415,3026236482749,0), (165337200,24872555377993,0), (166868100,20177570208118,1), (222350315,22570477073624,0), (230004815,2807865079499,1),
  (233066615,4991579111999,0), (270969300,3581343561118,1), (274031100,19413270296743,0), (297364415,405779643749,0), (306180000,21706170030868,1), (317266115,14599920854999,1),
  (318797015,15691777871249,0), (323019900,20505127312993,0), (324920615,20059205936249,0), (326081700,11115156973243,0), (352476815,14490735153374,1), (353637900,2271115141618,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (42036495125625, 162176891528, [
  (170100,15351121162028,0), (539915,15284881051129,0), (1701000,25942134219653,0), (7824600,26269691324528,1), (15479100,37188261487028,1), (15848915,41489449441129,1),
  (18540900,16333792476653,0), (22963500,32917887379028,0), (23133600,6070336523903,0), (23503415,12555238510504,0), (31157915,25657522705504,0), (33709415,2000620686754,0),
  (35210700,33573001588778,1), (38442600,27907476848903,0), (38812415,38759806900504,0), (45927000,23637102740903,1), (46466915,9825595969879,0), (53751600,7708122048278,0),
  (54121415,22927880164879,0), (61236000,3437747940278,1), (61406100,18626692210778,1), (69430415,7095953429254,0), (72122400,8690793362903,1), (77084915,20198237624254,1),
  (84199500,36193458427778,0), (92024100,20264477735153,0), (94945415,22745903995504,0), (102599915,35848188190504,0), (102740400,10328578887278,0), (107702915,30570879278629,1),
  (118049400,32165719212278,1), (123011915,14738952543004,0), (125563415,33118545649879,1), (128765700,22229820364403,0), (130666415,27841236738004,1), (137951100,1702908458903,0),
  (138320915,40943520933004,1), (140872415,17286618914254,1), (148526915,30388903109254,0), (151729200,12949035726278,1), (153629915,25111594197379,1), (154791000,34131061841528,1),
  (156181415,1454692178629,1), (161284415,38213878392379,1), (162445500,3013136878403,1), (163835915,14556976373629,1), (163976400,13604149936028,0), (168938915,9279667461754,0),
  (170100000,13931707040903,1), (171630900,24522720098528,0), (176593415,22381951656754,1), (180646200,30843359048153,0), (182347200,14586821250653,1), (184247915,35484235851754,0),
  (186799415,11827333833004,1), (188300700,41761929210653,0), (191902415,6550024921129,0), (193063500,4650922402778,1), (194453915,24929618028004,0), (194594400,15241935460403,1),
  (195955200,10644004247528,0), (197656200,36423961575653,1), (199556915,19652309116129,0), (200718000,15569492565278,0), (202108415,38031902223004,1), (205310700,5306036612528,1),
  (208372500,26488062727778,0), (211264200,32481144572528,0), (214326000,11626675562153,1), (214865915,3820382380504,1), (217417415,22199975487379,1), (217557900,5961150822278,0),
  (223681500,6288707927153,0), (225212400,16879720984778,0), (226573200,12281789771903,1), (230174915,30024950770504,1), (235928700,6943822136903,1), (237829415,1090739839879,0),
  (240380915,19470332946754,1), (244944000,13264461086528,1), (245483915,14193024034879,1), (246645000,39044418414653,0), (251237700,28780962461903,1), (253138415,27295308229879,0),
  (258892200,39699532624403,1), (260423100,8254050556403,0), (264845700,24838145458778,1), (267907500,3983676448403,0), (268447415,11463381494254,0), (275732100,30091190881403,1),
  (276101915,24565665689254,0), (283756415,37667949884254,0), (291410915,8733738953629,0), (299065415,21836023148629,0), (306719915,34938307343629,0), (318427200,17195146345028,1),
  (321659100,11529621605153,1), (322028915,19106380608004,1), (329143500,7259247497153,1), (329313600,22448191767653,0), (329683415,32208664803004,0), (332375400,1593722757278,0),
  (337337915,3274453872379,0), (339889415,21654046979254,0), (344622600,2248836967028,0), (344992415,16376738067379,0), (355198415,5822120243629,0), (359931600,24085977292028,0),
  (362993400,3231508281653,1), (370647900,14150078444153,0), (373709700,35332104559403,0), (375240600,3886622491403,1), (375610415,26749379721754,0), (382725000,41652743509028,1),
  (382895100,14805192653903,1), (385956900,35987218769153,1), (390549600,25723762816403,0), (390919415,10917452986129,0), (393470915,29297046093004,1), (393611400,4869293806028,1),
  (398573915,24019737181129,1), (405858600,5524408015778,0), (413513100,16442978178278,1), (420997500,12172604070278,1), (421537415,21290094640504,1), (431743415,10735476816754,0),
  (436476600,7162193540153,1), (436846415,5458167904879,0), (439538400,28344219655403,0), (440899200,23746288442528,0), (444500915,18560452099879,1), (447052415,36940045206754,1),
  (452155415,31662736294879,1), (456208200,3546933641903,1), (462361415,21108118471129,0), (463862700,14465503804403,0), (467464415,15830809559254,1), (468625500,19390992122153,1),
  (470015915,34210402666129,1), (475118915,28933093754254,0), (476280000,30309562284653,1), (477670415,5276191735504,1), (482773415,42035377949254,0), (483934500,41228132447153,0),
  (490427915,13101167018629,1), (498082415,26203451213629,0), (502135200,27021859491278,1), (503836200,10765321693778,1), (505736915,39305735408629,0), (506898000,31947347809028,0),
  (508288415,15648833389879,1), (509789700,37940429653778,0), (514552500,829422845903,1), (517444200,6822504690653,1), (521045915,23473808673004,0), (522207000,11747993008403,0),
  (526799700,1484537055653,1), (531251915,12919190849254,0), (535815000,7805176005278,1), (536354915,7641881937379,0), (537516000,33585133333403,0), (544009415,20744166132379,0),
  (551663915,33846450327379,0), (555716700,19378860377528,1), (558778500,40560886492778,0), (559318415,4912239396754,0), (561869915,23291832503629,1), (563371200,30297430540028,0),
  (572726700,24959462905028,0), (574087500,20361531692153,0), (575788500,4104993894653,1), (580381200,35878033067528,1), (581742000,31280101854653,0), (581912100,4432550999528,1),
  (589396500,162176891528,1)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (54970801318125, 782524657231, [
  (22823015,2485328591033,1), (43235015,21998773214783,0), (45927000,23627532997231,0), (53441015,31755495526658,1), (57153600,1115681028856,1), (58174200,4066494606106,0),
  (58544015,9148456023533,1), (84059015,6054861144158,0), (89162015,38418622959158,0), (92874600,49423354914481,0), (103080600,23960689368856,0), (104471015,25568305767908,1),
  (114307200,1448837400481,1), (119410200,16202905286731,1), (135089015,54838472703533,1), (160234200,24293845740481,0), (170440200,53801981512981,0), (175913015,38894560632908,0),
  (183708000,37191756699106,1), (184728600,40142570276356,0), (186769800,46044197430856,1), (201428015,35800965753533,0), (211634015,45557688065408,0), (232696800,13918404452731,1),
  (237149015,42464093186033,0), (240861600,37524913070731,0), (257561015,7006736491658,1), (258211800,32717942565856,0), (267397200,4304463442981,1), (267767015,16763458803533,0),
  (270459000,13156904174731,0), (272870015,49127220618533,0), (283076015,3913141612283,0), (288179015,36276903427283,0), (303488015,23426586236033,0), (322509600,53706793978231,1),
  (323530200,1686806237356,0), (323900015,42940030859783,0), (324550800,4637619814606,1), (339859800,48899823473356,1), (364724015,26996118789158,0), (367416000,18630187422856,1),
  (390239015,23902523909783,1), (394972200,43331352690481,0), (395992800,46282166267731,1), (404157600,14917873567606,1), (405548015,11052206718533,0), (408240000,26721127876606,1),
  (415754015,20808929030408,1), (425960015,30565651342283,0), (451475015,27472056462908,1), (456578015,4865016959783,0), (465393600,27054284248231,0), (471887015,46985501086658,0),
  (474579000,53611606443481,0), (476620200,4542432279856,1), (482093015,1771422080408,0), (487196015,34135183895408,1), (502505015,21284866704158,1), (508258800,41046851856481,1),
  (510300000,46948479010981,0), (517814015,8434549512908,0), (522917015,40798311327908,0), (530712000,50993949237856,1), (531732600,53944762815106,1), (533123015,50555033639783,0),
  (538226015,27947994136658,1), (542959200,31432910846731,1), (573947015,34611121569158,0), (578680200,24769783414231,1), (588886200,54277919186731,0), (589256015,21760804377908,0),
  (591948000,8159558600356,1), (599092200,28815253641106,0), (604565015,8910487186658,0), (615421800,21057469558981,1), (617463000,26959096713481,1), (630080015,5816892307283,1),
  (646039800,54611075558356,0), (660328200,40951664321731,1), (665801015,12480019739783,1), (685843200,4780401116731,0), (686863800,7731214693981,0), (701522015,19143147172283,1),
  (706625015,51506908987283,1), (716461200,38334007116106,1), (725646600,9920527993231,1), (732140015,48413314107908,0), (737243015,25806274604783,0), (747449015,35562996916658,1),
  (750141000,25769252529106,1), (752182200,31670879683606,1), (753202800,34621693260856,1), (786882600,22056938673856,0), (788273015,19619084846033,0), (803582015,6768767654783,1),
  (807294600,26102408900731,1), (808315200,29053222477981,1), (823624200,18344624818606,0), (834200015,36038934590408,0), (839303015,13431895087283,0), (854242200,51898230817981,0),
  (854612015,581577896033,0), (864448200,26435565272356,0), (890333015,7244705328533,0), (900539015,17001427640408,0), (905642015,49365189455408,0), (915848015,4151110449158,1),
  (920951015,36514872264158,1), (931157015,46271594576033,1), (938952000,21961751139106,1), (946466015,33421277384783,0), (950178600,54420700488856,0), (951569015,10814237881658,1),
  (959364000,26007221365981,0), (960384600,28958034943231,1), (961405200,31908848520481,1), (987290015,17477365314158,1), (1007332200,54753856860481,1), (1008352800,2733869119606,0),
  (1017538200,29291191314856,1), (1017908015,46747532249783,0), (1033217015,33897215058533,1), (1053629015,53410659682283,1), (1071630000,20771906954731,0), (1072650600,23722720531981,1),
  (1090000800,18915750027106,0), (1098165600,42522258645106,0), (1104659015,47223469923533,1), (1114865015,2009390917283,1), (1119968015,34373152732283,1), (1135277015,21522835541033,0),
  (1141030800,1544024935231,1), (1146133800,16298092821481,0), (1154298600,39904601439481,1), (1165895015,50793002476658,1), (1178793000,782524657231,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (54970801318125, 1120969225231, [
  (5103000,15875037111481,1), (6153215,10206095298533,1), (16359215,19962817610408,1), (18370800,54235613615731,1), (26565215,29719539922283,1), (31668215,7112500419158,0),
  (41874215,16869222731033,1), (56133000,53474113337731,1), (62286215,36382667354783,1), (67389215,13775627851658,0), (74503800,51617956410106,0), (81648000,17302850132731,1),
  (92904215,10682032972283,1), (98007215,43045794787283,0), (115327800,4738095545731,1), (151048800,53045769431356,1), (212284800,10211378793856,0), (225582215,27577820390408,1),
  (230685215,4970780887283,1), (276612215,21390630631658,0), (281715215,53754392446658,1), (326592000,10877691537106,0), (327642215,15203440872908,0), (347004000,14923161763981,0),
  (378672215,9016251114158,0), (399084215,28529695737908,0), (409290215,38286418049783,1), (428652000,31105042671481,0), (455217215,54706267794158,0), (472537800,48048423856981,0),
  (490938215,6398593908533,0), (496041215,38762355723533,1), (500094000,17778787806481,1), (541968215,211404149783,1), (546021000,40623796146481,1), (613410215,13537659014783,1),
  (640936800,40195452240106,1), (671554800,18778256921356,1), (681760800,48286392693856,1), (750141000,26107697097106,1), (775656000,44907235210231,0), (827736215,53516423609783,1),
  (831789000,42289578004606,1), (834850800,51142018736356,1), (888972215,2115154844783,1), (901189800,23061695985106,1), (914487215,53992361283533,0), (918540000,18254725480231,1),
  (949158000,51808331479606,0), (962425800,35198106665731,0), (972631800,9735441120106,1), (975723215,2591092518533,0), (980826215,34954854333533,1), (1011444215,9254219951033,1),
  (1018558800,32580449460106,0), (1041012000,42527546841481,0), (1090000800,19254194595106,0), (1097145000,39909889635856,1), (1128813215,39000324560408,1), (1154328215,35906729681033,0),
  (1156339800,46144673161981,0), (1159431215,13299690177908,0), (1178793000,1120969225231,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (79402268570625, 580412333191, [
  (8505000,24297973075066,1), (13637615,53258196243188,0), (19391400,61008632310316,0), (35410415,68313691322813,0), (39123000,77920284317566,1), (43205400,32135080102816,0),
  (47628000,22235576488816,1), (54461615,12010264518188,0), (57523415,72438484495313,1), (64327415,12628983494063,1), (73172615,46039808191313,1), (75524400,26979088637191,1),
  (76545000,55233921868816,0), (90182615,55320592829438,1), (91854000,2642808919441,1), (110254415,45627328874063,1), (117058415,65220096443438,0), (123152400,48634252792816,0),
  (123862415,5410595442188,1), (130977000,580412333191,1)
])

set_option maxRecDepth 4096 in
private def orb25 : Orbit := (79402268570625, 880498191289, [
  (1020600,74714295979039,0), (1390415,11380677993452,0), (1701000,71001982123789,0), (3091415,32004643855952,1), (4792415,52628609718452,1), (5103000,52440412847539,0),
  (6493415,73252575580952,0), (7824600,37591157426539,1), (9895415,35098238735327,0), (10206000,24598058933164,0), (10886400,20885745077914,0), (11596415,55722204597827,0),
  (13297415,76346170460327,0), (14998415,17567867752202,0), (15309000,76157973589414,1), (16699415,38191833614702,0), (17010000,66877188951289,1), (17350200,65021032023664,1),
  (17690400,63164875096039,0), (18400415,58815799477202,0), (18711000,57596404313164,0), (19051200,55740247385539,0), (21802415,20661462631577,1), (23503415,41285428494077,0),
  (24154200,27897893471164,0), (24494400,26041736543539,0), (26905415,3131091648452,0), (27556200,9336324194914,1), (29597400,77601651199789,0), (30307415,44379023373452,1),
  (30958200,70177023489289,1), (31638600,66464709634039,0), (32659200,60896238851164,1), (33709415,6224686527827,0), (34360200,51615454213039,0), (35040600,47903140357789,1),
  (35721000,44190826502539,0), (37111415,47472618252827,0), (38442600,29341571081539,0), (38812415,68096584115327,0), (39463200,23773100298664,0), (40513415,9318281407202,0),
  (41164200,14492315660539,1), (42214415,29942247269702,1), (43545600,1499217167164,0), (44566200,75333014954914,0), (45246600,71620701099664,1), (45616415,71190178994702,1),
  (45927000,67908387244414,1), (46607400,64196073389164,0), (46947600,62339916461539,0), (48648600,53059131823414,0), (49018415,33035842149077,0), (49669200,47490661040539,1),
  (50009400,45634504112914,1), (50349600,43778347185289,1), (51030000,40066033330039,0), (52420415,74283773874077,0), (52731000,30785248691914,0), (53411400,27072934836664,0),
  (53751600,25216777909039,0), (54121415,15505471165952,1), (54432000,21504464053789,0), (55452600,15935993270914,1), (55822415,36129437028452,0), (56133000,12223679415664,0),
  (57523415,56753402890952,1), (57834000,2942894777539,0), (59224415,77377368753452,0), (59535000,73064378710039,1), (60925415,18599066045327,0), (63617400,50790495578539,1),
  (64327415,59846997770327,1), (64638000,45222024795664,0), (65318400,41509710940414,0), (66028415,1068695062202,0), (66679200,34085083229914,1), (68720400,22948141664164,0),
  (69430415,42316626787202,0), (70081200,15523513953664,1), (71131415,62940592649702,1), (72832415,4162289941577,0), (74533415,24786255804077,1), (75864600,63371114754664,1),
  (76234415,45410221666577,1), (76885200,57802643971789,1), (77935415,66034187529077,0), (78586200,48521859333664,1), (79636415,7255884820952,0), (79947000,41097231623164,1),
  (81337415,27879850683452,0), (81988200,29960290057414,1), (82668600,26247976202164,1), (83038415,48503816545952,0), (83349000,22535662346914,0), (84369600,16967191564039,1),
  (86440415,10349479700327,1), (88141415,30973445562827,0), (89132400,70383263147914,1), (89842415,51597411425327,0), (91173600,59246321582164,1), (91543415,72221377287827,0),
  (92874600,49965536944039,1), (93244415,13443074579702,1), (93555000,46253223088789,1), (94945415,34067040442202,0), (95256000,36972438450664,1), (96276600,31403967667789,1),
  (96646415,54691006304702,1), (96957000,27691653812539,0), (98347415,75314972167202,1), (98658000,18410869174414,1), (100048415,16536669459077,0), (100359000,9130084536289,1),
  (101039400,5417770681039,0), (101379600,3561613753414,0), (101749415,37160635321577,0), (105151415,78408567046577,1), (105462000,60689999192539,1), (106852415,19630264338452,1),
  (107163000,51409214554414,1), (107503200,49553057626789,1), (107843400,47696900699164,0), (111245400,29135331422914,0), (111955415,2099893355327,1), (113656415,22723859217827,0),
  (114307200,12429919074289,0), (117058415,63971790942827,0), (117369000,75126775296289,1), (117709200,73270618368664,0), (119410200,63989833730539,1), (119750400,62133676802914,1),
  (120460415,25817454097202,0), (122812200,45428264454289,0), (123492600,41715950599039,0), (123862415,67065385822202,0), (124513200,36147479816164,0), (125563415,8287083114077,1),
  (126214200,26866695178039,0), (126894600,23154381322789,1), (127264415,28911048976577,1), (128965415,49535014839077,1), (129276000,10161282829414,0), (129616200,8305125901789,0),
  (130296600,4592812046539,0), (130666415,70158980701577,1), (130977000,880498191289,1)
])

set_option maxRecDepth 4096 in
private def orb26 : Orbit := (79402268570625, 2490038801941, [
  (340200,38375739402691,1), (1360800,66630572634316,0), (2070815,9596496661688,1), (3091415,56206659510938,0), (5443200,20845368419566,1), (6463800,49100201651191,1),
  (6804000,5583633681316,0), (10886400,39200698037191,1), (11936615,10215215637563,1), (16019015,37851329893313,1), (18740615,29807983206938,1), (27585815,63218807904188,1),
  (28606415,30426702182813,1), (29627015,77036865032063,1), (37762200,15689376953941,0), (38812415,20114719251563,0), (44566200,18782971833316,0), (44906400,54668672434066,0),
  (47628000,24145202957566,0), (50009400,37138301450941,1), (50039015,56412899169563,1), (51399815,12690091541063,1), (53071200,42500532575191,1), (54091800,70755365806816,1),
  (58514400,60855862192816,0), (58544015,21352157203313,0), (60895800,73848960686191,1), (65348015,40944924772688,0), (66679200,48687722333941,0), (68380200,69311688196441,1),
  (68720400,25795120226566,0), (69400800,18164252857441,0), (69770615,57650337121313,1), (72152015,60537692342063,0), (73512815,16814884713563,0), (76885200,13626980367691,0),
  (77905800,41881813599316,0), (80316815,36407652282938,0), (82328400,31982309985316,1), (82358015,50225709410813,0), (83378615,17433603689438,1), (85760015,20320958910188,0),
  (89162015,69818476980188,0), (90153000,63330738096316,0), (90182615,37026371258813,1), (90493200,19814170126441,1), (95966015,10008975978938,1), (97297200,22907765005816,1),
  (97637400,58793465606566,0), (98347415,12896331199688,1), (100048415,37645090234688,1), (105491615,21558396861938,1), (108523800,16101856271191,1), (109233815,60125213024813,0),
  (113967000,34457185888816,1), (116008200,11564583781441,0), (118079015,14133769151438,1), (119099615,60743932000688,1), (121451400,29919913399066,1), (122841815,19908479592938,0),
  (125903615,934430999438,0), (128255400,33013508278441,1), (129305615,50431949069438,1), (130977000,2490038801941,1)
])

set_option maxRecDepth 4096 in
private def orb27 : Orbit := (79402268570625, 3948993424066, [
  (6153215,68038705111313,1), (22113000,33853743924691,1), (35070215,12353997282563,0), (41874215,31946764851938,1), (43575215,56695523886938,1), (45927000,4980191717191,1),
  (60245015,76907010432188,1), (60555600,39422214707566,1), (61236000,31791347338441,1), (74193215,25759575093188,1), (77595215,75257093163188,0), (84059015,26378294069063,1),
  (110565000,74070477356566,1), (120090600,46640602759441,0), (129276000,62727296132191,1), (130977000,3948993424066,1)
])

set_option maxRecDepth 4096 in
private def orb28 : Orbit := (79402268570625, 4071209518066, [
  (2381400,17064308011441,0), (6153215,56069166405188,1), (10886400,40781868753316,1), (14658215,21008424438938,0), (19051200,28613728894441,1), (24183815,32557845321938,1),
  (24524015,21627143414813,1), (28266215,60193959577688,1), (34049615,33176564297813,0), (39803400,73780214133316,1), (40853615,52769331867188,0), (47968200,61612074274441,0),
  (48338015,50500695622313,1), (59535000,11289597569941,1), (63277200,9020961325066,0), (63617400,44906661925816,0), (67389215,73599537388313,0), (68720400,27376290942691,1),
  (69770615,76486892609063,1), (71782200,32738522066941,1), (83349000,61818313933066,0), (83378615,36270159177188,1), (84059015,14408755362938,0), (92534400,77905007305816,1),
  (101409215,12758838093938,1), (102400200,6958564738816,1), (105491615,40394952349688,1), (110905200,30676125480691,0), (112295615,59987719919063,1), (113286600,43669223974066,1),
  (119099615,178218917813,1), (123522215,16883631266438,1), (126214200,57487281101941,1), (130977000,4071209518066,1)
])

set_option maxRecDepth 4096 in
private def orb29 : Orbit := (79402268570625, 5048938270066, [
  (1701000,25672904132566,0), (14998415,73125950024063,1), (20101415,67969958558438,1), (21092400,6698855539066,1), (21802415,13316449022813,1), (22793400,27322821401566,0),
  (23814000,55577654633191,0), (25544615,51883265185688,1), (44906400,57227571902191,1), (47628000,26704102425691,0), (47657615,56008058358188,0), (55822415,31878018299063,0),
  (57523415,56626777334063,0), (61265615,15791324926313,1), (64638000,74139223909441,1), (88141415,25690828540313,1), (88452000,45265671701941,0), (89132400,37634804332816,0),
  (91543415,75188346610313,1), (93584615,9604135167563,1), (112266000,16392119494441,0), (117058415,49408389282188,0), (120800615,8572936874438,1), (123152400,53102778729691,0),
  (127575000,43203275115691,1), (127604615,28165704443813,1), (128255400,35572407746566,1), (130977000,5048938270066,1)
])

set_option maxRecDepth 4096 in
private def orb30 : Orbit := (79402268570625, 5239900916941, [
  (3431615,53869276713188,0), (4762800,31226097903691,1), (5443200,23595230534566,1), (5813015,56756631933938,1), (19421015,16539898502063,1), (22793400,27513784048441,1),
  (29257200,74123946897691,1), (32348615,77586837455063,1), (36061200,77217541777066,1), (39152615,17777336453813,0), (41534015,20664691674563,1), (42894815,56344152616688,0),
  (44595815,1690643081063,0), (46607400,78042500411566,0), (47287800,70411633042441,0), (51399815,21283410650438,1), (55142015,59850226813313,0), (59875200,48343989569566,1),
  (60925415,32832831533438,0), (65348015,49538243882063,1), (68040000,36175849710691,1), (68069615,41494897195688,1), (69430415,77174358137813,1), (69741000,56799815573191,0),
  (71101800,41538080834941,1), (78615815,20252212357313,0), (83689200,19470437362066,0), (88111800,9570933748066,0), (89842415,56550392275313,1), (90833400,58449732842191,1),
  (91854000,7302297503191,0), (96616800,33288494489941,1), (96646415,76143159844688,1), (101069015,13446303622688,1), (104130815,73874523599813,0), (107503200,69999153725191,1),
  (112606200,52468782742066,0), (114647400,29576180634691,0), (114677015,52631838761438,1), (117369000,78454979728816,0), (127604615,34276509143813,0), (128965415,69955970085938,1),
  (129956400,56387336255941,1), (130977000,5239900916941,1)
])

set_option maxRecDepth 4096 in
private def orb31 : Orbit := (126109485376875, 385744960537, [
  (4592700,117651188505787,1), (9555215,81944985160916,1), (47317415,69788977046666,1), (55482215,26260277332166,0), (58174200,56507195595787,1), (70280915,41946623132291,0),
  (78445715,124527408794666,0), (116207915,112371400680416,1), (125363700,71914511269537,1), (134719200,77252478904537,1), (138150815,26915391541916,1), (146796300,72678811180912,0),
  (150028200,5735844340162,0), (154450800,99975236587162,0), (162134915,56686692851666,0), (165337200,60328695152662,0), (180505715,84856603870916,1), (184077815,97340169090041,1),
  (195955200,43404911400787,1), (202448615,125510080109291,0), (218918700,125294187619537,0), (231025415,99269116485416,1), (235758600,8793043985662,1), (243413100,36089469391912,1),
  (248375615,69825372280541,1), (283216500,1477601976787,0), (285117215,55708942166,0), (294302615,14140664451791,1), (312673415,42310575471041,0), (316726200,123777719541412,1),
  (324550800,47990710869037,1), (331044215,70480486490291,1), (335636915,14468221556666,0), (354007715,42638132575916,0), (356699700,112191903424537,1), (365885100,94503819761287,1),
  (376971215,14795778661541,1), (381563915,84892999104791,0), (390749315,98977954614416,1), (391769915,30482124461666,1), (396503100,77580036009412,1), (398034000,32595526939912,0),
  (405688500,59891952346162,1), (410140715,58652035480916,0), (420997500,114484803158662,0), (437667300,101067093603412,0), (459639815,15450892871291,0), (460660415,73064548095416,0),
  (477470700,66455226188287,1), (489888000,107933661061162,0), (500974115,15778449976166,1), (505566815,85875670419416,1), (508258800,72557493734662,0), (523937615,114045581438666,0),
  (524958215,45549751285916,0), (526629600,37181326408162,0), (543469500,46789668151162,0), (552484800,6075533189662,1), (558778500,101382518963662,1), (569864615,58360873609916,0),
  (584803800,93302777043412,1), (606606215,114700695648416,0), (616812215,60289821005291,1), (634162415,30846076800416,1), (652533215,59015987819666,1), (653694300,86751634945912,0),
  (657125915,3003722886041,0), (664410600,24079042213162,1), (665941500,105204018520537,1), (668833200,118318434460162,0), (669003300,15235000381537,0), (676657800,42531425787787,0),
  (703052915,73428500434166,0), (712238315,87513455943791,0), (713258915,19017625791041,1), (721423715,101598411453416,1), (731629715,47187536810291,1), (735201815,59671102029416,1),
  (745548300,35980283690287,1), (754593215,19345182895916,0), (758165315,31828748115041,0), (759185915,89442403339166,0), (777556715,117612314358416,0), (781128815,3986394200666,0),
  (782119800,68311383115912,1), (803722500,92101734325537,1), (814438800,29429141592787,1), (821923200,33699515700787,1), (822463115,4313951305541,0), (826686000,47881525167412,0),
  (846447215,34085252615291,1), (851010300,61760241018412,0), (860195700,44072157355162,1), (869410715,6242898700916,0), (882168215,32811419429666,0), (891353615,46896374939291,0),
  (900169200,32486341238287,1), (914317115,19054021024916,1), (921431700,10224589851412,0), (928095215,103236196977791,0), (929086200,37521015257662,1), (936910800,87843491962162,0),
  (937280615,117321152487416,1), (955651415,19381578129791,0), (964467000,34779240972412,1), (965857415,91080188863541,1), (969059700,25935199140787,1), (978614915,117648709592291,0),
  (1005801300,81292349864662,1), (1011784415,35395481034791,1), (1027063800,59030598477787,1), (1030155215,63565392054041,1), (1039481100,100509033350662,1), (1051728300,118961416925287,0),
  (1052098115,104218868292416,0), (1053118715,35723038139666,1), (1063975500,11304315123037,1), (1079654315,20364249444416,1), (1082176200,79011581875162,0), (1086939000,93193591341787,1),
  (1089830700,106308007281412,0), (1093432415,104546425397291,1), (1095954300,52479456380287,0), (1102617815,118631380906916,1), (1103638415,50135550754166,1), (1114495200,40129340352037,1),
  (1125581315,90789026992541,0), (1128273300,13597214857162,0), (1132866000,4753173025537,0), (1164844800,45928314282787,1), (1167936215,22620753944666,1), (1183385700,33578198254537,0),
  (1187808300,1708105124662,1), (1201756500,124311516304912,0), (1203657215,21346920759041,1), (1204648200,11316446867662,0), (1207880100,70482965403787,1), (1209411000,25498456334287,0),
  (1212472800,61638923572162,0), (1226620715,119614052221541,1), (1227611700,93205723086412,1), (1241389800,66673597591537,1), (1241419415,9190912644791,1), (1256698800,121266448404037,0),
  (1272007800,49749813839662,1), (1281193200,32061730176412,1), (1287346415,79615690192916,1), (1289017800,82384206880912,1), (1293610500,73540165049287,0), (1295511215,36086990478416,0),
  (1300103915,106184210921666,1), (1307388600,47008039554412,0), (1309289315,120269166431291,0), (1321166700,20475914059537,1), (1327660115,22329592073666,0), (1332252815,92426812516916,0),
  (1350083700,25510588078912,1), (1374607715,24258539469041,0), (1391588100,95049748269412,1), (1396010700,63179655139537,0), (1397571215,122525670931541,1), (1399242600,122346173675662,1),
  (1401143315,8899750773791,0), (1402134300,9351104238412,0), (1420534715,94683317017166,1), (1431391500,60437880854287,1), (1437884915,65239572812291,1), (1447070315,79324528321916,0),
  (1460848415,37397218897916,1), (1468133100,115795031578162,0), (1479219215,65567129917166,1), (1480380300,8137929775912,1), (1483442100,44278397013787,1), (1491096600,71574822420037,0),
  (1502182715,37724776002791,1), (1506775415,107821996446041,0), (1507936500,81183164163037,0), (1534331615,23967377598041,0), (1552332600,37727254916287,1), (1553863500,118852231223662,1),
  (1562908415,123835899351041,1), (1584851315,38379890212541,1), (1585842300,33917887104037,0), (1585871915,95993545436666,1), (1607445000,57708238313662,0), (1618161300,121145130957787,1),
  (1630408500,13488029155537,1), (1630778315,108804667760666,0), (1633300200,26602445095162,1), (1645717500,68080879968037,1), (1653741815,80962313846291,0), (1672112615,109132224865541,1),
  (1695076115,81289870951166,1), (1699668815,25277606017541,1), (1703891700,124202330603287,1), (1722632315,123544737480041,1), (1740633300,53449995950287,0), (1745595815,95702383565666,1),
  (1746586800,102704879127787,1), (1757473200,63058337693287,1), (1768189500,385744960537,1)
])

set_option maxRecDepth 4096 in
private def orb32 : Orbit := (126109485376875, 468639092854, [
  (16869515,41394793254872,1), (28066500,10477328408479,0), (39152615,93900983991872,0), (49018415,105595985810372,1), (51030000,18666256030354,0), (64808100,124467200904979,0),
  (68890500,25035421958479,1), (73993500,26855183652229,1), (92364300,83850119900479,1), (94945415,125249412102872,1), (95795915,8845322425997,1), (101069015,119462569916747,1),
  (110735100,14735570771854,1), (115327800,92039047522354,0), (134068415,67259672795372,0), (139341515,51767434909247,1), (141722915,28498748718497,0), (156151800,106597141072354,1),
  (167748215,98486783460122,1), (172340915,125674023164747,1), (177614015,110181785278622,0), (179995415,86913099087872,1), (202108415,87034416534122,1), (202589100,47491281259354,1),
  (253108800,15063127876729,1), (282565715,21510863814497,1), (294812915,9937179442247,1), (302467415,97285740742247,1), (321999300,39629910742354,0), (328492715,41164290106997,1),
  (333085415,68351529811622,0), (339859800,45999076670479,1), (358740900,27510297861979,0), (362823300,54188004292354,0), (362852915,29711923180997,0), (363333600,104813774612479,1),
  (366765215,99578640476372,0), (371357915,656394804122,1), (374419715,60817716399497,0), (397383215,70644429545747,0), (398914115,37670347654997,0), (413343000,21759850909729,1),
  (417284915,20309821096622,0), (473928215,61363644907622,0), (477640800,95132642401729,1), (493829915,11029036458497,1), (496521900,76643863593229,0), (500604300,103321570023604,0),
  (523567800,111510497645479,1), (523597415,98498915204747,1), (528160500,62704489019104,0), (532102415,69443386827872,0), (559658615,106457339678747,1), (588375900,109399574080729,0),
  (597931115,38762204671247,0), (604054715,32975362485122,1), (611339400,117588501702604,0), (634672715,4041151554497,0), (638385300,26345650377979,0), (649981715,52628788777622,1),
  (657266400,7856871569479,0), (661348800,34534577999854,0), (688905000,120026982372229,0), (703193400,24234726813229,0), (707275800,50912433243604,0), (712378800,52732194937354,1),
  (726156900,32423654435104,1), (739935000,12115113932854,0), (749120400,40612582056979,0), (764799215,101762354508872,1), (772083900,48801509678854,1), (774665015,113457356327372,1),
  (783170015,84401827950497,1), (795047400,56990437300729,1), (795417215,72828143578247,0), (803071715,34067219501372,0), (808825500,36681896798479,0), (854752500,53059752042229,0),
  (864307715,102308283016997,0), (868530600,32751211539979,1), (871962215,63547358940122,1), (872613000,59428917970354,1), (877716000,61248679664104,1), (879616715,24786434863247,1),
  (881147615,117921838349372,1), (900679500,69437607285979,0), (905642015,94774469604872,0), (919420115,50226703341872,0), (934729115,98814340564997,0), (940852715,93027498378872,1),
  (941503500,83995700835979,1), (948507215,54266574301997,1), (956161715,15505650225122,1), (966027515,27200652043622,0), (969570000,94004390151604,0), (992533500,102193317773479,1),
  (1006311600,81884777271229,0), (1012805015,56559474036122,1), (1015497000,110382245395354,1), (1020459515,17798549959247,1), (1025052215,44985789663872,0), (1029275100,90073704893104,0),
  (1032706715,6224865586997,0), (1033357500,116751411323479,1), (1034237615,99360269073122,0), (1044103415,111055270891622,1), (1056831300,49456623888604,0), (1066386515,37451976251747,0),
  (1074691800,55825789816729,0), (1075202100,106451560136854,1), (1079794800,57645551510479,1), (1088499515,37573293697997,0), (1096154015,124921854997997,0), (1098165600,114640487758729,1),
  (1101597215,35705005025747,0), (1104659015,95866326621122,1), (1109251715,123053566325747,0), (1125721800,74023406754229,1), (1127622515,105693039767372,1), (1181204015,86585541982997,0),
  (1185796715,113772781687622,0), (1190019600,21286712869354,1), (1205698415,63438173238497,0), (1217575800,106779117241729,1), (1227131015,106238968275497,0), (1231353900,86470576739479,0),
  (1235436300,113148283169854,0), (1240539300,114968044863604,0), (1256218115,110278839235622,1), (1265403515,38543833267997,0), (1282243415,54157388600372,0), (1286466300,5236414730479,0),
  (1300244400,111037359605104,1), (1312010915,15517781969747,1), (1323207900,119226287226979,1), (1325108615,13649493297497,1), (1332763115,100998054597497,1), (1333443515,58318577006747,1),
  (1334294015,68023972706747,0), (1350253800,27983435902354,1), (1350283415,73932132339122,1), (1369134900,9494657093854,0), (1371035615,33302919589997,0), (1378320300,37992125217979,0),
  (1392098400,17683584715729,1), (1396180800,44361291146104,1), (1396210415,93585558631622,0), (1415061900,25872512337604,1), (1416962615,52956345882497,1), (1423737000,3744210141604,1),
  (1426828415,64651347700997,1), (1442107800,60739146389854,1), (1442137415,113238984924122,1), (1447210800,62558908083604,0), (1449111515,117157538437997,1), (1460988900,42250367581354,1),
  (1465071300,68928074011729,0), (1474767000,21941827079104,1), (1488034800,77117001633604,1), (1492627500,28310993007229,1), (1493507615,43675561244372,0), (1495038515,10701479353622,0),
  (1506915900,58628222825104,1), (1511508600,9822214198729,0), (1520694000,38319682322854,0), (1526336915,65197276209122,1), (1527187415,74902671909122,0), (1534472100,18011141820604,1),
  (1538554500,44688848250979,0), (1541645915,113784913432247,0), (1547769515,107998071246122,0), (1552842900,75006078068854,1), (1556954915,36263065278497,1), (1575806400,83195005690729,1),
  (1586042015,40302936238622,0), (1603362600,42577924686229,0), (1603732415,65621887270997,1), (1607445000,69255631116604,1), (1609856015,59835045084872,0), (1631969015,59956362531122,0),
  (1635511500,79264320432229,0), (1639623515,21195438454247,1), (1646597615,25113991968122,1), (1662587015,31022151600497,1), (1671092015,1966623223622,1), (1672253100,67144707551854,0),
  (1676335500,93822413982229,1), (1681438500,95642175675979,1), (1695216600,75333635173729,1), (1699299000,102011341604104,0), (1704402000,103831103297854,1), (1708514015,50675577892997,0),
  (1713587400,6219086045104,1), (1717699415,105050057302247,0), (1722262500,110200269225979,1), (1727365500,112020030919729,0), (1746786515,109089928262372,1), (1748317415,76115846371622,0),
  (1749167915,85821242071622,1), (1759514400,22596941288854,0), (1768189500,468639092854,0)
])

set_option maxRecDepth 4096 in
private def orb33 : Orbit := (126109485376875, 2008250869517, [
  (12106715,46417288868806,1), (13608000,51202475323892,1), (15309000,104642810397017,1), (16699415,98498868543931,1), (21262500,102519755087642,0), (24864215,8930197977556,0),
  (28917000,27727549474517,1), (44226000,4252623625142,0), (45927000,57692958698267,0), (61605815,47254379247931,1), (62626415,114876723787681,0), (66198515,99335958923056,0),
  (67189500,32094977539517,0), (76545000,10743106999517,1), (84199500,62060386763267,0), (91854000,113377666527017,0), (107163000,89902740677642,1), (130126500,117745094592017,1),
  (131516915,13334021276431,0), (145435500,94270168742642,1), (160744500,70795242893267,1), (176053500,47320317043892,1), (183708000,98637596807642,1), (191362500,23845391194517,1),
  (199017000,75162670958267,0), (199386815,96387944979181,0), (200407415,37900804142056,1), (220279500,49564689799517,1), (223370915,46089731763931,0), (229635000,28212819259517,0),
  (246334415,54278659385806,0), (258552000,53932117864517,1), (273861000,30457192015142,0), (291240815,3034170089806,1), (292261415,70656514629556,1), (314204315,11223097711681,1),
  (358060500,90509327908892,1), (360131315,27600952955431,0), (361151915,95223297495181,1), (388678500,43559476210142,1), (390379500,96999811283267,0), (398034000,22207605670142,1),
  (406058315,43978808199181,1), (415243715,22032482172556,1), (428652000,101367239348267,1), (429021815,52167735821056,1), (436306500,26575033735142,1), (442799915,82302989469556,1),
  (448413215,75897428307556,1), (451615500,3100107885767,1), (451985315,60356663442931,1), (474948815,68545591064806,1), (482233500,82259741563892,0), (497542500,58784815714517,0),
  (497912315,76734518686681,1), (505197000,110102095478267,1), (511690415,106869772335181,1), (512851500,35309889865142,0), (520506000,86627169628892,1), (528160500,11834964015767,1),
  (557077500,37554262620767,0), (557617415,123247627578931,0), (571395515,27273395850556,1), (580580915,5327069823931,1), (603544415,13515997445806,1), (610659000,18446764836392,0),
  (618313500,69764044600142,0), (632121215,15299363905681,0), (633622500,46289118750767,0), (655084715,23488291527556,1), (656586000,74131472665142,1), (672434915,38082780311431,1),
  (695398415,46271707933306,1), (705604415,91947726446431,0), (709176515,76406961581806,0), (711868500,108464309953892,1), (718361915,54460635555181,0), (719523000,33672104340767,0),
  (727177500,84989384104517,0), (732140015,84595889203681,0), (734832000,10197178491392,0), (750141000,112831738018892,0), (757795500,38039532405767,0), (759696215,18756911123806,1),
  (769902215,64432929636931,1), (773104500,14564606556392,0), (778067015,100973744447431,0), (782659715,26945838745681,1), (792865715,72621857258806,0), (801030515,109162672069306,0),
  (803722500,93724240234517,0), (815829215,80810784880681,1), (820421915,6782879178931,1), (826686000,121566594148892,1), (828586715,43323693989431,0), (872613000,51141816600767,0),
  (880267500,102459096364517,0), (892884515,15808897179931,0), (903231000,4191964902017,1), (918540000,106826524429517,0), (920440715,76079404476931,1), (926194500,32034318816392,1),
  (930646715,121755422990056,0), (934218815,106214658125431,0), (943404215,84268332098806,1), (953610215,3834865235056,0), (981166415,64105372532056,0), (989331215,100646187342556,0),
  (999537215,20212720478806,0), (1003109315,4671955614181,0), (1026072815,12860883236056,1), (1039311000,117805753315142,0), (1041012000,45136603011392,1), (1071630000,124296236689517,1),
  (1071999815,29238738479806,0), (1081185215,7292412453181,0), (1094593500,26029105227017,1), (1094963315,37427666101681,0), (1100547000,23906049917642,0), (1117926815,45616593723556,1),
  (1125211500,105188738905142,0), (1140520500,81713813055767,1), (1146474000,79590757746392,1), (1148175000,6921607442642,0), (1150075715,31859195318806,1), (1154128500,4798552133267,1),
  (1161783000,56115831897017,0), (1163853815,61994448967306,0), (1164874415,3507308130181,0), (1177631915,92129702615806,0), (1201756500,113923595035142,1), (1209411000,39131389422017,1),
  (1209780815,78372304211056,1), (1214373515,4344398509306,0), (1223558915,108507557859556,1), (1224720000,15656463572642,1), (1232374500,66973743336392,1), (1233764915,28074090995806,1),
  (1237337015,12533326131181,0), (1240029000,118291023100142,1), (1247683500,43498817487017,0), (1255707815,94750159454806,0), (1278671315,102939087076681,0), (1306227515,37100108996806,0),
  (1325618915,60829801483306,1), (1338376415,23342710592056,0), (1345491000,26635692458267,1), (1360800000,3160766608892,0), (1366953215,25126077051931,0), (1375118015,61666891862431,0),
  (1384303415,39720565835806,1), (1398081515,69855819484306,1), (1399072500,7528194673892,0), (1400773500,60968529747017,1), (1407266915,47909493457681,1), (1416452315,25963167431056,0),
  (1430230415,56098421079556,1), (1446700500,116653237575767,1), (1452654000,114530182266392,0), (1462379315,42341022674806,0), (1467963000,91055256417017,0), (1469664000,18386106113267,0),
  (1475617500,16263050803892,0), (1483272000,67580330567642,0), (1499120915,80665203945181,1), (1513890000,20630478868892,1), (1515591000,74070813942017,1), (1522084415,88854131567056,1),
  (1523245500,125388093705767,1), (1527697715,82448570405056,0), (1535862515,118989385215556,0), (1538554500,101913167856392,0), (1545047915,97043059188931,0), (1546209000,27120962243267,0),
  (1553863500,78438242007017,1), (1561518000,3646036393892,1), (1563418715,53150407135681,0), (1576827000,106280595921392,1), (1581789515,9257755082431,0), (1586382215,61339334757556,1),
  (1592136000,82805670072017,0), (1607445000,59330744222642,1), (1622754000,35855818373267,1), (1642515215,123393208514431,1), (1673643515,42013465569931,1), (1676335500,16748320588892,1),
  (1688442215,13661578381306,1), (1697598000,117259824807017,0), (1715998415,73932085678306,1), (1720561500,18992693344517,1), (1724163215,110472900488806,0), (1734369215,30039433625056,0),
  (1757332715,38228361246931,1), (1758834000,23360121409517,0), (1768189500,2008250869517,1)
])

set_option maxRecDepth 4096 in
private def orb34 : Orbit := (2143861251406875, 1, [
  (9555215,1530492063288143,0), (15678815,2057640630733643,0), (18400415,1815515271507893,0), (21462215,2079089555230643,1), (24864215,704502230495018,0), (52420415,932809532592893,1),
  (55482215,1196383816315643,0), (64327415,1481407024535393,1), (83038415,1424691118413518,1), (107532815,1389424136788643,1), (116718215,36285736550018,0), (140872415,1639180363383518,1),
  (162645215,1846038740984393,1), (184077815,1547197475636768,0), (186799415,1305072116411018,0), (205510415,1248356210289143,1), (214695815,2039079061457393,0), (220819415,422366377496018,0),
  (226943015,949514944941518,1), (235788215,1234538153161268,0), (245313815,387099395871143,0), (257561015,1441396530762143,1), (266406215,1726419738981893,0), (266746415,88258130523518,1),
  (272870015,615406697969018,1), (275931815,878980981691768,0), (281715215,900429906188768,1), (282055415,1406129549137268,1), (293962415,1954727041079768,1), (297024215,74440073395643,1),
  (297364415,580139716344143,0), (306549815,1370862567512393,0), (652533215,1140699108486893,1), (655595015,1404273392209643,1), (670904015,578283559416518,1), (698460215,806590861514393,1),
  (704583815,1333739428959893,1), (707305415,1091614069734143,0), (719892815,507749596166768,1), (725676215,529198520663768,1), (827055815,1157404520835518,1), (848488415,858563255487893,1),
  (875704415,581170914637268,1), (894415415,524455008515393,0), (909384215,1336626784180643,1), (909724415,1842326427129143,0), (918909815,489188026890518,1), (924693215,510636951387518,0),
  (925033415,1016336594336018,1), (936940415,1564934086278518,0), (949527815,981069612711143,1), (955311215,1002518537208143,1), (958713215,1771792463879393,0), (961775015,2035366747602143,1),
  (1273738415,544047776084768,0), (1298573015,1014480437408393,0), (1307418215,1299503645628143,0), (1310820215,2068777572299393,0), (1338376415,153223622990393,0), (1347561815,943946474158643,1),
  (1368994415,645105208811018,1), (1380901415,1193702700753518,1), (1383963215,1457276984476268,1), (1393488815,609838227186143,0), (1396210415,367712867960393,1), (1402674215,1400561078354393,1),
  (1426828415,859594453781018,0), (1439415815,275729980213643,1), (1448601215,1066452831381893,0), (1470033815,767611566034268,1), (1472755415,525486206808518,0), (1512899015,169929035339018,1),
  (2569220015,1060884360599018,0), (2881183415,1713426640488518,0), (2902956215,1920285018089393,0), (2906018015,39998050405268,1), (2918265215,1094295185296268,0), (2921327015,1357869469019018,1),
  (2945481215,816902844445643,0), (2955006815,2113325338562393,1), (2957728415,1871199979336643,0), (2967254015,1023761222046518,0), (3000933815,1779217091589893,1), (3010119215,426078691351268,1),
  (3016242815,953227258796768,1), (3046860815,1445108844617393,1), (3056046215,91970444378768,1), (3067953215,640567936321268,1), (3077478815,1936990430438018,1), (3098911415,1638149165090393,0),
  (3108096815,285010764851768,1), (3120344015,1339307899742768,1), (3138714815,776892350672393,1), (3144838415,1304040918117893,0), (3150962015,1831189485563393,0), (3159807215,2116212693783143,1),
  (3169332815,1268773936493018,1), (3175116215,1290222860990018,1), (3175456415,1795922503938518,0), (3187363415,200658744474143,0), (3190425215,464233028196893,0), (3190765415,969932671145393,0),
  (3212198015,671091405797768,1), (3536379000,1,1)
])

set_option maxRecDepth 4096 in
private def orb35 : Orbit := (2143861251406875, 9281747474801, [
  (1730615,481468318803418,1), (10546200,1727051864162426,1), (36741600,599539650459551,1), (52050600,1917411069073301,1), (62966615,1947832291627168,0), (67359600,1091421236280176,0),
  (79636415,1751492136616168,0), (124202615,1270335013044043,0), (185438615,592837734460918,1), (200747615,2031359353370293,0), (246674615,2059201707284668,1), (258552000,351639580792301,0),
  (279984600,1767887316570176,0), (289170000,843521166612926,1), (292601615,2087044061199043,0), (293962415,452182287278668,1), (307910615,1381704428701543,1), (325911600,1433779069597676,1),
  (384455615,2142728769027793,0), (413343000,1290030027536051,1), (434775600,562416511907051,0), (445691615,1465231490444668,0), (456237815,1122254938151293,1), (460630800,1454196795801551,1),
  (506557800,1120088548829051,0), (521866800,294098716035926,0), (552484800,785980301856551,0), (561670200,2005475403306176,0), (581742000,779586872439176,0), (583102800,1277861887677176,1),
  (586164600,255119420555801,1), (592288200,353495737719926,1), (607597200,1671367156333676,1), (613720800,1769743473497801,0), (617152415,1283328111537418,0), (642978000,1763350044080426,0),
  (644338800,117763807911551,1), (649101600,1861726361244551,0), (674956800,609645393732176,1), (679719600,209746695658301,1), (695028600,1527618114272051,0), (709006415,1339012819366168,0),
  (710337600,701628281478926,1), (739624415,2072194805778043,0), (770242415,661515540783043,0), (788613215,1101424732630168,0), (849849215,423927454047043,0), (880467215,1157109440458918,1),
  (884889815,667496490883168,0), (932517815,1331588191655668,0), (938271600,552104528975801,1), (946125815,2133860463706918,1), (976743815,723181198711918,0), (979776000,742463733886676,1),
  (990322200,316372599167426,0), (1005631200,1634244017781176,0), (1007361815,1456363185123793,0), (1024371815,1387272899484418,0), (1030125600,2027749286437676,1), (1057681800,1398512087972801,0),
  (1073360615,416502826336543,1), (1076052600,1693641039465176,1), (1086939000,1392118658555426,0), (1102248000,566128825762301,1), (1120648415,953344657737418,1), (1132866000,1058010411582926,1),
  (1138989600,1156386728747051,0), (1149535800,730295594027801,1), (1178793000,723902164610426,1), (1226080800,888068932875926,1), (1256698800,1379950518696551,1), (1257068615,527872241994043,0),
  (1287316800,1871832104517176,1), (1296502200,947465954559926,1), (1317934800,219852438930926,0), (1322697600,1963814992263926,1), (1338006600,1137825159470801,0), (1348552800,711734024751551,1),
  (1368624600,1629706745291426,1), (1410158615,2049920922646543,0), (1457446415,442901502640543,1), (1471394615,1372423644063418,1), (1532630615,694926365480293,1), (1544877815,988199160045043,0),
  (1579918415,1231768196881168,0), (1581619415,1868017543739293,0), (1593866615,17429086897168,1), (1596928415,1162677911241793,0), (1633300200,2070440895773051,0), (1645917215,191907838093918,0),
  (1655102615,1483793059720918,1), (1658164415,485180632658668,1), (1673473415,1923702251568043,0), (1676535215,925089824505793,1), (1720731600,1926691853711426,0), (1734709415,1246204972984918,0),
  (1746586800,674610886199051,0), (1761895800,1992482304812801,0), (1765327415,1979386959396793,0), (1797276600,2084465192559551,0), (1847626200,1225889493703676,0), (1864665815,546846290587543,0),
  (1869058800,498275978074676,0), (1896984815,1916277623857543,0), (1927602815,505598358862543,1), (1932025415,15985409286793,0), (1936788215,1797483580489543,0), (1960912800,1973920735536551,1),
  (1991530800,321941069950301,1), (2019087000,1836565122892301,0), (2065014000,1502456875919801,0), (2085115415,1538034089939293,0), (2095632000,1994338461740426,0), (2110941000,1168348628947301,1),
  (2111310815,616967774520043,0), (2203164815,672652482348793,0), (2232081815,769585121902543,0), (2249091815,700494836263168,1), (2253514415,210881886687418,1), (2258277215,1992380057890168,1),
  (2262699815,1502767108314418,0), (2323935815,825269829731293,1), (2389564800,284817931397801,0), (2432799815,811864251920668,0), (2435491800,2094570935832176,1), (2451170615,1251773443767793,0),
  (2467840415,1055433288756793,0), (2481418800,1760462688859676,1), (2481788615,1984955430179668,0), (2498458415,1788615275168668,0), (2508975000,1131225490394801,1), (2512036800,108483023273426,0),
  (2524653815,867548959749418,0), (2530407600,403611974765801,0), (2539593000,1623107076215426,0), (2544385415,1816457629083043,1), (2545716600,1721483393379551,0), (2559694415,1111117996585543,1),
  (2561395415,1747367343443668,0), (2587221000,1911842598290426,1), (2610384215,776597270295793,0), (2622631415,1069870064860543,1), (2637570600,1053266899434551,1), (2641002215,1509779256707668,0),
  (2651548415,1166802704414293,0), (2662065000,1446772168091051,0), (2663766000,2069615937138551,1), (2677374000,620782335297926,0), (2683497600,719158652462051,0), (2696114615,685645580842168,1),
  (2723301000,286674088325426,1), (2732856215,1565463964536418,0), (2738610000,1604545506939176,1), (2753919000,778555674146051,0), (2767896815,1809033001372543,0), (2867575415,503742201934918,1),
  (2879822615,797014996499668,1), (2893401000,399074702276051,1), (2898193415,1236924188346793,0), (2903947200,2116844818963676,0), (2931873215,971493747696418,0), (2941058615,119517717916543,1),
  (2990047415,1292608896175543,0), (3012840815,1242905138446918,0), (3020665415,2025790882587418,0), (3028149815,537565505949418,0), (3039036215,321838823027668,1), (3051283415,615111617592418,0),
  (3100272215,1788202795851418,1), (3173385600,13819019964551,1), (3181239815,2059614186601918,0), (3182940815,552002282053168,0), (3188694600,1331690438578301,0), (3196548815,1354274554104418,0),
  (3213558815,1285184268465043,0), (3219312600,1823572024398926,1), (3222744215,433208238685168,1), (3227166815,2087456540516293,0), (3240745200,1095958508769926,0), (3256054200,269968675976801,0),
  (3257784815,676777275521293,0), (3260817000,2013931229309801,0), (3274794815,607686989881918,1), (3279217415,118074040306168,1), (3280548600,663473944633301,0), (3301981200,2079721680411176,1),
  (3305043000,1056979213289801,1), (3306744000,1679822982337301,1), (3326475600,329365697660801,0), (3350970000,722870966317301,1), (3358794600,1444091052528926,1), (3360525215,516735300428293,0),
  (3366279000,2040742384931051,0), (3371071415,173758748134918,0), (3381588000,1214752552137926,1), (3383289000,1837596321185426,0), (3397266815,1396553684122543,0), (3415637615,1836462875969668,1),
  (3429216000,1503488074212926,0), (3455071200,251407106700551,0), (3481266600,1267756144404551,1), (3485689200,743288692521176,0), (3489120815,1452238391951293,1), (3507491615,1892147583798418,1),
  (3524161415,1695807428787418,1), (3536379000,9281747474801,1)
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

private def orbList_17 : List Orbit := [orb34, orb35]
private lemma orbList_17_ok : ∀ o ∈ orbList_17, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12 ++ (orbList_13 ++ (orbList_14 ++ (orbList_15 ++ (orbList_16 ++ (orbList_17)))))))))))))))))

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok (forall_append orbList_1_ok (forall_append orbList_2_ok (forall_append orbList_3_ok (forall_append orbList_4_ok (forall_append orbList_5_ok (forall_append orbList_6_ok (forall_append orbList_7_ok (forall_append orbList_8_ok (forall_append orbList_9_ok (forall_append orbList_10_ok (forall_append orbList_11_ok (forall_append orbList_12_ok (forall_append orbList_13_ok (forall_append orbList_14_ok (forall_append orbList_15_ok (forall_append orbList_16_ok (orbList_17_ok)))))))))))))))))

private lemma rowChunk_0 : checkRows orbitTable [792969, 889254, 895974, 896919, 900699, 901644, 909099, 912039, 912879, 915819, 926214, 929049, 930939, 940389, 943224, 946899, 949839, 956454, 959289, 963069, 968739, 970629] [
  [(0,0,0),(0,0,1),(1,8,7),(2,4,1),(3,64,6),(25,123,67),(4,64,78),(21,120,6),(31,174,54),(20,26,7),(5,47,56),(6,31,44),(9,101,7),(10,19,71),(32,97,3),(33,186,75),(15,47,56),(16,121,135),(22,0,23),(26,37,12),(35,160,107),(34,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,10,15),(3,0,58),(25,129,128),(4,130,72),(21,124,107),(31,145,63),(18,26,37),(8,60,38),(7,38,9),(12,15,5),(11,52,45),(32,42,166),(33,148,74),(13,28,3),(14,5,43),(23,4,34),(27,8,7),(35,140,106),(34,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,18,19),(3,9,30),(25,22,42),(4,16,137),(21,172,160),(31,16,151),(17,46,59),(5,64,32),(6,91,60),(9,49,41),(10,100,90),(32,9,125),(33,45,177),(15,15,122),(16,100,66),(22,83,4),(30,14,22),(35,134,104),(34,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,4,1),(3,3,6),(25,99,126),(4,45,15),(21,74,54),(31,41,178),(20,23,2),(5,59,28),(6,84,54),(9,2,128),(10,36,26),(32,164,85),(33,14,134),(15,33,6),(16,7,118),(22,77,136),(28,0,7),(35,179,141),(34,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,14,17),(3,39,44),(25,122,13),(4,21,157),(21,169,162),(31,154,73),(17,60,15),(5,40,20),(6,56,37),(9,112,104),(10,62,53),(32,14,130),(33,47,180),(15,114,92),(16,47,25),(22,40,106),(26,31,52),(35,137,105),(34,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,0,21),(3,31,17),(25,50,97),(4,50,32),(21,72,57),(31,179,103),(20,3,10),(5,35,16),(6,49,30),(9,69,55),(10,135,130),(32,168,88),(33,15,139),(15,133,117),(16,96,78),(22,31,100),(30,2,13),(35,180,144),(34,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,2,11),(3,35,11),(25,18,91),(4,31,30),(21,13,12),(31,88,22),(17,2,23),(8,12,10),(7,30,29),(12,37,36),(11,25,24),(32,18,138),(33,112,49),(13,30,29),(14,61,60),(23,48,23),(27,13,5),(35,191,155),(34,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,0,21),(3,10,17),(25,32,118),(4,94,102),(21,127,131),(31,59,198),(19,32,5),(5,122,128),(6,109,115),(9,132,135),(10,0,2),(32,126,60),(33,167,104),(15,76,81),(16,39,46),(22,82,12),(26,56,26),(35,24,198),(34,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,12,5),(3,4,51),(25,37,125),(4,4,14),(21,114,119),(31,199,131),(18,36,55),(8,61,2),(7,12,15),(12,22,25),(11,35,36),(32,51,194),(33,153,93),(13,2,4),(14,19,23),(23,37,9),(29,21,13),(35,147,112),(34,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,10,15),(3,49,58),(25,55,5),(4,68,83),(21,60,70),(31,173,98),(20,20,6),(5,102,116),(6,82,96),(9,106,111),(10,24,31),(32,176,105),(33,17,144),(15,20,31),(16,86,103),(22,48,122),(30,32,16),(35,186,152),(34,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,10,15),(3,27,58),(25,36,24),(4,112,164),(21,123,137),(31,50,196),(19,15,43),(5,46,89),(6,1,43),(9,37,50),(10,27,38),(32,133,70),(33,172,110),(15,102,2),(16,31,71),(22,99,34),(26,36,28),(35,25,204),(34,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,12,5),(3,4,51),(25,127,125),(4,53,104),(21,157,2),(31,132,67),(17,18,49),(5,29,77),(6,121,23),(9,45,60),(10,117,129),(32,25,162),(33,53,191),(15,24,65),(16,29,77),(22,76,9),(26,59,58),(35,143,115),(34,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,6,13),(3,59,1),(25,135,141),(4,122,22),(21,122,140),(31,190,127),(19,26,8),(5,22,70),(6,108,15),(9,98,119),(10,127,8),(32,135,76),(33,174,111),(15,62,110),(16,130,30),(22,56,132),(28,3,4),(35,26,1),(34,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,20,9),(3,46,23),(25,39,82),(4,134,54),(21,117,145),(31,45,194),(19,4,30),(5,115,42),(6,38,107),(9,80,102),(10,52,78),(32,142,84),(33,176,115),(15,124,54),(16,23,95),(22,117,54),(26,15,34),(35,27,5),(34,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,0,21),(3,20,17),(25,130,30),(4,70,5),(21,148,10),(31,126,64),(17,0,36),(5,99,33),(6,12,92),(9,85,113),(10,4,30),(32,29,179),(33,56,6),(15,44,123),(16,22,102),(22,93,32),(26,39,61),(35,149,116),(34,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,14,17),(3,61,44),(25,80,138),(4,76,20),(21,168,27),(31,141,82),(17,50,35),(8,50,27),(7,23,1),(12,0,13),(11,13,28),(32,32,182),(33,119,68),(13,12,54),(14,10,45),(23,33,6),(29,24,11),(35,201,164),(34,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,12,5),(3,32,51),(25,96,20),(4,149,91),(21,112,149),(31,105,52),(19,23,10),(5,62,14),(6,104,58),(9,51,90),(10,120,12),(32,148,93),(33,178,120),(15,48,3),(16,62,17),(22,29,118),(30,36,11),(35,30,8),(34,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,2,11),(3,47,11),(25,57,7),(4,57,26),(21,82,121),(31,87,37),(18,59,45),(5,25,140),(6,53,20),(9,27,63),(10,94,128),(32,68,28),(33,97,48),(15,49,18),(16,108,76),(22,116,63),(28,5,27),(35,110,86),(34,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,4,1),(3,21,6),(25,145,106),(4,163,129),(21,108,155),(31,177,118),(19,0,34),(5,12,129),(6,32,6),(9,33,74),(10,42,84),(32,156,103),(33,181,128),(15,108,83),(16,106,82),(22,92,38),(28,16,8),(35,34,9),(34,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,14,17),(3,61,44),(25,19,138),(4,132,108),(21,31,93),(31,68,25),(20,1,22),(5,134,117),(6,2,127),(9,130,39),(10,68,113),(32,6,149),(33,23,171),(15,51,34),(16,10,2),(22,55,7),(26,2,54),(35,200,167),(34,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,18,19),(3,9,30),(25,47,42),(4,16,11),(21,105,160),(31,26,191),(19,16,12),(5,104,101),(6,101,97),(9,10,53),(10,109,14),(32,163,117),(33,182,133),(15,30,28),(16,9,6),(22,6,101),(26,46,42),(35,37,11),(34,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,12,5),(3,66,51),(25,63,65),(4,74,77),(21,73,125),(31,79,34),(18,42,31),(5,94,95),(6,86,87),(9,68,116),(10,121,28),(32,77,43),(33,99,57),(15,72,74),(16,98,99),(22,128,85),(28,28,29),(35,111,93),(34,0,94),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [972519, 975249, 978189, 979974, 980079, 983754, 984699, 984804, 991419, 1094424, 1096314, 1097154, 1098099, 1099149, 1107654, 1108599, 1111329, 1117104, 1124664, 1127499, 1134954, 1141674] [
  [(0,0,0),(0,0,1),(1,1,7),(2,6,13),(3,48,1),(25,72,81),(4,146,152),(21,29,95),(31,137,89),(20,15,12),(5,86,91),(6,72,79),(9,121,25),(10,132,41),(32,13,161),(33,25,179),(15,112,119),(16,48,51),(22,115,69),(30,25,26),(35,202,169),(34,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,12,5),(3,22,51),(25,86,104),(4,114,128),(21,154,38),(31,121,75),(17,12,10),(8,46,51),(7,58,60),(12,33,52),(11,39,56),(32,45,12),(33,123,85),(13,37,41),(14,0,7),(23,41,26),(29,9,14),(35,3,174),(34,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,10,15),(3,0,58),(25,101,128),(4,27,46),(21,100,163),(31,90,47),(19,41,38),(5,53,71),(6,26,48),(9,126,43),(10,33,87),(32,172,121),(33,183,142),(15,93,111),(16,44,63),(22,68,18),(30,7,17),(35,39,17),(34,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,8,3),(3,54,65),(25,35,76),(4,123,150),(21,152,39),(31,49,8),(17,27,24),(8,34,45),(7,43,51),(12,57,23),(11,23,42),(32,48,16),(33,126,89),(13,17,31),(14,40,49),(23,28,10),(27,6,11),(35,4,178),(34,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,4,1),(3,53,6),(25,114,2),(4,88,115),(21,67,128),(31,148,100),(18,3,64),(5,43,66),(6,14,39),(9,42,97),(10,46,102),(32,78,46),(33,100,62),(15,134,19),(16,3,20),(22,46,2),(26,7,16),(35,113,96),(34,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,18,19),(3,19,30),(25,59,109),(4,93,131),(21,88,151),(31,164,116),(18,56,58),(8,26,41),(7,24,45),(12,43,6),(11,32,54),(32,82,50),(33,166,129),(13,55,7),(14,59,16),(23,16,53),(29,10,19),(35,158,136),(34,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,4,1),(3,12,6),(25,134,40),(4,127,9),(21,147,43),(31,189,147),(17,37,42),(8,24,36),(7,19,42),(12,26,47),(11,2,30),(32,49,21),(33,127,92),(13,0,14),(14,20,31),(23,12,47),(24,6,14),(35,6,181),(34,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,0,21),(3,10,17),(25,68,118),(4,94,136),(21,64,131),(31,72,32),(18,11,15),(5,18,52),(6,120,11),(9,105,20),(10,11,67),(32,83,52),(33,102,64),(15,95,129),(16,89,127),(22,5,105),(28,20,31),(35,114,99),(34,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,12,5),(3,22,51),(25,26,104),(4,13,63),(21,23,103),(31,56,20),(20,11,14),(5,126,30),(6,69,118),(9,77,129),(10,123,47),(32,24,183),(33,30,185),(15,99,9),(16,0,37),(22,91,50),(26,24,60),(35,2,177),(34,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,4,1),(3,42,6),(25,77,85),(4,109,121),(21,85,89),(31,107,108),(17,14,16),(5,3,8),(6,131,138),(9,24,28),(10,60,65),(32,107,108),(33,82,84),(15,64,70),(16,113,122),(22,28,30),(30,6,8),(35,170,172),(34,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,20,9),(3,25,23),(25,84,102),(4,25,36),(21,36,41),(31,166,168),(19,21,24),(5,133,4),(6,114,125),(9,80,83),(10,73,78),(32,33,39),(33,9,10),(15,104,116),(16,61,75),(22,14,15),(26,1,10),(35,60,61),(34,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,10,15),(3,18,58),(25,90,111),(4,82,97),(21,25,28),(31,92,94),(18,14,21),(8,4,14),(7,13,20),(12,51,55),(11,4,8),(32,150,153),(33,188,189),(13,11,19),(14,26,33),(23,11,13),(29,25,2),(35,182,184),(34,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,18,19),(3,9,30),(25,22,42),(4,117,137),(21,96,104),(31,119,125),(17,4,8),(8,1,13),(7,10,18),(12,35,38),(11,40,41),(32,109,113),(33,147,149),(13,22,33),(14,46,55),(23,1,5),(24,18,2),(35,21,23),(34,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,0,21),(3,2,17),(25,25,53),(4,119,141),(21,83,91),(31,35,38),(17,28,33),(5,118,138),(6,94,111),(9,85,92),(10,21,30),(32,111,116),(33,83,88),(15,27,42),(16,59,81),(22,127,130),(26,18,33),(35,173,175),(34,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,6,13),(3,69,1),(25,0,58),(4,96,143),(21,3,19),(31,71,76),(18,5,12),(5,72,113),(6,27,66),(9,110,124),(10,13,22),(32,158,167),(33,121,130),(15,67,105),(16,53,94),(22,53,62),(26,19,51),(35,131,139),(34,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,14,17),(3,61,44),(25,80,138),(4,132,20),(21,77,93),(31,97,104),(17,54,1),(5,67,110),(6,21,63),(9,64,79),(10,89,103),(32,118,120),(33,86,95),(15,86,128),(16,105,5),(22,45,51),(30,38,10),(35,176,183),(34,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,20,9),(3,34,23),(25,95,16),(4,103,160),(21,20,33),(31,85,91),(18,62,6),(8,37,57),(7,37,55),(12,8,17),(11,18,26),(32,160,173),(33,190,4),(13,25,46),(14,24,41),(23,17,20),(29,17,5),(35,188,194),(34,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,20,9),(3,57,23),(25,49,142),(4,106,24),(21,171,22),(31,139,150),(18,41,51),(5,23,85),(6,98,16),(9,88,108),(10,77,97),(32,165,177),(33,122,135),(15,130,50),(16,97,15),(22,113,123),(30,40,23),(35,135,142),(34,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,18,19),(3,62,30),(25,93,69),(4,55,147),(21,26,63),(31,149,163),(19,39,9),(5,124,58),(6,42,117),(9,10,38),(10,125,14),(32,47,56),(33,16,26),(15,14,87),(16,43,126),(22,44,59),(26,23,14),(35,68,72),(34,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,20,9),(3,34,23),(25,31,16),(4,162,89),(21,66,98),(31,21,33),(17,48,9),(5,111,51),(6,18,102),(9,19,47),(10,79,107),(32,124,139),(33,91,101),(15,73,17),(16,42,133),(22,21,35),(26,49,41),(35,185,197),(34,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,0,21),(3,41,17),(25,3,12),(4,135,87),(21,8,46),(31,144,161),(18,4,32),(8,47,29),(7,11,61),(12,18,31),(11,55,10),(32,178,198),(33,194,19),(13,62,47),(14,38,21),(23,44,52),(24,7,9),(35,196,205),(34,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,8,3),(3,54,65),(25,35,76),(4,18,150),(21,53,106),(31,13,29),(17,30,55),(5,31,9),(6,51,25),(9,54,96),(10,106,5),(32,132,155),(33,94,108),(15,96,71),(16,33,12),(22,39,58),(26,25,45),(35,189,203),(34,0,13),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [1148289, 1149129, 1154904, 1157739, 1159629, 1161519, 1164249, 1167189, 1170969, 1173699, 1173804, 1175694, 1176639, 1178424, 1178529, 1182204, 1183149, 1183254, 1186089, 1292874, 1293819, 1298544] [
  [(0,0,0),(0,0,1),(1,3,7),(2,20,9),(3,68,23),(25,1,62),(4,86,75),(21,18,78),(31,0,18),(19,1,20),(5,0,132),(6,0,135),(9,29,76),(10,82,124),(32,57,75),(33,18,36),(15,100,88),(16,79,67),(22,121,1),(30,27,4),(35,70,80),(34,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,10,15),(3,60,58),(25,6,71),(4,155,148),(21,0,55),(31,133,158),(18,49,16),(8,8,3),(7,31,26),(12,34,50),(11,9,29),(32,187,10),(33,2,27),(13,10,8),(14,34,29),(23,51,62),(24,1,10),(35,199,7),(34,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,10,15),(3,7,58),(25,112,44),(4,3,12),(21,153,35),(31,186,4),(18,25,61),(5,105,114),(6,93,99),(9,134,48),(10,54,105),(32,191,17),(33,131,155),(15,101,106),(16,124,132),(22,65,89),(28,33,19),(35,146,156),(34,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,12,5),(3,55,51),(25,51,146),(4,99,113),(21,14,84),(31,57,81),(19,17,2),(5,92,103),(6,71,83),(9,5,57),(10,7,55),(32,61,81),(33,20,38),(15,22,32),(16,119,136),(22,37,67),(28,10,32),(35,71,82),(34,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,6,13),(3,37,1),(25,66,14),(4,10,29),(21,150,37),(31,109,140),(18,43,8),(5,80,98),(6,57,74),(9,58,118),(10,17,70),(32,196,22),(33,132,157),(15,60,77),(16,69,87),(22,20,47),(30,0,29),(35,148,159),(34,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,0,21),(3,20,17),(25,75,30),(4,70,95),(21,116,10),(31,170,193),(20,16,4),(5,68,93),(6,45,64),(9,117,26),(10,32,86),(32,102,129),(33,56,80),(15,103,123),(16,22,41),(22,3,32),(26,53,35),(35,28,46),(34,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,6,13),(3,69,1),(25,88,58),(4,47,73),(21,68,132),(31,157,184),(17,13,51),(8,39,54),(7,47,56),(12,30,53),(11,50,17),(32,146,180),(33,159,187),(13,34,43),(14,48,1),(23,56,14),(27,9,3),(35,38,49),(34,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,4,1),(3,42,6),(25,103,85),(4,109,154),(21,9,89),(31,120,156),(19,42,25),(5,36,74),(6,140,33),(9,125,44),(10,69,126),(32,64,92),(33,21,43),(15,80,118),(16,19,50),(22,98,124),(26,29,21),(35,73,83),(34,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,14,17),(3,8,44),(25,124,120),(4,84,138),(21,110,15),(31,24,51),(20,28,18),(5,19,63),(6,110,13),(9,93,9),(10,96,15),(32,110,137),(33,59,87),(15,26,66),(16,60,107),(22,64,95),(30,15,12),(35,32,47),(34,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,20,9),(3,57,23),(25,137,142),(4,56,111),(21,61,135),(31,9,40),(17,38,26),(8,16,40),(7,4,34),(12,24,48),(11,22,46),(32,152,192),(33,161,192),(13,59,16),(14,8,27),(23,24,36),(29,4,8),(35,40,52),(34,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,16,7),(3,56,36),(25,70,73),(4,28,81),(21,144,44),(31,102,135),(18,13,65),(5,6,54),(6,88,141),(9,100,21),(10,45,110),(32,2,27),(33,137,165),(15,84,132),(16,58,112),(22,36,72),(30,31,33),(35,151,163),(34,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,10,15),(3,38,58),(25,78,89),(4,90,158),(21,109,17),(31,162,192),(20,5,27),(5,137,49),(6,76,130),(9,8,78),(10,56,122),(32,114,143),(33,60,90),(15,125,40),(16,14,64),(22,19,52),(26,32,38),(35,33,48),(34,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,18,19),(3,29,30),(25,8,23),(4,124,34),(21,4,92),(31,187,11),(19,13,7),(5,130,45),(6,67,122),(9,109,30),(10,133,59),(32,69,101),(33,22,51),(15,7,61),(16,54,117),(22,13,43),(30,3,5),(35,75,87),(34,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,16,7),(3,14,36),(25,92,117),(4,62,133),(21,56,139),(31,146,181),(17,53,43),(8,0,33),(7,59,16),(12,46,16),(11,1,34),(32,157,197),(33,163,193),(13,42,5),(14,44,13),(23,0,21),(27,2,4),(35,41,53),(34,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,12,5),(3,13,51),(25,17,38),(4,35,100),(21,141,48),(31,31,62),(18,34,17),(5,119,39),(6,52,112),(9,17,86),(10,10,74),(32,5,31),(33,140,168),(15,45,107),(16,13,73),(22,135,27),(26,55,4),(35,153,165),(34,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,4,1),(3,53,6),(25,114,2),(4,41,115),(21,159,79),(31,46,77),(18,20,7),(8,59,31),(7,48,8),(12,32,1),(11,15,44),(32,7,35),(33,13,39),(13,13,49),(14,4,35),(23,46,3),(29,7,12),(35,0,16),(34,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,12,5),(3,45,51),(25,41,83),(4,69,153),(21,52,142),(31,70,106),(17,6,56),(8,56,28),(7,44,5),(12,14,44),(11,48,21),(32,159,1),(33,164,1),(13,24,56),(14,25,56),(23,43,59),(24,3,8),(35,43,57),(34,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,8,3),(3,43,65),(25,119,9),(4,42,120),(21,138,51),(31,172,2),(18,46,39),(5,96,24),(6,17,89),(9,81,4),(10,112,39),(32,8,38),(33,141,173),(15,10,78),(16,104,32),(22,97,129),(28,12,22),(35,154,168),(34,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,10,15),(3,18,58),(25,61,111),(4,139,65),(21,174,94),(31,43,74),(19,36,29),(5,81,17),(6,137,75),(9,87,16),(10,58,131),(32,74,115),(33,24,55),(15,68,8),(16,101,35),(22,74,107),(28,24,2),(35,78,91),(34,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,12,5),(3,4,51),(25,127,125),(4,53,104),(21,157,2),(31,1,67),(17,41,34),(5,78,125),(6,24,73),(9,131,13),(10,20,37),(32,25,87),(33,114,191),(15,115,21),(16,131,26),(22,120,57),(30,43,41),(35,13,50),(34,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,20,9),(3,68,23),(25,60,62),(4,86,144),(21,50,78),(31,23,96),(20,21,17),(5,73,120),(6,19,68),(9,95,114),(10,101,116),(32,186,53),(33,78,150),(15,135,41),(16,28,80),(22,111,49),(28,21,23),(35,55,90),(34,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,16,7),(3,24,36),(25,11,27),(4,92,2),(21,47,81),(31,159,28),(20,0,24),(5,48,108),(6,124,46),(9,14,32),(10,63,83),(32,189,55),(33,79,152),(15,97,16),(16,125,36),(22,73,8),(30,28,35),(35,56,94),(34,0,35),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [1307049, 1308939, 1309779, 1313664, 1315449, 1346739, 1353354, 1361754, 1367529, 1372149, 1372254, 1375089, 1376874, 1376979, 1380654, 1384539, 1386324, 1387374, 1388319, 1484604, 1492269, 1494999] [
  [(0,0,0),(0,0,1),(1,9,7),(2,0,21),(3,20,17),(25,130,30),(4,70,5),(21,148,10),(31,195,64),(17,20,17),(5,5,83),(6,62,139),(9,36,65),(10,50,76),(32,29,100),(33,117,6),(15,1,75),(16,116,49),(22,134,81),(30,30,1),(35,18,58),(34,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,16,7),(3,5,36),(25,140,48),(4,142,71),(21,115,146),(31,42,124),(19,28,27),(5,136,76),(6,47,128),(9,91,122),(10,64,92),(32,145,30),(33,41,118),(15,38,121),(16,65,11),(22,119,66),(26,30,57),(35,97,126),(34,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,6,13),(3,69,1),(25,0,58),(4,47,143),(21,99,132),(31,183,55),(18,27,28),(8,6,48),(7,53,21),(12,58,11),(11,58,12),(32,63,147),(33,33,107),(13,53,21),(14,28,6),(23,50,31),(29,15,22),(35,20,65),(34,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,12,5),(3,32,51),(25,96,20),(4,149,91),(21,112,149),(31,180,52),(19,40,45),(5,112,61),(6,8,103),(9,5,40),(10,25,55),(32,148,37),(33,42,120),(15,4,91),(16,18,111),(22,80,22),(28,1,17),(35,98,129),(34,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,10,15),(3,18,58),(25,28,111),(4,82,39),(21,164,28),(31,136,15),(17,25,29),(8,58,43),(7,32,7),(12,4,19),(11,19,31),(32,34,112),(33,188,70),(13,40,19),(14,26,11),(23,35,13),(29,6,20),(35,67,102),(34,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,6,13),(3,26,1),(25,52,100),(4,33,61),(21,97,166),(31,86,188),(19,18,35),(5,75,106),(6,40,70),(9,0,59),(10,40,99),(32,174,58),(33,50,143),(15,11,37),(16,92,123),(22,71,25),(30,18,34),(35,103,150),(34,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,18,19),(3,40,30),(25,15,87),(4,101,156),(21,58,133),(31,66,175),(18,53,9),(5,38,88),(6,132,36),(9,120,35),(10,16,80),(32,86,199),(33,169,65),(15,12,53),(16,1,34),(22,11,114),(28,26,9),(35,187,35),(34,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,6,13),(3,37,1),(25,66,14),(4,110,29),(21,80,158),(31,14,112),(18,57,24),(8,11,44),(7,63,28),(12,39,7),(11,59,33),(32,91,4),(33,37,138),(13,44,9),(14,36,2),(23,39,25),(24,13,4),(35,29,81),(34,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,6,13),(3,59,1),(25,21,141),(4,122,49),(21,49,140),(31,61,171),(18,35,1),(5,107,41),(6,22,100),(9,12,89),(10,43,118),(32,95,11),(33,174,72),(15,35,110),(16,130,57),(22,26,132),(28,15,11),(35,190,42),(34,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,6,13),(3,16,1),(25,43,34),(4,0,98),(21,136,59),(31,101,6),(17,7,44),(8,52,30),(7,25,2),(12,10,45),(11,0,38),(32,59,171),(33,5,103),(13,18,58),(14,15,50),(23,58,42),(29,27,23),(35,76,117),(34,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,2,11),(3,15,11),(25,121,113),(4,126,66),(21,45,143),(31,197,95),(18,47,18),(5,82,26),(6,126,77),(9,75,6),(10,9,85),(32,96,15),(33,175,73),(15,136,82),(16,74,21),(22,126,96),(30,21,19),(35,193,44),(34,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,4,1),(3,64,6),(25,64,67),(4,64,19),(21,90,6),(31,69,182),(19,37,14),(5,65,21),(6,105,61),(9,84,18),(10,98,35),(32,193,79),(33,54,156),(15,55,13),(16,72,24),(22,104,75),(30,37,39),(35,108,157),(34,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,2,11),(3,47,11),(25,144,7),(4,8,118),(21,134,65),(31,30,143),(17,19,57),(8,42,21),(7,6,57),(12,37,9),(11,47,24),(32,62,175),(33,7,106),(13,1,48),(14,52,32),(23,40,32),(27,15,1),(35,77,121),(34,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,20,9),(3,46,23),(25,74,82),(4,134,85),(21,42,145),(31,128,27),(18,60,40),(5,55,13),(6,90,50),(9,127,73),(10,111,49),(32,99,20),(33,176,77),(15,98,54),(16,23,129),(22,87,54),(26,44,50),(35,195,45),(34,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,12,5),(3,13,51),(25,17,38),(4,140,100),(21,69,167),(31,142,44),(18,50,29),(8,32,15),(7,62,49),(12,22,56),(11,57,36),(32,104,23),(33,40,145),(13,39,23),(14,12,57),(23,30,19),(29,0,3),(35,36,85),(34,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,18,19),(3,52,30),(25,116,4),(4,79,52),(21,86,11),(31,138,39),(19,11,47),(5,15,135),(6,34,9),(9,56,1),(10,18,108),(32,200,90),(33,58,160),(15,120,94),(16,114,91),(22,17,131),(28,18,25),(35,109,162),(34,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,16,7),(3,33,36),(25,46,94),(4,23,161),(21,130,71),(31,93,3),(17,47,32),(8,18,5),(7,46,35),(12,29,3),(11,16,51),(32,65,184),(33,8,109),(13,32,20),(14,9,62),(23,8,54),(29,18,26),(35,79,122),(34,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,20,9),(3,25,23),(25,54,102),(4,25,1),(21,111,41),(31,10,122),(17,11,52),(5,2,127),(6,10,136),(9,70,15),(10,114,57),(32,66,185),(33,136,44),(15,39,25),(16,110,93),(22,133,109),(28,30,6),(35,31,84),(34,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,6,13),(3,16,1),(25,132,34),(4,51,40),(21,7,118),(31,36,155),(20,9,29),(5,141,123),(6,4,134),(9,23,115),(10,48,134),(32,36,136),(33,96,12),(15,58,43),(16,16,4),(22,125,103),(26,6,22),(35,74,120),(34,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,12,5),(3,22,51),(25,143,104),(4,114,38),(21,16,38),(31,12,165),(18,48,22),(8,35,62),(7,17,54),(12,40,49),(11,3,14),(32,169,106),(33,61,11),(13,35,60),(14,22,51),(23,57,2),(27,14,12),(35,54,119),(34,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,6,13),(3,26,1),(25,115,100),(4,33,125),(21,129,166),(31,113,60),(20,8,25),(5,10,97),(6,59,3),(9,71,99),(10,61,91),(32,80,41),(33,113,63),(15,46,131),(16,40,134),(22,61,78),(28,14,13),(35,89,161),(34,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,12,5),(3,4,51),(25,127,125),(4,4,104),(21,87,119),(31,99,48),(17,58,39),(8,9,55),(7,50,27),(12,14,27),(11,5,21),(32,127,72),(33,28,170),(13,6,51),(14,58,39),(23,22,29),(24,12,11),(35,95,166),(34,0,57),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_4 : checkRows orbitTable [1496049, 1504554, 1507389, 1514004, 1517679, 1518624, 1521564, 1522404, 1524399, 1531854, 1535739, 1538574, 1545189, 1546029, 1558419] [
  [(0,0,0),(0,0,1),(1,4,7),(2,16,7),(3,67,36),(25,131,133),(4,6,105),(21,62,101),(31,19,176),(17,21,3),(5,131,87),(6,29,123),(9,31,67),(10,88,119),(32,128,73),(33,154,105),(15,127,79),(16,88,38),(22,24,41),(26,62,63),(35,51,118),(34,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,0,21),(3,63,17),(25,107,136),(4,145,107),(21,161,30),(31,53,7),(18,0,52),(5,90,57),(6,106,81),(9,52,94),(10,75,115),(32,181,123),(33,0,146),(15,29,5),(16,84,52),(22,94,112),(26,0,13),(35,12,88),(34,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,2,11),(3,35,11),(25,45,91),(4,80,58),(21,21,76),(31,134,84),(19,6,46),(5,69,50),(6,85,65),(9,66,107),(10,23,66),(32,54,19),(33,76,34),(15,89,69),(16,83,56),(22,70,90),(26,17,40),(35,123,10),(34,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,14,17),(3,50,44),(25,10,79),(4,159,151),(21,156,32),(31,114,65),(18,30,23),(5,34,27),(6,35,28),(9,34,82),(10,1,44),(32,188,131),(33,3,151),(15,90,85),(16,128,120),(22,10,33),(30,24,42),(35,14,92),(34,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,6,13),(3,16,1),(25,105,34),(4,0,7),(21,173,59),(31,130,83),(18,19,10),(8,22,25),(7,40,41),(12,39,59),(11,11,33),(32,190,134),(33,66,29),(13,36,38),(14,53,54),(23,55,7),(24,5,16),(35,63,127),(34,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,14,17),(3,8,44),(25,33,120),(4,37,43),(21,75,126),(31,160,110),(17,5,61),(8,20,23),(7,33,39),(12,20,41),(11,43,7),(32,140,94),(33,32,184),(13,45,52),(14,14,18),(23,49,60),(27,0,10),(35,100,171),(34,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,12,5),(3,55,51),(25,51,146),(4,99,113),(21,14,84),(31,129,81),(19,33,31),(5,139,7),(6,116,133),(9,103,11),(10,51,104),(32,61,26),(33,81,38),(15,113,126),(16,70,85),(22,86,110),(26,5,43),(35,125,15),(34,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,2,11),(3,47,11),(25,57,7),(4,8,26),(21,170,65),(31,58,17),(18,38,33),(8,7,17),(7,14,22),(12,2,28),(11,53,20),(32,195,141),(33,67,31),(13,15,26),(14,30,37),(23,38,45),(29,1,16),(35,64,130),(34,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,14,17),(3,28,44),(25,139,98),(4,44,60),(21,40,113),(31,5,169),(17,45,40),(5,121,1),(6,95,113),(9,112,22),(10,3,53),(32,144,98),(33,158,116),(15,36,52),(16,68,90),(22,60,88),(26,20,9),(35,59,124),(34,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,16,7),(3,33,36),(25,110,94),(4,23,59),(21,165,71),(31,123,80),(18,63,2),(8,53,63),(7,52,3),(12,54,21),(11,27,49),(32,0,151),(33,69,35),(13,50,61),(14,47,3),(23,61,18),(24,0,17),(35,66,138),(34,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,0,21),(3,2,17),(25,56,53),(4,119,17),(21,5,91),(31,117,78),(19,19,22),(5,60,109),(6,7,55),(9,132,62),(10,81,2),(32,67,40),(33,83,46),(15,0,42),(16,59,109),(22,102,130),(26,48,47),(35,128,19),(34,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,2,11),(3,47,11),(25,144,7),(4,57,118),(21,34,121),(31,200,167),(17,22,31),(5,44,100),(6,129,41),(9,3,72),(10,29,93),(32,154,119),(33,162,125),(15,57,109),(16,55,115),(22,79,108),(26,8,11),(35,62,133),(34,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,14,17),(3,61,44),(25,108,138),(4,132,48),(21,1,93),(31,185,153),(19,44,3),(5,11,79),(6,80,5),(9,123,46),(10,6,72),(32,71,44),(33,86,52),(15,59,128),(16,105,27),(22,16,51),(30,9,20),(35,132,22),(34,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,4,1),(3,53,6),(25,114,2),(4,41,115),(21,159,79),(31,111,77),(18,44,54),(8,19,49),(7,0,36),(12,12,42),(11,37,6),(32,7,170),(33,71,39),(13,57,27),(14,42,17),(23,15,27),(24,15,19),(35,69,145),(34,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,16,7),(3,14,36),(25,29,117),(4,116,67),(21,102,24),(31,152,115),(20,13,19),(5,84,37),(6,119,78),(9,61,133),(10,95,34),(32,122,89),(33,124,98),(15,63,23),(16,45,8),(22,42,84),(26,27,3),(35,101,192),(34,0,72),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (checkRows_sound orbitTable_ok rowChunk_4))))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 :=
  A249609OrbitProof.all_rows
