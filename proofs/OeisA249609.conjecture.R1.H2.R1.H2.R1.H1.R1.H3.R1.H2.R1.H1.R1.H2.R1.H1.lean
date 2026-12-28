import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic

/- Binary long-division shared-orbit parity certificate for column 22 (181 rows, 25 orbits). -/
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
private def orb2 : Orbit := (10082827755, 649761176, [
  (3695,3307674493,0), (7560,1566381881,1), (11255,2391053788,0), (15120,2483002586,1), (18815,1474433083,1), (22680,3399623291,0),
  (26375,557812378,1), (30240,4316243996,0), (33935,9724019428,0), (37800,5232864701,1), (41495,8807398723,0), (45360,6149485406,1),
  (49055,7890778018,0), (52920,7066106111,1), (56615,6974157313,1), (60480,7982726816,0), (64175,6057536608,0), (68040,8899347521,0),
  (71735,5140915903,0), (75600,9815968226,1), (79295,4224295198,1), (83160,649761176,0)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (1058696914275, 1404320534, [
  (18815,364677087037,0), (22680,922608129059,0), (45360,785115023309,1), (90720,510128811809,0), (113400,372635706059,0), (136080,235142600309,0),
  (158760,97649494559,1), (177575,268431913012,0), (181440,1018853303084,1), (204120,881360197334,1), (226800,743867091584,0), (249480,606373985834,1),
  (272160,468880880084,1), (294840,331387774334,1), (317520,193894668584,0), (336335,172186738987,1), (340200,56401562834,1), (362880,977605371359,0),
  (385560,840112265609,0), (408240,702619159859,1), (430920,565126054109,0), (453600,427632948359,1), (476280,290139842609,1), (495095,75941564962,1),
  (498960,152646736859,1), (544320,936357439634,1), (567000,798864333884,1), (589680,661371228134,0), (612360,523878122384,1), (635040,386385016634,0),
  (653855,1038393305212,0), (657720,248891910884,0), (680400,111398805134,0), (703080,1032602613659,0), (725760,895109507909,0), (748440,757616402159,1),
  (771120,620123296409,1), (793800,482630190659,1), (812615,942148131187,1), (816480,345137084909,1), (839160,207643979159,0), (861840,70150873409,0),
  (884520,991354681934,0), (907200,853861576184,0), (929880,716368470434,1), (952560,578875364684,0), (971375,845902957162,1), (975240,441382258934,1),
  (997920,303889153184,1), (1020600,166396047434,1), (1043280,28902941684,0), (1065960,950106750209,1), (1088640,812613644459,0), (1111320,675120538709,1),
  (1130135,749657783137,1), (1134000,537627432959,0), (1156680,400134327209,0), (1179360,262641221459,1), (1202040,125148115709,1), (1224720,1046351924234,1),
  (1247400,908858818484,1), (1270080,771365712734,1), (1288895,653412609112,0), (1292760,633872606984,0), (1315440,496379501234,0), (1338120,358886395484,0),
  (1360800,221393289734,1), (1383480,83900183984,0), (1406160,1005103992509,1), (1428840,867610886759,1), (1447655,557167435087,1), (1451520,730117781009,0),
  (1474200,592624675259,0), (1496880,455131569509,0), (1519560,317638463759,0), (1542240,180145358009,1), (1564920,42652252259,0), (1587600,963856060784,0),
  (1606415,460922261062,1), (1610280,826362955034,1), (1632960,688869849284,0), (1655640,551376743534,0), (1678320,413883637784,0), (1701000,276390532034,0),
  (1746360,1404320534,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (1077858849375, 692868259, [
  (789935,522902221187,1), (1190700,738862868134,1), (1470335,285866595437,0), (1640435,765537113687,1), (2041200,342248140009,0), (2490935,1008172006187,0),
  (2551500,966566382634,1), (3001235,291465862187,1), (3341435,172948049312,0), (3402000,569951654509,0), (3742200,626877533134,0), (5552735,1019370539687,1),
  (5892935,900852726812,0), (6743435,65628769937,1), (7144200,118277470009,0), (8505000,345980984509,1), (8675100,913373348509,0), (8845200,402906863134,0),
  (9805235,76827303437,1), (10376100,120143892259,1), (10995935,200944383062,1), (11056500,233995649509,0), (11907000,915239770759,1), (12247200,972165649384,1),
  (12696935,686214168062,0), (13547435,928849060562,1), (13608000,122010314509,1), (14057735,212142916562,1), (14458500,803254435759,0), (14798700,860180314384,0),
  (15309000,406639707634,1), (16098935,578894888687,0), (16159500,10024979509,0), (16329600,577417343509,1), (16779335,341859262937,1), (16949435,821529781187,0),
  (17010000,691269100759,1), (17799935,1064164673687,0), (18030600,862046736634,0), (18650435,228940716812,0), (18881100,465432008509,0), (19051200,1032824372509,1),
  (21262500,863913158884,1), (21602700,920839037509,1), (23303700,127609581259,1), (23413235,725409035312,0), (23984100,241461338509,1), (24154200,808853702509,1),
  (24603935,849526114937,1), (25004700,412238974384,0), (25964735,375454863437,1), (26365500,639942488884,1), (27216000,243327760759,1), (28236600,414105396634,1),
  (28686335,505171209812,1), (28856435,984841728062,0), (29767500,131342425759,0), (30107700,188268304384,1), (30557435,392252663687,0), (31407935,634887556187,0),
  (31468500,415971818884,0), (32768735,160816304687,1), (33169500,700601212009,1), (33619235,403451197187,1), (33959435,284933384312,0), (34020000,303986483884,0),
  (34190100,871378847884,0), (34870500,985230605134,1), (35320235,888720982187,0), (35721000,588615877009,0), (37762200,930171148759,1), (39062435,662883889937,0),
  (39742835,425848264187,0), (40423235,188812638437,1), (41273735,431447530937,1), (41613935,312929718062,0), (41844600,535422842884,0), (42464435,555564610562,0),
  (42865200,706200478759,0), (42974735,916717315937,1), (43314935,798199503062,0), (44226000,933903993259,1), (44396100,423437507884,1), (44566200,990829871884,0),
  (46546835,211209705437,1), (46777500,821918658259,1), (47628000,425303930134,0), (48928235,459443864687,1), (49948835,103890426062,0), (50519700,370244473759,0),
  (51030000,994562716384,0), (51479735,109489692812,0), (52050600,87481502884,0), (52500335,831795103562,1), (52670435,233606772437,1), (52731000,201333260134,0),
  (53071200,258259138759,1), (53180735,594759477812,0), (53581500,882577381384,1), (55221935,961511449937,0), (55622700,146273803759,0), (56133000,770592046384,0),
  (56582735,487440198437,1), (58854600,148140226009,0), (59024700,715532590009,0), (59134235,137486026562,0), (59535000,261991983259,1), (60324935,261603106187,1),
  (60725700,1000161983134,0), (61175435,504237998687,1), (61685735,865390704062,0), (61855835,267202372937,1), (62086500,150006648259,0), (62426700,206932526884,1),
  (62937000,831250769509,0), (63957600,1002028405384,0), (64577435,396918719312,0), (64638000,38021313259,0), (65427935,639553611812,1), (66339000,322650706384,1),
  (67128935,46964547437,0), (67189500,1003894827634,0), (67529700,1060820706259,0), (67639235,408117252812,0), (67809335,887787771062,1), (68040000,607280099509,0),
  (68489735,650752145312,0), (69680435,774869224937,1), (70530935,1017504117437,0), (70931700,552220643134,1), (71612100,666072400384,1), (72231935,424915053062,0),
  (72462600,269457672259,0), (72632700,836850036259,0), (73082435,667549945562,0), (73483200,440235308134,1), (73993500,1064553550759,0), (74443235,193478694062,1),
  (74783435,74960881187,1), (74844000,667938822634,1), (76144235,678748479062,1), (76885200,1009494094384,0), (77565600,45487002259,1), (78586200,216264638134,1),
  (79035935,210276494312,1), (79546235,571429199687,1), (79716335,1051099717937,1), (79947000,443968152634,1), (80287200,500894031259,1), (80797500,47353424509,0),
  (81247235,1056698984687,0), (81818100,218131060384,1), (82267835,701145546062,1), (82437935,102957214937,1), (83288435,345592107437,1), (84138935,588226999937,1),
  (84199500,616612210759,0), (84649235,949379705312,1), (84989435,830861892437,0), (85499735,114155748437,1), (86350235,356790640937,0), (88452000,789256268884,0),
  (88792200,846182147509,1), (88901735,6836469062,0), (89922335,729141879812,0), (90493200,52952691259,0), (90772835,971776772312,1), (90942935,373588441187,0),
  (91854000,280656205759,1), (92643935,858858226187,1), (92704500,961900327009,0), (93044700,1018826205634,0), (94004735,384786974687,1), (94855235,627421867187,0),
  (95195435,508904054312,0), (95256000,849914992009,1), (95596200,906840870634,0), (96446700,510226142509,0), (97746935,158949882437,0), (97977600,227463171634,1),
  (98147700,794855535634,1), (98658000,341314928884,0), (99107735,762737480312,0), (99678600,512092564759,0), (100128335,407184041687,0), (100298435,886854559937,0),
  (100359000,625944322009,0), (101209500,229329593884,1), (101549700,286255472509,0), (102849935,536900388062,1), (103250700,570884865634,0), (104101200,174270137509,0),
  (104210735,62829136562,0), (105401435,186946216187,0), (105462000,401973652009,1), (105632100,969366016009,0), (106081835,1027769439812,1), (106251935,429581108687,1),
  (106762235,790733814062,1), (107102435,672216001187,0), (107163000,686603045134,0), (108013500,289988317009,0), (108183600,857380681009,0), (108633335,677815267937,0),
  (108803435,79626936812,1), (110504435,564896721812,1), (110565000,178002982009,0), (111184835,327861096062,0), (111865235,90825470312,0), (112606200,519558253759,0),
  (112715735,333460362812,0), (113286600,633410011009,0), (114307200,804187646884,1), (114416735,818730147812,0), (114756935,700212334937,0), (115267235,1061365040312,0),
  (115437335,463176709187,0), (116518500,635276433259,1), (118158935,592893055562,0), (118219500,919905826384,1), (119070000,523291098259,1), (119859935,303991187,1),
  (120370235,361456696562,1), (120710435,242938883687,0), (121390835,5903257937,1), (121621500,411305763259,0), (122071235,846726481562,0), (122472000,14691035134,1),
  (122921735,11502524687,1), (123492600,185468671009,0), (123942335,733807935437,0), (124112435,135619604312,1), (124173000,299320428259,1), (124513200,356246306884,1),
  (124962935,378254496812,0), (125193600,470098064134,1), (125643335,141218871062,1), (126044100,73483336009,1), (126663935,863524281812,0), (127514435,28300324937,0),
  (129045335,33899591687,1), (130296600,246127394134,0), (130576235,39498858437,0), (130916435,998839894937,0), (130977000,359979151384,0), (131147100,927371515384,0),
  (131317200,416905030009,0), (132167700,20290301884,0), (132617435,406250830562,0), (133127735,767403535937,1), (135399600,22156724134,1), (136930500,817252602634,1),
  (137270700,874178481259,0), (138631500,24023146384,1), (139251335,789800602937,0), (139822200,762193146259,0), (141122435,676882056812,1), (141802835,439846431062,1),
  (141972935,919516949312,1), (142373700,650207811259,0), (142483235,202810805312,0), (143054100,764059568509,0), (143503835,925116216062,1), (143673935,326927884937,1),
  (143734500,877911325759,1), (144524435,569562777437,0), (145374935,812197669937,1), (145435500,84681869509,0), (146225435,1054832562437,1), (146905835,817796936687,1),
  (147586235,580761310937,1), (148157100,540088898509,1), (148436735,823396203437,0), (148837500,653940655759,0), (149007600,143474170384,0), (149177700,710866534384,1),
  (149627435,947513283062,1), (150988235,473442031562,1), (151559100,31488835384,0), (152239500,145340592634,0), (152689235,958711816562,0), (153709835,603158377937,0),
  (154791000,33355257634,0), (155641500,714599378884,0), (156941735,16168580312,1), (157111835,495839098562,0), (157342500,999228772009,1), (158193000,602614043884,0),
  (158642735,501438365312,0), (158982935,382920552437,0), (159043500,205999315759,1), (159213600,773391679759,1), (159663335,145884926687,1), (159894000,887243437009,0),
  (160683935,868190337437,0), (161364335,631154711687,0), (161935200,150939859384,1), (163745735,879388870937,1), (164146500,1059887495134,0), (164486700,38954524384,1),
  (166017600,834050402884,0), (166187700,323583917509,1), (166297235,529434699062,0), (166637435,410916886187,0), (166698000,947902160134,1), (167487935,653551778687,0),
  (167888700,608213310634,1), (168848735,179480527187,1), (169018835,659151045437,0), (169188935,60962714312,0), (170100000,439302097009,1), (170549735,664750312187,1),
  (171120600,610079732884,1), (171570335,309196873562,1), (171740435,788867391812,1), (171801000,723931490134,1), (172590935,1031502284312,1), (172991700,384242640634,1),
  (173441435,196278327437,1), (173951735,557431032812,1), (174352500,611946155134,0), (174802235,800065925312,0), (174972335,201877594187,0), (176503235,207476860937,0),
  (176904000,499960820134,1), (177074100,1067353184134,1), (177693935,331593940562,0), (177754500,103346092009,1), (178094700,160271970634,1), (178605000,784590213259,1),
  (179394935,816863725562,1), (180075335,579828099812,1), (180245435,1059498618062,1), (181095935,224274661187,0), (181606235,585427366562,0), (182347200,332916028759,0),
  (184048200,617545421884,0), (184157735,235473194687,1), (184728600,731397179134,1), (184898700,220930693759,0), (185348435,359590274312,0), (185749200,902174815009,0),
  (187450200,108945358759,0), (187960500,733263601384,0), (189430835,15235369187,0), (189661500,1017892994509,1), (190451435,737540779937,0), (190852200,678204145009,0),
  (191362500,224663538259,0), (192213000,905907659509,1), (192662735,506104420937,0), (192832835,985774939187,0), (193403700,566218810009,1), (193513235,748739313437,0),
  (194363735,991374205937,0), (194764500,793922324509,1), (195384335,635820767312,1), (195554435,37632436187,1), (195615000,397307596384,1), (195955200,454233475009,1),
  (196404935,280267328687,1), (196465500,692868259,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1077858849375, 4859066558, [
  (279635,488428771969,1), (960035,448300693594,0), (1190700,991263225683,1), (2041200,156039268808,1), (2551500,732763744058,1), (2721600,565718952683,0),
  (2831135,68483765719,0), (3511535,28355687344,1), (3681635,287788380094,0), (5382635,726397608844,0), (5443200,48719989433,0), (5722835,167404144969,1),
  (6233135,945702223219,0), (6293700,291354881933,1), (7764035,47019909844,1), (7934135,306452602594,1), (7994700,776624666933,1), (8505000,275490292808,1),
  (8675100,108445501433,1), (9355500,518125185308,1), (9635135,745061831344,1), (10315535,704933752969,0), (10546200,426670495058,0), (10825835,405372981844,1),
  (11336135,105812210719,0), (11396700,669305387558,1), (11676335,624677596219,1), (12186635,325116825094,1), (13097700,76716323183,0), (13717535,504293361094,1),
  (13948200,319351215683,0), (15309000,60851734058,0), (15649200,804621000683,1), (16269035,84348354844,1), (17010000,546121519058,1), (17970035,522957583594,0),
  (19901700,939936613808,1), (20412000,438802239683,0), (20582100,271757448308,1), (20691635,362445270094,0), (22113000,924072024683,1), (22392635,801054498844,1),
  (23133600,999662125808,1), (23243135,1020359113219,1), (23303700,832617334433,0), (23583335,461365649344,1), (24093635,161804878219,1), (24154200,1075252226933,0),
  (24433835,680670263719,0), (25004700,240028270058,0), (25515000,816752745308,0), (25624535,340981414219,0), (25855200,482663162558,0), (26365500,1059387637808,0),
  (27216000,224163680933,0), (28176035,998895257344,0), (28346135,180469100719,1), (28686335,699334486219,0), (29026535,140341022344,1), (29196635,399773715094,1),
  (29536835,918639100594,1), (29767500,952068358433,1), (30788100,1027658459558,1), (30897635,838382943844,1), (31638600,192434502683,0), (31808700,25389711308,0),
  (33449135,418437937594,0), (33509700,510659496308,0), (34129535,378309859219,0), (34870500,252160014683,1), (35721000,494794907183,0), (35830535,816919087969,0),
  (36000635,1076351780719,1), (36061200,160705324433,0), (38552135,656406774469,1), (38612700,888610001933,1), (39232535,616278696094,1), (39402635,875711388844,0),
  (39973500,630110520308,1), (40253135,17157153844,0), (40994100,705700621433,1), (41103635,236461768219,1), (41164200,538655830058,0), (41443835,755327153719,0),
  (43485035,634942918594,1), (43715700,188701658183,0), (43995335,335382147469,1), (45076500,1008061025933,0), (45356135,255125990719,1), (46036535,214997912344,1),
  (46267200,916606335683,0), (46546835,993295990594,1), (46887035,434302526719,1), (46947600,248427170183,0), (47117700,81382378808,1), (47397335,134741755594,0),
  (47628000,658106854058,1), (47907635,913039833844,0), (47968200,324017271308,1), (49499100,976331847683,1), (49608635,273790213219,0), (49669200,809287056308,0),
  (51139535,452966749219,0), (51370200,216697991933,0), (51990035,672271363594,0), (52050600,626377675808,0), (52500335,372710592469,1), (52731000,1036057359683,0),
  (52840535,891575977969,0), (53581500,200833402808,1), (53691035,33021742969,0), (54541535,252326357344,0), (55051835,1030624435594,0), (55282500,686103187808,0),
  (55622700,352013605058,1), (56133000,928738080308,1), (56303100,761693288933,0), (58964135,530423272594,1), (59024700,244694325683,1), (60154835,190734423094,0),
  (60725700,729964110683,1), (61236000,228829736558,1), (61576200,972599003183,1), (62256600,304419837683,0), (62937000,714099521558,1), (63787500,956734414058,0),
  (64747535,728264031094,0), (64808100,1032324515183,1), (64978200,865279723808,1), (65257835,428703259969,1), (65768135,129142488844,1), (65828700,30055766933,1),
  (66448535,89014410469,1), (66509100,439735450808,0), (67299035,308319024844,0), (67469135,567751717594,0), (67529700,515325551933,0), (68380200,757960444433,1),
  (69850535,966232867969,1), (69911100,332416171433,1), (70360835,666672096844,1), (71442000,984730747808,1), (71782200,650641165058,1), (73422635,1025025168844,1),
  (73483200,58052100683,0), (73993500,634776575933,1), (74953535,126342855469,0), (75123635,385775548219,1), (76824635,824384776969,1), (77164835,265391313094,0),
  (77675135,1043689391344,1), (79376135,404439770719,0), (80117100,10458333308,1), (81988200,328683326933,1), (82608035,1022225535469,0), (82668600,738363010808,1),
  (82778135,203799378844,1), (82838700,571318219433,0), (83118335,722664764344,0), (83349000,70183845308,0), (84369600,145773946433,0), (84479135,642408607594,0),
  (84539700,1056588004433,1), (85390200,221364047558,1), (86240700,463998940058,1), (86860535,1040889757969,1), (87030635,222463601344,0), (87091200,706633832558,1),
  (87711035,182335522969,0), (87771600,38454667058,1), (88221335,960633601219,0), (88452000,448134350933,1), (88561535,401640137344,0), (89302500,690769243433,0),
  (90262535,840249366094,1), (90493200,599314553183,1), (91283135,241127823844,1), (91854000,340815071558,0), (92133635,460432438219,1), (93555000,826084856558,0),
  (94575600,901674957683,1), (94685135,40487431969,1), (95025335,559352817469,0), (95535635,259792046344,0), (97236635,698401275094,1), (97576835,139407811219,1),
  (97807500,961400469683,0), (97977600,794355678308,0), (99508500,368811405308,0), (99848700,34721822558,0), (100468535,238328190469,1), (100529100,444401506433,0),
  (100638635,497760883219,1), (100978835,1016626268719,1), (101549700,519991607558,0), (102230100,929671291433,0), (102339635,936370111969,0), (103020035,896242033594,1),
  (103190135,77815876969,0), (104611500,746761910933,1), (105571535,476297027344,1), (107163000,396807739058,1), (107272535,914906256094,0), (107442635,96480099469,0),
  (107503200,62718156308,0), (108123035,56352021094,1), (108353700,305353048808,1), (108633335,834650099344,0), (109143635,535089328219,0), (109714500,46853567183,1),
  (109884600,957667625183,1), (110054700,790622833808,0), (110674535,714265864219,1), (110844635,973698556969,0), (111415500,532123352183,1), (112436100,607713453308,0),
  (112606200,440668661933,0), (112885835,853314321844,0), (113396135,553753550719,1), (113456700,683303554433,0), (114307200,925938446933,0), (114817500,424804072808,0),
  (114927035,732930086719,1), (115668000,667438965308,1), (115838100,500394173933,0), (117369000,74849900933,1), (118329035,532289694844,0), (118499135,791722387594,0),
  (118559700,1061254060058,1), (119349635,1011027001969,1), (120200135,152472766969,1), (120260700,468664995683,0), (120880535,112344688594,0), (120941100,878344679558,1),
  (121050635,371777381344,0), (121111200,711299888183,0), (121961700,953934780683,0), (122472000,452800406558,1), (122581535,550953917344,0), (122751635,810386610094,0),
  (123432035,770258531719,0), (123942335,470697760594,0), (124282535,989563146094,1), (125023500,102846234683,0), (125303135,390441603844,0), (126214200,11391544433,0),
  (127004135,829050832594,1), (128535035,1008227368594,1), (130296600,313751948933,1), (130406135,628410440719,1), (131256635,847715055094,1), (131317200,389342050058,0),
  (133528500,373477460933,1), (133698600,206432669558,0), (134379000,616112353433,1), (134658635,647074663219,0), (135229500,858747245933,0), (135509135,866379277594,0),
  (136250100,934337347058,1), (136359635,7825042594,0), (136420200,767292555683,0), (137210135,227129656969,0), (137270700,1009927448183,1), (138060635,446434271344,0),
  (138121200,174703491308,1), (138801600,584383175183,0), (138911135,665738885719,1), (138971700,417338383808,1), (139822200,659973276308,1), (140332500,158838902183,1),
  (140442035,844915421719,1), (140612135,26489265094,1), (140672700,902608168808,1), (142884000,886743579683,1), (143224200,552653996933,0), (144074700,795288889433,1),
  (144354335,344714258719,1), (145715135,264458101969,1), (147136500,1022059192808,1), (147416135,703067330719,0), (148327200,930604502558,1), (149117135,63817710094,1),
  (149457335,582683095594,0), (150028200,338015438183,0), (150648035,242994246094,1), (150818135,502426938844,1), (150878700,580650330683,1), (151389000,79515956558,0),
  (153199535,900908089219,0), (153430200,230696158808,0), (154050035,42353854219,1), (154110600,640375842683,0), (154280700,473331051308,0), (155131200,715965943808,1),
  (155751035,480963082969,0), (155981700,958600836308,0), (159153035,280322691094,1), (159663335,1058620769344,0), (160003535,499627305469,0), (160744500,592782075308,0),
  (160854035,718931919844,0), (161024135,978364612594,1), (161935200,501327385058,0), (162725135,339114991969,1), (163296000,242827903433,0), (165276635,997028835094,0),
  (166017600,803687789558,0), (166187700,636642998183,0), (167888700,44053933808,1), (168739200,286688826308,1), (169018835,237394979344,1), (170100000,28189344683,0),
  (170379635,157138822594,0), (170950500,270824237183,1), (171060035,117010744219,1), (171290700,1014593503808,1), (171570335,895308822469,0), (172080635,595748051344,0),
  (172420835,36754587469,0), (172651500,756094022183,1), (174462035,994229201719,0), (174632135,175803045094,1), (176163035,354979581094,1), (176333135,614412273844,1),
  (176393700,314685160058,0), (177013535,574284195469,0), (177074100,724364843933,1), (177523835,274723424344,1), (177754500,56185678433,1), (177864035,793588809844,0),
  (178605000,298820570933,0), (178884635,194467267594,1), (178945200,1042589837558,1), (179795700,207365880683,0), (180075335,932637267469,0), (180306000,784090355933,0),
  (180646200,450000773183,1), (181436135,852381110719,0), (183878100,509726285183,0), (184327835,951301489969,0), (184838135,651740718844,1), (185178335,92747254969,1),
  (186259500,326816904683,1), (186539135,12491098219,0), (186879335,531356483719,0), (187280100,402407005808,0), (188240135,451100326969,1), (188811000,1054721582183,1),
  (189831600,52452833933,1), (189941135,889709555719,0), (190001700,963266891933,0), (190512000,462132517808,1), (191642135,250459935094,0), (192322535,210331856719,0),
  (192492635,469764549469,0), (192553200,613312720058,1), (193914000,354813238433,1), (194023535,648941085469,0), (194874035,868245699844,1), (195384335,568684928719,1),
  (195724535,9691464844,1), (196465500,4859066558,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 7534982449, [
  (960035,981244303232,0), (2490935,328929726857,1), (2551500,119520317449,1), (3511535,253339625732,1), (5103000,231505652449,1), (7593935,1028838070607,0),
  (7654500,343490987449,1), (8104235,452113595357,1), (8614535,953247969482,1), (10145435,300933393107,0), (10655735,802067767232,0), (11166035,225343291982,1),
  (12696935,650887564982,1), (12757500,567461657449,1), (13717535,575297463857,1), (15248435,1000841736857,1), (15309000,679446992449,1), (17799935,272937059357,1),
  (17860500,791432327449,0), (18820535,197346958232,0), (20351435,622891231232,1), (20412000,903417662449,0), (21372035,547301130107,0), (22902935,972845403107,1),
  (22963500,1015402997449,0), (23413235,396120927857,0), (23923535,897255301982,0), (25454435,244940725607,0), (25515000,49529483074,0), (25964735,746075099732,0),
  (26475035,169350624482,1), (28066500,161514818074,0), (28516235,18170422232,0), (29026535,519304796357,1), (30557435,944849069357,1), (30618000,273500153074,0),
  (31067735,368124594107,1), (31578035,869258968232,1), (33108935,216944391857,0), (33169500,385485488074,1), (35660435,566898563732,1), (35721000,497470823074,1),
  (36681035,491308462607,0), (38211935,916852735607,1), (38272500,609456158074,1), (40763435,188948058107,1), (40824000,721441493074,1), (43314935,538902229982,0),
  (43375500,833426828074,1), (45866435,888856401857,0), (45927000,945412163074,1), (46376735,312131926607,0), (46887035,813266300732,1), (48417935,160951724357,0),
  (48478500,1057397498074,0), (48928235,662086098482,1), (50969435,510905896232,1), (51030000,91523983699,1), (54541535,785269966982,0), (56133000,315494653699,0),
  (56582735,634089764732,0), (58623935,482909562482,0), (58684500,427479988699,1), (59644535,407319461357,0), (61175435,832863734357,1), (61236000,539465323699,0),
  (63726935,104959056857,1), (63787500,651450658699,1), (64237235,606093430982,1), (64747535,29368955732,1), (66278435,454913228732,0), (66339000,763435993699,0),
  (66788735,956047602857,1), (67299035,379323127607,1), (68829935,804867400607,0), (68890500,875421328699,0), (71442000,987406663699,0), (72402035,1372621982,0),
  (73993500,21533149324,1), (74953535,351326793857,0), (76545000,133518484324,0), (79035935,48966389357,1), (81648000,357489154324,1), (82097735,900054935357,0),
  (82608035,323330460107,1), (84138935,748874733107,0), (84199500,469474489324,1), (84649235,172150257857,0), (85159535,673284631982,1), (86690435,20970055607,0),
  (86751000,581459824324,0), (89241935,370924227482,1), (89302500,693445159324,1), (91793435,720878399357,1), (91854000,805430494324,0), (94344935,1070832571232,1),
  (94405500,917415829324,1), (95365535,995242470107,0), (96896435,342927893732,0), (96957000,1029401164324,1), (97917035,267337792607,1), (99447935,692882065607,1),
  (99508500,63527649949,1), (99958235,116157590357,1), (100468535,617291964482,0), (101999435,1042836237482,1), (102060000,175512984949,0), (103020035,967246136357,1),
  (104611500,287498319949,1), (107163000,399483654949,0), (108123035,589295630732,1), (109653935,1014839903732,1), (109714500,511468989949,1), (110164235,438115428482,0),
  (112266000,623454324949,1), (114756935,636889398107,1), (114817500,735439659949,0), (115777535,561299296982,1), (117308435,986843569982,0), (117369000,847424994949,0),
  (117818735,410119094732,1), (118329035,911253468857,0), (119859935,258938892482,0), (119920500,959410329949,0), (120370235,760073266607,1), (122411435,608893064357,0),
  (122472000,1071395664949,1), (124962935,958847236232,0), (125023500,105522150574,1), (125983535,883257135107,0), (127575000,217507485574,0), (128535035,155352457607,1),
  (130126500,329492820574,1), (132617435,930850902482,0), (132678000,441478155574,0), (133638035,855260801357,0), (135229500,553463490574,1), (135679235,704080599107,0),
  (136189535,127356123857,1), (137720435,552900396857,1), (137781000,665448825574,0), (138230735,1054034770982,0), (138741035,477310295732,0), (140271935,902854568732,1),
  (140332500,777434160574,1), (142884000,889419495574,1), (143844035,99359790107,0), (145435500,1001404830574,1), (145885235,1026038437232,0), (147926435,874858234982,1),
  (147987000,35531316199,0), (148436735,298133759732,0), (148947035,799268133857,1), (150477935,146953557482,0), (150538500,147516651199,0), (151498535,71363456357,0),
  (153090000,259501986199,0), (153539735,998042103482,0), (154050035,421317628232,0), (155580935,846861901232,1), (155641500,371487321199,1), (156091235,270137425982,0),
  (158132435,118957223732,1), (158193000,483472656199,1), (160683935,468911395607,1), (160744500,595457991199,1), (161704535,393321294482,1), (163235435,818865567482,0),
  (163296000,707443326199,0), (165786935,90960889982,0), (165847500,819428661199,0), (166297235,592095264107,1), (166807535,15370788857,1), (168338435,440915061857,1),
  (168399000,931413996199,0), (168848735,942049435982,1), (169359035,365324960732,1), (170950500,1043399331199,1), (171400235,214144758482,0), (171910535,715279132607,1),
  (173441435,62964556232,1), (173502000,77525816824,1), (173951735,564098930357,0), (174462035,1065233304482,0), (175992935,412918728107,0), (176053500,189511151824,1),
  (178605000,301496486824,0), (179565035,687282798857,1), (181095935,34968222482,0), (181156500,413481821824,1), (181606235,536102596607,1), (183708000,525467156824,0),
  (184157735,886056768482,1), (186198935,734876566232,1), (186259500,637452491824,1), (186709235,158152090982,1), (187219535,659286465107,0), (188750435,6971888732,0),
  (188811000,749437826824,1), (189771035,1009240636982,1), (191301935,356926060607,0), (191362500,861423161824,1), (191812235,858060434732,1), (192322535,281335959482,1),
  (193853435,706880232482,1), (193914000,973408496824,0), (196404935,1056834404357,0), (196465500,7534982449,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (3233576548125, 2064352789, [
  (2041200,2611322658289,1), (3061800,682375262914,1), (4021835,584518959977,1), (4592700,2639318992039,0), (5613300,710371596664,0), (7144200,2667315325789,0),
  (10206000,114049687789,0), (13267800,794360597914,1), (14738135,1113649667852,0), (17860500,198038689039,1), (18310235,2367885419852,0), (18370800,850353265414,1),
  (19901700,2807296994539,0), (22453200,2835293328289,1), (32598635,917675331602,1), (32659200,2947278663289,1), (33679800,1018331267914,0), (36231300,1046327601664,1),
  (39742835,192570287477,1), (45927000,505998360289,1), (47968200,3115256665789,1), (50459135,721700995352,1), (50519700,3143252999539,1), (53071200,3171249333289,1),
  (55622700,3199245667039,1), (57603335,3230172499352,1), (59194800,1298294605414,0), (63277200,49658120164,0), (63787500,701972696539,1), (66849300,1382283606664,1),
  (71442000,785961697789,0), (71891735,1779962411102,0), (73483200,161643455164,1), (79096500,869950699039,1), (84709800,1578257942914,0), (86180135,329752322852,1),
  (87261300,1606254276664,1), (89752235,1583988074852,0), (89812800,1634250610414,1), (93324335,2838223826852,0), (93895200,385614125164,1), (94915800,1690243277914,0),
  (104040635,133777986602,1), (105121800,1802228612914,1), (107163000,1177910370289,0), (109204200,553592127664,1), (111184835,2642249490602,0), (111755700,581588461414,0),
  (112776300,1886217614164,0), (116858700,637581128914,1), (117369000,1289895705289,1), (121901135,3171380198477,0), (125473235,1192039402352,1), (125533800,2026199282914,0),
  (129045335,2446275154352,0), (135739800,2138184617914,1), (138291300,2166180951664,1), (139761635,2975405862227,1), (139822200,889548132664,0), (140842800,2194177285414,0),
  (142373700,917544466414,0), (143333735,996065066102,0), (144925200,945540800164,0), (146905835,2250300818102,1), (155131200,1057526135164,0), (157622135,2779431525977,1),
  (157682700,1085522468914,0), (164766335,2054326481852,1), (166357800,2474140622914,0), (170440200,1225504137664,0), (174012300,2558129624164,0), (175482635,2583457189727,1),
  (178094700,1309493138914,1), (178605000,1961807715289,0), (179054735,604116393602,1), (183708000,2017800382789,1), (189321300,2726107626664,1), (193343135,2387482853477,0),
  (193403700,1477471141414,0), (194424300,2782100294164,0), (196915235,408142057352,1), (196975800,2810096627914,1), (198506700,1533463808914,1), (200487335,1662377809352,1),
  (206671500,2269767386539,0), (208712700,1645449143914,0), (211203635,2191508517227,0), (212284800,2978074630414,1), (213815700,1701441811414,1), (214326000,2353756387789,0),
  (216367200,1729438145164,0), (217387800,3034067297914,0), (218347835,1466403473102,1), (218918700,1757434478914,1), (219939300,3062063631664,1), (221470200,1785430812664,1),
  (224021700,1813427146414,1), (224532000,2465741722789,1), (227593800,3146052632914,0), (229064135,1995534180977,0), (231676200,1897416147664,1), (232186500,2549730724039,0),
  (232636235,16193384852,0), (234227700,1925412481414,1), (236208335,1270429136852,1), (236779200,1953408815164,1), (237289500,2605723391539,0), (239330700,1981405148914,1),
  (239841000,2633719725289,1), (242902800,80454087289,1), (246924635,1799559844727,1), (247495500,2717708726539,1), (249536700,2093390483914,0), (250496735,3053795596727,0),
  (254068835,1074454800602,0), (254639700,2149383151414,0), (262294200,2233372152664,0), (264845700,2261368486414,0), (267907500,2941679396539,0), (271929335,878480464352,0),
  (272500200,2345357487664,0), (273520800,416410092289,1), (275051700,2373353821414,0), (277603200,2401350155164,1), (281175300,500399093539,1), (282645635,1407611172227,1),
  (285257700,2485339156414,1), (286217735,2661846924227,1), (287809200,2513335490164,1), (290360700,2541331823914,1), (290871000,3193646400289,1), (299035800,696373429789,0),
  (300506135,1211636835977,1), (300566700,2653317158914,1), (301077000,72055187164,1), (301587300,724369763539,0), (304078235,2465872587977,0), (304138800,752366097289,0),
  (305669700,2709309826414,1), (307650335,486531791852,1), (308221200,2737306160164,1), (309241800,808358764789,0), (315875700,2821295161414,0), (318366635,1015662499727,0),
  (321489000,296025857164,1), (323530200,2905284162664,0), (325510835,290557455602,0), (326081700,2933280496414,1), (331695000,408011192164,0), (336227135,819688163477,0),
  (338839200,3073262165164,1), (339349500,492000193414,1), (339799235,2073923915477,0), (339859800,1144314769789,0), (341390700,3101258498914,1), (343371335,94583119352,0),
  (343942200,3129254832664,1), (346493700,3157251166414,0), (347004000,575989194664,0), (350065800,1256300104789,0), (354148200,7663619539,1), (355168800,1312292772289,0),
  (357659735,1877949579227,1), (359251200,63656287039,0), (361231835,3132185331227,0), (361802700,91652620789,1), (362823300,1396281773539,1), (371948135,427739490977,1),
  (372008700,203637955789,0), (373029300,1508267108539,1), (374560200,231634289539,0), (379092335,2936210994977,0), (380683800,1592256109789,1), (385276500,995934200914,1),
  (392420700,427608625789,1), (392931000,1079923202164,1), (393380735,1486000906727,1), (394972200,455604959539,1), (406198800,1872219447289,1), (407669135,35790818477,1),
  (407729700,595586628289,1), (408240000,1247901204664,1), (410281200,623582962039,1), (414813335,2544262322477,1), (420997500,1387882873414,1), (423038700,763564630789,1),
  (425529635,3073393030352,0), (425590200,791560964539,0), (428652000,1471871874664,0), (431713800,2152182784789,1), (432673835,2348287986227,1), (433244700,875549965789,0),
  (434265300,2180179118539,0), (438347700,931542633289,0), (439368300,2236171786039,1), (441919800,2264168119789,0), (443390135,2877418694102,1), (446962235,898077897977,0),
  (447022800,2320160787289,1), (450534335,2152313649977,0), (459780300,2460142456039,1), (461250635,2681444357852,1), (464822735,702103561727,1), (468394835,1956339313727,0),
  (474579000,1975805882164,1), (479111135,2485470021602,1), (479171700,1379483973289,0), (480192300,2684113126039,1), (482233500,2059794883414,0), (485295300,2740105793539,0),
  (486255335,1760364977477,1), (486826200,1463472974539,1), (487846800,2768102127289,0), (489377700,1491469308289,0), (492439500,2171780218414,0), (495501300,2852091128539,0),
  (496971635,2289495685352,1), (504115835,1564390641227,1), (504686700,1659447310789,0), (505197000,2311761887164,1), (507748500,2339758220914,1), (514832135,2093521349102,1),
  (518404235,114180552977,0), (518464800,3104058132289,1), (521976335,1368416304977,1), (522547200,1855421647039,0), (523567800,3160050799789,0), (532692635,1897547012852,0),
  (532753200,1967406982039,1), (533773800,38459586664,1), (535304700,1995403315789,1), (538876800,94452254164,0), (539836835,1172441968727,1), (540407700,2051395983289,0),
  (541428300,122448587914,0), (546531300,178441255414,1), (550553135,1701572676602,1), (553675500,2843692228414,0), (554185800,262430256664,1), (555716700,2219373985789,0),
  (557697335,976467632477,0), (566943300,402411925414,1), (568413635,1505598340352,0), (568474200,2359355654539,1), (568984500,3011670230914,0), (571025700,2387351988289,0),
  (571985735,2759834092352,0), (572046300,458404592914,1), (573577200,2415348322039,0), (576128700,2443344655789,1), (577149300,514397260414,0), (586274135,1309624004102,0),
  (586334700,2555329990789,1), (588886200,2583326324539,0), (589396500,2064352789,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 8781304561, [
  (1980635,2667760635698,0), (3572100,2987591215561,1), (11166035,1752280522073,0), (12696935,2138629927823,1), (17860500,1968524667061,0), (21432600,1713758029936,1),
  (22902935,1480716084698,1), (24944135,1995848625698,1), (28005935,2768547437198,0), (30047135,50103430073,1), (30557435,178886565323,0), (33108935,822802241573,0),
  (35660435,1466717917823,0), (35721000,694691481436,1), (37701635,1981850458823,1), (39293100,439924844311,0), (40253135,2625766135073,0), (46437300,3163968118186,1),
  (53520935,2740551103448,1), (53581500,2654434843936,1), (57153600,2399668206811,1), (60665135,1309938448823,1), (61175435,1438721584073,1), (68829935,136892064698,0),
  (71442000,1380601658311,1), (76484435,2068639093448,1), (79035935,2712554769698,1), (82158300,616301746936,1), (83628635,638026438823,0), (86690435,1410725250323,1),
  (89302500,106768472686,0), (91283135,2569773467573,1), (92874600,3085578383686,0), (95365535,366462001448,0), (100018800,2576045109436,1), (100468535,1654293353948,1),
  (107102435,94897564073,1), (107163000,2066511835186,1), (108123035,352463834573,1), (110735100,1811745198061,0), (114246635,1897861457573,1), (117308435,2670560269073,1),
  (118329035,2928126539573,1), (119859935,80899397198,0), (121901135,596031938198,1), (128595600,537912012436,0), (132107135,3171694643198,0), (135168935,710816906573,1),
  (135739800,28378738186,0), (137210135,1225949447573,0), (137720435,1354732582823,1), (142823435,2642563935323,0), (142884000,2752422012061,0), (144864635,3157696476323,0),
  (145374935,52903063448,1), (146456100,2497655374936,1), (152519135,1855866956948,0), (153600300,1988122100686,1), (154050035,2242216362698,1), (155580935,2628565768448,0),
  (160683935,682820572823,1), (160744500,1478588826436,0), (164316600,1223822189311,1), (170379635,3129700142573,0), (171910535,282473000198,0), (173441435,668822405948,1),
  (178605000,204755640811,0), (179565035,2214220028948,1), (185688635,526041103823,0), (188750435,1298739915323,0), (189321300,2674032277561,0), (190791635,1813872456323,0),
  (193343135,2457788132573,1), (196404935,3230486944073,0), (198446135,512042936948,1), (198956435,640826072198,0), (200037600,1909732366186,0), (200997635,1155958613198,0),
  (202528535,1542308018948,0), (206610935,2572573100948,1), (207181800,1400199091936,0), (207631535,2830139371448,1), (209162435,3216488777198,1), (214265435,1270743581573,0),
  (214326000,890665817686,0), (215286035,1528309852073,1), (216306635,1785876122573,0), (217898100,635899180561,0), (221409635,3073707475073,1), (221919935,3202490610323,1),
  (223961135,484046603198,0), (224471435,612829738448,0), (226512635,1127962279448,1), (227022935,1256745414698,1), (229574435,1900661090948,0), (232186500,2850409180186,0),
  (235758600,2595642543061,1), (237228935,598831571573,1), (239780435,1242747247823,1), (242331935,1886662924073,1), (244883435,2530578600323,0), (250047000,1576575994561,1),
  (252027635,1099965945698,1), (253619100,1321809357436,0), (259682135,3031712974448,0), (260192435,3160496109698,0), (260763300,812276083186,0), (261213035,184485832073,0),
  (262743935,570835237823,1), (267907500,302742808936,0), (268867535,2116232860823,1), (269888135,2373799131323,0), (274991135,428053935698,1), (279073535,1458319017698,0),
  (280604435,1844668423448,1), (283155935,2488584099698,0), (285768000,2262486171436,1), (290810435,1186754580323,1), (292851635,1701887121323,0), (295913435,2474585932823,1),
  (296484300,1498186260061,0), (297954635,2989718473823,1), (298464935,3118501609073,0), (299485535,142491331448,0), (301016435,528840737198,1), (303567935,1172756413448,1),
  (303628500,988652985811,0), (305609135,1687888954448,0), (306119435,1816672089698,0), (307200600,733886348686,1), (308160635,2331804630698,0), (313263635,386059435073,1),
  (313773935,514842570323,1), (318876935,1802673922823,1), (321428435,2446589599073,1), (321489000,2948396348311,0), (322449035,2704155869573,1), (323469635,2961722140073,0),
  (325061100,2693629711186,0), (331124135,1659892620698,1), (331634435,1788675755948,1), (333675635,2303808296948,1), (336227135,2947723973198,1), (339349500,1674563162686,0),
  (342921600,1419796525561,0), (344391935,1774677589073,1), (346943435,2418593265323,0), (349494935,3062508941573,1), (350065800,910263251311,0), (351536135,344064934448,0),
  (353067035,730414340198,1), (354087635,987980610698,0), (357149435,1760679422198,1), (357210000,400729977061,0), (359190635,2275811963198,0), (359700935,2404595098448,1),
  (360721535,2662161368948,1), (360782100,145963339936,0), (366845135,973982443823,0), (367355435,1102765579073,1), (372458435,2390596931573,0), (375009935,3034512607823,0),
  (375070500,2360473339561,0), (376030535,58502330198,0), (378642600,2105706702436,0), (384705635,2247815629448,1), (385215935,2376598764698,1), (387257135,2891731305698,0),
  (387767435,3020514440948,1), (389808635,302070433823,0), (393891035,1332335515823,1), (396503100,831873516811,1), (403647300,322340242561,1), (405117635,931987943198,1),
  (406648535,1318337348948,0), (410791500,3046383516436,0), (412772135,2863734971948,1), (414303035,16507829573,1), (414363600,2791616879311,0), (415323635,274074100073,0),
  (416854535,660423505823,1), (420426635,1561905452573,0), (421507800,2282083605061,1), (423488435,2334604264073,1), (426039935,2978519940323,0), (428591435,388859068448,1),
  (428652000,1772550330811,0), (429612035,646425338948,1), (432224100,1517783693686,0), (435735635,2191822961948,1), (438287135,2835738638198,1), (439818035,3222088043948,1),
  (440838635,246077766323,1), (443900435,1018776577823,1), (446512500,498717145186,1), (447472535,1920258524573,1), (450084600,243950508061,0), (451554935,2950523606573,0),
  (456657935,1004778410948,0), (457228800,2967993781936,1), (459209435,1648694087198,0), (464312435,2936525439698,0), (464373000,2458460507686,0), (466863935,346864567823,0),
  (467884535,604430838323,0), (467945100,2203693870561,0), (474518435,2278611596573,0), (475089300,1694160596311,0), (475539035,2536177867073,1), (477069935,2922527272823,1),
  (479621435,332866400948,0), (484214135,1491914618198,1), (485805600,929860684936,1), (492378935,318868234073,0), (493399535,576434504573,0), (494420135,834000775073,0),
  (494930435,962783910323,0), (497481935,1606699586573,1), (500094000,3144370684561,0), (501054035,2508181533323,1), (510239435,1592701419698,0), (510810300,2380070773186,1),
  (513811535,2494183366448,0), (515342435,2880532772198,1), (517893935,290871900323,0), (517954500,1870537498936,0), (519935135,806004441323,1), (520445435,934787576573,1),
  (521466035,1192353847073,0), (521526600,1615770861811,1), (528670800,1106237587561,1), (529120535,3124100875823,1), (535815000,596704313311,1), (536775035,1822271356448,0),
  (539387100,341937676186,0), (542898635,134092431323,1), (545450135,778008107573,0), (546981035,1164357513323,0), (548001635,1421923783823,0), (550553135,2065839460073,1),
  (553675500,2556447675811,1), (560759135,1407925616948,0), (561269435,1536708752198,1), (564391800,1792147764436,1), (568923935,234879232823,0), (571475435,878794909073,1),
  (571536000,1282614490186,0), (573516635,1393927450073,0), (575108100,1027847853061,0), (576068135,2037843126323,0), (577599035,2424192532073,1), (581681435,220881065948,0),
  (582252300,518314578811,0), (582702035,478447336448,0), (589396500,8781304561,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (14012165041875, 55064492878, [
  (449735,4103925311729,0), (789935,8313640696604,0), (850500,4543810004128,0), (2551500,13521301026628,1), (3851735,4164584034854,0), (4362035,3473074591229,0),
  (5103000,12975372518503,1), (5892935,1398546260354,0), (5953500,3451952987878,0), (6743435,4916752201604,1), (6913535,15527373104,1), (7593935,8434958142854,0),
  (7654500,12429444010378,1), (8444435,11953164084104,0), (8505000,2906024479753,1), (9294935,1459204983479,0), (10655735,4285901481104,1), (11846435,12013822807229,0),
  (12696935,1519863706604,1), (12757500,11337586994128,0), (13547435,5038069647854,1), (13608000,1814167463503,0), (13717535,136844819354,1), (14057735,4346560204229,0),
  (14397935,8556275589104,1), (15309000,10791658486003,0), (16159500,1268238955378,1), (16269035,10691462643104,0), (17010000,5756984466628,1), (17119535,197503542479,1),
  (17799935,8616934312229,1), (18310235,7925424868604,1), (20412000,9699801469753,1), (22052435,12195798976604,1), (22963500,9153872961628,0), (23814000,13642618472878,1),
  (24263735,4528536373604,0), (24603935,8738251758479,1), (24664500,4119198942253,0), (24774035,3837026929979,1), (25454435,12256457699729,0), (25515000,8607944453503,1),
  (25624535,7355232871229,0), (26304935,1762498599104,1), (26365500,13096689964753,1), (27155435,5280704540354,1), (28066500,8062015945378,1), (28516235,8107401037979,1),
  (30618000,7516087437253,0), (31067735,4649853819854,1), (31578035,3958344376229,1), (32319000,2481413417878,1), (33169500,6970158929128,0), (33619235,1192306601729,0),
  (34020000,11458904440378,0), (34129535,500797158104,1), (34870500,1935484909753,1), (35721000,6424230421003,0), (36170735,11746924425479,1), (36510935,1944474768479,1),
  (36571500,10912975932253,1), (36681035,11055414981854,0), (37422000,1389556401628,0), (39123000,10367047424128,0), (39912935,2005133491604,1), (39973500,843627893503,0),
  (40083035,11116073704979,1), (41613935,9041545374104,1), (41674500,9821118916003,0), (41784035,4140320545604,0), (42464435,12559751315354,0), (42525000,297699385378,1),
  (43375500,4786444896628,0), (44165435,5583998155979,1), (44226000,9275190407878,1), (45015935,9102204097229,0), (45076500,13763935919128,1), (47567435,5644656879104,0),
  (47628000,13218007411003,1), (47737535,743432050604,0), (48417935,9162862820354,0), (49329000,8183333391628,1), (49438535,7779843933104,0), (50118935,2187109660979,0),
  (50179500,12672078902878,0), (51880500,7637404883503,0), (51990035,4322296714979,0), (52731000,12126150394753,0), (52840535,7840502656229,1), (53581500,2602730864128,1),
  (54031235,1556258940479,1), (54371435,5765974325354,0), (54432000,7091476375378,1), (54541535,864749496854,0), (55221935,9284180266604,0), (56133000,2056802356003,0),
  (59474435,12863044930979,1), (59644535,7961820102479,0), (61236000,964945339753,0), (62086500,5453690851003,1), (62196035,4504272884354,1), (63787500,419016831628,1),
  (65488500,9396507854128,0), (65598035,4564931607479,0), (66339000,13885253365378,1), (67189500,4361833834753,1), (67979435,6008609217854,0), (68040000,8850579346003,1),
  (68890500,13339324857253,0), (69340235,8835305715479,0), (69741000,3815905326628,0), (69850535,8143796271854,1), (70530935,2551061999729,0), (71442000,12793396349128,1),
  (71891735,5377758497354,1), (72292500,3269976818503,1), (73082435,13105679823479,1), (73143000,7758722329753,0), (74844000,2724048310378,1), (75293735,5438417220479,1),
  (75633935,9648132605354,0), (75804035,4746907776854,0), (76484435,13166338546604,1), (77334935,2672379445979,1), (77395500,2178119802253,0), (77505035,11783319659354,1),
  (78355535,1289360558729,1), (79035935,9708791328479,0), (79096500,11155610824753,0), (79206035,4807566499979,0), (79947000,1632191294128,0), (80736935,2733038169104,1),
  (81648000,10609682316628,1), (84138935,2793696892229,0), (84649235,2102187448604,1), (84989435,6311902833479,1), (85050000,540334277878,1), (85159535,1410678004979,1),
  (86751000,9517825300378,0), (87200735,12656805272354,0), (87601500,14006570811628,1), (87711035,11965295828729,0), (88391435,6372561556604,0), (88452000,4483151281003,0),
  (88561535,1471336728104,1), (89302500,8971896792253,0), (90092435,13408973439104,1), (90262535,8507748610604,0), (92704500,12914713795378,0), (93555000,3391294264753,0),
  (94405500,7880039776003,1), (95195435,6493879002854,1), (95365535,1592654174354,0), (95705735,5802369559229,0), (96045935,10012084944104,0), (96216035,5110860115604,0),
  (97066535,8629066056854,1), (97807500,11822856779128,0), (98597435,6554537725979,0), (98658000,2299437248503,0), (99508500,6788182759753,0), (99958235,9381234223604,1),
  (101148935,3096990507854,0), (101209500,1753508740378,0), (101319035,12207930721229,1), (102509735,5923687005479,0), (102910500,10730999762878,1), (103020035,5232177561854,0),
  (103360235,9441892946729,1), (103700435,13651608331604,1), (103761000,1207580232253,0), (103870535,8750383503104,1), (104611500,5696325743503,1), (105462000,10185071254753,0),
  (105571535,1774630343729,1), (106312500,661651724128,0), (106422035,5292836284979,1), (107102435,13712267054729,1), (107163000,5150397235378,1), (108013500,9639142746628,1),
  (108123035,12329248167479,1), (108864000,115723216003,0), (109714500,4604468727253,0), (111014735,13081416334229,1), (111354935,3278966677229,0), (111415500,13581959749753,0),
  (112205435,6797172618479,0), (112266000,4058540219128,1), (113055935,10315378559729,0), (113116500,8547285730378,1), (113967000,13036031241628,0), (114756935,3339625400354,1),
  (114927035,12450565613729,0), (115607435,6857831341604,1), (115668000,8001357222253,1), (116457935,10376037282854,0), (117369000,2966683202878,1), (119009435,6918490064729,0),
  (119179535,2017265236229,0), (119859935,10436696005979,0), (120771000,6909500206003,0), (121220735,13263392503604,1), (121621500,11398245717253,0), (121731035,12571883059979,1),
  (122921735,6287639344229,1), (123322500,6363571697878,0), (123432035,5596129900604,0), (124173000,10852317209128,1), (125023500,1328897678503,1), (125473235,2830092126104,0),
  (125813435,7039807510979,0), (125874000,5817643189753,0), (126724500,10306388701003,1), (127575000,782969170378,0), (128425500,5271714681628,0), (128875235,2890750849229,0),
  (129215435,7100466234104,1), (130065935,10618672175354,1), (130126500,237040662253,0), (130916435,124713074729,0), (130977000,4725786173503,1), (131086535,9235653288104,1),
  (131827500,9214531684753,0), (131937035,12753859229354,1), (132678000,13703277196003,0), (133467935,10679330898479,0), (133528500,4179857665378,0), (135229500,13157348687878,1),
  (136930500,8122674668503,0), (137040035,5838764793104,1), (137720435,246030520979,0), (138570935,3764236462229,1), (138741035,12875176675604,1), (139421435,7282442403479,0),
  (139482000,7576746160378,0), (140782235,10109138901104,1), (141183000,2542072141003,0), (142823435,7343101126604,1), (142884000,11519563163503,1), (143673935,10861307067854,1),
  (144524435,367347967229,0), (144585000,6484889144128,1), (145435500,10973634655378,0), (146286000,1450215124753,1), (146735735,6712250406104,1), (147075935,10921965790979,0),
  (147246035,6020740962479,0), (148776935,3946212631604,0), (148837500,904286616628,1), (148947035,13057152844979,0), (149287235,3254703187979,1), (150477935,10982624514104,0),
  (150648035,6081399685604,1), (151328435,488665413479,1), (151389000,358358108503,0), (151498535,9599605626854,1), (153090000,9335849131003,1), (153539735,6833567852354,0),
  (154730435,549324136604,1), (156091235,3376020634229,1), (156431435,7585736019104,1), (156492000,13278666134128,1), (156941735,6894226575479,1), (157342500,3755246603503,0),
  (158193000,8243992114753,1), (158642735,13930638457979,0), (159043500,12732737626003,1), (159153035,13239129014354,1), (160683935,11164600683479,1), (160744500,7698063606628,1),
  (161595000,12186809117878,0), (161704535,9781581796229,0), (162384935,4188847524104,0), (162445500,2663389587253,1), (163296000,7152135098503,0), (164146500,11640880609753,0),
  (164596235,10533749962979,0), (164997000,2117461079128,0), (165786935,4249506247229,0), (165847500,6606206590378,1), (166698000,11094952101628,1), (167548500,1571532571003,0),
  (168399000,6060278082253,0), (168508535,9902899242479,0), (169188935,4310164970354,0), (169249500,10549023593503,1), (169359035,13421105183729,1), (170950500,5514349574128,0),
  (172590935,4370823693479,0), (173502000,4968421066003,1), (174462035,6506010747479,0), (175142435,913276475354,0), (176053500,4422492557878,0), (177013535,3048463529354,0),
  (177754500,13399983580378,1), (178605000,3876564049753,0), (179054735,282425754854,1), (179394935,4492141139729,0), (180245435,8010347080979,0), (181156500,3330635541628,0),
  (182007000,7819381052878,0), (182456735,343084477979,0), (182857500,12308126564128,1), (182967035,13663740076229,0), (183708000,2784707033503,1), (184558500,7273452544753,0),
  (185008235,10897702301729,1), (185348435,1095252644729,0), (185409000,11762198056003,0), (185518535,10206192858104,1), (186259500,2238778525378,0), (187049435,8131664527229,1),
  (187110000,6727524036628,1), (187219535,3230439698729,1), (190512000,10670341039753,1), (191362500,1146921509128,1), (192213000,5635667020378,0), (193002935,4734776032229,0),
  (193914000,600993001003,0), (194363735,7561472529854,1), (194874035,6869963086229,1), (195615000,9578484023503,0), (195724535,10388169027479,1), (196404935,4795434755354,0),
  (196465500,55064492878,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (14012165041875, 115093791209, [
  (850500,3633299732459,0), (1020600,12744239945834,0), (1701000,7151505673709,0), (1810535,4555932890662,1), (2661035,5041202675662,1), (5212535,6497012030662,1),
  (5273100,2310939568334,0), (5953500,10730370338084,0), (6063035,6982281815662,1), (7654500,3754617178709,0), (7824600,12865557392084,1), (8505000,7272823119959,0),
  (8614535,8438091170662,1), (8675100,2371598291459,0), (9465035,8923360955662,0), (9525600,5889804232709,0), (10206000,297069960584,0), (10315535,9408630740662,0),
  (10376100,9408010173959,0), (11056500,3815275901834,0), (11166035,9893900525662,1), (12016535,10379170310662,0), (12757500,10851687784334,1), (12867035,10864440095662,0),
  (13267800,10160178340709,1), (13717535,11349709880662,1), (14568035,11834979665662,1), (15418535,12320249450662,1), (15819300,6702631122584,0), (16269035,12805519235662,1),
  (17119535,13290789020662,0), (19221300,6763289845709,0), (19561500,10973005230584,0), (19671035,734433333787,1), (19731600,6071780402084,0), (20521535,1219703118787,0),
  (21372035,1704972903787,1), (23073035,2675512473787,0), (23133600,6132439125209,0), (23814000,539704853084,0), (23923535,3160782258787,0), (24774035,3646052043787,1),
  (24834600,13168851007709,1), (25685100,2674891907084,0), (26365500,11094322676834,0), (26475035,4616591613787,0), (27325535,5101861398787,0), (27386100,9711303789584,1),
  (28066500,4118569517459,1), (28236600,13229509730834,1), (28576800,3427060073834,1), (29026535,6072400968787,0), (29877035,6557670753787,1), (30788100,9771962512709,1),
  (31128300,13981677897584,0), (31638600,13290168453959,1), (32428535,8013480108787,0), (33339600,6314415294584,0), (34980035,9469289463787,1), (35721000,7758092904959,0),
  (36571500,11276298846209,1), (36681035,10439829033787,1), (37531535,10925098818787,0), (37592100,9893279958959,1), (38442600,13411485900209,1), (39232535,11895638388787,0),
  (39633300,7127242184459,1), (41674500,4361204409959,1), (41784035,13351447743787,1), (42634535,13836717528787,0), (42695100,2978185522709,1), (43375500,11397616292459,0),
  (43885800,10706106848834,1), (44335535,795092056912,1), (45186035,1280361841912,0), (46036535,1765631626912,0), (46437300,7248559630709,0), (46887035,2250901411912,0),
  (47287800,10766765571959,0), (48588035,3221440981912,1), (49438535,3706710766912,1), (50289035,4191980551912,0), (51139535,4677250336912,0), (51200100,10135914851459,1),
  (51880500,4543180579334,1), (51990035,5162520121912,1), (52840535,5647789906912,0), (53581500,11579592461834,1), (53691035,6133059691912,1), (53751600,6678367633334,1),
  (54942300,394123917584,0), (55282500,4603839302459,1), (55392035,7103599261912,1), (56133000,8122045243709,0), (56303100,3220820415209,0), (58794035,9044678401912,1),
  (58854600,13775438238959,1), (59705100,3281479138334,1), (60495035,10015217971912,1), (60555600,6799685079584,0), (61345535,10500487756912,1), (62196035,10985757541912,1),
  (62256600,13836096962084,0), (63046535,11471027326912,1), (63787500,11761568631209,1), (63897035,11956297111912,1), (63957600,6860343802709,0), (64747535,12441566896912,0),
  (65148300,576100086959,1), (65598035,12926836681912,0), (66339000,8304021413084,1), (66448535,13412106466912,0), (66849300,7612511969459,0), (67299035,13897376251912,0),
  (67359600,6921002525834,1), (68210100,10439208467084,0), (69000035,855750780037,1), (69400800,4154964751334,1), (70701035,1826290350037,0), (71551535,2311560135037,1),
  (71612100,10499867190209,1), (72802800,4215623474459,1), (73143000,8425338859334,1), (73252535,3282099705037,0), (73313100,3524114030834,1), (73993500,11943544800584,1),
  (74953535,4252639275037,1), (76654535,5223178845037,1), (77505035,5708448630037,1), (78355535,6193718415037,1), (78416100,10621184636459,1), (79096500,5028450364334,1),
  (79206035,6678988200037,0), (79266600,127225535834,1), (80056535,7164257985037,0), (80907035,7649527770037,1), (81648000,1570903146209,0), (81757535,8134797555037,1),
  (81818100,10681843359584,1), (82608035,8620067340037,1), (83458535,9105337125037,1), (84309035,9590606910037,1), (84369600,7224296141459,0), (84709800,11434011526334,0),
  (85159535,10075876695037,0), (86010035,10561146480037,1), (86860535,11046416265037,0), (86921100,3766748923334,0), (87601500,12186179693084,1), (87711035,11531686050037,1),
  (89412035,12502225620037,1), (90153000,8728632474959,0), (90262535,12987495405037,1), (90323100,3827407646459,0), (90663300,8037123031334,0), (91113035,13472765190037,1),
  (91854000,1752879315584,1), (92814035,431139718162,0), (93214800,4579575813209,1), (94575600,7406272310834,0), (95365535,1886949073162,0), (95426100,10924478252084,1),
  (96276600,430519151459,0), (97467300,8158440477584,1), (97917035,3342758428162,1), (97977600,7466931033959,0), (98767535,3828028213162,1), (98828100,10985136975209,1),
  (99508500,5392402703084,1), (99618035,4313297998162,1), (99678600,491177874584,1), (100018800,4700893259459,0), (100359000,8910608644334,1), (100468535,4798567783162,0),
  (100869300,8219099200709,0), (101319035,5283837568162,0), (102230100,11045795698334,1), (102570300,1243346041334,0), (103020035,6254377138162,0), (103080600,551836597709,1),
  (103870535,6739646923162,0), (105462000,1995514208084,0), (106422035,8195456278162,0), (108013500,12550132031834,1), (108123035,9165995848162,0), (108523800,11858622588209,0),
  (109034100,11167113144584,0), (109824035,10136535418162,0), (110674535,10621805203162,1), (112436100,11227771867709,1), (113286600,733812767084,0), (114137100,4252018708334,1),
  (114817500,12671449478084,1), (115777535,13533423913162,0), (116628035,6528656287,0), (116688600,794471490209,0), (117369000,9213902259959,1), (118219500,12732108201209,1),
  (119179535,1462338011287,1), (120941100,4373336154584,0), (121791600,7891542095834,1), (122581535,3403417151287,0), (122642100,11409748037084,1), (122982300,1607298380084,0),
  (123432035,3888686936287,1), (125874000,2359466546834,1), (126044100,11470406760209,1), (126384300,1667957103209,1), (126724500,5877672488084,0), (126834035,5829766076287,0),
  (126894600,976447659584,1), (127745100,4494653600834,1), (128535035,6800305646287,0), (128935800,12222574926959,0), (130236035,7770845216287,1), (130296600,1037106382709,0),
  (131937035,8741384786287,0), (131997600,8073518265209,1), (132678000,2480783993084,1), (133638035,9711924356287,1), (133698600,1097765105834,1), (134488535,10197194141287,1),
  (134549100,4615971047084,1), (135229500,13035401816834,1), (135339035,10682463926287,1), (136189535,11167733711287,0), (137040035,11653003496287,1), (137781000,9577854598709,1),
  (137951100,4676629770209,0), (138291300,8886345155084,0), (138741035,12623543066287,1), (139591535,13108812851287,1), (139652100,11713041652709,1), (140842800,5428797936959,0),
  (141183000,9638513321834,0), (141292535,67187379412,0), (142884000,2662760162459,1), (143844035,1522996734412,1), (143904600,1279741275209,1), (144244800,5489456660084,0),
  (145605600,8316153157709,0), (146395535,2978806089412,1), (148837500,13278036709334,0), (148947035,4434615444412,0), (149007600,8376811880834,0), (150538500,6302283549959,1),
  (151048800,5610774106334,0), (151498535,5890424799412,1), (152349035,6375694584412,0), (152409600,8437470603959,1), (153090000,2844736331834,0), (153940500,6362942273084,1),
  (154050035,7346234154412,1), (154450800,5671432829459,1), (154900535,7831503939412,0), (155641500,13399354155584,0), (155811600,8498129327084,1), (157452035,9287313294412,1),
  (158302535,9772583079412,0), (158363100,5040582108959,0), (158703300,9250297493834,0), (160003535,10743122649412,0), (160744500,6484259719334,0), (160854035,11228392434412,0),
  (161704535,11713662219412,0), (162615600,8619446773334,1), (163296000,3026712501209,0), (163405535,12684201789412,1), (163466100,12137652714584,0), (164256035,13169471574412,0),
  (164656800,5853408998834,0), (165957035,127846102537,0), (166698000,3087371224334,0), (166807535,613115887537,0), (167658035,1098385672537,0), (168569100,5222558278334,0),
  (168909300,9432273663209,0), (170209535,2554195027537,0), (170270100,12258970160834,1), (170950500,6666235888709,0), (171060035,3039464812537,1), (171460800,5974726445084,0),
  (173611535,4495274167537,1), (174012300,2517179226959,0), (174462035,4980543952537,1), (175312535,5465813737537,1), (176223600,8862081665834,1), (176563800,13071797050709,0),
  (176904000,3269347393709,1), (177013535,6436353307537,0), (177864035,6921623092537,0), (178605000,10305759276209,1), (178714535,7406892877537,1), (179455500,13823965217459,1),
  (179625600,8922740388959,1), (180306000,3330006116834,0), (180476100,12440946330209,1), (181266035,8862702232537,0), (184668035,10803781372537,1), (185518535,11289051157537,1),
  (185579100,5525851893959,1), (186259500,13945282663709,1), (186429600,9044057835209,1), (187219535,12259590727537,0), (187280100,12562263776459,1), (188070035,12744860512537,0),
  (188130600,2068304675834,1), (188811000,10487735445584,0), (188920535,13230130297537,0), (188981100,5586510617084,1), (189661500,14005941386834,1), (190621535,188504825662,1),
  (191362500,7030188227459,0), (191472035,673774610662,0), (191532600,2128963398959,1), (192322535,1159044395662,1), (192383100,5647169340209,0), (193173035,1644314180662,0),
  (193233600,9165375281459,1), (194023535,2129583965662,1), (194084100,12683581222709,1), (194424300,2881131565709,1), (194874035,2614853750662,0), (195724535,3100123535662,1),
  (196465500,115093791209,0)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (25221897075375, 77010173563, [
  (1470335,17588820703934,0), (3061800,15908936909188,0), (4592700,11213951739313,0), (6123600,6518966569438,0), (7654500,1823981399563,0), (12247200,12960922965313,1),
  (15309000,3570952625563,0), (19901700,14707894191313,0), (22963500,5317923851563,0), (25964735,9836635888559,1), (26025300,21149850587188,0), (27556200,16454865417313,0),
  (29026535,12020349921059,0), (32148900,2369909907688,0), (33619235,15295920969809,0), (35150135,16387777986059,0), (42804635,21847063067309,1), (42865200,19948807869313,0),
  (44335535,22938920083559,0), (44396100,15253822699438,0), (48988800,1168867189813,0), (51990035,3176308089434,1), (53520935,4268165105684,0), (53581500,12305808755563,1),
  (55112400,7610823585688,1), (58174200,23442750321313,0), (59705100,18747765151438,0), (64237235,11911164219434,1), (64297800,4662809641813,0), (65768135,13003021235684,0),
  (68890500,15799751207563,1), (70421400,11104766037688,0), (71891735,17370449300684,0), (71952300,6409780867813,0), (73422635,18462306316934,0), (76484435,20646020349434,1),
  (81077135,23921591398184,0), (82608035,25013448414434,1), (84138935,883408355309,0), (84199500,19293693659563,1), (85669835,1975265371559,1), (87261300,9903723319813,1),
  (90323100,513752980063,1), (93324335,7434550452809,0), (94855235,8526407469059,0), (96446700,6955709375938,1), (99447935,11801978517809,1), (99508500,22787636111563,0),
  (101039400,18092650941688,1), (102570300,13397665771813,0), (104040635,15077549566559,1), (105571535,16169406582809,0), (108633335,18353120615309,0), (108693900,19839622167688,1),
  (113286600,5754666658063,1), (114756935,22720548680309,0), (116287835,23812405696559,0), (116348400,21586593393688,1), (117818735,24904262712809,0), (122411435,2957936686184,1),
  (123942335,4049793702434,0), (125473235,5141650718684,0), (128595600,9248609110063,1), (130065935,8417221767434,0), (131596835,9509078783684,1), (133188300,20385550675813,1),
  (136189535,12784649832434,1), (136250100,10995580336063,0), (139251335,14968363864934,0), (139311900,1605609996313,1), (140842800,22132521901813,1), (145374935,19335791929934,0),
  (146905835,20427648946184,1), (148436735,21519505962434,1), (149967635,22611362978684,1), (151559100,14489522788063,1), (154560335,665036952059,1), (154620900,5099552448313,1),
  (156091235,1756893968309,0), (157622135,2848750984559,1), (159153035,3940608000809,1), (159213600,16236494014063,1), (160683935,5032465017059,1), (160744500,11541508844188,1),
  (163745735,7216179049559,0), (163806300,2151538504438,1), (165337200,22678450409938,0), (169869335,11583607114559,0), (171460800,3898509730438,1), (172931135,13767321147059,1),
  (177584400,10340466126313,1), (182116535,20318463244559,1), (182177100,21477407692063,1), (183708000,16782422522188,1), (186709235,23594034293309,1), (186769800,7392452182438,0),
  (188300700,2697467012563,0), (194363735,3831422299184,1), (195894635,4923279315434,1), (195955200,4444438238563,1), (197486100,24971350144063,1), (200547900,15581379804313,1),
  (202018235,9290707380434,1), (203549135,10382564396684,1), (205080035,11474421412934,0), (205140600,1496424294688,0), (208202400,17328351030313,0), (218858135,21301134559184,0),
  (220449600,4990366746688,1), (221919935,23484848591684,1), (223450835,24576705607934,1), (228104100,6737337972688,0), (229635000,2042352802813,1), (232636235,5905950630059,0),
  (232696800,17874279538438,0), (235758600,8484309198688,1), (240351300,19621250764438,1), (241882200,14926265594563,0), (244883435,14640806760059,0), (248005800,21368221990438,1),
  (251007035,19008234825059,1), (255599735,22283805873809,1), (257130635,23375662890059,0), (258661535,24467519906309,0), (260192435,337479847184,0), (263314800,24862164442438,1),
  (269377835,6888621944684,0), (275501435,11256050009684,1), (277032335,12347907025934,1), (278623800,3134209819063,0), (280154700,23661121724563,1), (284686835,17807192107184,1),
  (286217735,18899049123434,1), (287748635,19990906139684,0), (287809200,186195875188,1), (289279535,21082763155934,0), (290810435,22174620172184,1), (292401900,11323137440938,0),
  (295463700,1933167101188,1), (296934035,1320151161809,0), (298464935,2412008178059,0), (299995835,3503865194309,1), (301526735,4595722210559,1), (301587300,8375123497063,0),
  (304649100,24207050232688,0), (309181235,10055007291809,0), (310772700,5427109553188,1), (312303600,732124383313,0), (318366635,16606149389309,0), (321428435,18789863421809,0),
  (321489000,23006007514813,1), (322959335,19881720438059,0), (326081700,8921052005188,0), (329082935,24249148503059,1), (329143500,24752978740813,1), (332205300,15363008401063,1),
  (333736200,10668023231188,0), (336798000,1278052891438,0), (338328900,21804964796938,0), (339799235,6670250541434,1), (341390700,12414994457188,0), (342921600,7720009287313,0),
  (347514300,18856950853063,1), (348984635,13221392638934,1), (350515535,14313249655184,1), (353637900,77010173563,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (25221897075375, 142521594538, [
  (1470335,9596427344984,1), (1530900,20669433500038,1), (4532135,11780141377484,1), (6063035,12871998393734,0), (6123600,6584477990413,0), (7593935,13963855409984,1),
  (9185400,22416404726038,0), (10716300,17721419556163,1), (15309000,3636464046538,1), (16839900,24163375952038,0), (18310235,21606854523734,1), (22902935,24882425572484,0),
  (41273735,12762812692109,0), (47457900,5929363780663,1), (48988800,1234378610788,1), (50459135,19313954789609,1), (55051835,22589525838359,1), (56582735,23681382854609,0),
  (56643300,2981349836788,1), (59644535,643199811734,1), (68829935,7194341909234,0), (68890500,15865262628538,0), (70360835,8286198925484,1), (70421400,11170277458663,0),
  (73422635,10469912957984,1), (73483200,1780307118913,1), (79606800,8222263514788,1), (82608035,17021055055484,1), (87200735,20296626104234,0), (88792200,5274249570913,1),
  (97977600,2326235627038,1), (101039400,18158162362663,1), (102509735,5993299191359,1), (102570300,13463177192788,1), (104040635,7085156207609,1), (105571535,8177013223859,0),
  (107163000,24600118758538,1), (111695135,12544441288859,1), (119349635,18003726370109,0), (119410200,12262134474913,1), (120941100,7567149305038,1), (123942335,21279297418859,0),
  (128595600,9314120531038,1), (130065935,424828408484,0), (133127735,2608542440984,0), (134658635,3700399457234,1), (136189535,4792256473484,1), (139311900,1671121417288,0),
  (142373700,17503048152913,0), (143904600,12808062983038,1), (146905835,12435255587234,0), (151498535,15710826635984,1), (153090000,9860049039163,0), (160744500,11607020265163,0),
  (162275400,6912035095288,0), (165276635,315642706859,0), (166807535,1407499723109,1), (166868100,18048976661038,1), (171460800,3964021151413,1), (175992935,7958641820609,0),
  (177584400,10405977547288,0), (179054735,10142355853109,1), (183647435,13417926901859,0), (185178335,14509783918109,1), (185238900,12152948773288,1), (192893400,13899919999288,1),
  (194363735,21060926015609,1), (197425535,23244640048109,0), (200487335,206457005234,1), (206671500,22088847621163,0), (208141835,5665742086484,0), (209733300,12698877281413,1),
  (212734535,8941313135234,0), (215796335,11125027167734,1), (217327235,12216884183984,0), (217387800,14445848507413,0), (220389035,14400598216484,1), (225042300,16192819733413,0),
  (226512635,18768026281484,1), (226573200,11497834563538,1), (229574435,20951740313984,0), (229635000,2107864223788,0), (234227700,13244805789538,0), (238820400,24381747355288,0),
  (243352535,5556556384859,1), (247945235,8832127433609,0), (249476135,9923984449859,1), (249536700,16738748241538,0), (252537935,12107698482359,0), (263314800,24927675863413,1),
  (264785135,20842554612359,0), (272439635,1079942618234,1), (272500200,21979661919538,1), (275501435,3263656650734,1), (277032335,4355513666984,0), (280094135,6539227699484,1),
  (281625035,7631084715734,1), (281685600,19031647975663,0), (289340100,20778619201663,1), (293932800,6693663692038,0), (295463700,1998678522163,0), (296934035,18549654878234,1),
  (298525500,17830605257788,0), (303118200,3745649748163,1), (304649100,24272561653663,1), (306180000,19577576483788,0), (312243035,4246327965359,0), (313834500,21324547709788,1),
  (316835735,7521899014109,1), (322959335,11889327079109,0), (326081700,8986563426163,1), (327552035,15164898127859,0), (327612600,4291578256288,0), (330613835,17348612160359,1),
  (330674400,20123504991913,0), (332205300,15428519822038,0), (335267100,6038549482288,1), (336737435,21716040225359,0), (338328900,21870476217913,0), (344452500,3090535538413,1),
  (345983400,23617447443913,1), (353637900,142521594538,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 491915839738, [
  (4532135,2783239563584,1), (7593935,4966953596084,1), (7654500,2238887065738,1), (18370800,19817785027363,1), (32148900,2784815573863,1), (44335535,5949624910709,1),
  (50459135,10317052975709,0), (50519700,22110684761488,0), (59705100,19162670817613,0), (67299035,22327480154459,0), (71891735,381154127834,0), (71952300,6824686533988,1),
  (76484435,3656725176584,0), (78075900,13266642929863,0), (82668600,24403584495613,1), (85730400,15013614155863,1), (87200735,11299724290334,1), (96446700,7370615042113,1),
  (104040635,23310151469084,0), (104101200,9117586268113,0), (108633335,1363825442459,0), (110224800,15559542663988,0), (114756935,5731253507459,0), (114817500,1474587154363,0),
  (117879300,17306513889988,0), (127004135,14466109637459,0), (127064700,14358499946113,1), (128595600,9663514776238,0), (136189535,21017251734959,0), (159213600,16651399680238,0),
  (160744500,11956414510363,0), (163745735,15448780952084,1), (165276635,16540637968334,1), (172931135,21999923049584,1), (179054735,1145454039209,0), (182177100,21892313358238,1),
  (183647435,4421025087959,1), (191362500,18944299414363,0), (192893400,14249314244488,1), (211203635,24074451380459,1), (211264200,8353286356738,1), (214326000,24185213092363,0),
  (215796335,2128125353834,1), (220449600,5405272412863,0), (223450835,7587410435084,1), (232636235,14138552532584,1), (237228935,17414123581334,1), (238820400,24731141600488,0),
  (243413100,10646186090863,1), (252598500,7698172146988,1), (255660300,23530098882613,0), (260192435,8570081749709,0), (264785135,11845652798459,1), (264845700,20582084938738,1),
  (269377835,15121223847209,1), (270969300,1802144259238,0), (275501435,19488651912209,1), (278623800,3549115485238,1), (284747400,9991071881113,1), (287748635,3001610966834,1),
  (289340100,21128013446863,1), (293872235,7369039031834,1), (307650335,17195752178084,0), (310772700,5842015219363,1), (319897535,708711232709,1), (324490235,3984282281459,1),
  (326021135,5076139297709,1), (329082935,7259853330209,0), (333675635,10535424378959,0), (339799235,14902852443959,0), (339859800,17524885293238,1), (342921600,8134914953488,0),
  (344391935,18178423492709,1), (353637900,491915839738,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (42036495125625, 92236420928, [
  (3001235,37573784437879,1), (4592700,31865275593803,1), (10655735,8639573507254,0), (10716300,32192832698678,0), (18310235,21741857702254,0), (18370800,1074907735553,0),
  (22963500,32847946908428,0), (25964735,34844141897254,0), (27556200,22584490955678,0), (33619235,5909930966629,0), (33679800,22912048060553,0), (41273735,19012215161629,1),
  (41334300,33830618223053,1), (42865200,2385136155053,0), (45927000,23567162270303,0), (48928235,32114499356629,1), (48988800,2712693259928,1), (50519700,13303706317553,1),
  (56582735,3180288426004,0), (56643300,13631263422428,1), (58174200,24222276480053,0), (64237235,16282572621004,1), (64297800,24549833584928,1), (71891735,29384856816004,0),
  (71952300,35468403747428,0), (79546235,450645885379,1), (79606800,4350478784303,1), (81137700,14941491841928,1), (84199500,36123517957178,0), (87200735,13552930080379,1),
  (87261300,15269048946803,1), (94855235,26655214275379,0), (94915800,26187619109303,1), (99508500,15924163156553,0), (102570300,37106189271803,1), (104101200,5660707203803,0),
  (110164235,10823287539754,0), (117818735,23925571734754,0), (119410200,27497847528803,0), (125473235,37027855929754,0), (130126500,17561948680928,1), (133127735,8093644999129,0),
  (133188300,38743974796178,1), (134719200,7298492728178,0), (140782235,21195929194129,0), (140842800,7626049833053,0), (142373700,18217062890678,0), (148436735,34298213389129,1),
  (148497300,18544619995553,0), (150028200,29135633053178,1), (153090000,8281164042803,1), (156091235,5364002458504,0), (156151800,29463190158053,0), (157682700,40054203215678,1),
  (163745735,18466286653504,0), (163806300,40381760320553,0), (168399000,30118304367803,1), (171400235,31568570848504,1), (171460800,9263835357428,1), (179054735,2634359917879,1),
  (179115300,20182405519928,0), (183708000,9918949567178,1), (186709235,15736644112879,0), (186769800,31100975682428,1), (188300700,41691988740053,0), (194363735,28838928307879,1),
  (202018235,41941212502879,1), (202078800,10901620881803,1), (203609700,21492633939428,1), (206671500,638164929053,0), (209672735,13007001572254,1), (209733300,21820191044303,1),
  (211264200,32411204101928,0), (214326000,11556735091553,0), (217327235,26109285767254,0), (217387800,32738761206803,0), (218918700,1293279138803,1), (221980500,22475305254053,0),
  (224981735,39211569962254,1), (225042300,1620836243678,0), (232636235,10277359031629,1), (237289500,2275950453428,0), (240290735,23379643226629,1), (241882200,34048989626303,1),
  (247945235,36481927421629,1), (249536700,2931064663178,1), (255660300,3258621768053,0), (257191200,13849634825678,0), (260253000,35031660940928,1), (263254235,20650000686004,0),
  (263314800,14177191930553,1), (264845700,24768204988178,1), (267907500,3913735977803,0), (270908735,33752284881004,0), (270969300,25095762093053,1), (272500200,35686775150678,1),
  (275562000,14832306140303,0), (278563235,4818073950379,1), (278623800,36014332255553,1), (280154700,4568850187553,1), (286217735,17920358145379,1), (286278300,4896407292428,1),
  (290871000,36669446465303,1), (293872235,31022642340379,0), (293932800,15814977454928,0), (295463700,26405990512553,1), (301526735,2088431409754,1), (303118200,37324560675053,1),
  (309181235,15190715604754,1), (309241800,37652117779928,1), (310772700,6206635711928,1), (313834500,27388661827178,0), (316835735,28292999799754,1), (316896300,6534192816803,1),
  (318427200,17125205874428,1), (326081700,28043776036928,1), (332144735,12461073064129,1), (332205300,28371333141803,1), (339799235,25563357259129,1), (344452500,29026447351553,0),
  (347453735,38665641454129,0), (349045200,18762991398803,1), (352107000,39945017514053,1), (355108235,9731430523504,0), (356699700,29681561561303,1), (362762735,22833714718504,1),
  (362823300,30009118666178,1), (364354200,40600131723803,1), (370417235,35935998913504,0), (370477800,40927688828678,0), (378071735,7001787982879,1), (378132300,9809763865553,0),
  (379663200,20400776923178,1), (382725000,41582803038428,0), (385726235,20104072177879,1), (385786800,20728334028053,1), (387317700,31319347085678,1), (393380735,33206356372879,0),
  (393441300,31646904190553,0), (398034000,21383448237803,1), (401035235,4272145442254,1), (401095800,528979227428,0), (402626700,11119992285053,0), (405688500,32302018400303,1),
  (408689735,17374429637254,1), (408750300,11447549389928,0), (416344235,30476713832254,0), (416404800,22366119552428,1), (417935700,32957132610053,0), (420997500,12102663599678,0),
  (423998735,1542502901629,0), (424059300,33284689714928,0), (425590200,1839207646928,1), (431653235,14644787096629,0), (439307735,27747071291629,1), (439368300,13085334914303,1),
  (446962235,40849355486629,0), (447022800,24003905076803,1), (451615500,13740449124053,1), (454616735,11915144556004,1), (456208200,3476993171303,0), (459270000,24659019286553,0),
  (462271235,25017428751004,0), (463862700,14395563333803,1), (469925735,38119712946004,0), (469986300,14723120438678,0), (471517200,25314133496303,0), (474579000,4459664485928,0),
  (477580235,9185502015379,1), (477640800,25641690601178,1), (485234735,22287786210379,1), (485295300,36560260763678,1), (486826200,5114778695678,1), (492889235,35390070405379,1),
  (492949800,5442335800553,1), (494480700,16033348858178,1), (500543735,6455859474754,0), (505197000,6097450010303,0), (508198235,19558143669754,0), (509789700,37870489183178,0),
  (515852735,32660427864754,1), (515913300,38198046288053,0), (523507235,3726216934129,1), (523567800,7080121324928,0), (525098700,17671134382553,0), (531161735,16828501129129,0),
  (531222300,17998691487428,0), (535815000,7735235534678,0), (538816235,29930785324129,1), (538876800,28917261649928,1), (540407700,39508274707553,0), (546470735,996574393504,1),
  (546531300,39835831812428,1), (554125235,14098858588504,1), (558778500,40490946022178,1), (561779735,27201142783504,0), (561840300,19636477011803,0), (563371200,30227490069428,0),
  (569434235,40303426978504,1), (569494800,30555047174303,1), (577088735,11369216047879,1), (577149300,41473617336803,0), (578680200,10028135268803,0), (581742000,31210161384053,0),
  (584743235,24471500242879,1), (584803800,10355692373678,0), (586334700,20946705431303,0), (589396500,92236420928,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (54970801318125, 121013260531, [
  (2041200,6022640415031,0), (5103000,14875081146781,0), (7593935,21455683841033,0), (10206000,29629149033031,1), (12247200,35530776187531,1), (12696935,53819445656033,0),
  (17350200,50284844073781,1), (20412000,4166483487406,0), (22902935,8605366649783,0), (24494400,15969737796406,0), (25515000,18920551373656,0), (33108935,18362088961658,0),
  (39803400,5261140137031,0), (43314935,28118811273533,0), (53520935,37875533585408,1), (55112400,49523343795781,1), (63726935,47632255897283,0), (66339000,27011491827406,0),
  (73932935,2418176891033,1), (78586200,7450453436281,1), (79035935,34781938706033,1), (89241935,44538661017908,0), (91854000,45811029940531,1), (99447935,54295383329783,0),
  (102060000,20348364394906,0), (104550935,31688343826658,0), (106142400,32151618703906,0), (107163000,35102432281156,1), (109204200,41004059435656,0), (114756935,41445066138533,1),
  (119859935,18838026635408,0), (121451400,21443021044531,0), (124513200,30295461776281,0), (127575000,39147902508031,1), (130065935,28594748947283,1), (135168935,5987709444158,0),
  (136760400,10734423385156,1), (137781000,13685236962406,0), (140271935,38351471259158,0), (147987000,43193372734906,1), (155131200,8878266457531,0), (160683935,2894114564783,1),
  (165786935,35257876379783,0), (170889935,12650836876658,1), (172481400,4071295952656,1), (173502000,7022109529906,1), (175992935,45014598691658,0), (178605000,21776177416156,0),
  (182687400,33579431725156,1), (188811000,51284313188656,0), (192893400,8116766179531,1), (195955200,16969206911281,0), (201507935,41921003812283,1), (206610935,19313964309158,0),
  (211713935,51677726124158,1), (213305400,12162236406406,1), (214326000,15113049983656,1), (216816935,29070686621033,1), (219429000,29867117869906,0), (221919935,6463647117908,0),
  (226573200,50522812910656,1), (228614400,1453638747031,0), (231676200,10306079478781,1), (237228935,48584131244783,0), (238820400,30961774519531,0), (239841000,33912588096781,1),
  (255150000,23203990437406,1), (257640935,13126774550408,1), (260253000,37958058323656,0), (262294200,43859685478156,0), (267846935,22883496862283,0), (270459000,12495392778031,0),
  (272949935,276457359158,0), (278052935,32640219174158,0), (279644400,39052714973281,0), (283155935,10033179671033,1), (288258935,42396941486033,1), (289850400,13590049427656,1),
  (295974000,31294930891156,0), (298464935,52153663797908,1), (300056400,43098185200156,1), (301077000,46048998777406,0), (303567935,29546624294783,0), (305159400,2881451768281,1),
  (306180000,5832265345531,0), (308670935,6939584791658,1), (316386000,35340401118031,0), (320468400,47143655427031,1), (321489000,50094469004281,1), (323979935,49060068918533,0),
  (329082935,26453029415408,0), (334185935,3845989912283,1), (338839200,45287498499406,1), (339288935,36209751727283,0), (341901000,54139939231156,0), (345983400,10972392222031,1),
  (347004000,13923205799281,1), (351086400,25726460108281,0), (361292400,263794562656,1), (364803935,33116156847908,0), (375009935,42872879159783,0), (380112935,20265839656658,1),
  (387828000,22014146253031,0), (390318935,30022561968533,1), (391910400,33817400562031,1), (392931000,36768214139281,0), (395421935,7415522465408,1), (400075200,2453107861906,1),
  (400524935,39779284280408,0), (405627935,17172244777283,1), (407219400,23108802902656,0), (408240000,26059616479906,0), (410281200,31961243634406,1), (410730935,49536006592283,0),
  (420936935,4321927586033,1), (423549000,15351018820531,0), (425590200,21252645975031,0), (426039935,36685689401033,1), (427631400,27154273129531,0), (430693200,36006713861281,1),
  (431142935,14078649897908,1), (436245935,46442411712908,1), (438858000,4642421161156,0), (442940400,16445675470156,0), (446002200,25298116201906,1), (451554935,33592094521658,1),
  (454167000,48904624819906,1), (459270000,8687891388031,0), (468455400,35245213583281,0), (471966935,53105539145408,0), (476620200,3880920883156,0), (477069935,30498499642283,1),
  (482172935,7891460139158,0), (487275935,40255221954158,0), (493970400,54044751696406,0), (494991000,2024763955531,1), (497481935,50011944266033,0), (502584935,27404904762908,1),
  (507238200,37434526882531,0), (512790935,37161627074783,0), (515403000,6070234182406,1), (517893935,14554587571658,0), (520506000,20824302068656,1), (528099935,24311309883533,0),
  (533202935,1704270380408,0), (534794400,7164890832031,0), (538305935,34068032195408,1), (546021000,39623840181781,1), (550103400,51427094490781,1), (553614935,21217715004158,1),
  (556227000,14161174636156,0), (558717935,53581476819158,0), (563820935,30974437316033,1), (565412400,40718496831406,1), (566433000,43669310408656,1), (568923935,8367397812908,1),
  (575618400,15255831285781,1), (579129935,18124120124783,1), (581742000,32960712749281,0), (589335935,27880842436658,0), (591948000,7498047203656,1), (599541935,37637564748533,1),
  (601133400,34055369398906,0), (604644935,15030525245408,0), (606236400,48809437285156,0), (607257000,51760250862406,0), (609747935,47394287060408,1), (614850935,24787247557283,0),
  (617463000,26297585316781,0), (621545400,38100839625781,1), (624607200,46953280357531,1), (625056935,34543969869158,1), (627669000,834919771156,0), (635262935,44300692181033,0),
  (637875000,30343055543656,1), (640365935,21693652677908,0), (641957400,42146309852656,0), (645468935,54057414492908,1), (650571935,31450374989783,1), (653184000,19634457884281,1),
  (655225200,25536085038781,1), (655674935,8843335486658,1), (657266400,31437712193281,1), (660777935,41207097301658,0), (665880935,18600057798533,1), (670983935,50963819613533,1),
  (672575400,20729114533906,0), (673596000,23679928111156,1), (676086935,28356780110408,0), (688905000,12971330451781,1), (690946200,18872957606281,0), (696498935,47870224734158,1),
  (699111000,42479466224281,1), (701601935,25263185231033,0), (708296400,14065987101406,1), (709317000,17016800678656,1), (711807935,35019907542908,0), (714420000,31770868564906,0),
  (716910935,12412868039783,0), (718502400,43574122873906,0), (722013935,44776629854783,1), (727116935,22169590351658,1), (728708400,18111457328281,0), (729729000,21062270905531,0),
  (733811400,32865525214531,0), (737322935,31926312663533,1), (745038000,10353673246156,1), (747079200,16255300400656,1), (747528935,41683034975408,0), (749120400,22156927555156,1),
  (750141000,25107741132406,0), (752182200,31009368286906,0), (752631935,19075995472283,0), (762388200,5546702741281,0), (762837935,28832717784158,0), (764429400,11448329895781,1),
  (767491200,20300770627531,1), (767940935,6225678281033,1), (770553000,29153211359281,0), (773043935,38589440096033,0), (780759000,3690545813656,0), (793455935,3132083401658,1),
  (803661935,12888805713533,1), (806274000,22490083926781,0), (813867935,22645528025408,1), (820562400,8830672690156,1), (824073935,32402250337283,0), (828727200,32437181308156,1),
  (831789000,41289622039906,1), (834279935,42158972649158,1), (839382935,19551933146033,0), (840974400,12876142917031,1), (841995000,15826956494281,0), (854691935,6701615954783,0),
  (856283400,2167545257656,0), (857304000,5118358834906,1), (859794935,39065377769783,1), (862407000,19872426721156,0), (864897935,16458338266658,0), (869551200,40528121761906,1),
  (870000935,48822100081658,0), (875103935,26215060578533,0), (880206935,3608021075408,1), (881798400,20967083370781,0), (885309935,35971782890408,0), (886901400,35721151257031,1),
  (887922000,38671964834281,1), (890412935,13364743387283,1), (897107400,10258485711406,1), (905272200,33864994329406,1), (910824935,32878188011033,1), (913437000,2500701629281,1),
  (915927935,10271148507908,0), (926133935,20027870819783,1), (927725400,43812091710781,1), (928746000,46762905288031,0), (936339935,29784593131658,1), (941442935,7177553628533,0),
  (944055000,36054307628656,0), (946096200,41955934783156,0), (946545935,39541315443533,1), (948137400,47857561937656,0), (949158000,50808375514906,1), (951648935,16934275940408,1),
  (956751935,49298037755408,1), (961405200,31247337123781,0), (961854935,26690998252283,0), (963446400,37148964278281,0), (964467000,40099777855531,0), (972060935,36447720564158,0),
  (976714200,20538739464406,0), (977163935,13840681061033,1), (982266935,46204442876033,1), (988961400,977701073281,0), (989982000,3928514650531,0), (994064400,15731768959531,1),
  (995085000,18682582536781,1), (1007781935,43110847996658,1), (1010394000,7973984877406,0), (1012435200,13875612031906,0), (1017987935,52867570308533,1), (1023090935,30260530805408,1),
  (1029785400,9068641527031,0), (1033296935,40017253117283,0), (1035909000,26773522990531,1), (1039991400,38576777299531,1), (1046115000,1310857444906,1), (1048605935,27166935926033,0),
  (1051218000,16064925331156,0), (1053708935,4559896422908,0), (1058811935,36923658237908,0), (1063914935,14316618734783,1), (1066527000,5356327671781,0), (1068568200,11257954826281,1),
  (1069017935,46680380549783,1), (1070609400,17159581980781,1), (1071630000,20110395558031,0), (1074120935,24073341046658,1), (1076733000,34864463444281,0), (1079223935,1466301543533,0),
  (1081836000,49618531330531,0), (1083877200,549357166906,0), (1084326935,33830063358533,1), (1088980200,15303425053156,0), (1089429935,11223023855408,0), (1097145000,38909933671156,0),
  (1099635935,20979746167283,1), (1101227400,50713187980156,1), (1102248000,53664001557406,1), (1111433400,25250522434531,1), (1114944935,8129428976033,1), (1119598200,48857031052531,0),
  (1120047935,40493190791033,1), (1125150935,17886151287908,0), (1126742400,14541924775156,0), (1130253935,50249913102908,1), (1135356935,27642873599783,0), (1140459935,5035834096658,0),
  (1142051400,3833327115781,0), (1143072000,6784140693031,0), (1147154400,18587395002031,0), (1163484000,10829610919906,1), (1165974935,1942239217283,1), (1176180935,11698961529158,0),
  (1178793000,121013260531,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (79402268570625, 248585938291, [
  (1130135,68620056031463,0), (4082400,33865650294166,0), (4191935,49646007437963,1), (4872335,27784603623713,0), (5783400,54489616156666,1), (8164800,67482714650041,1),
  (9635135,33559314065213,1), (11907000,65214078405166,0), (12696935,14585265471713,0), (13037135,3654563564588,0), (14397935,39334024506713,0), (14968800,70576309529416,0),
  (15078335,17472620692463,0), (15989400,19428874190416,0), (16439135,53152081634588,0), (16669800,11798006821291,0), (17010000,47683707422041,0), (18370800,32421972683791,0),
  (18480335,66970138762463,0), (18711000,68307673284541,1), (20181335,12316629226838,0), (21772800,73669904408791,1), (22113000,30153336438916,0), (22902935,4273282540463,1),
  (24603935,29022041575463,0), (24944135,18091339668338,1), (28005935,78519559645463,0), (28576800,76763499288166,0), (30618000,53870897180791,0), (31978800,38609162442541,0),
  (32088335,26753405330588,0), (34020000,15716560335166,1), (34809935,18710058644213,0), (35490335,76250923400588,0), (35721000,36340526197666,1), (36510935,43458817679213,1),
  (38211935,68207576714213,0), (39912935,13554067178588,0), (40253135,2623365271463,0), (40824000,18810155214541,0), (42294335,16441422399338,1), (42525000,39434121077041,0),
  (43885800,24172386338791,0), (43995335,41190181434338,0), (45356135,76869642376463,0), (45927000,1279784231416,0), (46716935,33146834747963,0), (47628000,21903750093916,0),
  (50689800,27265981218166,1), (51819935,27990843282338,1), (52390800,47889947080666,1), (52500335,6129439468088,0), (53411400,76144780312291,0), (54201335,30878198503088,0),
  (54432000,24997344973291,1), (55112400,17366477604166,0), (55902335,55626957538088,0), (57493800,30359576097541,1), (57834000,66245276698291,0), (58623935,47583610851713,0),
  (59304335,25722207037463,1), (59535000,7466973990166,1), (62596800,12829205114416,0), (62706335,75219725107463,1), (63617400,41084038346041,0), (63726935,42427619386088,0),
  (64067135,31496917478963,1), (64297800,33453170976916,1), (64407335,20566215571838,1), (65318400,61708004208541,0), (66339000,10560568869541,0), (69400800,15922799993791,0),
  (72231935,7366877419838,0), (72572135,75838444083338,1), (73932935,32115636454838,0), (74503800,77794697581291,1), (74613335,10254232640588,1), (75524400,26647262242291,1),
  (75633935,56864395489838,1), (75974135,45933693582713,1), (76204800,19016394873166,0), (76314335,35002991675588,0), (78015335,59751750710588,0), (78926400,67895193967291,1),
  (79606800,60264326598166,1), (79716335,5098241174963,0), (81077135,40777702117088,1), (81307800,1486023890041,1), (81648000,37371724490791,0), (82437935,76457163059213,0),
  (83349000,57995690353291,0), (84138935,21803653523588,0), (87431400,12210486138541,0), (87540935,71301171593588,1), (87881135,60370469686463,0), (88221335,49439767779338,1),
  (89812800,25203584631916,1), (90153000,61089285232666,1), (90833400,53458417863541,0), (91623335,19535017278713,1), (93555000,22934948387041,0), (95256000,43558914249541,0),
  (96045935,36240429627338,1), (99338400,77175978605416,1), (100359000,26028543266416,1), (101039400,18397675897291,1), (102060000,46652509128916,1), (102740400,39021641759791,1),
  (103420800,31390774390666,0), (105462000,8498172283291,1), (106251935,25928446696088,0), (107952935,50677205731088,0), (109653935,75425964766088,0), (110334335,53564560951838,1),
  (111354935,20772455230463,1), (111695135,9841753323338,1), (113967000,32215733025166,0), (117028800,37577964149416,0), (117369000,73463664750166,0), (118158935,40365222799838,1),
  (122131800,20047593166291,0), (122241335,68001337055588,0), (123152400,48302426397916,0), (123602135,24278529427088,0), (124173000,76557259629541,1), (125643335,38096586554963,1),
  (127234800,2517222183166,1), (128705135,19122537961463,0), (130065935,54801998903588,1), (130977000,248585938291,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (79402268570625, 730565233114, [
  (340200,78276676876114,0), (680400,76420519948489,1), (789935,71091969633452,1), (1701000,70852049165614,0), (2490935,12313666925327,1), (3402000,61571264527489,0),
  (4082400,57858950672239,1), (4191935,32937632787827,1), (5783400,48578166034114,0), (5892935,53561598650327,1), (6804000,43009695251239,0), (7144200,41153538323614,0),
  (7484400,39297381395989,0), (7593935,74185564512827,0), (8505000,33728910613114,1), (8845200,31872753685489,1), (9185400,30016596757864,1), (9294935,15407261804702,1),
  (10886400,20735812119739,1), (10995935,36031227667202,1), (11907000,15167341336864,1), (12247200,13311184409239,0), (12587400,11455027481614,0), (12696935,56655193529702,1),
  (14397935,77279159392202,0), (15309000,76008040631239,1), (16098935,18500856684077,1), (17010000,66727255993114,0), (17690400,63014942137864,0), (17799935,39124822546577,1),
  (18711000,57446471354989,1), (19051200,55590314427364,0), (19391400,53734157499739,0), (19500935,59748788409077,1), (20412000,48165686716864,0), (21092400,44453372861614,0),
  (21201935,970485700952,0), (22793400,35172588223489,0), (22902935,21594451563452,0), (23814000,29604117440614,0), (24154200,27747960512989,0), (25515000,20323332802489,0),
  (26304935,62842383288452,1), (27896400,7330234309114,1), (28005935,4064080580327,1), (29597400,77451718241614,1), (29706935,24688046442827,1), (30618000,71883247458739,0),
  (31298400,68170933603489,0), (31407935,45312012305327,0), (32319000,62602462820614,1), (32659200,60746305892989,0), (32999400,58890148965364,0), (33108935,65935978167827,0),
  (34360200,51465521254864,1), (34809935,7157675459702,1), (35721000,44040893544364,0), (36061200,42184736616739,0), (36401400,40328579689114,1), (36510935,27781641322202,0),
  (38211935,48405607184702,0), (39463200,23623167340489,0), (39803400,21767010412864,0), (39912935,69029573047202,1), (40824000,16198539629989,0), (41504400,12486225774739,0),
  (42525000,6917754991864,1), (43314935,30875236201577,0), (44226000,77039238924364,0), (44566200,75183081996739,0), (44906400,73326925069114,0), (45927000,67758454286239,0),
  (46607400,64046140430989,1), (46716935,72123167926577,0), (47628000,58477669648114,0), (47968200,56621512720489,1), (48308400,54765355792864,0), (48417935,13344865218452,1),
  (49329000,49196885009989,1), (50118935,33968831080952,1), (51819935,54592796943452,0), (52731000,30635315733739,0), (53411400,26923001878489,0), (53520935,75216762805952,1),
  (54432000,21354531095614,1), (55221935,16438460097827,1), (56133000,12073746457489,1), (56473200,10217589529864,1), (56813400,8361432602239,1), (56922935,37062425960327,1),
  (57834000,2792961819364,0), (58514400,78482916534739,0), (58623935,57686391822827,1), (59535000,72914445751864,0), (59875200,71058288824239,1), (60215400,69202131896614,0),
  (60324935,78310357685327,0), (61236000,63633661113739,1), (62025935,19532054977202,0), (63726935,40156020839702,1), (65427935,60779986702202,0), (66339000,35791307199364,0),
  (66679200,33935150271739,1), (67128935,2001683994077,0), (68040000,26510522561239,1), (68380200,24654365633614,0), (68720400,22798208705989,1), (68829935,22625649856577,0),
  (70421400,13517424067864,1), (70530935,43249615719077,0), (71442000,7948953284989,0), (71782200,6092796357364,1), (72231935,63873581581577,0), (73143000,78070437217489,1),
  (73932935,5095278873452,1), (74844000,68789652579364,1), (75184200,66933495651739,0), (75633935,25719244735952,1), (77225400,55796554085989,1), (77334935,46343210598452,0),
  (78246000,50228083303114,1), (78926400,46515769447864,1), (79035935,66967176460952,0), (79947000,40947298664989,1), (80287200,39091141737364,1), (80627400,37234984809739,1),
  (80736935,8188873752827,0), (81648000,31666514026864,1), (82328400,27954200171614,0), (82437935,28812839615327,0), (83349000,22385729388739,0), (83689200,20529572461114,0),
  (84029400,18673415533489,0), (84138935,49436805477827,0), (85839935,70060771340327,0), (86751000,3824160112489,1), (87091200,1968003184864,1), (87540935,11282468632202,1),
  (88452000,73945644044989,0), (89132400,70233330189739,1), (89241935,31906434494702,0), (90153000,64664859406864,0), (90942935,52530400357202,1), (91854000,55384074768739,1),
  (92194200,53527917841114,0), (92534400,51671760913489,0), (92643935,73154366219702,0), (93895200,44247133202989,1), (94235400,42390976275364,1), (94344935,14376063511577,1),
  (95256000,36822505492489,1), (95596200,34966348564864,1), (95936400,33110191637239,0), (96045935,35000029374077,1), (97746935,55623995236577,0), (98658000,18260936216239,0),
  (99338400,14548622360989,1), (99447935,76247961099077,0), (101148935,17469658390952,1), (102060000,79101635510614,0), (102400200,77245478582989,0), (102849935,38093624253452,0),
  (103761000,69820850872489,1), (104101200,67964693944864,1), (104441400,66108537017239,0), (104550935,58717590115952,1), (105462000,60540066234364,1), (105802200,58683909306739,1),
  (106142400,56827752379114,0), (106251935,79341555978452,1), (107163000,51259281596239,0), (107843400,47546967740989,0), (107952935,20563253270327,0), (108864000,41978496958114,0),
  (109653935,41187219132827,1), (111245400,28985398464739,0), (111354935,61811184995327,1), (112266000,23416927681864,0), (112946400,19704613826614,1), (113055935,3032882287202,1),
  (113967000,14136143043739,1), (114756935,23656848149702,0), (115668000,4855358405614,0), (116008200,2999201477989,1), (116348400,1143044550364,0), (116457935,44280814012202,1),
  (117369000,74976842338114,0), (118049400,71264528482864,1), (118158935,64904779874702,0), (119070000,65696057699989,1), (119410200,63839900772364,0), (119859935,6126477166577,0),
  (120771000,56415273061864,1), (121560935,26750443029077,0), (122472000,47134488423739,0), (122812200,45278331496114,0), (123261935,47374408891577,0), (124173000,37853703785614,0),
  (124962935,67998374754077,1), (125874000,28572919147489,1), (126663935,9220072045952,0), (128255400,15579820654114,1), (128364935,29844037908452,0), (129276000,10011349871239,1),
  (129616200,8155192943614,0), (129956400,6299036015989,0), (130065935,50468003770952,1), (130977000,730565233114,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 936051467041, [
  (3171335,25034741508713,0), (4191935,71644904357963,0), (6463800,47546214316291,0), (9294935,66488912892338,0), (10206000,45277578071416,0), (10995935,11835403356713,0),
  (11907000,65901543933916,1), (13608000,7123241225791,1), (17010000,48371172950791,0), (17799935,31428170926088,0), (20412000,10216836105166,0), (22902935,26272179460463,1),
  (23814000,51464767830166,1), (24603935,51020938495463,1), (25515000,72088733692666,0), (26985335,53908293716213,1), (27216000,13310430984541,1), (28917000,33934396847041,0),
  (30277800,18672662108791,1), (33108935,15960196529213,0), (34809935,40708955564213,0), (37422000,57651957588916,0), (39123000,78275923451416,0), (39912935,35552964098588,1),
  (42525000,40121586605791,0), (44226000,60745552468291,1), (45015935,30396972632963,0), (45927000,1967249760166,0), (47628000,22591215622666,0), (49329000,43215181485166,0),
  (50799335,3379577353088,1), (51030000,63839147347666,0), (51819935,49989740202338,1), (54091800,69201378471916,0), (58623935,69582507771713,0), (62706335,17816353456838,1),
  (62937000,49402371243916,0), (63726935,64426516306088,0), (68829935,59270524840463,1), (72231935,29365774339838,0), (73932935,54114533374838,1), (74844000,34965595140166,1),
  (76545000,55589561002666,0), (77334935,24209782874213,1), (77905800,40327826264416,1), (79035935,48958541909213,1), (79947000,17435224157041,0), (80736935,73707300944213,1),
  (81648000,38059190019541,1), (84138935,43802550443588,0), (85050000,79307121744541,1), (86751000,20528819036416,0), (88452000,41152784898916,0), (89241935,38646558977963,1),
  (89812800,25891050160666,0), (90942935,63395318012963,1), (91854000,2998448053291,1), (92643935,8741808477338,0), (95256000,44246379778291,0), (96045935,58239326547338,1),
  (97746935,3585817011713,1), (98427335,61126681768088,1), (99447935,28334576046713,1), (101148935,53083335081713,0), (101719800,11454274056916,1), (102849935,77832094116713,0),
  (103761000,67963940520166,0), (105462000,9185637812041,1), (106251935,47927343616088,1), (107163000,29809603674541,1), (107952935,72676102651088,1), (110565000,71057535399541,0),
  (111354935,42771352150463,0), (113967000,32903198553916,1), (114756935,12866601649838,0), (115668000,53527164416416,1), (117369000,74151130278916,0), (119859935,7710610184213,1),
  (120771000,35996793433291,1), (122241335,10597965404963,0), (124173000,77244725158291,0), (124962935,2554618718588,1), (126663935,27303377753588,0), (128364935,52052136788588,0),
  (130065935,76800895823588,1), (130977000,936051467041,0)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (79402268570625, 5335830851041, [
  (680400,77107232052541,1), (789935,67657604291213,0), (3511535,59614257604838,0), (7593935,7848103289963,1), (8505000,29053391592916,0), (8954735,43527564232088,0),
  (11226600,77932190687041,0), (13608000,11523020609791,1), (13717535,49302274673588,1), (14057735,38371572766463,0), (14397935,27440870859338,0), (15758735,63120331801463,1),
  (16098935,52189629894338,1), (16329600,60401819703916,0), (17119535,19397524172963,1), (17690400,45140084965666,1), (19500935,22284879393713,1), (20861735,57964340335838,1),
  (21092400,6985748120041,1), (23814000,55864547214166,1), (25624535,63739050777338,1), (26304935,41877646963088,1), (28236600,45965043600166,0), (30727535,58583059311713,0),
  (31298400,51327274724416,1), (31407935,36721655497463,0), (32768735,72401116439588,0), (32999400,71951240586916,0), (34469735,17747606903963,0), (34809935,6816904996838,0),
  (36510935,31565664031838,0), (37422000,62051736972916,0), (37871735,67245124973963,1), (38211935,56314423066838,0), (39232535,23522317345463,1), (40143600,31528267496416,0),
  (40824000,23897400127291,1), (43205400,36890498620666,1), (43314935,51158431601213,1), (44906400,57514464483166,0), (46376735,32184383007713,1), (46607400,78138430345666,0),
  (46716935,21253681100588,0), (46947600,34621862375791,1), (47628000,26990995006666,1), (48308400,19360127637541,0), (49778735,2279632507088,1), (51479735,27028391542088,1),
  (52050600,17091491392666,1), (52840535,62707852484213,0), (55112400,22453722516916,1), (55221935,65595207704963,1), (56133000,50708555748541,1), (56582735,21872400076463,0),
  (56813400,43077688379416,1), (57153600,78963388980166,1), (58623935,35690457204338,1), (58854600,20185086272041,0), (59535000,12554218902916,1), (60324935,60439216239338,1),
  (61236000,33178184765416,0), (61685735,16716408610838,0), (63046535,52395869552963,1), (64638000,74426116490416,1), (64747535,77144628587963,0), (65318400,66795249121291,0),
  (65658600,23278681151416,0), (66448535,22491119052338,0), (68489735,36309176180213,0), (68720400,28640912275666,0), (70190735,61057935215213,1), (70530935,50127233308088,0),
  (71442000,77519711369791,1), (72122400,69888844000666,0), (73252535,42083886621713,0), (73932935,20222482807463,0), (75293735,55901943749588,0), (75864600,67620207755791,0),
  (77225400,52358473017541,1), (77565600,8841905047666,1), (79035935,15066491341838,1), (79947000,21835003541041,1), (80627400,14204136171916,0), (80967600,50089836772666,0),
  (82328400,34828102034416,0), (85499735,45589960818338,0), (85839935,34659258911213,1), (88452000,45552564282916,0), (88561535,26615912224838,0), (89132400,37921696913791,0),
  (90833400,58545662776291,0), (90942935,29503267445588,1), (91854000,7398227437291,0), (92303735,65182728387713,0), (92534400,79169628638791,1), (92874600,35653060668916,1),
  (94344935,79000785515588,1), (95936400,41015291793166,1), (96045935,24347275979963,0), (97066535,70957438829213,0), (99447935,73844794049963,1), (100468535,41052688328588,0),
  (101039400,23484920810041,1), (102169535,65801447363588,1), (102849935,43940043549338,0), (103761000,72363719904166,1), (104210735,217235920838,0), (104441400,64732852535041,1),
  (104781600,21216284565166,0), (105911735,24965994955838,1), (106142400,5954549826916,1), (106482600,41840250427666,1), (107163000,34209383058541,0), (108864000,54833348921041,1),
  (109313735,74463513025838,1), (109653935,63532811118713,0), (110674535,30740705397338,1), (111014735,19810003490213,0), (111354935,8879301583088,1), (112266000,16679012075416,0),
  (112946400,9048144706291,1), (113286600,44933845307041,0), (114076535,835954896713,1), (114647400,29672110568791,0), (114756935,58376819653088,1), (115668000,57926943800416,0),
  (116348400,50296076431291,1), (118049400,70920042293791,1), (118158935,28472069152463,0), (119070000,19772606954791,0), (119750400,12141739585666,1), (119859935,53220828187463,1),
  (121220735,9498020558963,1), (121560935,77969587222463,0), (122581535,45177481501088,0), (123261935,23316077686838,0), (124853400,74013637173166,0), (125193600,30497069203291,1),
  (125983535,15272731000463,1), (126554400,15235334465041,0), (126663935,72813595756838,1), (127575000,43490167696666,1), (128255400,35859300327541,1), (128595600,71745000928291,0),
  (130296600,12966698220166,1), (130977000,5335830851041,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 26925148142, [
  (15248435,5682818792506,1), (15309000,102661484675642,1), (22963500,27869279062517,1), (29026535,35818072441006,0), (30618000,79186558826267,0), (33619235,87899652116131,1),
  (38211935,13871746414381,1), (38272500,4394353213142,0), (45927000,55711632976892,0), (51990035,44007000062881,0), (53581500,107028912740642,1), (61175435,22060674036256,1),
  (61236000,32236707127517,0), (68890500,83553986891267,0), (74953535,52195927684756,0), (76545000,8761781278142,0), (79546235,104277507359881,0), (84199500,60079061041892,0),
  (107102435,38438529280006,0), (114817500,13129209343142,0), (120880535,68573782928506,1), (122472000,64446489106892,0), (130065935,46627456901881,1), (130126500,115763768870642,1),
  (145435500,92288843021267,1), (153029435,54816384523756,1), (160744500,68813917171892,0), (168399000,120131196935642,0), (175992935,63005312145631,1), (176053500,45338991322517,0),
  (191362500,21864065473142,0), (194363735,19112660092381,0), (198956435,71194239767506,0), (199017000,73181345236892,1), (206671500,124498625000642,0), (212734535,101329493416006,1),
  (229635000,26231493538142,1), (235698035,109518421037881,0), (237289500,77548773301892,0), (258661535,117707348659756,1), (260253000,105391127216267,1), (263254235,43679442958006,0),
  (267846935,95761022633131,0), (275562000,81916201366892,0), (281625035,125896276281631,0), (283216500,7123995753767,0), (290810435,103949950255006,1), (313773935,112138877876881,0),
  (313834500,86283629431892,1), (321489000,11491423818767,0), (327552035,16164646148506,0), (329143500,62808703582517,0), (332144735,68246225823631,1), (336737435,120327805498756,1),
  (344452500,39333777733142,1), (352107000,90651057496892,1), (355108235,76435153445506,1), (367416000,67176131647517,1), (373479035,32542501392256,0), (375070500,118493411411267,0),
  (398034000,20226279948767,0), (405627935,18785102987506,0), (420997500,48068633863142,1), (423998735,101001936311131,1), (428591435,26974030609381,1), (428652000,99385913626892,1),
  (436306500,24593708013767,0), (442369535,57109284257881,1), (443961000,75910987777517,1), (474518435,43351885853131,0), (482233500,80278415842517,0), (489888000,5486210229392,0),
  (492889235,125568719176756,0), (497481935,51540813475006,1), (497542500,56803489993142,1), (505197000,108120769756892,1), (511260035,81676067123506,0), (520445435,59729741096881,1),
  (520506000,84645843907517,0), (534223535,89864994745381,0), (535815000,61170918058142,0), (543408935,67918668718756,1), (543469500,112488197821892,0), (551124000,37695992208767,0),
  (557187035,98053922367256,1), (566372435,76107596340631,1), (584743235,32214944287381,1), (589335935,84296523962506,0), (597051000,93380700037517,0), (603114035,114431777611006,1),
  (604705500,18588494424392,0), (612299435,92485451584381,0), (620014500,121223053951892,1), (635262935,100674379206256,1), (635323500,97748128102517,0), (642978000,22955922489392,1),
  (658226435,108863306828131,1), (665941500,50798276403767,1), (672004535,12889075099756,0), (673596000,102115556167517,0), (676597235,64970654774881,0), (694968035,21078002721631,1),
  (696559500,3848424705017,0), (711868500,106482984232517,1), (717931535,29266930343506,0), (719523000,31690778619392,1), (722524235,81348510018631,1), (742486500,59533132533767,0),
  (745487735,89537437640506,0), (750080435,15509531938756,1), (750141000,110850412297517,1), (757795500,36058206684392,0), (763858535,45644785587256,0), (765450000,87375486448142,0),
  (773104500,12583280835017,0), (780759000,63900560598767,0), (788413500,115217840362517,1), (796007435,31887387182506,1), (803722500,91742914513142,1), (811377000,16950708900017,1),
  (818970935,40076314804381,1), (826686000,119585268427517,0), (832749035,70211568452881,1), (837341735,122293148128006,1), (849649500,21318136965017,1), (857304000,72635416728767,0),
  (864897935,56454170048131,0), (872613000,49160490879392,0), (878676035,86589423696631,1), (883268735,12561517994881,1), (887861435,64643097670006,1), (887922000,25685565030017,1),
  (906232235,20750445616756,1), (910824935,72832025291881,1), (910885500,53527918944392,1), (918540000,104845198708142,0), (924603035,102967278940381,1), (926194500,30052993095017,1),
  (933788435,81020952913756,0), (941503500,6578067245642,0), (952159235,37128300860506,1), (956751935,89209880535631,0), (964467000,34420421160017,0), (970530035,119345134184131,0),
  (972121500,85737700923767,1), (979715435,97398808157506,1), (979776000,10945495310642,1), (987430500,62262775074392,1), (993493535,1424576429131,1), (1002739500,38787849225017,1),
  (1010394000,90105128988767,1), (1025703000,66630203139392,0), (1039420535,17802431672881,1), (1041012000,43155277290017,0), (1044013235,69884011348006,0), (1062384035,25991359294756,1),
  (1063975500,70997631204392,0), (1066976735,78072938969881,1), (1071569435,4045033268131,0), (1071630000,122314910968142,0), (1079284500,47522705355017,0), (1085347535,34180286916631,0),
  (1086939000,98839985118767,0), (1094532935,12233960890006,1), (1094593500,24047779505642,0), (1109902500,572853656267,1), (1117496435,20422888511881,0), (1117557000,51890133420017,0),
  (1125211500,103207413183767,0), (1132866000,28415207570642,0), (1140459935,28611816133756,1), (1140520500,79732487334392,0), (1155829500,56257561485017,0), (1158830735,110828649457381,0),
  (1163484000,107574841248767,1), (1177201535,66935997404131,0), (1178793000,84099915399392,1), (1186386935,44989671377506,1), (1194102000,60624989550017,0), (1200165035,75124925026006,1),
  (1201756500,111942269313767,1), (1209350435,53178598999381,0), (1227721235,9285946946131,1), (1232313935,61367526621256,1), (1232374500,64992417615017,1), (1246092035,91502780269756,0),
  (1247683500,41517491765642,0), (1255277435,69556454243131,0), (1255338000,92834771529392,1), (1262992500,18042565916267,1), (1270647000,69359845680017,0), (1273648235,25663802189881,0),
  (1278240935,77745381865006,1), (1278301500,120677125443767,1), (1285956000,45884919830642,0), (1292019035,107880635513506,1), (1293610500,97202199594392,1), (1296611735,33852729811756,0),
  (1301204435,85934309486881,1), (1314982535,116069563135381,1), (1316574000,125044553508767,1), (1319575235,42041657433631,1), (1324167935,94123237108756,0), (1324228500,50252347895642,1),
  (1331883000,101569627659392,0), (1339537500,26777422046267,1), (1347131435,102312164730631,1), (1347192000,78094701810017,1), (1354846500,3302496196892,1), (1360909535,6337933002256,1),
  (1362501000,54619775960642,0), (1383873035,14526860624131,0), (1385464500,82462129875017,0), (1388465735,66608440299256,0), (1393119000,7669924261892,1), (1400773500,58987204025642,1),
  (1406836535,22715788246006,1), (1416082500,35512278176267,1), (1423737000,86829557940017,0), (1431391500,12037352326892,0), (1434392735,82986295543006,1), (1438985435,8958389841256,0),
  (1439046000,63354632090642,1), (1446700500,114671911854392,1), (1457356235,91175223164881,1), (1461948935,17147317463131,0), (1469664000,16404780391892,1), (1475727035,47282571111631,1),
  (1477318500,67722060155642,1), (1480319735,99364150786756,1), (1484912435,25336245085006,1), (1484973000,119039339919392,1), (1492627500,44247134306267,0), (1498690535,55471498733506,1),
  (1500282000,95564414070017,0), (1507875935,33525172706881,0), (1507936500,20772208456892,1), (1515591000,72089488220642,0), (1521654035,63660426355381,0), (1530839435,41714100328756,1),
  (1544617535,71849353977256,0), (1549210235,123930933652381,0), (1553802935,49903027950631,1), (1553863500,76456916285642,0), (1567581035,80038281599131,0), (1569172500,52981990436267,0),
  (1576766435,58091955572506,1), (1584481500,29507064586892,0), (1592136000,80824344350642,1), (1595137235,14199303519256,1), (1599729935,66280883194381,0), (1599790500,6032138737517,0),
  (1607445000,57349418501267,1), (1613508035,96416136842881,0), (1615099500,108666698265017,1), (1622693435,74469810816256,1), (1630408500,85191772415642,0), (1636471535,104605064464756,0),
  (1638063000,10399566802517,0), (1641064235,30577158763006,1), (1645656935,82658738438131,1), (1645717500,61716846566267,1), (1659435035,112793992086631,0), (1676335500,14766994867517,0),
  (1682398535,120982919708506,0), (1683990000,66084274631267,0), (1691583935,99036593681881,1), (1705362035,3062361953506,0), (1709954735,55143941628631,0), (1714547435,107225521303756,0),
  (1722262500,70451702696267,0), (1728325535,11251289575381,1), (1729917000,121768982460017,1), (1737571500,46976776846892,1), (1745226000,98294056610642,1), (1752880500,23501850997517,1),
  (1760474435,123603376547506,1), (1768189500,26925148142,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 670244000362, [
  (7654500,27966669406612,0), (10716300,64107136644487,1), (32088335,54031111723466,1), (38272500,11042885654737,0), (45866435,12103802299466,1), (47457900,119464287368362,1),
  (50459135,82201022742716,0), (53581500,65635736467237,1), (55051835,26188757809091,1), (68829935,110370933761966,0), (70421400,75244078210237,1), (71952300,30259569140737,1),
  (78015335,124455889271591,0), (91793435,82528579847591,1), (100978835,96613535357216,0), (108693900,85616719864612,1), (116348400,112913145270862,1), (117879300,67928636201362,0),
  (119349635,124783446376466,1), (123942335,68771181442841,1), (125533800,95225061607612,1), (137720435,26843872018841,0), (137781000,113677445182237,0), (145435500,14864385211612,1),
  (154620900,123285786925237,0), (160683935,125111003481341,1), (160744500,69457236024112,1), (168399000,96753661430362,0), (171460800,6784643291362,0), (176053500,124050086836612,1),
  (183647435,97268649566966,0), (183708000,25237026865987,1), (191362500,52533452272237,1), (192832835,111353605076591,1), (194424300,88673919510112,1), (199017000,79829877678487,1),
  (206671500,107126303084737,0), (208202400,62141794015237,0), (217387800,44453710351987,0), (221980500,35609668520362,1), (231165900,17921584857112,0), (234167135,111681162181466,1),
  (238759835,55668897247841,0), (252537935,13741587823841,0), (261723335,27826543333466,0), (269438400,28294226511487,0), (275562000,100575160987237,1), (277092900,55590651917737,1),
  (278623800,10606142848237,1), (280094135,55996454352716,1), (284686835,126093674795966,0), (298464935,84166365371966,0), (301587300,92495419066987,1), (321428435,56324011457591,1),
  (321489000,12134742670987,0), (329143500,39431168077237,0), (336798000,66727593483487,1), (344391935,28481657543216,1), (352107000,121320444295987,0), (353577335,42566613052841,1),
  (355168800,31351426156987,0), (368946900,4819300662112,1), (375070500,77100235137862,0), (378132300,113240702375737,1), (384255900,59412151474612,1), (401095800,69020493217612,0),
  (413282435,71064081176966,1), (422467835,85149036686591,1), (431713800,52096709465737,0), (436245935,43221727262591,0), (445431335,57306682772216,1), (447022800,106689560278237,0),
  (459209435,15379373348216,1), (459270000,125141943852862,1), (460800900,80157434783362,0), (462331800,35172925713862,0), (463802135,85476593791466,0), (468394835,29464328857841,1),
  (476109900,8640800218987,1), (482233500,80921734694737,1), (489888000,108218160100987,1), (492949800,18249141961987,1), (505136435,85804150896341,1), (505197000,36701525536612,0),
  (508258800,72841992774487,0), (514321835,99889106405966,0), (515913300,100138418180737,0), (520506000,91294376349112,1), (528099935,57961796981966,1), (528160500,118590801755362,0),
  (529691400,73606292685862,0), (532692635,1949532048341,0), (535815000,19777741784737,1), (538876800,55918209022612,0), (551063435,30119443067591,0), (551124000,74370592597237,0),
  (566433000,2853958032862,0), (574026935,2277089153216,1), (577149300,66290850676987,1), (578619635,72374309596466,0), (583212335,16362044662841,0), (590927400,39758725182112,1),
  (592458300,120883701489487,1), (601583135,44531955682091,0), (606175835,114629176125341,0), (607767300,49367066925112,1), (619953935,72701866701341,0), (621545400,22834941430237,0),
  (623076300,103959917737612,1), (624546635,16689601767716,0), (627669000,95115875905987,1), (629139335,86786822210966,1), (636854400,77427792242737,1), (642917435,44859512786966,0),
  (650632500,50895666747862,0), (653694300,87036133985737,1), (665941500,105488517560362,0), (675066335,31102114382216,0), (681250500,33971882995987,0), (696559500,88564733808487,1),
  (699621300,124705201046362,0), (704214000,115861159214737,1), (716400635,31429671487091,1), (720993335,101526891930341,0), (722584800,80484991888237,0), (727177500,71640950056612,1),
  (734771435,59599582506341,1), (734832000,98937375462862,0), (743956835,73684538015966,0), (753202800,63561208136362,0), (757734935,31757228591966,1), (759326400,9732657235237,1),
  (760857300,90857633542612,0), (762327635,101854449035216,1), (766920335,45842184101591,0), (768511800,118154058948862,0), (780698435,3914874677591,0), (783820800,46637424384487,0),
  (785291135,74012095120841,0), (788413500,37793382552862,0), (789883835,17999830187216,0), (803661935,102182006140091,0), (803722500,92386233365362,1), (811377000,119682658771612,1),
  (814438800,29713640632612,1), (835810835,88424607735341,1), (841995000,102758875019737,0), (849588935,46497298311341,0), (858774335,60582253820966,1), (864958500,58538665861612,1),
  (866489400,13554156792112,1), (874143900,40850582198362,1), (875674800,121975558505737,1), (895515935,116922075859466,0), (895576500,41614882109737,1), (898638300,77755349347612,0),
  (900108635,60909810925841,0), (904701335,4897545992216,0), (913947300,6238714783237,1), (918540000,123504158328487,0), (920070900,78519649258987,0), (921601800,33535140189487,0),
  (923072135,33067457011466,0), (927664835,103164677454716,1), (929256300,60831565595737,0), (941442935,61237368030716,0), (941503500,79283949170362,1), (946035635,5225103097091,1),
  (950628335,75322323540341,0), (958343400,88892290913362,0), (964406435,33395014116341,0), (964467000,35063740012237,0), (987369935,5552660201966,1), (996555335,19637615711591,0),
  (1010333435,103819791664466,1), (1010394000,72732807072862,1), (1011924900,27748298003362,0), (1018048500,100029232479112,1), (1021110300,10060214340112,1), (1033296935,75977437750091,0),
  (1037889635,19965172816466,1), (1044073800,91949490558862,0), (1048666500,83105448727237,1), (1056260435,48135083835716,1), (1056321000,110401874133487,0), (1059382800,20432855994487,0),
  (1080815400,21197155905862,1), (1083816635,90389950364591,1), (1088409335,34377685430966,0), (1090000800,3509072242612,0), (1102187435,118559861383841,1), (1105309800,58101923055112,0),
  (1106780135,62547596450216,1), (1109902500,49257881223487,0), (1111372835,6535331516591,1), (1119087900,31569797560237,1), (1125150935,90717507469466,0), (1135927800,41178139303237,0),
  (1148175000,59630522877862,1), (1155829500,86926948284112,1), (1157299835,76960109064716,0), (1171077935,35032799640716,1), (1175670635,105130020083966,0), (1178793000,42706739125987,0),
  (1181854800,78847206363862,0), (1186447500,70003164532237,1), (1187978400,25018655462737,1), (1194102000,97299589938487,1), (1197163800,7330571799487,1), (1203226835,21275401235966,0),
  (1217004935,105457577188841,0), (1217065500,53079380780362,0), (1220127300,89219848018237,0), (1221597635,49445312255216,1), (1226190335,119542532698466,0), (1239968435,77615223274466,1),
  (1241559900,89984147929612,0), (1244561135,21602958340841,0), (1249153835,91700178784091,1), (1250745300,72296064266362,1), (1262931935,49772869360091,0), (1262992500,90748447840987,0),
  (1264523400,45763938771487,0), (1267524635,119870089803341,1), (1270647000,118044873247237,0), (1272117335,63857824869716,0), (1279832400,100356789583987,1), (1285895435,21930515445716,1),
  (1285956000,46528238682862,1), (1308919500,2308029524737,1), (1316574000,29604454930987,1), (1318044335,8173117040966,0), (1319635800,65744922168862,1), (1331822435,92355292993841,1),
  (1331883000,84197305743487,1), (1333413900,39212796673987,0), (1336415135,36343028060216,0), (1341007835,106440248503466,0), (1348722900,93805647486487,0), (1354785935,64512939079466,0),
  (1357908300,76117563823237,0), (1359378635,8500674145841,1), (1370155500,94569947397862,1), (1377749435,36670585165091,1), (1400712935,8828231250716,1), (1400773500,77646163645987,0),
  (1402304400,32661654576487,0), (1405305635,78925451693966,0), (1409898335,22913186760341,0), (1411489800,14973570913237,1), (1423676435,107095362713216,0), (1425267900,114550930795237,1),
  (1426798800,69566421725737,1), (1428269135,51083097779591,1), (1431391500,60722379894112,1), (1446639935,79253008798841,0), (1462009500,43798596142237,0), (1469603435,51410654884466,0),
  (1478788835,65495610394091,0), (1480380300,8422428815737,1), (1492566935,23568300970091,0), (1492627500,26874812390362,0), (1494158400,107999788697737,0), (1500282000,54171237796612,0),
  (1503343800,90311705034487,1), (1515530435,121835432432591,1), (1530900000,37247454044737,1), (1538493935,93993078518216,1), (1538554500,64543879450987,1), (1541616300,100684346688862,0),
  (1543086635,37980813584591,1), (1547679335,108078034027841,0), (1556925300,29167712124487,1), (1561457435,66150724603841,0), (1561518000,20323670292862,0), (1564579800,56464137530737,0),
  (1566050135,10138459670216,0), (1570642835,80235680113466,1), (1572234300,83760562936987,1), (1584420935,38308370689466,0), (1584481500,102212946511612,0), (1589013635,108405591132716,0),
  (1592136000,3399886540987,1), (1593606335,52393326199091,0), (1607384435,10466016775091,0), (1615099500,85289162759737,1), (1622754000,112585588165987,0), (1630347935,108733148237591,0),
  (1630408500,13772528195362,0), (1633470300,49912995433237,0), (1653372000,95661804414112,1), (1661026500,122958229820362,1), (1662496835,94975749832841,0), (1668681000,24145169849737,0),
  (1676274935,53048440408841,1), (1677866400,6457086186487,0), (1679397300,87582062493862,0), (1685460335,67133395918466,0), (1687051800,114878487900112,1), (1699238435,25206086494466,0),
  (1699299000,7221386097862,1), (1716138900,16829727840862,0), (1717669800,97954704148237,1), (1722201935,123473217956966,0), (1722262500,89110662316612,1), (1726794635,67460953023341,1),
  (1731387335,11448688089716,0), (1732978800,26438069583862,0), (1745165435,95630864042591,0), (1749758135,39618599108966,0), (1752880500,72186878564737,1), (1754350835,109715819552216,0),
  (1762065900,54498794901487,0), (1768128935,67788510128216,1), (1768189500,670244000362,1)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (126109485376875, 1836175563154, [
  (1470335,44186750598047,1), (4592700,79139652313654,1), (18370800,58831111811404,0), (19841135,26826224039672,1), (22963500,10025103185029,1), (24433835,54013463744297,1),
  (27495635,114174785339672,0), (27556200,87328579935529,0), (32088335,15252539667422,0), (41334300,67020039433279,1), (45927000,18214030806904,0), (50459135,124001498485922,0),
  (50519700,95517507557404,0), (65768135,46479650332172,1), (71891735,40692808146047,1), (73422635,7718726255297,1), (73483200,103706435179279,0), (85669835,122254527259922,1),
  (87261300,83397894677029,1), (88731635,56306363478422,0), (93324335,83493603183047,0), (96386135,17545439401547,0), (110224800,91586822298904,1), (114817500,42780813672529,1),
  (119349635,27372152547797,1), (127004135,114720713847797,1), (131596835,15798468175547,1), (133188300,99775749920779,0), (142313135,37198865694047,1), (157622135,85786502917172,0),
  (160744500,59158668916279,1), (165276635,47025578840297,1), (165337200,10352660289904,1), (183708000,67347596538154,0), (185178335,122800455768047,0), (188300700,18541587911779,0),
  (192832835,84039531691172,1), (195894635,18091367909672,1), (202078800,124342532786404,1), (206671500,75536524160029,1), (208141835,6517683537422,0), (211203635,66679005132797,0),
  (211264200,26730515533654,0), (218858135,27918081055922,0), (225042300,6421975031404,0), (232636235,109479800169797,0), (234227700,34919443155529,1), (240290735,70718876092922,1),
  (248005800,14610902653279,0), (249476135,125093355502172,0), (254068835,26171109829922,1), (257130635,86332431425297,0), (257191200,43108370777404,0), (264785135,47571507348422,0),
  (270969300,22799830275154,1), (275562000,100103307025654,0), (280154700,51297298399279,0), (292341335,84585460199297,0), (293932800,30988757897029,1), (303118200,59486226021154,0),
  (321489000,116481162269404,0), (326081700,67675153643029,0), (338268335,104238886491797,0), (339859800,47366613140779,1), (341330135,38290722710297,0), (345922835,65477962414922,0),
  (347453735,32503880524172,0), (349045200,75864081264904,1), (353577335,26717038338047,1), (356639135,86878359933422,0), (362823300,55555540762654,0), (367416000,6749532136279,0),
  (372008700,84053008886779,0), (385786800,63744468384529,1), (387257135,57944149002797,0), (391849835,85131388707422,0), (393380735,52157306816672,0), (394911635,19183224925922,0),
  (401035235,13396382739797,0), (408750300,71933396006404,0), (410220635,67770862149047,0), (417935700,100430864130529,1), (423998735,23223095886047,1), (425529635,116358499372172,0),
  (430122335,17436253699922,1), (431713800,80122323628279,1), (436306500,31316315001904,1), (440838635,38836651218422,1), (440899200,108619791752404,0), (448493135,75727141547,0),
  (453085835,27262966846172,1), (454677300,88311251250154,0), (463802135,48663364364672,0), (486826200,124997646996154,1), (502074635,107077714734047,0), (508198235,101290872547922,0),
  (509789700,7077089241154,0), (514321835,95504030361797,1), (517383635,29555866580297,0), (523567800,112878034115779,0), (528160500,64072025489404,1), (532753200,15266016863029,0),
  (546531300,121066961737654,0), (548001635,621655649672,1), (552594335,27808895354297,0), (554125235,120944298840422,1), (555716700,23454944484904,1), (561779735,82183374763547,1),
  (569494800,3146403982654,0), (570965135,10448368795922,0), (574087500,80449880733154,1), (577088735,4661526609797,1), (578619635,97796930095922,0), (586274135,59036006019047,0),
  (601583135,107623643242172,0), (601643700,39832799728654,0), (607706735,101836801056047,1), (613830335,96049958869922,1), (615421800,19524259226404,0), (624546635,117450356388422,1),
  (624607200,48021727350529,0), (636793835,105876672016172,1), (647510135,1167584157797,0), (647570700,56210654972404,0), (659757335,115703385162422,1), (668942735,43968379194797,1),
  (670473635,10994297304047,0), (670534200,64399582594279,1), (688905000,121394518842529,0), (690375335,86769174231797,0), (693437135,20821010450297,1), (693497700,72588510216154,0),
  (701091635,108169571750297,0), (707275800,52279969713904,0), (714869735,63621805487297,1), (716400635,30647723596547,1), (722524235,24860881410422,1), (728647835,19074039224297,0),
  (730239300,60468897335779,1), (736302335,106422600524297,1), (737833235,73448518633547,0), (747018635,1713512665922,0), (751611335,28900752370547,0), (753202800,68657824957654,1),
  (757795500,19851816331279,1), (762327635,50301149889047,1), (762388200,97155293081779,1), (768451235,44514307702922,1), (776166300,76846752579529,0), (785351700,105344220703654,0),
  (797538335,48554178663047,1), (805192835,9793254586172,0), (808315200,113533148325529,0), (820501835,58380891809297,1), (822093300,93224607823279,1), (823563635,118542213404672,1),
  (826686000,44418599196904,1), (828156335,19619967732422,0), (831218135,79781289327797,1), (831278700,121722075947404,0), (849649500,52607526818779,1), (868020300,109602463067029,0),
  (869490635,12086154320297,0), (874083335,39273394024922,0), (889392335,87861031248047,1), (892454135,21912867466547,1), (898577735,16126025280422,0), (900169200,20179373436154,0),
  (906232235,103474586580422,0), (918540000,77174309684404,0), (923132700,28368301058029,1), (929195735,113301299726672,1), (935319335,107514457540547,1), (936910800,8059760555779,1),
  (965937335,78580246609922,1), (969059700,44746156301779,0), (981246335,1058398456172,1), (987430500,101741092550029,0), (990431735,55432877865422,0), (992023200,52935083923654,0),
  (999617135,109807357274672,0), (1005801300,32626543421404,1), (1014986700,61124011545529,0), (1022580635,119634070420922,1), (1028764800,40815471043279,0), (1030235135,80873146344047,1),
  (1034827835,108060386048672,1), (1036358735,75086304157922,1), (1037950200,69312939167404,1), (1044013235,36325380081047,0), (1050136835,30538537894922,0), (1051728300,49004398665154,0),
  (1057791335,117887099194922,0), (1060853135,51938935413422,1), (1060913700,77501866789279,0), (1073100335,40365251041172,0), (1079284500,8387317660654,1), (1083877200,85690794411154,0),
  (1091471135,23004724482797,0), (1096063835,50191964187422,0), (1097655300,65382253908904,1), (1106780135,71592361705922,0), (1106840700,93879722033029,1), (1129804200,102068649654904,0),
  (1141990835,69845390479922,1), (1145052635,3897226698422,0), (1149645335,31084466403047,1), (1151176235,124219869889172,1), (1152707135,91245787998422,0), (1152767700,110257577276779,0),
  (1160361635,52484863921547,0), (1166545800,89949036774529,0), (1171138500,41143028148154,1), (1175670635,101072501144672,1), (1189509300,98137964396404,1), (1190979635,23550652990922,0),
  (1195572335,50737892695547,0), (1204757735,105112372104797,1), (1210881335,99325529918672,1), (1212472800,106326892018279,0), (1213943135,33377366137172,0), (1217065500,57520883391904,1),
  (1220066735,27590523951047,0), (1221597635,120725927437172,1), (1227721235,114939085251047,1), (1233844835,109152243064922,1), (1240029000,65709811013779,1), (1244621700,16903802387404,0),
  (1256808335,118978956211172,1), (1258399800,122704747262029,0), (1265993735,47243950243547,0), (1279771835,2696183980547,1), (1287426335,90044745280547,0), (1290548700,33281657631154,0),
  (1305797135,72684218722172,0), (1311920735,66897376536047,0), (1313451635,33923294645297,1), (1313512200,41470585253029,1), (1318044335,61110534349922,1), (1327290300,21162044750779,0),
  (1331883000,98465521501279,1), (1336415135,43750007791547,1), (1351724135,92337645014672,1), (1359378635,53576720937797,0), (1359439200,57848440496779,1), (1373217300,37539899994529,0),
  (1377810000,114843376745029,1), (1379280335,3242112488672,0), (1382402700,66037368118654,1), (1389996635,24642510007172,1), (1400773500,123032304366904,0), (1405305635,73230147230297,0),
  (1405366200,74226295740529,1), (1412960135,34469223153422,0), (1417552835,61656462858047,1), (1419144300,53917755238279,1), (1426738235,116030942267297,1), (1428329700,82415223362404,1),
  (1443578135,5535012222797,1), (1446700500,13300674233779,0), (1448170835,32722251927422,0), (1451293200,90604150984279,1), (1465071300,70295610482029,1), (1466541635,15361725369047,0),
  (1472665235,9574883182922,1), (1474256700,98793078606154,0), (1488034800,78484538103904,0), (1517061335,62202391366172,1), (1518592235,29228309475422,0), (1520123135,122363712961547,1),
  (1526246735,116576870775422,0), (1532370335,110790028589297,0), (1533961800,94862393347654,0), (1535432135,44841864807797,0), (1538554500,46056384721279,0), (1549210235,294098544797,1),
  (1555333835,120616741735547,0), (1556925300,103051320969529,0), (1561518000,54245312343154,1), (1566050135,15907653877172,0), (1566110700,5439303716779,1), (1578297335,4333969504922,0),
  (1579888800,111240248591404,1), (1587482735,58708448914172,1), (1589013635,25734367023422,0), (1589074200,13628231338654,1), (1604322635,74322004246547,0), (1612037700,21817158960529,1),
  (1627286135,84148717392797,0), (1634940635,45387793315922,1), (1635001200,30006086582404,0), (1639533335,72575033020547,1), (1653372000,87001022830654,1), (1665558635,16453582385297,1),
  (1671742800,17886473702029,0), (1673213135,103802143685297,1), (1680867635,65041219608422,1), (1680928200,46383941826154,1), (1693114835,53467535236172,1), (1694706300,26075401323904,0),
  (1703831135,74867932754672,1), (1703891700,54572869448029,0), (1716078335,63294248382422,0), (1722262500,111567805696279,1), (1726794635,84694645900922,0), (1726855200,62761797069904,0),
  (1732918235,78907803714797,1), (1734449135,45933721824047,0), (1739041835,73120961528672,1), (1740633300,42453256567654,1), (1748227235,1385955561047,0), (1749818700,70950724691779,1),
  (1762005335,82947674674922,0), (1765067135,16999510893422,0), (1768189500,1836175563154,0)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 1, [
  (7593935,1562051968890368,1), (25964735,999636419819993,1), (44335535,437220870749618,0), (71891735,665528172847493,0), (84138935,1719825307738493,0), (151498535,1086875795418368,1),
  (163745735,2141172930309368,0), (166807535,260885962625243,0), (182116535,1578757381238993,0), (191301935,225618981000368,1), (240290735,155085017750618,1), (252537935,1209382152641618,0),
  (267846935,383392319848493,1), (273970535,910540887293993,1), (283155935,1701263738462243,1), (286217735,1964838022184993,1), (304588535,1402422473114618,0), (313773935,49284072875993,1),
  (365824535,242324393348993,1), (393380735,470631695446868,1), (396442535,734205979169618,1), (420936935,698938997544743,0), (439307735,136523448474368,1), (482172935,1682702169185993,0),
  (488296535,65989485224618,1), (497481935,856712336392868,1), (503605535,1383860903838368,1), (512790935,30722503599743,0), (561779735,2104049791756868,0), (589335935,188495842447868,1),
  (604644935,1506367261061618,1), (619953935,680377428268493,0), (635262935,1998248846882243,1), (641386535,381536162920868,1), (665880935,346269181295993,0), (668942735,609843465018743,0),
  (687313535,47427915948368,1), (711807935,12160934323493,0), (714869735,275735218046243,1), (717931535,539309501768993,1), (745487735,767616803866868,0), (794476535,697082840617118,0),
  (806723735,1751379975508118,1), (834279935,1979687277605993,1), (855712535,1680846012258368,0), (883268735,1909153314356243,1), (895515935,819589197840368,1), (910824935,2137460616454118,1),
  (956751935,1803352369481618,0), (962875535,186639685520243,1), (990431735,414946987618118,1), (993493535,678521271340868,0), (1008802535,1996392689954618,1), (1036358735,80838740645618,1),
  (1039420535,344413024368368,1), (1048605935,1135135875536618,0), (1066976735,572720326466243,0), (1082285735,1890591745079993,0), (1125150935,1292909214384743,1), (1131274535,1820057781830243,1),
  (1140459935,466919381591618,0), (1146583535,994067949037118,1), (1171077935,958800967412243,1), (1177201535,1485949534857743,1), (1247622935,1116574306260368,0), (1269055535,817733040912743,1),
  (1278240935,1608455892080993,0), (1284364535,2135604459526493,1), (1311920735,220050510217493,1), (1330291535,1801496212553993,1), (1370094935,940239398135993,1), (1400712935,1432120983956618,0),
  (1422145535,1133279718608993,0), (1437454535,307289885815868,0), (1446639935,1098012736984118,0), (1498690535,1291053057457118,1), (1526246735,1519360359554993,0), (1553802935,1747667661652868,0),
  (1559926535,130954977691493,0), (1572173735,1185252112582493,0), (1584420935,95687996066618,1), (1599729935,1413559414680368,0), (1605853535,1940707982125868,1), (1630347935,1905441000500993,0),
  (1676274935,1571332753528493,1), (1679336735,1834907037251243,0), (1706892935,2063214339349118,1), (1743634535,938383241208368,0), (1768128935,903116259583493,1), (1771190735,1166690543306243,1),
  (1774252535,1430264827028993,0), (1783437935,77126426790368,1), (1814055935,569008012610993,1), (1859982935,234899765638493,1), (1875291935,1552771184252243,1), (1881415535,2079919751697743,1),
  (1893662735,990355635181868,1), (1905909935,2044652770072868,0), (1927342535,1745811504725243,0), (1936527935,392673104486618,1), (1951836935,1710544523100368,0), (2003887535,1903584843573368,1),
  (2013072935,550446443334743,0), (2028381935,1868317861948493,0), (2080432535,2061358182421493,1), (2089617935,708219782182868,0), (2111050535,409378516835243,0), (2135544935,374111535210368,1),
  (2141668535,901260102655868,0), (2181471935,40003288237868,1), (2196780935,1357874706851618,0), (2215151735,795459157781243,1), (2233522535,233043608710868,1), (2248831535,1550915027324618,1),
  (2258016935,197776627085993,0), (2273325935,1515648045699743,1), (2276387735,1779222329422493,0), (2319252935,1181539798727243,0), (2334561935,355549965934118,1), (2352932735,1936995668270618,0),
  (2386612535,548590286407118,1), (2411106935,513323304782243,1), (2426415935,1831194723395993,1), (2432539535,214482039434618,0), (2457033935,179215057809743,1), (2463157535,706363625255243,0),
  (2502960935,1988968062244118,0), (2518269935,1162978229450993,1), (2524393535,1690126796896493,0), (2555011535,38147131310243,1), (2564196935,828869982478493,1), (2570320535,1356018549923993,1),
  (2594814935,1320751568299118,1), (2597876735,1584325852021868,0), (2616247535,1021910302951493,1), (2640741935,986643321326618,1), (2646865535,1513791888772118,1), (2656050935,160653488533493,1),
  (2689730735,916109358076868,0), (2732595935,318426827381618,1), (2738719535,845575394827118,1), (2754028535,19585562033993,0), (2763213935,810308413202243,0), (2824449935,1794071584843493,0),
  (2855067935,142091919257243,0), (2858129735,405666202979993,1), (2876500535,1987111905316493,1), (2885685935,633973505077868,1), (2891809535,1161122072523368,1), (2919365735,1389429374621243,0),
  (2922427535,1653003658343993,0), (2965292735,1055321127648743,1), (2992848935,1283628429746618,0), (3044899535,1476668750219618,0), (3057146735,387104633703743,1), (3060208535,650678917426493,0),
  (3100011935,1933283354415368,1), (3167371535,1300333842095243,1), (3179618735,210769725579368,1), (3191865935,1265066860470368,1), (3207174935,439077027677243,0), (3213298535,966225595122743,1),
  (3222483935,1756948446290993,1), (3237792935,930958613497868,0), (3259225535,632117348150243,1), (3283719935,596850366525368,1), (3286781735,860424650248118,1), (3299028935,1914721785139118,0),
  (3314337935,1088731952345993,0), (3317399735,1352306236068743,1), (3329646935,262742119552868,1), (3332708735,526316403275618,1), (3351079535,2107762105612118,0), (3366388535,1281772272818993,0),
  (3406191935,420515458400993,0), (3421500935,1738386877014743,0), (3482736935,578288797249118,0), (3498045935,1896160215862868,0), (3501107735,15873248178743,1), (3513354935,1070170383069743,1),
  (3534787535,771329117722118,1), (3536379000,1,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 10235687737076, [
  (1470335,1861574354912218,0), (4532135,862961927849968,0), (21432600,1426483423514951,1), (35150135,1596143914261843,1), (36741600,600493590721826,1), (45927000,1819988692171451,0),
  (50459135,890804281764343,1), (78015335,478737443831593,0), (81077135,1623986268176218,0), (93324335,1917259062740968,0), (96386135,918646635678718,1), (101039400,561514295241701,1),
  (117818735,359943400463593,1), (123942335,506579797745968,0), (133127735,1798465019372968,0), (137781000,1151772198226451,0), (142313135,946488989593093,0), (162275400,1545277466882951,1),
  (174522600,1742030101211201,0), (177584400,719287634089826,0), (179054735,1826307373287343,1), (185178335,1972943770569718,0), (192893400,2037159052703576,1), (209672735,415628108292343,0),
  (220449600,1407921854238701,1), (223511400,385179387117326,0), (224981735,1854149727201718,0), (246414335,1295446491986593,0), (251067600,1899803440059326,1), (260253000,975437290102076,0),
  (277032335,2028628478398468,0), (292341335,1323288845900968,1), (312303600,739705360293701,0), (326021135,1057858405250593,0), (330674400,1034834311786076,1), (341330135,352518772753093,0),
  (342921600,1231586946114326,1), (356639135,1791040391662468,1), (358230600,405597113321201,1), (367416000,1625092214770826,1), (371948135,1085700759164968,1), (391910400,2018597483427326,1),
  (398034000,2116973800591451,1), (399504335,673633921232218,0), (404157600,71488866348701,0), (407219400,1192607650634201,0), (413343000,1290983967798326,0), (414813335,2112155540141593,0),
  (422528400,366617817841076,1), (430122335,1406815907644093,0), (434775600,563370452169326,1), (439307735,554839877864218,1), (445431335,701476275146593,1), (448493135,1846725099491218,0),
  (476049335,1434658261558468,0), (499073400,524391156689201,1), (514382400,1842262575302951,0), (526629600,2039015209631201,0), (529691400,1016272742509826,0), (537285335,757160982975343,0),
  (541938600,1213025376838076,0), (545000400,190282909716701,0), (546470735,2049046204602343,0), (552594335,51821350477843,1), (575618400,682164495537326,0), (581742000,780540812701451,1),
  (586274135,1930252161234343,1), (621545400,348056248564826,1), (623015735,666209293521718,1), (632201135,1958094515148718,0), (642978000,1764303984342701,1), (644448335,107506058306593,0),
  (662819135,547415250153718,0), (664410600,1036690468713701,0), (668942735,694051647436093,0), (678128135,1985936869063093,1), (679719600,210700635920576,1), (688905000,1430195737370201,1),
  (710337600,702582221741201,0), (736302335,163190766135343,1), (744017400,171721340440451,0), (751611335,1601712385044718,0), (760796735,749736355264843,1), (766920335,896372752547218,1),
  (769982135,2041621576891843,0), (780759000,761979243425201,1), (785291135,1336281944394343,1), (805253400,1155484512081701,1), (820562400,329494679288576,1), (832809600,526247313616826,0),
  (848118600,1844118732230576,0), (857304000,919752582273326,0), (866489400,2139247683722951,0), (867959735,100081430596093,1), (874083335,246717827878468,1), (889392335,1685239446787843,1),
  (903231000,585644335300826,0), (904701335,979899814290343,0), (907763135,2125148638634968,1), (920010335,274560181792843,0), (935319335,1713081800702218,1), (944504735,861105770922343,0),
  (953690135,9129741142468,0), (955281600,349912405492451,1), (958343400,1471031189777951,1), (984308135,742311727554343,1), (999617135,36972095056843,0), (1001208600,15804158519951,1),
  (1010394000,1235299259969576,1), (1011864335,330244889621593,0), (1034888400,1628804528626076,1), (1042482335,1063426876033468,0), (1047135600,1825557162954326,1), (1050197400,802814695832951,1),
  (1056321000,901191012997076,1), (1080815400,1294696281653576,0), (1088409335,1091269229947843,1), (1097594735,239293200167968,1), (1119027335,1824451216359718,1), (1138989600,1157340669009326,0),
  (1149645335,413771951364718,1), (1154298600,331350836216201,0), (1157360400,1452469620501701,0), (1178793000,724856104872701,1), (1180263335,1146953937776593,0), (1187978400,1944351206322326,0),
  (1189448735,294977907996718,0), (1195572335,441614305279093,1), (1226190335,1174796291690968,0), (1241499335,469456659193468,1), (1275179135,204026218543093,1), (1279832400,1276134712377326,1),
  (1285956000,1374511029541451,1), (1287426335,497299013107843,0), (1310450400,1768016298197951,1), (1321106135,231868572457468,1), (1322697600,1964768932526201,0), (1331883000,1040402782568951,1),
  (1333353335,525141367022218,0), (1336415135,1670390191366843,0), (1356377400,1433908051225451,1), (1362501000,1532284368389576,0), (1368624600,1630660685553701,1), (1379280335,552983720936593,0),
  (1403774735,1139529310066093,0), (1409898335,1286165707348468,1), (1412960135,287553280286218,1), (1423737000,372186288623951,0), (1463540400,2083562975894201,0), (1475787600,136454358815576,1),
  (1491096600,1454325777429326,1), (1494158400,431583310307951,0), (1495628735,1195214017894843,1), (1500282000,529959627472076,0), (1501752335,1341850415177218,0), (1506405600,628335944636201,0),
  (1509467400,1749454728921701,1), (1510937735,489874385397343,1), (1540085400,97475063335451,0), (1550741135,371080342029343,1), (1562988335,664353136594093,0), (1578297335,2102874755503468,1),
  (1586012400,1907228067769826,0), (1598259600,2103980702098076,0), (1607445000,1179614552140826,0), (1616630400,255248402183576,1), (1627286135,1132104682355593,0), (1628877600,452001036511826,0),
  (1633409735,1278741079637968,0), (1642595135,426765049858093,0), (1653372000,845506305168326,1), (1654842335,720037844422843,0), (1657904135,1865286668767468,1), (1677866400,1239011573824826,0),
  (1683990000,1337387890988951,1), (1685460335,1453219830834718,0), (1688522135,454607403772468,1), (1690113600,1435764208153076,1), (1693175400,413021741031701,0), (1699299000,511398058195826,0),
  (1700769335,747880198337218,0), (1720731600,1927645793973701,0), (1723793400,904903326852326,1), (1731387335,1481062184749093,0), (1740572735,629086154969218,0), (1769720400,570795079879826,0),
  (1785029400,1888666498493576,0), (1786499735,656928508883593,1), (1795685135,1948813730510593,0), (1812585600,1259429300028701,0), (1815647400,236686832907326,1), (1823241335,1536746892577843,1),
  (1827894600,433439467235576,0), (1838550335,831407260080343,1), (1846265400,728568418727951,0), (1861574400,2046439837341701,0), (1872230135,565976819429968,1), (1899786335,153909981497218,0),
  (1922810400,886341757576076,1), (1928934000,984718074740201,1), (1933466135,2032340792253718,0), (1938119400,60351924782951,1), (1948775135,1327001159756218,0), (1954898735,1473637557038593,1),
  (1965675600,1574975977724951,1), (1999355400,1044115096424201,0), (2006949335,1648116308235343,1), (2010011135,649503881173093,0), (2011602600,1240867730752451,1), (2022258335,942776675737843,1),
  (2042220600,1732749316573076,1), (2045282400,710006849451701,1), (2046752735,1529322264867343,0), (2055938135,677346235087468,0), (2071247135,2115867853996843,0), (2083494335,265279397154718,0),
  (2091209400,375898602479201,1), (2106518400,1693770021092951,0), (2107988735,851824986284218,1), (2117174135,2143710207911218,1), (2118765600,1890522655421201,0), (2143260000,140166672670826,1),
  (2144730335,1731643369978468,1), (2160039335,1026303737480968,1), (2167754400,533671941327326,0), (2180001600,730424575655576,1), (2183063400,1851543359941076,0), (2189187000,1949919677105201,0),
  (2190657335,1759485723892843,1), (2228990400,1517435112968576,0), (2230460735,1640691680524843,1), (2244299400,691445280175451,0), (2251893335,1081988445309718,1), (2254955135,83376018247468,1),
  (2276387735,1668534034439218,0), (2285573135,816558004659343,0), (2287164600,1380079500324326,0), (2296350000,455713350367076,1), (2300882135,111218372161843,0), (2317782600,1871961086144951,0),
  (2320844400,849218619023576,1), (2331500135,844400358573718,1), (2333091600,1045971253351826,0), (2336153400,23228786230451,1), (2359056335,432333520640968,1), (2363709600,1537852839172451,0),
  (2366771400,515110372051076,1), (2383550735,1018879109770468,1), (2388204000,1931358107828951,0), (2404983335,460175874555343,0), (2412698400,181002125078576,1), (2428007400,1498873543692326,0),
  (2455563600,869636345227451,0), (2460095735,1779903450096718,1), (2466219335,1926539847379093,0), (2470872600,43646512434326,1), (2473934400,1164765296719826,0), (2501490600,535528098254951,0),
  (2504552400,1656646882540451,0), (2510676000,1755023199704576,1), (2550479400,1322538635567951,1), (2561135135,983612128145593,1), (2565788400,496548802774826,0), (2573382335,1276884922710343,1),
  (2593344600,2011172855716826,0), (2597876735,1863430511839843,0), (2607062135,1011454482059968,0), (2608653600,1185183022923701,0), (2642333400,654322141622951,0), (2649927335,2037909263036593,1),
  (2652989135,1039296835974343,1), (2654580600,851074775951201,0), (2672951400,1146203727443576,1), (2689730735,1919115219668593,1), (2698916135,1067139189888718,0), (2711163335,1360411984453468,1),
  (2714225135,361799557391218,0), (2734187400,2129966899084826,1), (2746434600,182858282006201,0), (2750966735,1241617941085468,1), (2757090335,1388254338367843,0), (2760152135,389641911305593,1),
  (2761743600,1500729700619951,0), (2764805400,477987233498576,0), (2781584735,1974799927497343,0), (2787708335,2121436324779718,0), (2795423400,969868819319201,0), (2796893735,1269460294999843,1),
  (2803017335,1416096692282218,1), (2818326335,710757059784718,1), (2822979600,340631620854326,1), (2832165000,1560126722303951,1), (2836697135,1150666251631843,0), (2848944335,1443939046196593,0),
  (2884215600,1324394792495576,1), (2893401000,400028642538326,0), (2897933135,473168973048718,0), (2902586400,1619523743987951,0), (2913242135,1911690591958093,1), (2919365735,2058326989240468,1),
  (2928551135,1206350959460593,1), (2930142600,990286545523076,0), (2940798335,1499623754025343,0), (2969946000,557801981386451,1), (2971416335,88944489030343,0), (3002034335,822126475442218,1),
  (3009749400,125317417249826,0), (3011219735,2114011697069218,0), (3017343335,116786842944718,1), (3020405135,1262035667289343,0), (3032652335,1555308461854093,0), (3035714135,556696034791843,0),
  (3067923600,2131823056012451,1), (3078579335,1583150815768468,1), (3081641135,584538388706218,1), (3098541600,479843390426201,1), (3101603400,1600962174711701,0), (3109197335,172471550773468,1),
  (3116912400,774972341918576,0), (3132221400,2092843760532326,0), (3147530400,1266853927739201,0), (3170433335,1638835523597218,1), (3185742335,933495891099718,0), (3193457400,932745680766701,0),
  (3194927735,81519861319843,1), (3205704600,1129498315094951,1), (3208766400,106755847973576,0), (3214890000,205132165137701,1), (3216360335,1666677877511593,1), (3224075400,1424627266587326,1),
  (3239384400,598637433794201,1), (3240854735,109362215234218,1), (3250040135,1401247436861218,1), (3251631600,795390068122451,1), (3262287335,1694520231425968,1), (3265349135,695907804363718,1),
  (3295967135,1429089790775593,0), (3306744000,1680776922599576,1), (3311276135,723750158278093,0), (3315929400,756410772642326,1), (3323523335,1017022952842843,1), (3328176600,953163406970576,1),
  (3331238400,2074282191256076,0), (3338832335,311683320345343,0), (3341894135,1456932144689968,1), (3369450335,1044865306757218,1), (3392474400,914184111490451,0), (3400068335,1778047293169093,0),
  (3403130135,779434866106843,0), (3404721600,1110936745818701,1), (3407783400,88194278697326,1), (3423092400,1406065697311076,0), (3435339600,1602818331639326,1), (3439871735,1659253249801093,1),
  (3445995335,1805889647083468,0), (3453710400,1897947283131701,1), (3461304335,1100550014585968,0), (3465957600,2094699917459951,1), (3475143000,1170333767502701,1), (3476613335,395210382088468,1),
  (3530255400,2055720621979826,1), (3536379000,10235687737076,1)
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

private def orbList_12 : List Orbit := [orb24]
private lemma orbList_12_ok : ∀ o ∈ orbList_12, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12))))))))))))

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok (forall_append orbList_1_ok (forall_append orbList_2_ok (forall_append orbList_3_ok (forall_append orbList_4_ok (forall_append orbList_5_ok (forall_append orbList_6_ok (forall_append orbList_7_ok (forall_append orbList_8_ok (forall_append orbList_9_ok (forall_append orbList_10_ok (forall_append orbList_11_ok (orbList_12_ok))))))))))))

private lemma rowChunk_0 : checkRows orbitTable [22188, 25968, 46758, 50538, 56208, 82668, 84558, 88338, 94008, 112908, 122358, 129918, 135588, 148818, 150708, 158268, 173388, 186618, 196068, 197958, 205518, 220638] [
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,33,47),(17,22,134),(6,157,33),(14,41,67),(21,177,188),(13,61,2),(5,349,130),(4,326,94),(8,200,232),(7,74,114),(22,87,96),(20,259,269),(10,178,285),(9,139,266),(15,250,272),(19,126,54),(24,78,83),(23,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,80,8),(17,48,182),(6,124,6),(14,170,196),(21,28,44),(11,14,57),(5,303,101),(4,252,49),(8,127,169),(7,129,168),(22,153,166),(20,37,48),(10,35,181),(9,249,60),(15,173,197),(16,0,92),(24,361,8),(23,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,29,8),(17,2,37),(6,42,197),(14,116,169),(21,303,15),(12,72,6),(5,18,299),(4,210,124),(8,145,216),(7,132,200),(22,39,69),(20,204,228),(10,92,18),(9,322,253),(15,75,121),(18,45,62),(24,150,167),(23,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,76,55),(17,32,81),(6,3,172),(14,29,85),(21,152,181),(13,9,45),(5,327,277),(4,133,73),(8,71,151),(7,182,247),(22,111,141),(20,266,17),(10,277,226),(9,99,48),(15,1,43),(19,32,71),(24,86,102),(23,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,15,39),(17,73,155),(6,58,43),(14,111,174),(21,82,118),(12,9,68),(5,257,233),(4,24,355),(8,104,190),(7,248,68),(22,49,85),(20,206,239),(10,237,213),(9,96,70),(15,216,261),(19,140,43),(24,156,177),(23,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,78,24),(17,69,80),(6,17,90),(14,136,22),(21,292,26),(11,131,98),(5,261,25),(4,233,358),(8,154,13),(7,67,187),(22,198,243),(20,50,88),(10,250,47),(9,158,285),(15,0,71),(16,110,115),(24,20,53),(23,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,58,47),(17,83,101),(6,100,184),(14,92,189),(21,61,112),(12,48,20),(5,238,8),(4,192,335),(8,249,105),(7,88,211),(22,74,125),(20,213,263),(10,23,153),(9,49,181),(15,286,36),(19,46,60),(24,164,197),(23,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,18,8),(17,112,154),(6,68,158),(14,7,109),(21,227,277),(13,72,57),(5,181,340),(4,116,282),(8,183,43),(7,145,11),(22,145,190),(20,275,42),(10,208,34),(9,149,302),(15,214,288),(16,65,95),(24,97,127),(23,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,43,79),(17,157,20),(6,115,27),(14,86,194),(21,156,210),(12,103,87),(5,108,301),(4,11,209),(8,213,78),(7,210,84),(22,86,140),(20,216,268),(10,173,22),(9,141,323),(15,96,179),(16,22,69),(24,168,201),(23,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,14,55),(17,96,54),(6,146,118),(14,77,205),(21,39,101),(12,90,94),(5,210,155),(4,360,308),(8,130,29),(7,196,93),(22,100,165),(20,220,4),(10,132,86),(9,7,291),(15,37,138),(19,103,76),(24,178,214),(23,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,0,1),(17,169,175),(6,164,167),(14,69,3),(21,133,201),(12,22,38),(5,79,85),(4,177,183),(8,88,8),(7,54,225),(22,109,175),(20,224,15),(10,273,278),(9,100,104),(15,170,281),(16,76,83),(24,182,220),(23,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,5,8),(17,21,64),(6,95,123),(14,110,45),(21,147,221),(11,7,38),(5,337,28),(4,31,81),(8,219,141),(7,157,72),(22,238,308),(20,61,121),(10,2,52),(9,311,31),(15,18,134),(19,112,3),(24,35,82),(23,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,30,79),(17,62,135),(6,145,196),(14,188,135),(21,75,157),(13,14,32),(5,266,342),(4,279,3),(8,244,178),(7,221,163),(22,178,257),(20,11,73),(10,282,37),(9,300,50),(15,228,22),(19,64,118),(24,115,153),(23,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,62,71),(17,163,99),(6,127,16),(14,99,58),(21,27,114),(11,157,53),(5,83,250),(4,22,186),(8,136,84),(7,134,78),(22,253,25),(20,66,134),(10,287,117),(9,171,318),(15,285,94),(18,72,39),(24,42,95),(23,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,42,8),(17,179,120),(6,7,108),(14,54,19),(21,109,195),(12,66,112),(5,55,239),(4,343,161),(8,235,191),(7,162,115),(22,134,217),(20,233,36),(10,61,217),(9,61,224),(15,249,54),(16,127,100),(24,190,239),(23,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,48,16),(17,31,14),(6,141,65),(14,91,63),(21,122,211),(11,70,141),(5,309,177),(4,201,59),(8,96,60),(7,249,217),(22,262,38),(20,69,142),(10,115,304),(9,270,134),(15,95,234),(19,23,15),(24,49,101),(23,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,59,31),(17,145,207),(6,5,183),(14,168,157),(21,151,254),(13,3,43),(5,117,58),(4,262,217),(8,81,68),(7,185,177),(22,213,307),(20,20,101),(10,214,176),(9,27,307),(15,113,270),(16,99,128),(24,124,185),(23,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,4,24),(17,42,170),(6,192,2),(14,76,81),(21,97,202),(11,126,83),(5,294,313),(4,7,38),(8,241,245),(7,89,100),(22,286,84),(20,72,164),(10,221,244),(9,228,252),(15,169,14),(19,84,24),(24,57,119),(23,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,76,55),(17,111,81),(6,3,54),(14,68,85),(21,194,309),(11,31,165),(5,164,251),(4,182,266),(8,203,221),(7,212,228),(22,291,95),(20,76,171),(10,43,119),(9,317,68),(15,309,152),(16,55,33),(24,62,125),(23,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,56,79),(17,126,104),(6,87,139),(14,28,42),(21,279,71),(12,98,74),(5,142,241),(4,144,243),(8,33,54),(7,235,3),(22,174,282),(20,246,68),(10,137,220),(9,209,294),(15,268,118),(19,143,125),(24,205,267),(23,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,61,1),(17,187,203),(6,19,96),(14,64,90),(21,291,95),(11,112,95),(5,33,179),(4,356,139),(8,163,198),(7,70,111),(22,298,113),(20,79,178),(10,190,309),(9,88,217),(15,112,298),(18,51,60),(24,65,130),(23,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,73,16),(17,95,192),(6,83,11),(14,140,183),(21,6,134),(13,18,19),(5,192,61),(4,67,293),(8,149,209),(7,10,62),(22,251,67),(20,31,133),(10,284,179),(9,173,54),(15,131,6),(19,93,18),(24,138,213),(23,0,39),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [230088, 245208, 248988, 264108, 281118, 305688, 311358, 320808, 334038, 347268, 349158, 385068, 394518, 396408, 422868, 432318, 443658, 462558, 479568, 481458, 485238, 489018] [
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,58,47),(17,168,101),(6,100,61),(14,134,189),(21,102,237),(13,51,62),(5,63,345),(4,242,165),(8,107,181),(7,131,198),(22,260,83),(20,35,141),(10,109,42),(9,271,202),(15,266,144),(16,70,26),(24,142,219),(23,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,69,63),(17,77,90),(6,166,177),(14,2,71),(21,130,272),(12,10,35),(5,224,243),(4,302,322),(8,97,193),(7,57,156),(22,212,37),(20,262,99),(10,209,225),(9,29,43),(15,283,178),(18,34,36),(24,221,299),(23,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,28,24),(17,103,138),(6,131,152),(14,123,199),(21,296,123),(13,44,65),(5,170,208),(4,238,270),(8,28,124),(7,112,203),(22,275,112),(20,39,155),(10,73,108),(9,129,162),(15,212,102),(19,8,29),(24,148,231),(23,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,40,39),(17,17,123),(6,202,70),(14,198,83),(21,12,164),(12,117,44),(5,320,90),(4,297,69),(8,21,138),(7,42,165),(22,230,66),(20,264,113),(10,182,286),(9,221,6),(15,226,137),(16,81,13),(24,226,312),(23,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,30,79),(17,144,135),(6,145,75),(14,23,135),(21,120,285),(11,42,137),(5,95,318),(4,328,198),(8,102,246),(7,253,144),(22,57,216),(20,96,243),(10,48,249),(9,195,74),(15,211,133),(16,89,79),(24,89,184),(23,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,27,39),(17,125,39),(6,25,37),(14,89,24),(21,247,110),(13,24,6),(5,124,141),(4,212,225),(8,49,234),(7,51,223),(22,11,188),(20,52,202),(10,288,299),(9,47,59),(15,33,311),(19,130,62),(24,165,266),(23,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,53,24),(17,172,108),(6,77,101),(14,173,113),(21,179,45),(12,24,11),(5,38,93),(4,97,146),(8,77,10),(7,125,47),(22,267,138),(20,276,149),(10,246,290),(9,35,83),(15,246,199),(19,79,34),(24,243,345),(23,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,38,55),(17,38,25),(6,91,147),(14,167,117),(21,276,146),(12,82,71),(5,279,15),(4,276,19),(8,40,242),(7,239,184),(22,273,152),(20,0,153),(10,68,167),(9,131,230),(15,51,15),(16,49,41),(24,246,349),(23,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,70,47),(17,137,194),(6,76,176),(14,74,38),(21,223,100),(13,48,52),(5,100,283),(4,17,204),(8,200,157),(7,159,114),(22,34,231),(20,60,225),(10,77,242),(9,4,166),(15,108,83),(19,37,77),(24,180,285),(23,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,15,39),(17,35,155),(6,58,205),(14,193,174),(21,172,54),(11,71,105),(5,281,182),(4,118,21),(8,85,61),(7,59,36),(22,116,305),(20,111,19),(10,84,320),(9,203,107),(15,166,150),(18,52,20),(24,111,224),(23,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,82,63),(17,46,180),(6,135,89),(14,153,131),(21,253,141),(12,0,23),(5,255,166),(4,84,354),(8,189,166),(7,80,64),(22,295,187),(20,9,176),(10,184,99),(9,93,11),(15,129,115),(16,109,57),(24,253,7),(23,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,43,79),(17,114,20),(6,115,189),(14,172,194),(21,243,148),(11,32,123),(5,132,256),(4,102,235),(8,195,224),(7,24,52),(22,150,54),(20,120,47),(10,14,129),(9,257,41),(15,50,68),(19,56,139),(24,123,250),(23,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,28,24),(17,190,138),(6,131,35),(14,166,199),(21,24,251),(11,113,44),(5,356,184),(4,280,100),(8,154,199),(7,148,187),(22,160,65),(20,122,54),(10,163,324),(9,22,189),(15,188,220),(16,29,129),(24,126,255),(23,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,9,47),(17,202,162),(6,14,122),(14,122,160),(21,106,20),(12,30,107),(5,331,169),(4,248,75),(8,249,32),(7,173,211),(22,28,255),(20,22,217),(10,251,102),(9,239,87),(15,146,176),(19,108,81),(24,268,38),(23,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,72,31),(17,200,86),(6,182,174),(14,152,8),(21,1,244),(11,0,146),(5,334,322),(4,87,78),(8,31,115),(7,240,66),(22,176,110),(20,128,70),(10,266,258),(9,306,298),(15,263,318),(16,91,9),(24,132,270),(23,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,57,63),(17,65,3),(6,199,18),(14,146,12),(21,96,31),(11,82,72),(5,212,258),(4,265,310),(8,0,90),(7,108,202),(22,183,123),(20,132,78),(10,90,133),(9,77,113),(15,67,132),(18,74,41),(24,135,276),(23,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,22,31),(17,153,147),(6,93,156),(14,96,186),(21,273,215),(12,61,69),(5,54,173),(4,45,160),(8,46,168),(7,242,105),(22,71,9),(20,34,258),(10,3,106),(9,57,157),(15,163,237),(18,19,16),(24,283,73),(23,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,80,8),(17,89,182),(6,124,53),(14,84,196),(21,153,105),(12,49,79),(5,160,22),(4,42,261),(8,235,112),(7,227,115),(22,92,35),(20,37,272),(10,289,181),(9,249,122),(15,105,197),(16,51,114),(24,291,87),(23,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,70,47),(17,15,194),(6,76,57),(14,118,38),(21,264,228),(11,120,15),(5,293,260),(4,68,36),(8,53,225),(7,188,87),(22,228,186),(20,143,110),(10,168,136),(9,227,194),(15,89,192),(16,59,38),(24,149,309),(23,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,50,71),(17,29,10),(6,155,143),(14,73,1),(21,35,312),(12,37,89),(5,270,248),(4,30,8),(8,158,57),(7,208,120),(22,103,63),(20,41,10),(10,256,238),(9,105,94),(15,49,153),(19,1,132),(24,295,99),(23,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,10,31),(17,58,60),(6,120,121),(14,195,126),(21,196,163),(13,64,23),(5,216,218),(4,313,314),(8,81,3),(7,0,177),(22,170,137),(20,93,64),(10,122,124),(9,215,216),(15,302,80),(16,14,15),(24,228,27),(23,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,56,79),(17,85,104),(6,87,99),(14,114,42),(21,47,14),(11,24,111),(5,163,185),(4,245,264),(8,20,201),(7,46,222),(22,234,202),(20,147,118),(10,303,5),(9,315,10),(15,224,12),(18,53,64),(24,152,314),(23,0,81),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [517368, 526818, 538158, 545718, 547608, 574068, 594858, 602418, 621318, 642108, 651558, 659118, 661008, 678018, 683688, 689358, 696918, 702588, 715818, 736608, 744168, 772518] [
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,12,1),(17,98,56),(6,133,44),(14,95,60),(21,23,5),(11,91,41),(5,143,324),(4,52,244),(8,163,116),(7,151,111),(22,258,242),(20,152,139),(10,95,264),(9,278,117),(15,301,109),(18,5,75),(24,163,335),(23,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,84,31),(17,171,177),(6,148,86),(14,87,66),(21,119,107),(11,158,128),(5,4,262),(4,228,110),(8,117,92),(7,14,237),(22,266,254),(20,154,146),(10,239,140),(9,42,269),(15,103,253),(19,58,63),(24,166,341),(23,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,49,1),(17,49,113),(6,51,23),(14,39,32),(21,299,293),(12,2,114),(5,222,175),(4,5,320),(8,179,170),(7,160,147),(22,155,151),(20,56,51),(10,157,114),(9,26,314),(15,205,31),(19,111,13),(24,313,131),(23,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,54,8),(17,105,5),(6,186,185),(14,80,79),(21,0,314),(11,144,143),(5,119,118),(4,220,219),(8,38,37),(7,244,243),(22,281,280),(20,160,159),(10,203,202),(9,235,234),(15,48,218),(18,37,84),(24,174,355),(23,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,34,31),(17,119,30),(6,66,74),(14,36,37),(21,76,78),(12,54,57),(5,88,103),(4,181,193),(8,139,140),(7,17,19),(22,162,164),(20,58,59),(10,294,300),(9,116,127),(15,13,174),(16,85,21),(24,316,140),(23,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,11,16),(17,116,159),(6,29,119),(14,61,94),(21,289,304),(11,34,85),(5,91,264),(4,27,194),(8,187,228),(7,86,133),(22,302,7),(20,168,182),(10,310,142),(9,191,16),(15,127,317),(18,76,6),(24,186,10),(23,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,48,16),(17,71,14),(6,141,105),(14,9,63),(21,250,278),(12,88,17),(5,174,105),(4,342,273),(8,206,15),(7,95,172),(22,201,229),(20,69,90),(10,49,304),(9,270,207),(15,27,234),(19,83,39),(24,334,170),(23,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,53,24),(17,128,108),(6,77,62),(14,43,113),(21,262,295),(11,100,10),(5,68,40),(4,195,170),(8,62,146),(7,194,15),(22,17,52),(20,175,207),(10,97,76),(9,144,121),(15,204,90),(18,22,14),(24,196,31),(23,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,25,1),(17,67,143),(6,107,154),(14,35,121),(21,144,184),(11,84,22),(5,176,267),(4,188,277),(8,247,94),(7,178,22),(22,33,81),(20,179,222),(10,64,146),(9,9,92),(15,143,47),(16,62,112),(24,199,44),(23,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,61,1),(17,23,203),(6,19,136),(14,191,90),(21,103,158),(12,119,102),(5,253,109),(4,142,351),(8,6,142),(7,179,55),(22,240,292),(20,79,123),(10,123,309),(9,88,284),(15,45,298),(18,3,80),(24,350,203),(23,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,46,31),(17,92,115),(6,40,188),(14,185,98),(21,198,259),(12,50,45),(5,126,30),(4,318,229),(8,230,113),(7,39,191),(22,246,303),(20,81,129),(10,263,189),(9,183,98),(15,183,114),(19,51,72),(24,353,208),(23,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,52,39),(17,151,8),(6,169,140),(14,13,145),(21,212,280),(11,43,51),(5,17,332),(4,171,121),(8,85,252),(7,141,36),(22,68,136),(20,189,256),(10,315,272),(9,63,18),(15,25,291),(18,7,33),(24,212,72),(23,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,32,63),(17,165,34),(6,55,34),(14,180,104),(21,297,51),(12,104,110),(5,352,315),(4,134,98),(8,189,87),(7,167,64),(22,256,6),(20,84,137),(10,85,57),(9,281,247),(15,319,254),(16,28,77),(24,358,215),(23,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,23,16),(17,87,43),(6,206,39),(14,4,155),(21,93,171),(11,25,64),(5,129,193),(4,162,232),(8,14,202),(7,118,43),(22,89,163),(20,195,270),(10,279,15),(9,255,312),(15,297,251),(16,32,3),(24,218,84),(23,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,49,1),(17,132,113),(6,51,104),(14,82,32),(21,25,104),(13,25,40),(5,43,150),(4,54,153),(8,35,238),(7,189,128),(22,24,108),(20,140,214),(10,240,4),(9,244,5),(15,181,140),(16,123,116),(24,292,158),(23,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,75,71),(17,176,189),(6,97,173),(14,164,119),(21,270,43),(12,26,64),(5,329,111),(4,300,74),(8,63,17),(7,2,204),(22,278,51),(20,89,156),(10,198,312),(9,237,30),(15,65,30),(16,88,96),(24,3,234),(23,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,81,79),(17,28,78),(6,32,128),(14,200,165),(21,287,58),(11,8,79),(5,237,42),(4,157,334),(8,195,147),(7,96,52),(22,102,184),(20,201,7),(10,245,81),(9,109,279),(15,238,215),(19,122,9),(24,225,96),(23,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,20,63),(17,70,150),(6,81,203),(14,70,40),(21,217,310),(13,15,47),(5,153,360),(4,47,255),(8,222,188),(7,174,137),(22,40,135),(20,145,230),(10,204,69),(9,102,297),(15,125,100),(19,73,133),(24,296,169),(23,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,51,55),(17,174,110),(6,63,21),(14,190,177),(21,167,261),(11,159,92),(5,333,272),(4,148,76),(8,110,95),(7,73,58),(22,121,214),(20,208,23),(10,212,151),(9,303,241),(15,180,168),(18,77,46),(24,230,110),(23,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,3,55),(17,122,173),(6,178,4),(14,137,147),(21,125,238),(12,55,25),(5,51,112),(4,101,158),(8,130,143),(7,77,93),(22,3,122),(20,100,196),(10,267,316),(9,53,101),(15,84,92),(19,85,119),(24,19,262),(23,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,7,63),(17,183,61),(6,109,163),(14,175,192),(21,143,256),(11,54,19),(5,308,44),(4,316,56),(8,0,19),(7,181,202),(22,147,252),(20,215,43),(10,321,83),(9,264,25),(15,256,273),(18,23,58),(24,241,128),(23,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,50,71),(17,195,10),(6,155,102),(14,158,1),(21,117,245),(11,115,125),(5,290,197),(4,122,32),(8,136,204),(7,21,78),(22,168,290),(20,223,62),(10,107,24),(9,223,132),(15,11,44),(18,57,69),(24,251,144),(23,0,127),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [791418, 793308, 800868, 819768, 850008, 882138, 887808, 901038, 923718, 944508, 989868, 991758, 999318, 1014438, 1018218, 1023888, 1027668, 1039008, 1056018, 1074918, 1080588, 1084368] [
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,21,47),(17,131,45),(6,190,201),(14,148,10),(21,311,137),(11,101,133),(5,31,47),(4,115,135),(8,53,148),(7,4,87),(22,180,4),(20,227,74),(10,71,87),(9,82,97),(15,277,9),(16,117,60),(24,257,155),(23,0,131),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,2,71),(17,146,68),(6,72,85),(14,106,179),(21,72,219),(12,19,52),(5,0,34),(4,79,106),(8,158,248),(7,27,120),(22,59,200),(20,114,245),(10,169,194),(9,296,321),(15,235,295),(19,55,4),(24,39,301),(23,0,132),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,6,79),(17,204,166),(6,0,46),(14,142,16),(21,90,240),(11,2,60),(5,273,338),(4,291,9),(8,20,118),(7,124,222),(22,189,22),(20,232,82),(10,216,281),(9,176,246),(15,82,147),(18,8,78),(24,259,161),(23,0,133),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,64,55),(17,142,201),(6,36,134),(14,130,26),(21,286,127),(11,151,74),(5,3,199),(4,283,108),(8,203,66),(7,104,228),(22,204,50),(20,238,94),(10,187,27),(9,36,211),(15,23,104),(16,35,73),(24,263,176),(23,0,138),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,0,1),(17,169,175),(6,164,167),(14,69,3),(21,29,201),(12,105,81),(5,314,321),(4,58,64),(8,179,89),(7,224,147),(22,109,277),(20,126,15),(10,60,66),(9,214,222),(15,62,172),(19,25,30),(24,61,337),(23,0,142),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,3,55),(17,1,173),(6,178,84),(14,178,147),(21,170,50),(13,58,63),(5,249,84),(4,152,345),(8,253,215),(7,119,75),(22,197,79),(20,190,87),(10,32,210),(9,276,120),(15,61,202),(16,104,80),(24,359,288),(23,0,146),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,27,39),(17,44,39),(6,25,153),(14,47,24),(21,99,298),(12,83,97),(5,172,36),(4,44,271),(8,21,250),(7,190,165),(22,144,21),(20,136,40),(10,311,199),(9,267,145),(15,274,91),(16,58,52),(24,74,2),(23,0,147),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,59,31),(17,145,207),(6,5,183),(14,168,157),(21,48,254),(13,49,69),(5,346,298),(4,143,89),(8,173,164),(7,98,81),(22,213,106),(20,197,101),(10,322,274),(9,133,91),(15,7,158),(19,45,86),(24,0,300),(23,0,150),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,76,55),(17,111,81),(6,3,54),(14,68,85),(21,88,309),(11,145,56),(5,37,131),(4,63,145),(8,25,42),(7,130,150),(22,291,199),(20,266,171),(10,154,226),(9,99,178),(15,196,43),(19,7,135),(24,298,245),(23,0,153),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,26,55),(17,66,141),(6,117,38),(14,18,55),(21,53,284),(12,43,4),(5,125,323),(4,18,227),(8,40,91),(7,136,184),(22,185,105),(20,151,80),(10,206,70),(9,180,40),(15,99,292),(16,30,86),(24,91,41),(23,0,156),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,60,16),(17,0,100),(6,113,181),(14,33,124),(21,140,73),(11,3,13),(5,236,341),(4,218,333),(8,14,120),(7,192,43),(22,36,289),(20,3,226),(10,192,291),(9,106,220),(15,155,64),(16,98,24),(24,319,286),(23,0,161),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,40,39),(17,17,123),(6,202,70),(14,198,83),(21,220,164),(12,76,86),(5,202,326),(4,178,303),(8,104,227),(7,213,68),(22,230,173),(20,163,113),(10,280,74),(9,0,112),(15,119,26),(19,28,105),(24,108,76),(23,0,162),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,45,47),(17,72,18),(6,129,24),(14,27,129),(21,235,180),(11,86,108),(5,104,278),(4,33,206),(8,233,98),(7,50,180),(22,47,301),(20,8,236),(10,7,170),(9,208,34),(15,289,213),(18,79,50),(24,321,294),(23,0,164),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,57,63),(17,191,3),(6,199,138),(14,103,12),(21,263,218),(13,5,29),(5,259,159),(4,93,357),(8,222,108),(7,238,137),(22,304,265),(20,229,183),(10,113,26),(9,293,205),(15,312,241),(19,142,6),(24,40,13),(23,0,167),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,17,24),(17,11,50),(6,161,116),(14,17,141),(21,115,67),(11,63,119),(5,207,136),(4,23,306),(8,154,44),(7,33,187),(22,62,20),(20,14,251),(10,297,232),(9,69,2),(15,233,164),(16,8,36),(24,327,305),(23,0,168),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,42,8),(17,55,120),(6,7,191),(14,97,19),(21,46,7),(13,38,67),(5,134,87),(4,272,237),(8,183,79),(7,107,11),(22,0,276),(20,233,192),(10,254,217),(9,61,24),(15,117,54),(16,106,10),(24,43,21),(23,0,170),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,3,55),(17,82,173),(6,178,165),(14,11,147),(21,208,173),(11,135,37),(5,76,57),(4,202,179),(8,110,23),(7,158,58),(22,73,32),(20,18,261),(10,121,101),(9,160,143),(15,40,313),(18,25,61),(24,331,311),(23,0,171),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,53,24),(17,172,108),(6,77,101),(14,173,113),(21,69,45),(12,106,47),(5,288,330),(4,337,28),(8,172,93),(7,35,218),(22,267,239),(20,175,149),(10,33,76),(9,144,193),(15,135,90),(18,55,31),(24,122,106),(23,0,174),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,44,63),(17,94,118),(6,22,106),(14,202,163),(21,185,166),(11,26,140),(5,53,204),(4,10,159),(8,0,207),(7,250,202),(22,97,78),(20,24,1),(10,229,38),(9,118,259),(15,116,86),(18,59,73),(24,343,329),(23,0,176),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,15,39),(17,35,155),(6,58,205),(14,193,174),(21,63,54),(11,9,152),(5,158,60),(4,359,259),(8,176,153),(7,229,206),(22,116,104),(20,27,19),(10,196,104),(9,313,226),(15,57,42),(16,119,66),(24,347,344),(23,0,177),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,41,24),(17,76,24),(6,103,69),(14,62,48),(21,313,306),(13,16,7),(5,81,12),(4,251,185),(8,208,192),(7,45,32),(22,56,48),(20,248,242),(10,155,93),(9,301,245),(15,271,258),(16,78,39),(24,66,63),(23,0,179),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,2,71),(17,102,68),(6,72,48),(14,187,179),(21,160,154),(11,93,81),(5,29,344),(4,176,132),(8,136,123),(7,91,78),(22,124,120),(20,30,26),(10,11,298),(9,79,38),(15,193,189),(18,9,82),(24,352,348),(23,0,180),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_4 : checkRows orbitTable [1093818, 1099488, 1105158, 1142958, 1150518, 1165638, 1169418, 1178868, 1188318, 1212888, 1245018, 1246908, 1273368, 1282818, 1297938, 1303608, 1311168, 1313058, 1348968, 1364088, 1367868, 1386768] [
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,73,16),(17,178,192),(6,83,92),(14,182,183),(21,257,258),(11,161,164),(5,269,280),(4,349,6),(8,96,99),(7,214,217),(22,132,133),(20,31,33),(10,162,179),(9,173,187),(15,2,6),(19,67,75),(24,356,357),(23,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,12,1),(17,16,56),(6,133,162),(14,51,60),(21,187,193),(13,8,13),(5,188,242),(4,246,286),(8,121,137),(7,29,38),(22,72,77),(20,255,260),(10,118,161),(9,161,210),(15,217,222),(19,20,47),(24,71,75),(23,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,37,71),(17,59,127),(6,187,31),(14,133,151),(21,121,129),(12,5,16),(5,116,191),(4,130,216),(8,158,174),(7,99,120),(22,10,18),(20,191,200),(10,72,150),(9,151,233),(15,98,107),(19,121,22),(24,143,147),(23,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,66,24),(17,140,199),(6,49,15),(14,115,171),(21,192,226),(12,99,33),(5,312,271),(4,114,62),(8,2,64),(7,60,140),(22,45,76),(20,205,234),(10,1,275),(9,212,156),(15,310,24),(16,6,44),(24,151,173),(23,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,72,31),(17,200,86),(6,182,174),(14,152,8),(21,206,244),(11,116,35),(5,221,209),(4,330,319),(8,117,210),(7,164,237),(22,176,211),(20,46,70),(10,56,46),(9,90,81),(15,151,209),(19,36,102),(24,12,32),(23,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,83,47),(17,106,74),(6,47,88),(14,15,101),(21,239,282),(13,20,73),(5,6,92),(4,39,112),(8,107,220),(7,85,198),(22,129,172),(20,271,32),(10,159,227),(9,174,251),(15,171,239),(16,108,87),(24,92,118),(23,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,42,8),(17,136,120),(6,7,67),(14,139,19),(21,84,131),(11,102,47),(5,316,64),(4,321,65),(8,38,156),(7,143,243),(22,195,237),(20,49,86),(10,19,112),(9,282,46),(15,97,162),(18,26,21),(24,18,48),(23,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,27,39),(17,4,39),(6,25,112),(14,132,24),(21,183,234),(11,4,136),(5,195,347),(4,137,295),(8,5,125),(7,254,126),(22,203,250),(20,52,92),(10,166,299),(9,47,192),(15,229,311),(19,96,123),(24,23,55),(23,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,13,71),(17,75,158),(6,45,160),(14,127,30),(21,283,22),(11,87,62),(5,66,282),(4,311,168),(8,226,100),(7,121,252),(22,210,264),(20,55,97),(10,301,183),(9,137,8),(15,38,126),(16,71,120),(24,26,60),(23,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,10,31),(17,58,60),(6,120,121),(14,195,126),(21,91,163),(13,39,46),(5,94,96),(4,196,197),(8,173,82),(7,176,81),(22,170,236),(20,5,64),(10,230,231),(9,319,320),(15,191,303),(19,106,107),(24,109,145),(23,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,12,1),(17,98,56),(6,133,44),(14,95,60),(21,231,5),(11,27,104),(5,14,214),(4,287,119),(8,247,211),(7,61,22),(22,258,30),(20,67,139),(10,201,53),(9,55,232),(15,190,3),(16,40,11),(24,46,98),(23,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,78,24),(17,109,80),(6,17,130),(14,50,22),(21,2,86),(12,93,21),(5,348,198),(4,253,92),(8,77,41),(7,82,47),(22,139,226),(20,235,38),(10,292,158),(9,275,126),(15,149,290),(19,124,97),(24,193,242),(23,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,54,8),(17,105,5),(6,186,185),(14,80,79),(21,204,314),(11,94,30),(5,351,350),(4,96,95),(8,127,126),(7,169,168),(22,281,75),(20,71,159),(10,307,306),(9,15,14),(15,269,101),(16,101,27),(24,56,117),(23,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,40,39),(17,181,123),(6,202,28),(14,72,83),(21,305,98),(11,162,122),(5,232,286),(4,274,331),(8,85,101),(7,25,36),(22,288,93),(20,75,167),(10,134,188),(9,103,155),(15,72,248),(18,81,54),(24,59,121),(23,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,51,55),(17,88,110),(6,63,142),(14,150,177),(21,17,139),(13,41,34),(5,19,171),(4,339,125),(8,71,111),(7,215,247),(22,241,46),(20,28,124),(10,234,41),(9,197,1),(15,93,278),(19,0,10),(24,133,204),(23,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,77,39),(17,133,186),(6,110,9),(14,21,52),(21,265,68),(12,58,51),(5,305,127),(4,234,51),(8,104,150),(7,30,68),(22,182,299),(20,249,77),(10,193,30),(9,188,23),(15,308,167),(19,90,134),(24,209,275),(23,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,83,47),(17,193,74),(6,47,168),(14,56,101),(21,281,89),(11,55,59),(5,205,67),(4,82,304),(8,233,24),(7,127,180),(22,312,131),(20,83,188),(10,241,120),(9,66,273),(15,148,21),(18,28,66),(24,68,139),(23,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,62,71),(17,206,99),(6,127,59),(14,14,58),(21,49,174),(12,111,118),(5,180,52),(4,48,281),(8,63,119),(7,154,204),(22,192,1),(20,253,85),(10,8,222),(9,286,165),(15,111,314),(16,63,126),(24,211,282),(23,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,25,1),(17,67,143),(6,107,154),(14,35,121),(21,40,184),(11,18,88),(5,50,144),(4,70,156),(8,67,184),(7,83,197),(22,33,181),(20,91,222),(10,180,248),(9,114,200),(15,34,267),(19,14,65),(24,81,162),(23,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,35,16),(17,184,130),(6,171,73),(14,112,5),(21,65,224),(13,54,17),(5,211,24),(4,131,309),(8,58,196),(7,20,153),(22,293,148),(20,44,174),(10,271,110),(9,206,37),(15,52,300),(16,84,45),(24,154,248),(23,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,82,63),(17,6,180),(6,135,50),(14,25,131),(21,230,70),(11,5,99),(5,154,353),(4,61,257),(8,0,129),(7,65,202),(22,53,209),(20,95,240),(10,139,314),(9,309,159),(15,306,225),(18,11,85),(24,88,181),(23,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,52,39),(17,151,8),(6,169,140),(14,13,145),(21,111,280),(11,153,110),(5,268,219),(4,53,4),(8,176,70),(7,48,206),(22,68,235),(20,98,256),(10,100,59),(9,167,124),(15,247,185),(16,42,90),(24,93,192),(23,0,49),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_5 : checkRows orbitTable [1388658, 1398108, 1411338, 1415118, 1420788, 1443468, 1445358, 1452918, 1454808, 1483158, 1496388, 1502058, 1530408, 1537968, 1562538, 1585218, 1587108, 1594668, 1609788, 1638138, 1641918, 1651368] [
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,32,63),(17,165,34),(6,55,34),(14,180,104),(21,190,51),(12,65,29),(5,244,201),(4,15,338),(8,16,177),(7,69,233),(22,256,118),(20,273,137),(10,197,165),(9,58,28),(15,210,145),(19,127,26),(24,237,333),(23,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,18,8),(17,33,154),(6,68,80),(14,176,109),(21,290,149),(12,120,95),(5,114,133),(4,191,214),(8,235,152),(7,195,115),(22,263,130),(20,275,144),(10,12,34),(9,149,172),(15,16,288),(16,97,34),(24,240,339),(23,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,49,1),(17,132,113),(6,51,104),(14,82,32),(21,236,104),(13,0,68),(5,292,27),(4,292,35),(8,121,59),(7,102,38),(22,24,208),(20,56,214),(10,25,114),(9,26,110),(15,70,31),(19,82,69),(24,171,274),(23,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,9,47),(17,160,162),(6,14,82),(14,206,160),(21,81,268),(11,46,39),(5,246,355),(4,221,341),(8,53,4),(7,155,87),(22,94,274),(20,104,277),(10,211,318),(9,125,240),(15,322,284),(16,102,103),(24,105,207),(23,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,34,31),(17,205,30),(6,66,149),(14,78,37),(21,16,203),(13,30,33),(5,161,311),(4,104,263),(8,81,34),(7,220,177),(22,31,225),(20,58,221),(10,175,300),(9,116,263),(15,208,174),(16,53,74),(24,175,280),(23,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,51,55),(17,174,110),(6,63,21),(14,190,177),(21,59,261),(11,109,142),(5,220,148),(4,29,317),(8,203,185),(7,246,228),(22,121,314),(20,112,23),(10,319,255),(9,86,21),(15,69,60),(16,17,113),(24,114,229),(23,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,30,79),(17,188,135),(6,145,111),(14,149,135),(21,145,34),(12,27,56),(5,189,135),(4,348,289),(8,33,22),(7,18,3),(22,300,196),(20,11,180),(10,88,37),(9,300,250),(15,32,22),(19,91,57),(24,256,9),(23,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,36,1),(17,40,27),(6,79,71),(14,184,181),(21,155,52),(11,11,67),(5,86,73),(4,207,190),(8,163,160),(7,116,111),(22,128,16),(20,115,29),(10,143,128),(9,182,163),(15,207,206),(18,29,24),(24,116,233),(23,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,17,24),(17,53,50),(6,161,159),(14,143,141),(21,241,135),(12,84,1),(5,62,56),(4,166,164),(8,2,1),(7,142,140),(22,310,207),(20,14,186),(10,235,232),(9,69,67),(15,165,164),(16,68,64),(24,258,17),(23,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,59,31),(17,63,207),(6,5,98),(14,125,157),(21,213,124),(12,7,75),(5,35,203),(4,336,141),(8,139,180),(7,232,19),(22,23,248),(20,20,212),(10,20,176),(9,27,177),(15,244,270),(16,118,82),(24,265,34),(23,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,4,24),(17,164,170),(6,192,125),(14,34,81),(21,161,77),(13,4,55),(5,225,107),(4,77,323),(8,28,86),(7,149,203),(22,101,15),(20,72,6),(10,29,244),(9,228,115),(15,304,14),(19,113,115),(24,200,332),(23,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,29,8),(17,2,37),(6,42,197),(14,116,169),(21,94,15),(12,113,85),(5,146,59),(4,329,250),(8,56,122),(7,216,26),(22,39,272),(20,25,228),(10,302,236),(9,219,138),(15,187,227),(19,66,87),(24,272,54),(23,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,73,16),(17,13,192),(6,83,132),(14,100,183),(21,66,9),(12,31,36),(5,122,206),(4,136,223),(8,206,45),(7,56,172),(22,64,313),(20,31,254),(10,94,179),(9,173,256),(15,262,6),(19,128,101),(24,279,70),(23,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,78,24),(17,69,80),(6,17,90),(14,136,22),(21,80,26),(11,20,36),(5,11,149),(4,346,117),(8,62,186),(7,161,15),(22,198,146),(20,135,88),(10,148,259),(9,52,170),(15,106,184),(18,42,48),(24,141,289),(23,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,75,71),(17,52,189),(6,97,56),(14,204,119),(21,207,168),(13,12,37),(5,39,317),(4,236,147),(8,18,171),(7,205,103),(22,161,117),(20,89,57),(10,67,312),(9,237,154),(15,260,30),(16,56,7),(24,222,15),(23,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,5,8),(17,21,64),(6,95,123),(14,110,45),(21,255,221),(11,66,149),(5,102,151),(4,150,205),(8,127,48),(7,234,168),(22,238,206),(20,148,121),(10,218,262),(9,201,248),(15,128,243),(16,20,47),(24,157,318),(23,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,72,31),(17,36,86),(6,182,12),(14,65,8),(21,21,307),(12,121,63),(5,71,139),(4,109,174),(8,230,155),(7,5,191),(22,119,91),(20,46,21),(10,308,46),(9,90,142),(15,88,209),(19,95,141),(24,302,107),(23,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,77,39),(17,91,186),(6,110,170),(14,105,52),(21,37,10),(11,138,77),(5,325,75),(4,325,72),(8,85,26),(7,97,36),(22,245,224),(20,150,127),(10,39,138),(9,295,65),(15,259,58),(18,30,71),(24,159,322),(23,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,3,55),(17,1,173),(6,178,84),(14,178,147),(21,62,50),(13,31,11),(5,128,319),(4,34,231),(8,71,36),(7,31,247),(22,197,179),(20,100,87),(10,144,316),(9,53,236),(15,280,92),(19,53,27),(24,238,52),(23,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,44,63),(17,12,118),(6,22,26),(14,162,163),(21,41,42),(13,59,60),(5,106,113),(4,203,208),(8,222,223),(7,135,137),(22,222,223),(20,106,107),(10,247,253),(9,13,17),(15,29,194),(19,114,41),(24,249,69),(23,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,4,24),(17,42,170),(6,192,2),(14,76,81),(21,200,202),(11,12,17),(5,48,78),(4,126,155),(8,154,161),(7,183,187),(22,286,287),(20,161,164),(10,116,141),(9,111,136),(15,279,122),(16,125,75),(24,179,360),(23,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,76,55),(17,111,81),(6,3,54),(14,68,85),(21,301,309),(11,96,114),(5,287,1),(4,299,26),(8,110,133),(7,41,58),(22,291,297),(20,165,171),(10,257,6),(9,213,289),(15,87,264),(18,13,2),(24,183,1),(23,0,93),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_6 : checkRows orbitTable [1670268, 1672158, 1675938, 1679718, 1689168, 1709958, 1717518, 1736418, 1764768, 1785558, 1793118, 1812018, 1817688, 1840368, 1842258, 1849818, 1851708, 1868718, 1870608, 1880058, 1893288, 1898958] [
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,46,31),(17,51,115),(6,40,144),(14,59,98),(21,178,197),(11,76,124),(5,26,228),(4,294,129),(8,31,74),(7,23,66),(22,306,14),(20,169,184),(10,223,75),(9,75,254),(15,28,223),(16,46,94),(24,187,14),(23,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,26,55),(17,66,141),(6,117,38),(14,18,55),(21,260,284),(12,8,42),(5,357,213),(4,256,103),(8,130,182),(7,44,93),(22,185,205),(20,63,80),(10,313,185),(9,290,148),(15,321,186),(19,131,31),(24,326,160),(23,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,73,16),(17,95,192),(6,83,11),(14,140,183),(21,113,134),(13,42,70),(5,307,183),(4,184,55),(8,58,114),(7,90,153),(22,251,271),(20,116,133),(10,186,63),(9,64,277),(15,240,110),(16,2,67),(24,260,94),(23,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,32,63),(17,121,34),(6,55,194),(14,53,104),(21,275,300),(11,147,45),(5,265,152),(4,107,1),(8,0,51),(7,146,202),(22,2,29),(20,172,193),(10,44,268),(9,164,71),(15,161,39),(18,43,10),(24,191,22),(23,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,18,8),(17,198,154),(6,68,41),(14,46,109),(21,57,83),(11,58,132),(5,138,80),(4,284,240),(8,219,27),(7,6,72),(22,13,44),(20,173,203),(10,191,145),(9,265,218),(15,299,182),(19,138,100),(24,195,28),(23,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,54,8),(17,149,5),(6,186,20),(14,203,79),(21,18,60),(12,100,60),(5,215,285),(4,247,312),(8,235,69),(7,12,115),(22,220,261),(20,71,105),(10,243,306),(9,15,80),(15,203,101),(16,12,54),(24,342,189),(23,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,60,16),(17,0,100),(6,113,181),(14,33,124),(21,36,73),(11,117,73),(5,115,230),(4,91,215),(8,96,214),(7,106,217),(22,36,90),(20,181,226),(10,295,78),(9,225,324),(15,46,282),(19,44,117),(24,202,50),(23,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,30,79),(17,144,135),(6,145,75),(14,23,135),(21,229,285),(11,106,90),(5,217,82),(4,86,315),(8,20,162),(7,79,222),(22,57,115),(20,185,243),(10,260,147),(9,85,292),(15,320,242),(18,32,27),(24,206,64),(23,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,74,1),(17,156,84),(6,195,10),(14,6,154),(21,199,274),(11,155,16),(5,190,231),(4,254,290),(8,163,76),(7,186,111),(22,82,159),(20,194,267),(10,50,80),(9,39,76),(15,66,17),(18,67,35),(24,217,80),(23,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,25,1),(17,107,143),(6,107,200),(14,161,121),(21,165,249),(12,53,96),(5,274,69),(4,213,12),(8,179,128),(7,193,147),(22,283,58),(20,91,162),(10,105,248),(9,114,268),(15,296,267),(19,70,92),(24,5,236),(23,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,29,8),(17,167,37),(6,42,150),(14,197,169),(21,176,266),(11,48,121),(5,168,7),(4,66,269),(8,38,7),(7,28,243),(22,107,194),(20,204,12),(10,160,18),(9,322,185),(15,141,121),(18,15,40),(24,227,100),(23,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,2,71),(17,102,68),(6,72,48),(14,187,179),(21,56,154),(11,29,129),(5,276,235),(4,57,14),(8,226,217),(7,13,252),(22,124,221),(20,209,26),(10,125,82),(9,190,147),(15,85,76),(16,48,25),(24,232,112),(23,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,26,55),(17,148,141),(6,117,114),(14,57,55),(21,302,92),(13,27,1),(5,196,186),(4,301,296),(8,253,251),(7,76,75),(22,61,169),(20,151,250),(10,79,70),(9,180,169),(15,294,292),(16,5,1),(24,304,188),(23,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,43,79),(17,114,20),(6,115,189),(14,172,194),(21,33,148),(11,97,69),(5,252,9),(4,226,347),(8,102,134),(7,113,144),(22,150,259),(20,216,47),(10,233,22),(9,141,261),(15,159,179),(16,105,37),(24,244,129),(23,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,23,16),(17,129,43),(6,206,78),(14,128,155),(21,116,232),(12,14,3),(5,226,354),(4,189,324),(8,206,236),(7,138,172),(22,19,143),(20,103,210),(10,0,127),(9,33,153),(15,124,142),(19,38,129),(24,25,271),(23,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,28,24),(17,190,138),(6,131,35),(14,166,199),(21,128,251),(11,163,154),(5,123,302),(4,43,224),(8,62,106),(7,226,15),(22,160,270),(20,218,54),(10,54,215),(9,242,78),(15,293,323),(18,0,63),(24,247,134),(23,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,9,47),(17,202,162),(6,14,122),(14,122,160),(21,209,20),(12,70,67),(5,97,289),(4,2,199),(8,165,212),(7,251,40),(22,28,158),(20,104,217),(10,149,318),(9,125,304),(15,255,284),(16,16,122),(24,29,277),(23,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,0,1),(17,124,175),(6,164,126),(14,156,3),(21,8,142),(11,148,1),(5,229,157),(4,37,327),(8,247,52),(7,207,22),(22,171,296),(20,224,65),(10,16,278),(9,100,44),(15,236,281),(16,23,50),(24,252,146),(23,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,66,24),(17,140,199),(6,49,15),(14,115,171),(21,87,226),(12,59,77),(5,200,147),(4,353,298),(8,77,159),(7,230,47),(22,45,177),(20,108,234),(10,111,62),(9,316,272),(15,200,245),(19,98,2),(24,33,293),(23,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,51,55),(17,7,110),(6,63,64),(14,108,177),(21,186,13),(12,115,18),(5,70,72),(4,172,173),(8,40,131),(7,92,184),(22,55,193),(20,112,241),(10,252,255),(9,86,89),(15,10,60),(16,72,4),(24,37,297),(23,0,130),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,83,47),(17,106,74),(6,47,88),(14,15,101),(21,132,282),(13,71,21),(5,254,328),(4,275,352),(8,200,39),(7,7,114),(22,129,269),(20,170,32),(10,261,9),(9,288,32),(15,63,130),(19,59,33),(24,328,235),(23,0,134),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,22,31),(17,153,147),(6,93,156),(14,96,186),(21,64,215),(12,101,28),(5,178,291),(4,163,278),(8,230,72),(7,71,191),(22,71,219),(20,117,258),(10,219,323),(9,280,51),(15,276,19),(19,16,11),(24,45,310),(23,0,135),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_7 : checkRows orbitTable [1906518, 1908408, 1921638, 1934868, 1936758, 1944318, 1963218, 1972668, 1982118, 1984008, 1993458, 2006688, 2031258, 2035038, 2048268, 2069058, 2072838, 2076618, 2086068, 2097408, 2104968, 2114418] [
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,27,39),(17,4,39),(6,25,112),(14,132,24),(21,74,234),(11,118,23),(5,74,240),(4,16,175),(8,85,218),(7,175,36),(22,203,42),(20,237,92),(10,269,89),(9,150,299),(15,123,201),(18,68,83),(24,261,172),(23,0,136),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,7,63),(17,19,61),(6,109,1),(14,88,192),(21,162,3),(12,32,92),(5,41,223),(4,340,151),(8,189,47),(7,199,64),(22,80,233),(20,119,265),(10,40,195),(9,45,199),(15,81,160),(16,121,19),(24,51,315),(23,0,137),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,38,55),(17,117,25),(6,91,30),(14,0,117),(21,108,271),(13,22,66),(5,234,120),(4,83,332),(8,71,229),(7,109,247),(22,157,311),(20,177,53),(10,51,270),(9,243,135),(15,139,231),(19,120,48),(24,338,254),(23,0,139),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,70,47),(17,15,194),(6,76,57),(14,118,38),(21,55,228),(11,6,127),(5,45,10),(4,187,154),(8,233,135),(7,16,180),(22,228,88),(20,244,110),(10,58,28),(9,108,84),(15,198,305),(18,17,4),(24,269,194),(23,0,140),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,50,71),(17,29,10),(6,155,143),(14,73,1),(21,138,312),(12,78,46),(5,20,358),(4,149,127),(8,63,237),(7,37,204),(22,103,268),(20,125,10),(10,152,130),(9,3,310),(15,157,265),(16,43,31),(24,58,336),(23,0,141),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,56,79),(17,85,104),(6,87,99),(14,114,42),(21,150,14),(11,89,52),(5,284,304),(4,0,25),(8,195,109),(7,139,52),(22,234,99),(20,246,118),(10,200,220),(9,209,231),(15,8,118),(19,78,89),(24,273,198),(23,0,143),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,26,55),(17,26,141),(6,117,198),(14,102,55),(21,32,216),(11,68,65),(5,23,162),(4,350,128),(8,110,55),(7,117,58),(22,249,127),(20,252,131),(10,171,283),(9,72,196),(15,275,74),(18,47,12),(24,278,210),(23,0,144),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,12,1),(17,98,56),(6,133,44),(14,95,60),(21,126,5),(11,139,150),(5,263,89),(4,169,361),(8,67,30),(7,231,197),(22,258,142),(20,255,139),(10,305,161),(9,161,12),(15,79,222),(19,144,104),(24,284,216),(23,0,145),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,84,31),(17,171,177),(6,148,86),(14,87,66),(21,225,107),(11,49,80),(5,137,13),(4,344,239),(8,31,9),(7,94,66),(22,266,156),(20,257,146),(10,131,31),(9,262,152),(15,221,35),(16,107,111),(24,287,223),(23,0,148),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,64,55),(17,185,201),(6,36,180),(14,44,26),(21,308,189),(12,108,12),(5,110,359),(4,307,211),(8,130,103),(7,122,93),(22,149,27),(20,138,45),(10,224,135),(9,146,56),(15,177,324),(19,40,52),(24,77,4),(23,0,149),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,49,1),(17,49,113),(6,51,23),(14,39,32),(21,85,293),(12,40,73),(5,336,295),(4,123,80),(8,88,73),(7,236,225),(22,155,41),(20,140,51),(10,45,4),(9,244,204),(15,315,140),(16,18,61),(24,79,11),(23,0,151),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,81,79),(17,152,78),(6,32,52),(14,159,165),(21,38,248),(13,28,53),(5,156,194),(4,230,258),(8,244,254),(7,152,163),(22,227,126),(20,201,109),(10,55,81),(9,109,140),(15,41,215),(19,5,94),(24,6,308),(23,0,152),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,77,39),(17,133,186),(6,110,9),(14,21,52),(21,159,68),(12,15,91),(5,187,361),(4,105,285),(8,197,239),(7,201,241),(22,182,98),(20,150,77),(10,296,138),(9,295,130),(15,195,58),(18,65,1),(24,90,36),(23,0,154),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,36,1),(17,161,27),(6,79,193),(14,144,181),(21,11,242),(13,50,26),(5,140,335),(4,41,241),(8,121,175),(7,245,38),(22,247,167),(20,211,130),(10,164,21),(9,73,258),(15,120,316),(19,61,110),(24,16,325),(23,0,155),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,68,79),(17,57,197),(6,60,13),(14,49,107),(21,269,191),(11,78,33),(5,310,245),(4,140,60),(8,20,80),(7,166,222),(22,8,244),(20,274,199),(10,177,96),(9,274,198),(15,175,53),(18,70,38),(24,307,264),(23,0,157),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,19,79),(17,9,47),(6,175,204),(14,207,75),(21,233,169),(12,116,109),(5,32,77),(4,90,138),(8,33,132),(7,170,3),(22,215,154),(20,157,102),(10,228,265),(9,20,62),(15,78,307),(19,74,99),(24,104,67),(23,0,158),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,65,39),(17,41,97),(6,137,179),(14,120,201),(21,79,19),(13,36,35),(5,339,46),(4,20,85),(8,231,65),(7,209,53),(22,279,218),(20,219,158),(10,91,156),(9,119,184),(15,5,230),(16,93,124),(24,30,354),(23,0,159),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,25,1),(17,67,143),(6,107,154),(14,35,121),(21,246,184),(11,130,134),(5,296,16),(4,305,40),(8,163,11),(7,1,111),(22,33,285),(20,2,222),(10,276,36),(9,229,308),(15,252,156),(18,18,44),(24,317,281),(23,0,160),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,10,31),(17,139,60),(6,120,207),(14,31,126),(21,30,288),(11,40,61),(5,165,306),(4,120,267),(8,117,243),(7,123,237),(22,43,294),(20,5,231),(10,98,231),(9,319,123),(15,59,303),(19,80,21),(24,320,290),(23,0,163),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,61,1),(17,23,203),(6,19,136),(14,191,90),(21,205,158),(12,34,62),(5,5,227),(4,260,111),(8,179,50),(7,8,147),(22,240,191),(20,166,123),(10,10,205),(9,305,168),(15,154,77),(19,137,116),(24,113,85),(23,0,165),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,67,8),(17,79,93),(6,151,94),(14,20,138),(21,222,175),(11,21,75),(5,275,167),(4,113,13),(8,38,194),(7,101,243),(22,60,12),(20,13,247),(10,65,293),(9,186,95),(15,4,257),(18,49,56),(24,324,303),(23,0,166),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,52,39),(17,151,8),(6,169,140),(14,13,145),(21,4,280),(11,107,160),(5,145,98),(4,288,249),(8,5,167),(7,219,126),(22,68,26),(20,16,256),(10,207,174),(9,283,238),(15,136,73),(19,145,35),(24,330,306),(23,0,169),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_8 : checkRows orbitTable [2120088, 2125758, 2142768, 2171118, 2182458] [
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,78,24),(17,196,80),(6,17,8),(14,93,22),(21,252,214),(13,56,10),(5,65,49),(4,180,167),(8,28,205),(7,34,203),(22,5,284),(20,235,198),(10,172,158),(9,275,260),(15,20,290),(19,88,12),(24,47,24),(23,0,172),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,18,8),(17,33,154),(6,68,80),(14,176,109),(21,182,149),(12,80,13),(5,343,2),(4,71,88),(8,56,240),(7,110,26),(22,263,232),(20,173,144),(10,126,145),(9,265,287),(15,232,182),(19,42,136),(24,120,103),(23,0,173),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,9,47),(17,160,162),(6,14,82),(14,206,160),(21,294,268),(11,156,103),(5,121,247),(4,99,222),(8,144,83),(7,63,9),(22,94,70),(20,22,277),(10,317,102),(9,239,19),(15,219,176),(19,49,50),(24,340,323),(23,0,175),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,51,55),(17,174,110),(6,63,21),(14,190,177),(21,267,261),(11,50,28),(5,99,21),(4,268,200),(8,25,12),(7,171,150),(22,121,114),(20,28,23),(10,103,41),(9,197,128),(15,287,278),(19,109,68),(24,351,346),(23,0,178),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,17,24),(17,53,50),(6,161,159),(14,143,141),(21,136,135),(12,41,39),(5,300,297),(4,50,46),(8,77,75),(7,49,47),(22,310,309),(20,187,186),(10,17,13),(9,179,175),(15,56,55),(19,19,17),(24,137,136),(23,0,181),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (forall_append (checkRows_sound orbitTable_ok rowChunk_4) (forall_append (checkRows_sound orbitTable_ok rowChunk_5) (forall_append (checkRows_sound orbitTable_ok rowChunk_6) (forall_append (checkRows_sound orbitTable_ok rowChunk_7) (checkRows_sound orbitTable_ok rowChunk_8))))))))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 :=
  A249609OrbitProof.all_rows
