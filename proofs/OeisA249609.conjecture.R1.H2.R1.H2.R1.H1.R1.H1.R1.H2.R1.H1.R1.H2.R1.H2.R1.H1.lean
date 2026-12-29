import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- Binary long-division shared-orbit parity certificate for column 22 (178 rows, 21 orbits). -/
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
  | r :: rs, ws :: wss => checkRow orbs (3240 * r + 209 - 90) ws && checkRows orbs rs wss
  | _, _ => false

private theorem checkRows_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)}, checkRows orbs rs wss = true →
      ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0
  | [], [], _, _, hr => by cases hr
  | r0 :: rs, ws :: wss, h, r, hr => by
    simp only [checkRows, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have h1 := checkRow_sound horbs h.1
      rwa [show 3240 * r + 209 - 90 + 90 = 3240 * r + 209 by omega] at h1
    · exact checkRows_sound horbs h.2 r hr'
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h

set_option maxRecDepth 4096 in
private def orb0 : Orbit := (11, 6, [
  (9,3,1), (10,6,1)
])

set_option maxRecDepth 4096 in
private def orb1 : Orbit := (3556553, 1807074, [
  (360,1160428,1), (720,513782,1), (1080,3423689,0), (1199,2945577,0), (1440,2777043,0), (1800,2130397,0), 
  (2160,1483751,0), (2520,837105,1), (2880,190459,0), (3240,3100366,0), (3600,2453720,1), (3960,1807074,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 2462814236, [
  (1199,6610140478,1), (7560,6129297056,0), (8759,8443381888,0), (15120,9795779876,1), (16319,193795543,0), (22680,3379434941,0), 
  (23879,2027036953,1), (30240,7045917761,0), (31439,3860278363,1), (37800,629572826,1), (38999,5693519773,0), (45360,4296055646,1), 
  (46559,7526761183,1), (52920,7962538466,0), (54119,9360002593,1), (60480,1546193531,0), (61679,1110416248,0), (68040,5212676351,0), 
  (69239,2943657658,1), (75600,8879159171,1), (76799,4776899068,1), (83160,2462814236,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 152839949956, [
  (488819,340498851578,1), (677819,7135099703,1), (829019,99730381328,1), (957600,128092573456,1), (1001700,212047011331,1), (1207019,151575443828,1), 
  (1341900,89796353956,0), (1396019,177497975078,1), (1404900,107078041456,0), (1568700,8295915706,0), (1908900,245331541456,0), (1971900,262613228956,0), 
  (2095319,201554084078,1), (2227619,147842599328,0), (2624519,345994428203,0), (2674919,257097427703,1), (2725319,168200427203,0), (2813519,12630676328,0), 
  (2939519,149674458203,1), (3008819,207084224078,1), (3225600,31660757206,1), (3229319,357089271578,1), (3376800,216851320456,1), (3628800,285978070456,1), 
  (3836700,271150382581,0), (3853019,155204598203,0), (3928619,21859097453,1), (3943800,13100224831,1), (4006800,30381912331,0), (4092419,92230128953,0), 
  (4195800,82226974831,0), (4239900,166181412706,0), (4325519,220010926328,0), (4489319,290381957828,0), (4536000,319262600581,0), (5610719,108855112328,1), 
  (5972400,282141535831,0), (6003900,290782379581,1), (6444900,52467908956,1), (6570900,87031283956,1), (6763619,51410783078,0), (6782519,197717549453,1), 
  (6804000,222830784331,1), (6955200,48735064456,0), (7074900,225284783956,1), (7897619,206945970578,0), (8678819,266187595328,1), (8731800,248649625456,0), 
  (8767019,110617844453,0), (8861519,123579110078,0), (9182819,95790156578,0), (9204300,18975998581,1), (9330300,53539373581,1), (9487800,96743592331,0), 
  (9582300,122666123581,1), (9790200,107838435706,0), (9806519,253191766328,1), (9882119,119846265578,1), (9960300,226356248581,1), (10149300,278201311081,1), 
  (10279019,317998094453,0), (10594019,121678124453,1), (11230319,256855484078,1), (11547900,15139463956,0), (11907000,185502339331,1), (11925900,118829588956,0), 
  (12014100,286738464706,0), (12143819,262385624078,1), (12165300,112642744831,1), (12228300,129924432331,0), (12492900,274364776456,0), (12736019,295704717578,0), 
  (12795300,285459619831,1), (12830519,308665983203,1), (13028400,61972837081,0), (13214819,169755779078,0), (13303019,14186028203,1), (13397519,27147293828,1), 
  (13759200,118725898831,0), (14059019,117876153203,0), (14118300,289088774206,0), (14632319,4888480328,0), (14682719,275277762953,0), (14720519,208605012578,1), 
  (14815019,221566278203,0), (15130019,25246308203,0), (15136319,193777324703,1), (15157800,214950334831,0), (15592500,118622208706,0), (15835619,217833433703,1), 
  (16100219,110410464203,1), (16232519,56698979453,1), (16282919,327088262078,0), (16386300,192656957956,0), (16547519,219665292578,1), (16701300,279065395456,1), 
  (16764300,296347082956,0), (17183819,354842652203,1), (17293500,225941488081,1), (17366519,212234166953,1), (17425800,118518518581,1), (17860500,22190392456,1), 
  (17965019,54797993828,0), (18097319,1086509078,1), (18632819,314057869703,0), (18784019,47366868203,1), (19168319,267742947203,1), (19221300,251760329206,0), 
  (19265400,335714767081,0), (19351019,125134461953,1), (19712700,314700235081,1), (19769400,114681983956,0), (19804619,43634023703,0), (19832400,131963671456,0), 
  (20012519,215863321328,1), (20069219,295497337328,1), (20302319,63991851578,0), (21215819,69521991578,0), (21373319,330648289703,1), (21394800,129405981706,1), 
  (21470400,222001263331,0), (21505619,276936804953,0), (21789119,315820601828,0), (21804300,241736950456,1), (21829500,33077855581,0), (21867300,259018637956,0), 
  (21997019,128763616328,0), (22037400,18250167706,1), (22056300,310863700456,0), (22163400,52813542706,0), (22339800,29345011081,0), (22501019,317652460703,1), 
  (22790819,165780990953,1), (22923119,112069506203,1), (23320019,310221335078,0), (23370419,221324334578,1), (23801400,142851134581,1), (23832900,151491978331,1), 
  (24737519,145354036328,1), (24771600,193417352206,0), (25155900,155121132706,0), (25281900,189684507706,1), (25304519,223121630078,1), (25489800,174856819831,1), 
  (25720319,208293942203,0), (25751819,332376458453,0), (25785900,327938007706,1), (25966019,313850489453,1), (26255819,161979019703,1), (26822819,239746613453,0), 
  (27037019,221220644453,1), (27190800,282176099206,1), (27348300,325380317956,1), (27423900,58689316456,0), (27442800,351302849206,0), (27459119,15637689953,1), 
  (27518400,84611847706,1), (27667019,187866987578,0), (27783000,229052191831,0), (27820800,95706691081,1), (27990900,214224503956,1), (28053900,231506191456,1), 
  (28460819,224884362203,0), (29084519,22999688828,0), (29273519,48922220078,0), (29323919,319311502703,0), (29588519,211888533203,0), (29754900,338825470831,1), 
  (29786400,347466314581,1), (30088800,358561157956,1), (30258900,117792687706,1), (30277800,51119937331,1), (30445319,137784657203,0), (30596519,230379938828,1), 
  (30618000,288155563081,1), (30974519,282225001328,1), (31673819,306281110328,0), (31978800,158439216706,0), (31995119,278492156828,0), (32392019,117357702578,1), 
  (32442419,28460702078,0), (32581019,143280233828,0), (32707019,280324015703,0), (32776319,337733781578,1), (32886000,191723746831,0), (32993100,292959872206,0), 
  (33604200,173163214456,0), (33620519,285854155703,0), (33677219,6201888578,1), (34246800,62007400456,0), (34561800,148415837956,0), (34624800,165697525456,1), 
  (35038019,120986856953,0), (35154000,95291930581,0), (35261100,196528055956,1), (35327819,328401670328,0), (35361900,80464242706,1), (35542019,309875701328,0), 
  (35721000,250827118081,0), (35828100,352063243456,0), (35979300,177967523581,1), (36231300,247094273581,0), (36842400,127297615831,0), (37125900,205065209581,0), 
  (37375319,130180714703,1), (37665119,337595528078,0), (37948619,17193041828,0), (38345519,215344870703,0), (38395919,126447870203,1), (38499300,150662457331,0), 
  (38543400,234616895206,1), (38660519,19024900703,1), (38729819,76434666578,0), (38971800,280275113581,1), (39574019,24555040703,1), (39649619,250495823078,1), 
  (39690000,261714581206,1), (39813419,320866854578,0), (39914219,143072853578,1), (40200300,257981736706,0), (40367819,61572415328,1), (40515300,344390174206,0), 
  (40874400,155466766456,1), (40997819,28218758453,1), (41281319,67102555328,1), (41674500,87515171206,1), (42446819,346720259078,0), (42503519,67067991953,0), 
  (42598019,80029257578,1), (42982319,300405336578,1), (43016400,24471575206,1), (43035300,317085107956,0), (43070519,144835585703,1), (43079400,41753262706,0), 
  (43142400,59034950206,1), (43328819,228167882828,1), (43618619,76296413078,1), (43883219,328159726703,1), (44399819,135538037828,0), (44903819,324426882203,0), 
  (45208800,194730760456,0), (45603119,348482991203,1), (45618300,307061729206,0), (45851400,83574946456,1), (45914400,100856633956,0), (45977400,118138321456,1), 
  (46050419,98451536453,0), (46315019,350314850078,0), (47193300,20531350456,1), (47285219,76192722953,0), (47615400,208175913331,1), (48138300,279756662956,0), 
  (48213900,13065661456,1), (48245400,21706505206,0), (48551519,178016425703,0), (48585600,258742130956,1), (48629700,342696568831,1), (49024019,242822753828,0), 
  (49282319,326155050953,0), (49303800,240181598581,1), (49534319,240956331578,1), (49780019,346512878828,0), (49836719,66860611703,0), (50069819,194641409078,1), 
  (50450400,267279284581,1), (50746500,61074189331,1), (50853600,162310314706,1), (50983319,200171549078,0), (51162300,31418813581,0), (51256800,57341344831,0), 
  (51556619,87183876203,0), (51571800,143749782331,1), (51634800,161031469831,0), (51821219,339047189828,0), (51823800,212876532331,0), (51953519,285335705078,0), 
  (52003919,196438704578,0), (52558319,296430548453,0), (52690619,242719063703,0), (53121600,65878498456,1), (53581500,120177560581,0), (53600400,53504810206,0), 
  (53631900,62145653956,0), (53686019,283434719453,0), (53688600,221413685956,0), (53732700,305368123831,1), (53818319,229723234703,0), (54072900,183117466456,0), 
  (54167400,209039997706,0), (54353819,183408312203,1), (54432000,353480341831,0), (54469800,220134841081,1), (54505019,276003593828,1), (54702900,355934341456,1), 
  (54889319,137093389703,0), (55487819,338943499703,1), (55519319,103739732828,0), (56023319,292628577203,1), (56092619,350038343078,0), (56359800,20012899831,0), 
  (56403900,103967337706,1), (56489519,188903888828,1), (56700000,257048525581,0), (56807100,358284650956,1), (57094319,199998732203,1), (57491219,38864277953,1), 
  (57673919,255542075828,1), (57718019,357400341953,0), (58060800,127332179206,0), (58375800,213740616706,1), (58438800,231022304206,1), (58511819,35131433453,1), 
  (58644119,340706231828,0), (58734900,24817208956,1), (58968000,160616709331,1), (59075100,261852834706,0), (59100300,53193739831,0), (59141819,1777776578,1), 
  (59175900,145789021456,1), (59356019,342538090703,1), (59535000,316151896831,0), (59686200,142056176956,1), (60212819,268434214703,1), (60742019,53588275703,1), 
  (60876900,253108300831,1), (60895800,186435550456,1), (60939900,270389988331,1), (61002900,287671675831,1), (61025519,92472072578,1), (61210800,272843987956,1), 
  (61387200,249375456331,1), (61441319,77644384703,0), (61506900,66638892706,1), (61630319,103566915953,0), (61746300,60452048581,1), (61976819,31329462203,0), 
  (62159519,248007260078,1), (62313300,215987236081,1), (62474519,51687290078,1), (62758019,90571086953,0), (62785800,345599892331,1), (63047819,297985900328,1), 
  (63144900,156676484581,1), (63180119,244274415578,0), (63444719,136851446078,1), (63504000,327039359956,0), (63627419,353529243953,0), (63774900,329493359581,1), 
  (64014300,323306515456,1), (64024319,192394789703,1), (64181819,94234804703,1), (64392300,67710357331,1), (64688400,220791545206,1), (65044919,188661945203,1), 
  (65053800,249168076081,0), (65488500,152839949956,0)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 137015396443, [
  (469919,72640602959,0), (623700,72001688068,1), (658919,204327061709,1), (812700,335374605568,0), (942419,42570466709,0), (957600,345674491318,0), 
  (989100,269807883193,0), (1112519,17373766334,1), (1215900,82854587818,1), (1808100,93707487568,0), (1946700,119180694943,1), (2026019,55047845084,1), 
  (2041200,250867153693,1), (2123100,53613972568,0), (2268000,63913858318,1), (2349900,225946960318,1), (2482200,266593489318,1), (2633400,261720053443,0), 
  (2845019,26878694459,1), (2891700,358186433068,0), (3178919,283477190459,0), (3402000,207006230818,1), (3899700,86172671818,1), (4025700,141992522443,1), 
  (4076100,20605949443,1), (4155419,125522566709,1), (4214700,46079156818,0), (4438919,323052254834,0), (4495619,75129165959,1), (4533419,29609201084,1), 
  (4546019,134197973834,0), (4668300,31458849193,0), (5113019,169971066959,1), (5367600,143651564443,1), (5478419,328755211709,1), (5493600,199471415068,0), 
  (5572919,35312157959,1), (5913119,344205040334,0), (5953500,169677785818,0), (6029100,346884209443,0), (6167700,13071133693,1), (6215519,339331604459,1), 
  (6344100,306790694443,1), (6388200,200577443068,1), (6801419,172701573584,0), (7129019,17719400084,0), (7163100,130690298818,0), (7219800,353416687318,0), 
  (7446600,166463391943,0), (7462919,274317896084,0), (7752719,164855687459,1), (7761600,126369876943,0), (8036219,3099092459,0), (8263019,89265586334,0), 
  (8580600,309555764443,0), (8719200,335028971818,0), (9506700,234795184318,0), (9699419,155938336709,0), (9882119,235330409084,1), (10108919,321496902959,1), 
  (10266419,191711429834,0), (10732619,109346907209,0), (10770419,63826942334,0), (11016119,306876595334,1), (11066519,6659120084,0), (11132100,272227319443,0), 
  (11633519,42432213209,0), (11791019,271933023209,0), (12376919,105302992334,0), (12452519,14263062584,1), (12530700,137326466818,0), (12719700,41413101193,1), 
  (12754919,9389626709,1), (12814200,173099559943,0), (12925019,343479209459,0), (13122900,148179366568,1), (13208519,181722614459,0), (13416419,111005949209,1), 
  (13870019,283338936959,0), (13891500,93465543943,0), (14137200,220278566818,1), (14153519,121582341959,1), (14256900,291271739068,0), (14273219,37316833709,1), 
  (14783519,321013015709,0), (15082200,99998021818,0), (15085919,316139579834,1), (15309000,272331009568,0), (15447600,297804216943,1), (15552119,233775057209,0), 
  (15806700,151497450568,1), (15835619,72018462209,1), (15886019,131087270084,1), (15932700,207317301193,1), (15983100,85930728193,1), (16121700,111403935568,0), 
  (16219919,28399482959,0), (16266600,121703821318,0), (16440419,62271590459,0), (16443000,56137098943,1), (16453019,166860363209,0), (16575300,96783627943,0), 
  (16629419,193958049209,0), (17196419,229731142334,0), (17253119,341094336584,1), (17350200,26896483693,0), (17400600,264796193818,0), (17558100,244749436318,0), 
  (17577000,199229471443,1), (17587019,238406549459,1), (17744519,108621076334,1), (17820119,17581146584,1), (17860500,235002564568,1), (17942400,37749383443,1), 
  (17992800,275649093568,0), (18046919,103747640459,0), (18074700,78395912443,1), (18295200,265902221818,0), (18330419,301277328584,0), (18349319,98874204584,0), 
  (18519419,73677504209,0), (18809219,323501578709,1), (18818100,84375376318,1), (19076400,180841755943,1), (19162019,18410667584,0), (19429200,49708311193,1), 
  (19483319,170420390834,1), (19845000,126127933318,1), (19886519,283684570709,0), (19977300,166774462318,1), (20107019,317556678209,0), (20226719,233291169959,0), 
  (20487600,15594260068,0), (20626200,41067467443,0), (20705519,255515420084,0), (21322919,350357321084,0), (21789119,267992798459,0), (22015919,354159292334,1), 
  (22393919,258245926709,0), (22406519,3548416334,1), (22677419,96489331709,0), (22740419,260146912334,1), (23039100,337552098193,1), (23889600,85585094443,1), 
  (24248700,298564611193,1), (24302819,294848540834,1), (24437700,202651245568,1), (24472919,269651840459,0), (24586319,133091945834,1), (24626700,106737879943,1), 
  (24721200,238424338693,0), (24803100,41171157568,1), (24926519,82698545084,1), (25023600,228677466943,0), (25760700,249830252443,0), (25840019,120372623834,0), 
  (25937100,184263530068,0), (26044200,285603345568,1), (26123519,317902311959,0), (26705700,129549707443,0), (27216000,337655788318,0), (27276419,187045374209,1), 
  (27354600,3842712568,0), (27509519,325506254459,0), (27839700,272642079943,0), (28028700,176728714318,1), (28173600,187028600068,1), (28350000,121461877693,0), 
  (28488600,146935085068,0), (28593119,337983632834,0), (28630919,292463667959,1), (28693919,96834965459,0), (28876619,176227037834,1), (28927019,235295845709,0), 
  (29181600,274301121943,1), (29257200,92221262443,0), (29307600,330120972568,0), (29386919,100636936709,1), (29484000,264554250193,1), (29767500,300327343318,0), 
  (29849400,103074162193,0), (29899800,340973872318,0), (30029519,45370100084,1), (30158100,78153968818,0), (30539819,329066282084,1), (30580200,139400269318,0), 
  (30615419,238026352334,0), (30674700,271086728068,0), (31069019,51073056959,0), (31226519,280573866959,0), (31276919,339642674834,1), (31566719,230180466209,0), 
  (31730519,152689379459,1), (31752000,191452712068,1), (32240819,77099278334,0), (32249700,70619153068,1), (32533200,106392246193,0), (32644019,190363458209,1), 
  (33320700,6158458693,0), (33463019,162194307584,0), (33513419,221263115459,0), (33696119,300655187834,1), (33746519,437712584,0), (33843600,183917896318,0), 
  (34080419,257036208584,1), (34489919,63308491709,1), (34830119,12915090959,0), (35113619,210444779084,1), (35447519,107756991959,1), (35907419,332384366084,0), 
  (36080100,186682966318,1), (36190919,170627771084,1), (36379919,302314229834,1), (36550019,277117529459,0), (36568919,74714405459,0), (36669719,192852021209,1), 
  (36710100,106495936318,0), (36930600,294002245693,0), (37022519,247047393209,0), (37214100,329775338818,1), (37343819,39770833334,0), (37684019,348663715709,0), 
  (37762200,87555206818,0), (37803719,264398207459,0), (38566019,124865862584,0), (38896200,230647579318,1), (39649619,137343240959,0), (39746700,337966858693,0), 
  (39954600,196533528193,0), (40112100,176486770693,0), (40395600,212259863818,0), (40443419,259282827959,0), (40540500,222559749568,1), (41010419,295055921084,1), 
  (41088600,339625900693,0), (41164200,157546041193,1), (41391000,329879028943,0), (41558519,173945855084,0), (41634119,82905925334,1), (41674500,6365838943,1), 
  (41756400,168398940943,0), (42144419,7315824209,0), (42333419,139002282959,0), (42503519,113805582584,1), (42632100,215024933818,0), (42787019,311335270709,0), 
  (42890400,311491313443,0), (42940800,190104740443,1), (43243200,180357868693,1), (43297319,235745169584,0), (43306200,28624652443,1), (43482600,322344213193,1), 
  (43659000,256777490818,1), (43715700,120217596193,0), (43791300,297424019818,0), (43984019,187252754459,1), (44024400,95297402818,0), (44156700,135943931818,1), 
  (44307900,131070495943,0), (44519519,320840198834,1), (44853419,218152411709,0), (45136919,56395816709,0), (45227700,71483237443,0), (45750600,249242675068,1), 
  (46034100,285015768193,1), (46207919,323570705459,0), (46342800,260095574818,0), (46491419,161814110459,1), (46554419,325471691084,1), (46626300,295868667943,0), 
  (46787519,104646288209,1), (47152919,263430432959,0), (47168100,68821857568,1), (47247419,329273662334,1), (47703600,216234651943,1), (47760300,79674757318,1), 
  (47842200,241707859318,1), (47890019,274006825709,1), (48116819,887036459,1), (48570419,173220024209,1), (48803519,311680904459,1), (49121100,35813834443,0), 
  (49137419,208993117334,1), (49196700,213020258068,0), (49427219,99530908709,1), (49751100,314913087568,0), (50101319,305736003959,1), (50519700,260199264943,1), 
  (50803200,295972358068,0), (51323519,31544750084,1), (51607019,229074438209,1), (51653700,44005354318,1), (51783419,256172124209,1), (51842700,307378271818,1), 
  (52066919,94415529209,1), (52350419,291945217334,1), (52407119,44022128459,1), (52741019,300620624459,1), (52995600,45664396318,1), (53200919,165961715459,1), 
  (53279100,81437489443,0), (53581500,71690617693,1), (53767919,201734808584,1), (54205200,6676909318,0), (54394200,270049826818,0), (54488700,42450002443,0), 
  (54539100,280349712568,0), (55040519,345898645709,0), (55213200,93949431193,1), (55664219,133748649959,1), (55698300,3462515443,1), (55828019,56257563209,1), 
  (56054819,142424057084,1), (56214900,196395274693,1), (56347200,237041803693,1), (56756700,328634747443,1), (57134700,136808016193,0), (57277019,227519086334,1), 
  (57510119,6693683459,0), (57560519,65762491334,1), (57657600,314567453818,1), (57894419,322360987334,0), (57941100,350340546943,1), (58020419,290389865459,1), 
  (58117500,284773824568,0), (58927619,275769557834,1), (59535000,104353007068,0), (59610600,281559430693,1), (59740319,195306020834,0), (59749200,307032638068,0), 
  (59894100,317332523818,0), (59925600,241465915693,0), (59969700,135252664318,1), (60004919,235952549834,0), (60080519,144912620084,1), (60364019,342442308209,0), 
  (60382919,140039184209,0), (60483719,258176799959,1), (60836519,312372171959,0), (61103700,278345036818,1), (61166700,126611820568,1), (61498019,54702211334,1), 
  (61617719,329722986209,1), (61901219,167966391209,1), (62162100,244230985693,0), (62997419,285032542334,1), (63088200,169470405568,1), (63463619,202668019709,1), 
  (63560700,109330133068,0), (63926100,307136328193,1), (64713600,206902540693,1), (64824419,1094416709,0), (64902600,110989175068,0), (65186100,146762268193,0), 
  (65448119,148230704084,1), (65488500,137015396443,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1058696914275, 523523155499, [
  (22680,867255919874,1), (38999,266312136262,1), (45360,152291769974,0), (68040,496024534349,0), (90720,839757298724,1), (113400,124793148824,0), 
  (136080,468525913199,1), (158760,812258677574,0), (181440,97294527674,1), (197759,940028354437,0), (204120,441027292049,0), (226800,784760056424,1), 
  (249480,69795906524,1), (272160,413528670899,0), (294840,757261435274,0), (317520,42297285374,0), (340200,386030049749,0), (356519,555047658337,1), 
  (362880,729762814124,0), (385560,14798664224,1), (408240,358531428599,1), (430920,702264192974,1), (453600,1045996957349,1), (476280,331032807449,1), 
  (498960,674765571824,0), (515279,170066962237,0), (521640,1018498336199,0), (544320,303534186299,0), (567000,647266950674,0), (589680,990999715049,1), 
  (612360,276035565149,0), (635040,619768329524,0), (674039,843783180412,0), (680400,248536943999,1), (703080,592269708374,1), (725760,936002472749,0), 
  (748440,221038322849,1), (771120,564771087224,1), (793800,908503851599,0), (816480,193539701699,0), (832799,458802484312,1), (839160,537272466074,0), 
  (861840,881005230449,1), (907200,509773844924,0), (929880,853506609299,1), (975240,482275223774,0), (991559,73821788212,0), (997920,826007988149,1), 
  (1020600,111043838249,1), (1043280,454776602624,0), (1065960,798509366999,0), (1088640,83545217099,0), (1111320,427277981474,0), (1134000,771010745849,0), 
  (1150319,747538006387,0), (1156680,56046595949,0), (1179360,399779360324,0), (1202040,743512124699,0), (1224720,28547974799,1), (1247400,372280739174,1), 
  (1270080,716013503549,0), (1292760,1049353649,0), (1309079,362557310287,0), (1315440,344782118024,1), (1338120,688514882399,1), (1383480,317283496874,1), 
  (1406160,661016261249,0), (1428840,1004749025624,0), (1451520,289784875724,0), (1467839,1036273528462,1), (1474200,633517640099,1), (1496880,977250404474,1), 
  (1519560,262286254574,1), (1542240,606019018949,1), (1587600,234787633424,1), (1610280,578520397799,0), (1626599,651292832362,0), (1632960,922253162174,0), 
  (1655640,207289012274,0), (1678320,551021776649,1), (1701000,894754541024,1), (1723680,179790391124,1), (1746360,523523155499,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 755339085649, [
  (2551500,867324420649,0), (3418319,577479278912,1), (3928619,588677812412,1), (4252500,941981310649,1), (4438919,599876345912,0), (4949219,611074879412,1), 
  (5103000,979309755649,1), (6804000,1053966645649,0), (7654500,13436241274,1), (9541919,711861680912,1), (10052219,723060214412,1), (11907000,200078466274,1), 
  (12093419,767854348412,0), (12603719,779052881912,0), (12757500,237406911274,1), (15309000,349392246274,0), (17010000,424049136274,1), (17196419,879839683412,0), 
  (17706719,891038216912,1), (17860500,461377581274,1), (18217019,902236750412,1), (19747919,935832350912,0), (20412000,573362916274,0), (21789119,980626484912,1), 
  (22113000,648019806274,0), (22299419,991825018412,0), (22963500,685348251274,0), (24664500,760005141274,1), (25515000,797333586274,0), (26892119,14752970537,0), 
  (27402419,25951504037,0), (27912719,37150037537,0), (28066500,909318921274,0), (28423019,48348571037,0), (29767500,983975811274,1), (30618000,1021304256274,0), 
  (30974519,104341238537,1), (31484819,115539772037,1), (32505419,137936839037,0), (35056919,193929506537,1), (35567219,205128040037,0), (35721000,167416076899,1), 
  (36077519,216326573537,0), (36587819,227525107037,1), (38272500,279401411899,0), (39139319,283517774537,0), (40159919,305914841537,1), (40824000,391386746899,1), 
  (42525000,466043636899,1), (43375500,503372081899,0), (44752619,406701643037,0), (45076500,578028971899,1), (45262919,417900176537,1), (45773219,429098710037,0), 
  (45927000,615357416899,1), (46777500,652685861899,1), (47814419,473892844037,0), (48478500,727342751899,1), (48835019,496289911037,1), (49855619,518686978037,0), 
  (50179500,801999641899,1), (50365919,529885511537,1), (50876219,541084045037,1), (51030000,839328086899,1), (51880500,876656531899,0), (52917419,585878179037,1), 
  (53427719,597076712537,1), (53581500,951313421899,1), (53938019,608275246037,0), (54432000,988641866899,1), (54448319,619473779537,0), (55979219,653069380037,1), 
  (56133000,1063298756899,1), (56999819,675466447037,0), (58020419,697863514037,0), (58684500,97425242524,0), (61082219,765054715037,1), (61236000,209410577524,0), 
  (62086500,246739022524,0), (62613119,798650315537,0), (62937000,284067467524,1), (63787500,321395912524,1), (65674919,865841516537,1), (66185219,877040050037,1), 
  (67205819,899437117037,1), (68040000,508038137524,0), (68736719,933032717537,1), (68890500,545366582524,1), (69741000,582695027524,1), (70591500,620023472524,1), 
  (70777919,977826851537,1), (71288219,989025385037,0), (72308819,1011422452037,0), (73143000,732008807524,1), (73329419,1033819519037,1), (73993500,769337252524,1), 
  (75370619,754803662,0), (75694500,843994142524,0), (75880919,11953337162,1), (76391219,23151870662,0), (76545000,881322587524,1), (78432419,67946004662,0), 
  (79096500,993307922524,0), (80797500,1067964812524,1), (80983919,123938672162,0), (81494219,135137205662,0), (81648000,27434408149,0), (83535419,179931339662,0), 
  (84199500,139419743149,1), (85900500,214076633149,0), (86086919,235924007162,0), (86597219,247122540662,0), (87601500,288733523149,1), (88452000,326061968149,1), 
  (88638419,291916674662,1), (89302500,363390413149,1), (89659019,314313741662,1), (90679619,336710808662,1), (91189919,347909342162,1), (91854000,475375748149,1), 
  (93555000,550032638149,1), (93741419,403902009662,1), (94251719,415100543162,0), (94405500,587361083149,1), (95256000,624689528149,0), (95272319,437497610162,0), 
  (96292919,459894677162,0), (96803219,471093210662,1), (96957000,699346418149,1), (98658000,774003308149,1), (98844419,515887344662,1), (99354719,527085878162,1), 
  (99508500,811331753149,0), (100359000,848660198149,0), (101209500,885988643149,1), (101395919,571880012162,1), (101906219,583078545662,1), (102060000,923317088149,0), 
  (102926819,605475612662,0), (104611500,1035302423149,1), (106498919,683865347162,0), (107009219,695063880662,1), (107163000,69428908774,0), (107519519,706262414162,0), 
  (108013500,106757353774,0), (109560719,751056548162,1), (109714500,181414243774,1), (111091619,784652148662,1), (111601919,795850682162,0), (112112219,807049215662,0), 
  (112266000,293399578774,0), (113132819,829446282662,1), (113643119,840644816162,1), (114817500,405384913774,1), (115668000,442713358774,1), (116518500,480041803774,0), 
  (116704919,907836017162,1), (117215219,919034550662,0), (117369000,517370248774,0), (118219500,554698693774,1), (119256419,963828684662,0), (119920500,629355583774,0), 
  (120787319,997424285162,0), (121621500,704012473774,0), (122318219,1031019885662,0), (122472000,741340918774,0), (123322500,778669363774,1), (125023500,853326253774,0), 
  (126724500,927983143774,0), (126910919,53947837787,0), (127421219,65146371287,1), (128952119,98741971787,0), (129276000,1039968478774,0), (129462419,109940505287,1), 
  (129972719,121139038787,0), (130126500,1077296923774,0), (130977000,36766519399,0), (130993319,143536105787,1), (131503619,154734639287,1), (131827500,74094964399,1), 
  (132524219,177131706287,1), (132678000,111423409399,1), (133034519,188330239787,0), (134379000,186080299399,1), (135075719,233124373787,0), (135229500,223408744399,0), 
  (137116919,277918507787,1), (137781000,335394079399,0), (139482000,410050969399,1), (139668419,333911175287,0), (140332500,447379414399,0), (141183000,484707859399,1), 
  (141709619,378705309287,0), (142033500,522036304399,1), (142730219,401102376287,0), (142884000,559364749399,0), (145281719,457095043787,1), (146812619,490690644287,1), 
  (147136500,746006974399,0), (147833219,513087711287,1), (147987000,783335419399,0), (148837500,820663864399,0), (149364119,546683311787,1), (150384719,569080378787,0), 
  (152425919,613874512787,1), (152936219,625073046287,1), (153090000,1007306089399,0), (154977419,669867180287,0), (155487719,681065713787,0), (155641500,41432575024,1), 
  (158193000,153417910024,1), (160744500,265403245024,0), (161101019,804249582287,1), (161595000,302731690024,1), (162631919,837845182787,1), (163142219,849043716287,0), 
  (163296000,377388580024,0), (164673119,882639316787,0), (164997000,452045470024,1), (165183419,893837850287,1), (165693719,905036383787,1), (165847500,489373915024,1), 
  (167548500,564030805024,0), (168245219,961029051287,0), (168399000,601359250024,0), (169249500,638687695024,1), (170286419,1005823185287,1), (170796719,1017021718787,1), 
  (170950500,713344585024,1), (171801000,750673030024,0), (172651500,788001475024,1), (172837919,1061815852787,1), (173348219,1073014386287,1), (173502000,825329920024,0), 
  (175203000,899986810024,1), (176053500,937315255024,1), (177430619,84743804912,1), (178451219,107140871912,0), (178605000,1049300590024,1), (179455500,8770185649,1), 
  (180306000,46098630649,0), (181156500,83427075649,1), (182533619,196729139912,1), (183554219,219126206912,1), (183708000,195412410649,1), (185409000,270069300649,0), 
  (186105719,275118874412,0), (186616019,286317407912,1), (187110000,344726190649,0), (188657219,331111541912,0), (188811000,419383080649,1), (189661500,456711525649,1), 
  (190698419,375905675912,0), (191208719,387104209412,0), (191362500,531368415649,0), (191719019,398302742912,0), (193063500,606025305649,0), (193249919,431898343412,0), 
  (193914000,643353750649,0), (195291119,476692477412,1), (195801419,487891010912,1), (196311719,499089544412,0), (196465500,755339085649,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (3233576548125, 2473958437651, [
  (696719,2158365260363,0), (2381400,442357818526,1), (3572100,1043345783026,1), (3701819,2916754834613,1), (3928619,2973991783613,0), (4762800,1644333747526,0), 
  (7444019,627587944988,0), (17860500,1788048260776,1), (20638800,2112494661901,0), (21432600,357435606151,0), (21675719,985629946613,1), (24607800,3037929027526,1), 
  (25531319,1958658079613,0), (27386100,128798880526,0), (30634319,12912883988,0), (34433219,971631779738,0), (34530300,501150119401,1), (35721000,1102138083901,0), 
  (38458919,1987587624488,0), (38499300,1426584485026,0), (38896200,549054957151,1), (41277600,1751030886151,0), (42654719,3046471180988,1), (44242319,213553275863,0), 
  (47077319,929015138363,1), (52390800,3048816490651,1), (53581500,416227907026,0), (54278219,2746288269113,0), (54448319,2789215980863,1), (56359800,740674308151,0), 
  (57153600,2219191800526,0), (57283319,271101295238,0), (57510119,328338244238,1), (59551319,843470785238,1), (69060600,1761918349276,1), (73823400,932293659151,0), 
  (76334519,1845428463113,1), (76998600,379210532401,1), (77241719,2074376259113,0), (78262319,2331942529613,1), (80967600,1304644898026,0), (81437519,3133259815613,0), 
  (85463219,915639112238,0), (86921100,1076008172401,0), (88111800,1676996136901,0), (89302500,2277984101401,0), (92874600,847371446776,0), (97143419,629765437613,0), 
  (97823819,801476284613,1), (105988619,2862006448613,0), (106442219,2976480346613,1), (107859719,100634729738,0), (110338200,1038990797776,0), (110735100,161461269901,1), 
  (111091619,916261252988,1), (112452419,1259682946988,1), (112962719,1388466082238,1), (113132819,1431393793988,1), (113910300,2841954691276,1), (116688600,3166401092401,1), 
  (121070819,201110460863,1), (124019219,945190797863,0), (125023500,906163747651,0), (127404900,2108139676651,1), (127801800,1230610148776,0), (128198700,353080620901,1), 
  (128595600,2709127641151,1), (129786300,76539057526,0), (129916019,2433351471863,0), (130580100,1555056549901,0), (130823219,2662299267863,1), (131770800,2156044514401,0), 
  (134549100,2480490915526,0), (137797319,1188758901488,1), (141596219,2147477797238,0), (142884000,220253570776,0), (145662300,544699971901,0), (146059200,2900746992151,1), 
  (151405319,1389399293363,1), (156905219,2777395306613,1), (159553800,2166931977526,0), (160744500,2767919942026,0), (161611319,731485450238,0), (162008219,831650110988,0), 
  (163522800,3092366343151,1), (164673119,1504184261738,0), (165507300,1938295251901,1), (166714319,2019316802738,0), (174652319,789033469613,1), (177414300,1481021800651,1), 
  (177600719,1533113806613,1), (179471819,2005318635863,0), (180986400,50409146026,0), (182987219,2892491345363,0), (183497519,3021274480613,1), (184404719,16645728488,1), 
  (185085119,188356575488,1), (188130600,422760384901,0), (188600519,1075529284988,0), (193703519,2363360637488,1), (194084100,194123659276,1), (195177719,2735400805988,1), 
  (195274800,795111623776,1), (196465500,1396099588276,0), (199243800,1720545989401,0), (200037600,3199063481776,0), (202022100,2044992390526,0), (203115719,1505117472863,1), 
  (203285819,1548045184613,0), (210486719,131741767238,0), (211944600,2741790030526,0), (213135300,109201446901,1), (217501200,157106284651,1), (217898100,2513153304901,1), 
  (218254619,2092107270488,1), (219615419,2435528964488,0), (220295819,2607239811488,0), (227099819,1090771733363,0), (228460619,1434193427363,0), (232186500,24279234526,1), 
  (233563619,2722024779863,0), (234964800,348725635651,1), (235361700,2704772655901,0), (235758600,1827243128026,0), (236568719,246837805988,1), (236949300,2428231092526,1), 
  (237743100,673172036776,0), (238156319,647496448988,0), (241671719,1534669158488,1), (241712100,1598606402401,1), (243089219,1892400089738,1), (248192219,3180231442238,0), 
  (248759219,89747266613,1), (251197319,705044468363,0), (253222200,2018862479026,1), (253619100,1141332951151,1), (254809800,1742320915651,0), (255603600,3220838408026,0), 
  (256867319,2135968193363,0), (266716800,1285047464401,0), (267907500,1886035428901,1), (268774319,1907331467738,0), (269171219,2007496128488,0), (270685800,2210481830026,1), 
  (271479600,455422774276,0), (273196919,3023451973238,1), (273877319,3195162820238,0), (277279319,820140507113,1), (279377219,1349582285363,0), (280681319,1678694742113,1), 
  (281815319,1964879487113,1), (283386600,3231725871151,1), (286634819,3181164653363,1), (287145119,76371240488,0), (288505919,419792934488,0), (288546300,1524571653151,0), 
  (288943200,647042125276,1), (289340100,3003089145526,0), (291324600,1849018054276,1), (292248119,1364202592988,1), (295253219,2122592167238,0), (295293600,2774452419901,1), 
  (295763519,2251375302488,0), (296840819,2523250810238,1), (297351119,2652033945488,1), (300866519,305630106863,1), (301247100,2545815694276,1), (301773719,534577902863,1), 
  (302437800,3146803658776,0), (306009900,1716191004151,0), (306406800,838661476276,1), (306803700,3194708496526,0), (307557119,1994120102363,0), (309185100,1163107877401,1), 
  (309881819,2580798829613,0), (310278719,2680963490363,1), (317649719,1307587784738,0), (319107600,1859905517401,0), (322752719,2595419137238,1), (325061100,1631268791776,0), 
  (327458819,549509280863,1), (328236300,1078185665026,0), (331014600,1402632066151,0), (340726619,664294249238,0), (341730900,344370650401,1), (342127800,2700417670651,0), 
  (342921600,945358614901,0), (344112300,1546346579401,1), (344906100,3024864071776,1), (345319319,1823342466488,1), (345829619,1952125601738,0), (346096800,392275488151,1), 
  (347020319,2252619583988,1), (348875100,716721889276,0), (349345019,2839298311238,0), (350252219,3068246107238,1), (350932619,6380406113,1), (354448019,893553115613,0), 
  (354828600,488085163651,0), (358757219,1981055146613,1), (359988300,2014507493776,0), (360458219,2410332264113,1), (361138619,2582043111113,0), (362766600,2338953894901,0), 
  (363463319,3168721838363,0), (363860219,35309950988,0), (366735600,30811712401,1), (371231219,1895510793488,0), (373879800,403162951276,1), (375070500,1004150915776,1), 
  (376334219,3183342145988,1), (377848800,1328597316901,0), (378642600,2807114809276,0), (380627100,1653043718026,0), (384442319,1995986524613,1), (387844319,2854540759613,0), 
  (392931000,318240738901,1), (393797819,1123434122738,1), (395668919,1595638951988,0), (396503100,2121204632401,1), (396746219,1867514459738,0), (399678300,1568121505651,0), 
  (402456600,1892567906776,1), (404003819,465520279613,0), (404514119,594303414863,1), (408426419,1581640785113,0), (408936719,1710423920363,1), (410791500,2865907110151,0), 
  (412622219,2640524341613,1), (413172900,834306491026,1), (413529419,2869472137613,0), (413569800,3190353511276,1), (413966700,2312823983401,0), (414039719,2998255272863,0), 
  (414209819,3041182984613,0), (414720119,3169966119863,1), (417044819,523068298988,1), (417441719,623232959738,0), (417725219,694779145988,0), (426270600,978021004276,0), 
  (427461300,1579008968776,0), (432224100,749384278651,0), (435399300,196301151901,0), (438023819,2583909533363,0), (440121719,3113351311613,1), (441425819,208887220238,0), 
  (443126819,638164337738,1), (445321800,893098791901,1), (447379319,1711357131488,0), (448893900,2696062685401,0), (449250419,2183561960738,0), (450327719,2455437468488,0), 
  (451275300,664462066276,1), (452069100,2142979558651,0), (453259800,2743967523151,0), (453332819,3213827042738,0), (459286319,1482720405863,0), (463182300,207188615026,1), 
  (465523319,3056736503363,0), (467151300,1132622980651,0), (467621219,352601733488,1), (467791319,395529445238,0), (467945100,2611140473026,0), (471023219,1211155968488,0), 
  (473898600,2382503747401,0), (479852100,2153867021776,0), (482233500,122266402651,0), (482930219,982519242863,1), (485011800,446712803776,0), (485408700,2802759824026,0), 
  (485805600,1925230296151,0), (485935319,1740908817113,1), (486162119,1798145766113,1), (486996300,2526218260651,1), (487790100,771159204901,1), (488033219,2270350595363,0), 
  (489677519,2685318475613,1), (491605319,3171832542113,1), (495007319,796810228988,0), (497712600,1467956844901,0), (502475400,638332154776,0), (502872300,2994379175026,1), 
  (503269200,2116849647151,1), (503909219,3043360477238,0), (504856800,1840308083776,0), (506063819,353534944613,0), (506914319,568173503363,0), (507764819,782812062113,0), 
  (509619600,1010683393651,1), (511166819,1641366297113,0), (512867819,2070643414613,0), (514115219,2385446634113,0), (517954500,1984022597026,1), (519104819,411082963988,1), 
  (519785219,582793810988,0), (521129700,1430939470276,0), (521372819,983452453988,1), (523511100,2632915399276,0), (524207819,1698914316488,0), (524888219,1870625163488,0), 
  (525795419,2099572959488,0), (534624300,697124455651,0), (535815000,1298112420151,1), (539387100,3101076313651,0), (539516819,2328831825863,0), (539743619,2386068774863,1), 
  (541614719,2858273604113,1), (542562300,2547993186901,0), (543259019,39664936238,0), (545186819,526179002738,1), (547284719,1055620780988,1), (550289819,1814010355238,0), 
  (551294100,2643802862401,1), (552484800,11214278776,0), (552671219,2414998319738,0), (553675500,612202243276,1), (556453800,936648644401,1), (557247600,2415166136776,1), 
  (557490719,397706937863,1), (559232100,1261095045526,1), (560495819,1156096512113,0), (561346319,1370735070863,0), (564748319,2229289305863,0), (567696719,2973369642863,0), 
  (571536000,3159868614526,0), (573366719,1170716819738,1), (573917400,1128267995401,1), (574273919,1399664615738,1), (574314300,250738467526,1), (575464619,1700158597988,0), 
  (580057319,2859206815238,0), (582892319,341092129613,0), (587015100,1271982508651,0), (588675719,1800634329113,0), (589396500,2473958437651,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 1317538343599, [
  (3928619,1012637225762,1), (10943100,2208443897599,1), (11072819,1169416694762,0), (11469719,459554099012,1), (13778100,998380138849,0), (17026319,222207402887,1), 
  (21149100,1732506223849,1), (21789119,1404585898262,1), (23984100,522442465099,1), (26551919,2586964393637,0), (29330219,851502771512,1), (30277800,2492451149974,0), 
  (34886819,614156075387,0), (37268219,2822133597137,1), (38272500,1149560341099,1), (39293100,3042112502599,0), (39649619,1796534570762,1), (40840319,2900523331637,0), 
  (41504400,675489089599,0), (44396100,2804143665724,0), (47004300,1173512759974,1), (47287800,1699221693724,1), (49499100,2566174828849,1), (51086700,2276568309724,1), 
  (51159719,611978582762,0), (56189700,2038599472849,0), (57907019,1478620647512,0), (58854600,513110353849,1), (61916400,2957190290224,1), (62256600,354464462599,0), 
  (64654319,2345262712262,0), (67035719,1319663685887,1), (67359600,116495625724,1), (67416300,221637412474,1), (67983300,1273055279974,1), (69020219,1003927255262,0), 
  (71442000,1219551175474,1), (72802800,509377509349,0), (76561319,450844128512,1), (79776900,507511087099,1), (80530319,3052947815387,1), (81648000,743613501724,0), 
  (82668600,2636165663224,1), (86880719,1395875927762,1), (88468319,1790002092887,1), (90849719,764403066512,0), (92874600,2160227989474,0), (93498300,83211095599,0), 
  (93628019,2262517992512,0), (94421819,842792801012,1), (96276600,2001582098224,1), (97127100,345132351349,0), (98390819,211319939762,1), (100375319,3129160057262,1), 
  (104668200,1394683796599,0), (104741219,1787824600262,1), (107163000,2787345865474,1), (107333100,3102771225724,1), (108710219,1156351739012,0), (111091619,130752712637,0), 
  (112266000,2549377028599,0), (112282319,1234741473512,0), (115497900,2075305777099,1), (118235819,287532181637,1), (118632719,2811246134012,0), (119580300,3178361326849,1), 
  (120617219,2495509703387,1), (122601719,2179773272762,1), (124189319,2573899437887,1), (125080200,442808449099,1), (126570719,1548300411512,1), (131147100,1992249986974,1), 
  (132848100,1912927041349,1), (136096319,679480854137,0), (136493219,3203194806512,1), (137440800,728682123724,0), (138518100,2726376071974,0), (141976800,2672871967474,1), 
  (142543800,490713286849,1), (144431219,1940249084012,0), (144755100,1357666421974,1), (146812619,914650057637,0), (147079800,2434903130599,0), (148003319,2018638818512,0), 
  (149858100,1119697585099,1), (150708600,2696824386349,1), (153956819,1071429526637,1), (154450800,3169029215599,0), (159270300,2405351444974,1), (159553800,2931060378724,1), 
  (162291719,2332197756512,1), (162615600,2141563766974,0), (164673119,1306598730137,0), (168058800,2534445650599,0), (169419600,1824271984474,1), (171687600,2796366906349,1), 
  (171817319,1463378199137,0), (176183219,122042742137,1), (179965800,1979185031224,1), (181893600,2320429232599,0), (185352300,2266925128099,1), (187296419,2880925898012,0), 
  (193914000,1975452186724,0), (194043719,513991414637,1), (197542800,2237373442474,0), (198336600,475781908849,0), (199017000,1737483349849,0), (200791019,1380633479387,0), 
  (201584819,3194484836012,0), (202248900,1263412098349,0), (205553819,2563011974762,0), (207538319,2247275544137,0), (210243600,3154097837599,0), (211434300,2128498811224,0), 
  (211904219,905940087137,1), (213491819,1300066252262,0), (214326000,1023576839224,1), (215970300,839112106849,1), (216537300,1890529974349,1), (216934200,2626522481599,1), 
  (218254619,2482444747637,0), (219599100,1101033362599,1), (223001100,942387471349,0), (223017419,431246694887,0), (223057800,1047529258099,1), (223414319,2954960647262,1), 
  (228727800,1860978288724,0), (232186500,1807474184224,1), (233547300,1097300518099,0), (233733719,666415898387,1), (236115119,2874393420137,0), (236512019,2164530824387,1), 
  (240578100,1200575882599,0), (240877919,823195367387,1), (241274819,113332771637,1), (243413100,3224088671974,1), (249139800,909102941224,1), (251594219,1058364570887,1), 
  (253619100,2748150998224,1), (253975619,32765544512,1), (254242800,671134104349,0), (254372519,2556479496887,1), (257871600,933055360099,1), (260309700,2220575642224,1), 
  (261119819,189545013512,0), (263501219,2397522535262,0), (265412700,1982606805349,0), (265485719,2081786104637,0), (267907500,141692326099,1), (268644600,1508535553849,1), 
  (269454719,1450313243387,1), (269778600,377794740724,0), (271836119,424714217012,0), (272103300,1455031449349,1), (272233019,2948428169387,0), (278980319,581493686012,1), 
  (280324800,532707787474,1), (285768000,925589671099,0), (285824700,1030731457849,1), (291891600,2580172995724,0), (292515300,503156101849,1), (293592600,2500850050099,0), 
  (294159600,318691369474,0), (294459419,1999041384887,1), (294856319,1289178789137,0), (297237719,263579762762,0), (299222219,3181419880262,1), (301206719,2865683449637,0), 
  (302721300,27218428099,0), (303288300,1078636295599,1), (305175719,2234210588387,0), (308747819,2312600322887,1), (309411900,2733219620224,0), (310602600,1707620593849,1), 
  (311283000,2969322034849,1), (312303600,1628297648224,0), (312319919,2390990057387,0), (312716819,1681127461637,0), (314911800,3231243290599,0), (315195300,523375676224,0), 
  (317406600,1390328811349,0), (320014800,2993274453724,1), (323360100,2729486775724,1), (323700300,126760948099,1), (326608319,2704548995387,1), (326762100,2570840884474,0), 
  (330164100,2412194993224,1), (330180419,2782938729887,1), (330577319,2073076134137,0), (332432100,150713366974,1), (332561819,1757339703512,1), (332958719,1047477107762,0), 
  (334943219,731740677137,1), (335267100,2174226156349,0), (335890800,97209262474,1), (336927719,416004246512,0), (338515319,810130411637,1), (343278119,1992508907012,0), 
  (348437819,2465024806637,1), (349555500,2801344032349,0), (350422319,2149288376012,1), (354658500,2563375195474,0), (360782100,984381971974,1), (361535519,1674594983762,0), 
  (366298319,2856973479137,0), (372178800,2716421819974,0), (372575700,218837779099,1), (372648719,1199901591512,1), (375070500,1611499847974,0), (375240600,1926925208224,0), 
  (375807600,2978343075724,0), (376617719,568428730262,0), (376714800,1427035115599,0), (378999119,2776406252012,0), (379266300,2924838971224,1), (379396019,2066543656262,0), 
  (380343600,1688956371349,0), (383745600,1530310480099,1), (383802300,1635452266849,1), (386143319,2933185721012,0), (386540219,2223323125262,0), (389472300,2448901297474,1), 
  (390509219,1591850264012,0), (392931000,2395397192974,1), (396859619,3168354924512,0), (401265900,1683357104599,1), (401322600,1788498891349,1), (402019319,407294276012,0), 
  (404157600,578435132599,1), (406385219,2299535367137,0), (408369719,1983798936512,1), (409957319,2377925101637,0), (410451300,2548443817474,1), (412338719,1352326075262,1), 
  (414720119,326727048887,0), (415910819,1430715809762,1), (418616100,1520978368849,1), (421054200,2808498650974,1), (421864319,483506517887,0), (422358300,1993183198099,0), 
  (426230219,2375747609012,0), (427177800,1229505427474,0), (427817819,2769873774137,1), (428652000,729615334849,1), (430523100,965717749474,0), (431883900,255544083349,1), 
  (432977519,8813125637,0), (439724819,875455190387,1), (440121719,165592594637,1), (441069300,1120630796224,1), (442106219,3083432712137,1), (444090719,2767696281512,1), 
  (445678319,3161822446637,0), (446569200,1618654466599,0), (448059719,2136223420262,0), (450441119,1110624393887,0), (450838019,400761798137,0), (452636100,3168096004474,0), 
  (455203919,2293002889262,1), (457585319,1267403862887,0), (461821500,799606169224,0), (464032800,1666559304349,1), (466244100,2533512439474,1), (466924500,561637332349,0), 
  (468698519,792710470637,1), (469492319,2606561827262,0), (473461319,1975088966012,0), (475445819,1659352535387,1), (475939800,1111298684974,1), (481399319,712143243512,1), 
  (483877800,2896842637474,1), (484104600,83833236349,1), (484444800,714683956849,0), (484841700,1450676464099,0), (486162119,1894521738887,1), (489547800,476715119974,1), 
  (490908600,3000118001974,1), (490924919,3076900234262,0), (493176600,738636375724,0), (493306319,2051301207887,1), (495671400,2131298444599,0), (496068300,2867290951849,1), 
  (496635300,685132271224,1), (504022619,2286470411387,1), (506841300,209194597474,1), (510300000,155690492974,0), (511166819,2443249880387,1), (511563719,1733387284637,1), 
  (513588600,3020337576349,1), (515532719,1101914423387,1), (517120319,1496040588512,0), (519031800,179642911849,0), (519501719,470441562137,1), (523073819,548831296637,0), 
  (526629600,1334336143849,1), (527042819,3150934983512,0), (528217200,1044729624724,1), (532923300,70768280599,1), (533393219,1493863095887,0), (535815000,2199422856724,1), 
  (536552100,332689536349,1), (537362219,862390234637,1), (537459300,2014958124349,1), (539046900,1725351605224,0), (540010800,279185431849,1), (541088100,2276879380099,1), 
  (544149900,1487382768349,0), (546887819,3227147225387,0), (549269219,2201548199012,0), (551253719,1885811768387,1), (552841319,2279937933512,1), (557604119,228739880762,1), 
  (558001019,2752453833137,1), (558794819,1332728641637,1), (562010400,2271280113349,1), (562067100,2376421900099,0), (562366919,1411118376137,0), (562763819,701255780387,0), 
  (566092800,140759114974,0), (567129719,2593496871512,0), (567170100,2138453063224,1), (570628800,2084948958724,1), (573407100,769743413224,1), (575464619,620688553262,0), 
  (575731800,1846980121849,0), (575861519,3144402505637,0), (576655319,1724677314137,1), (578510100,531774576349,1), (580624319,1093204452887,0), (582608819,777468022262,1), 
  (582819300,2055397273099,0), (585314100,214482793849,1), (586974719,2669709113387,1), (588562319,3063835278512,0), (589396500,1317538343599,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (14012165041875, 11745646014499, [
  (963900,10439461509874,1), (2003400,13701552842374,1), (2381400,8518601944249,1), (2511119,13785603720587,0), (3078119,13401431807462,0), (3928619,5819091416837,1), 
  (5103000,4830551578249,1), (5251619,9593411966837,1), (5346119,11864744154962,0), (5535119,2395243489337,1), (5953500,3678035838874,0), (6196619,4282403764337,0), 
  (6860700,2448685716874,1), (7484400,1603507507999,1), (8181119,9943884589337,0), (8656200,9357040294999,1), (8748119,9559712676212,0), (9031619,2361544198712,0), 
  (9128700,13387475453749,0), (9315119,9175540763087,0), (9601200,3405745570624,1), (9787619,6520036661837,0), (9882119,8791368849962,0), (11394119,3096188734337,1), 
  (12150119,7254681197462,1), (12433619,56512719962,0), (12587400,8700578113624,1), (13851119,6102165458087,1), (15460200,136914379999,0), (15705900,4474687069249,0), 
  (15724800,9119797288999,0), (16119119,4565477805587,0), (16310700,12996563682499,1), (16839900,2937999416749,1), (17860500,1554980529499,1), (18103619,10226958630587,1), 
  (18198119,12498290818712,1), (19013400,4663403096749,1), (19618200,13185279709999,1), (19993619,13617107267462,0), (20563200,7233984985624,0), (20808900,11571757674874,0), 
  (20827800,2204702852749,0), (21149100,11110751379124,0), (21505619,7921927151837,1), (21789119,723758674337,0), (23395619,11312075788712,0), (24246119,3729735398087,1), 
  (24813119,3345563484962,1), (26041619,4848551846837,0), (26138700,4349325708124,1), (26252100,4195656942874,0), (26514119,2193047745587,0), (26516700,13178539851874,1), 
  (28026119,10510032671837,1), (29160119,9741688845587,1), (30183300,3539194761499,0), (31714200,1464666430624,1), (31806119,3278164903712,0), (32319000,9986543043874,0), 
  (32375700,9909708661249,0), (32656619,9707989554962,0), (32715900,9448702365499,1), (32845619,238488889337,1), (33566400,8296186626124,0), (33979619,13482310104962,1), 
  (34983900,6375327060499,0), (35721000,5376480086374,1), (35964119,5131625888087,1), (36058619,7402958076212,1), (36817200,8561737036249,1), (38423700,11055484542499,1), 
  (39009600,920085894124,1), (40972619,13414911523712,1), (41126400,2722323956749,1), (42201119,905734843712,1), (42957119,5064227306837,0), (43051619,7335559494962,1), 
  (43262100,9169672239124,0), (44374619,11109880044962,1), (45036119,12997040319962,1), (45319619,5798871842462,1), (45603119,12612868406837,1), (46229400,9819394562374,1), 
  (46607400,4636443664249,0), (47020619,4646356103087,0), (47304119,11460352667462,0), (47457900,3483927924874,1), (49574700,5286165987499,1), (49666619,12194997203087,1), 
  (49855619,2725496537462,0), (50517119,4612656812462,1), (50706119,9155321188712,1), (51273119,8771149275587,1), (52844400,10196826617374,1), (52882200,5474882014999,0), 
  (54432000,8045463903874,1), (54545400,7891795138624,0), (55584900,11153886471124,0), (56189700,5663598042499,0), (57510119,4545258231212,0), (58077119,4161086318087,1), 
  (58266119,8703750694337,0), (58457700,2590222737499,1), (58927619,10590910969337,1), (58986900,6543823513624,1), (59116619,1121410303712,0), (59683619,737238390587,0), 
  (60345119,2624398665587,0), (60912119,2240226752462,0), (61065900,13068006178624,1), (61479119,1856054839337,0), (61762619,8670051403712,0), (62329619,8285879490587,1), 
  (62896619,7901707577462,0), (63239400,781244816749,0), (63747119,319367186837,1), (63936119,4862031563087,1), (64089900,13640894119249,1), (65034900,7689599394874,0), 
  (66168900,6152911742374,1), (67432619,4828332272462,1), (69133619,3675816533087,0), (69287400,1927020697999,1), (69892200,10448897311249,0), (70156800,5419615178374,0), 
  (70742700,9296381571874,1), (71442000,13019479200124,0), (72292500,11866963460749,0), (72405900,11713294695499,0), (73445400,963220986124,1), (74050200,9485097599374,1), 
  (74390400,9024091303624,0), (74409300,13669201523374,1), (75370619,13462090530587,0), (76318200,6411722294374,0), (76545000,6104384763874,0), (77395500,4951869024499,1), 
  (77544119,9654070689962,0), (77638619,11925402878087,0), (77827619,2455902212462,1), (78302700,3722518902499,1), (78926400,2877340693624,0), (80379119,7733211124337,1), 
  (81324119,2422202921837,1), (81607619,9236199486212,0), (81796619,13778863862462,1), (82836119,10739187848087,0), (83235600,11050092655999,0), (83875619,7699511833712,1), 
  (84029400,9974411299249,0), (84312900,9590239386124,1), (84936600,8745061177249,0), (85293119,13745164571837,1), (86902200,1410747565624,1), (87147900,5748520254874,0), 
  (87166800,10393630474624,1), (87561119,12208476919337,0), (87939119,7281640629962,1), (88565400,3827660689249,1), (89302500,2828813715124,0), (89545619,3857792702462,1), 
  (89640119,6129124890587,0), (91060200,446947853749,0), (91435619,7247941339337,0), (91683900,13613934686749,0), (92005200,8507818171249,0), (92250900,12845590860499,1), 
  (92947619,1552761223712,1), (93555000,11078400060124,0), (93800700,1404007707499,0), (95688119,11372734511837,0), (96163200,7544018459374,0), (96255119,10988562598712,0), 
  (96349619,13259894786837,0), (97108200,1592723734999,0), (97580700,5623158893749,1), (97956119,9836046859337,1), (98658000,4163305623874,0), (98903700,8501078313124,1), 
  (99090119,9067703033087,1), (99184619,11339035221212,1), (101039400,936261553624,0), (102797100,12566560734124,0), (103156200,2738499616249,1), (103437119,1451663351837,0), 
  (103761000,11260376229499,0), (103817700,11183541846874,0), (104157900,10722535551124,1), (104287619,7881488003087,0), (104762700,5232247122499,1), (104854619,7497316089962,0), 
  (105421619,7113144176837,1), (105877800,13062614292124,1), (106142400,8033332159249,0), (107500619,1033792148087,0), (108126900,5344128767374,1), (109201619,13893441450587,0), 
  (109674119,11237937349337,0), (109865700,12329317728124,1), (111658619,2887253132462,0), (112039200,42556366249,1), (113076119,8932905870587,1), (113116500,12594868138249,0), 
  (113173200,12518033755624,1), (113643119,8548733957462,1), (113796900,11672855546749,1), (113926619,1350565479962,0), (114704100,10443505424749,0), (114968700,5414223291874,1), 
  (115441200,9444658450624,0), (115911119,7012046304962,1), (115913700,13475093609374,0), (116761619,13441870956212,0), (117045119,6243702478712,1), (117671400,11093227747999,0), 
  (118616400,5141933023624,1), (118651619,2819854551212,1), (118746119,5091186739337,0), (121959119,12255655926212,0), (122148119,2786155260587,0), (122715119,2401983347462,1), 
  (123660119,11103140186837,0), (123738300,2871948807124,1), (124324200,6748715200624,1), (125874000,9319297089499,1), (127062119,8798108708087,0), (127404900,7244768758624,0), 
  (127534619,6142604606837,0), (128952119,12188257344962,0), (129708119,2334584766212,0), (129899700,3864055923124,0), (130275119,1950412853087,0), (130428900,7817656699249,1), 
  (130977000,2404202653249,1), (131125619,8380237504337,1), (131787119,10267397779337,0), (132507900,329674322374,1), (132564600,252839939749,1), (133204619,2300885475587,1), 
  (133960619,6459377938712,1), (134338619,1532541649337,0), (134622119,8346538213712,0), (135189119,7962366300587,0), (135286200,10576954615624,0), (135378119,12505030676837,1), 
  (135909900,9731776406749,1), (136417619,9465354662462,0), (137173619,13623847125587,1), (137457119,6425678648087,0), (137610900,7426744927999,0), (137894400,7042573014874,0), 
  (140729400,3200853883624,0), (140748300,7845964103374,1), (141334200,11722730496874,0), (141426119,3736475256212,1), (141520619,6007807444337,0), (142884000,281147343874,0), 
  (143127119,2583959516837,0), (144036900,3389569911124,0), (144641700,11911446524374,1), (145017119,5974108153712,0), (145265400,11066268315499,0), (145492200,10758930784999,1), 
  (145851300,930869667124,0), (146812619,7092924602462,1), (147987000,7378217949499,1), (148419119,3669076674962,0), (149080619,5556236949962,0), (149517900,5303689618624,1), 
  (149744700,4996352088124,1), (150689700,13057222405624,0), (151065119,11217717774962,0), (151275600,2921823757249,1), (151540200,11904706666249,1), (151821119,1364045196212,0), 
  (151915619,3635377384337,0), (152485200,5953411941874,1), (152541900,5876577559249,0), (152671619,7793869847462,0), (152766119,10065202035587,1), (155206800,2265361575874,1), 
  (155317619,1330345905587,0), (155471400,11248244484874,1), (155754900,10864072571749,0), (156378600,10018894362874,0), (156829619,9647330831837,1), (157018619,177830166212,0), 
  (157399200,8635875475624,1), (158344200,2684580751249,1), (159194700,1532065011874,1), (159723900,5485665787999,1), (160007400,5101493874874,1), (160744500,4102646900749,1), 
  (161082119,13772124004337,1), (163692900,107259004249,0), (164389619,9195760337462,0), (165242700,2677840893124,1), (166374119,845076120587,0), (166754700,9970367384374,1), 
  (167378400,9125189175499,1), (167508119,76732294337,1), (167980619,11433393234962,1), (168642119,13320553509962,0), (169136100,6743323314124,0), (169398119,3466880931212,1), 
  (169492619,5738213119337,1), (169776119,12552209683712,1), (170626619,4969869293087,0), (171630900,3362610478624,0), (172044119,11015522031212,0), (172233119,1546021365587,1), 
  (172481400,2210094739249,0), (173067300,6086861132749,1), (174690119,4551998089337,0), (175203000,12534209415124,0), (175540619,10981822740587,1), (175729619,1512322074962,1), 
  (176863619,743978248712,1), (177319800,324282435874,1), (177905700,4201048829374,1), (179568900,6617961952999,0), (179701200,11109403407499,0), (180643619,7524275522462,1), 
  (182533619,10914424159337,0), (183289619,1060751580587,0), (183481200,1316389551874,1), (183951119,2947911855587,1), (184010400,5269990327999,1), (184615200,13791866941249,0), 
  (184707119,7106404318712,1), (185085119,2179568029337,0), (185368619,8993564593712,1), (185935619,8609392680587,0), (186502619,8225220767462,1), (187353119,642880376837,1), 
  (187355700,736761753124,0), (188262900,13519576672999,0), (188867700,8029288244374,1), (189113400,12367060933624,0), (189491400,7184110035499,1), (189999119,8191521476837,0), 
  (190188119,12734185853087,1), (191192400,4879078556749,0), (191475900,4494906643624,1), (193590119,10429154374337,1), (194157119,10044982461212,0), (195007619,2462642070587,0), 
  (195766200,8022548386249,1), (196465500,11745646014499,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (14012165041875, 208424258528, [
  (526619,11319852490189,1), (756000,12171672430403,0), (1606500,9866640951653,1), (2268000,8073838690403,1), (3323819,12200077961314,1), (4819500,1158744254153,1), 
  (4914000,902629645403,0), (4949219,5326770645439,1), (5575500,13121992426028,0), (5950919,13310806580314,1), (8067719,1100879601064,0), (9072000,3645751902278,1), 
  (9166500,3389637293528,0), (9258419,13499522607814,1), (9261000,3133522684778,0), (9355500,2877408076028,1), (10052219,12423841251064,0), (10108919,12347006868439,0), 
  (10489500,13816197812903,0), (11812500,10230593290403,1), (12036719,9734637859189,1), (12474000,8437791029153,0), (12679319,13534569870064,1), (13324500,6132759550403,1), 
  (14361419,6584428171564,0), (14742000,2291040419153,1), (15025500,1522696592903,0), (15306419,633133447189,1), (16065000,12717600938528,1), (16156919,13492782749689,1), 
  (16726500,10924798677278,1), (16915500,10412569459778,1), (17101919,7541488025314,0), (17706719,2051199596689,0), (17860500,7851423372278,1), (18616500,5802506502278,1), 
  (19467000,3497475023528,0), (20128500,1704672762278,1), (21581219,1471571797939,1), (21789119,10531289089564,0), (22015919,10223951559064,1), (22526219,9532442115439,0), 
  (22680000,8801743367903,0), (22960919,4272656834689,1), (23530500,6496711889153,1), (23811419,3120141095314,0), (24664500,3423336584153,1), (26271000,13081553277278,0), 
  (26438519,4230869714314,1), (26892119,3616194653314,1), (26932500,11288751016028,0), (27027000,11032636407278,0), (27121500,10776521798528,1), (27742619,2463678913939,1), 
  (27783000,8983719537278,1), (27972000,8471490319778,0), (28139519,1925838235564,0), (29859419,4265916976564,1), (30334500,2068625101028,1), (31314719,11635277850439,1), 
  (31371419,11558443467814,0), (32035500,11470727185403,1), (32602500,9934039532903,1), (32886000,9165695706653,1), (33169500,8397351880403,0), (34338719,12208165791064,0), 
  (35437500,2250601270403,1), (35721000,1482257444153,0), (36417719,4720183414189,0), (37327500,11140474137278,1), (38839500,7042640397278,1), (39649619,340623604564,1), 
  (39690000,4737608918528,1), (39819719,110120456689,1), (40540500,2432577439778,0), (41520719,11817254019814,1), (41674500,13371367176653,0), (41804219,11433082106689,1), 
  (42522419,5789124912814,1), (42525000,11066335697903,1), (43375500,8761304219153,0), (44317919,12697479490939,1), (44639219,7591362975439,0), (44887500,4663470479153,1), 
  (45643500,2614553609153,1), (46000019,5747337792439,1), (46210500,1077865956653,1), (47946719,7780079002939,0), (48097919,2904465635314,0), (48195000,9711624214778,1), 
  (49175219,1444612365439,0), (49231919,1367777982814,1), (49896000,5101561257278,1), (50746500,2796529778528,1), (51786000,13991434124153,1), (51972419,2324837836564,1), 
  (52447500,12198631862903,1), (52542000,11942517254153,0), (52636500,11686402645403,0), (52652819,1402825245064,1), (52731000,11430288036653,1), (53427719,9694198710439,1), 
  (53484419,9617364327814,0), (53581500,9125256557903,0), (54108119,8772186118939,0), (54337500,7076339687903,0), (55849500,2978505947903,1), (56451719,10267086651064,1), 
  (56905319,9652411590064,1), (57510119,4162123161439,0), (57907019,3624282483064,0), (59381219,1626588534814,0), (59535000,7002201248528,0), (59664719,1242416621689,0), 
  (60382919,9610624469689,1), (61236000,2392138291028,0), (62370000,13330928027903,0), (62653500,12562584201653,0), (63633719,9876174879814,0), (63693000,9745323505403,0), 
  (63917219,9492002966689,1), (67189500,269082981653,1), (67602719,4497768096064,0), (67942919,4036761800314,0), (69662819,6376840541314,0), (69738419,10945116378439,0), 
  (69741000,7366153587278,0), (70210919,963386495314,0), (70308000,5829465934778,0), (70402500,5573351326028,1), (70683419,4993821654064,0), (71288219,13515698267314,1), 
  (71442000,2756090629778,1), (71725500,1987746803528,0), (75540719,7753119570439,0), (75767519,7445782039939,1), (76221119,6831106978939,0), (76391219,6600603831064,0), 
  (76542419,1724990463439,0), (77392919,572474724064,0), (77395500,633035320403,1), (78057000,12852398101028,0), (78246000,12340168883528,0), (78718500,11059595839778,1), 
  (78907500,10547366622278,0), (79096500,10035137404778,1), (80608500,5937303664778,1), (80700419,761190751564,1), (81364500,3888386794778,0), (81645419,8822061069064,0), 
  (83478719,11008471044814,1), (83916000,10985457400403,0), (84199500,10217113574153,0), (85050000,7912082095403,0), (86751000,3302019137903,1), (87220919,5937401791564,1), 
  (87598919,754450893439,1), (87601500,996987659153,0), (87920219,9660499419814,1), (88168500,13472465048528,1), (88373819,9045824358814,1), (89302500,10399089743528,1), 
  (89586000,9630745917278,1), (92172719,3897920722939,0), (92421000,1947307654778,0), (92704500,1178963828528,1), (92796419,3052742514064,1), (93023219,2745404983564,1), 
  (93231119,11805122275189,0), (93401219,11574619127314,1), (93457919,11497784744689,0), (94081619,10652606535814,1), (94478519,10114765857439,0), (95102219,9269587648564,0), 
  (95256000,8276034434153,0), (95385719,8885415735439,0), (95728500,6995461390403,0), (96106500,5971002955403,0), (96579000,4690429911653,1), (96768000,4178200694153,0), 
  (97899419,10149813119689,1), (98091000,592596171653,0), (98334119,4890027838939,1), (99184619,3737512099564,1), (99505919,12643560625939,0), (99581519,3199671421189,0), 
  (101339219,817805559814,0), (102378719,4079896892314,0), (102756719,12909111036064,1), (102910500,1542916167278,0), (105084000,9664445207903,0), (106123500,6847184511653,1), 
  (106234319,12867323915689,1), (107163000,4029923815403,0), (107446500,3261579989153,0), (107859719,5994016599814,0), (110281500,9590306768528,1), (110565000,8821962942278,0), 
  (110656919,6874242070939,0), (110848500,8053619116028,1), (111091619,1614456790189,1), (112266000,4211899984778,1), (112339019,13936265414314,1), (112927500,2419097723528,1), 
  (112962719,13091087205439,0), (113589000,626295462278,1), (113778000,114066244778,1), (113964419,7062958098439,1), (113967000,13614002069153,1), (114628500,11821199807903,0), 
  (115344119,9864043135189,0), (116081219,8865196161064,1), (117215219,7328508508564,1), (117271919,7251674125939,1), (119388719,9053912188564,0), (119539919,4178298820939,0), 
  (119920500,11490946759778,1), (120447119,2948948698939,1), (120771000,9185915281028,0), (121184219,1950101724814,1), (122472000,4575852323528,0), (123244319,3829174170064,0), 
  (123322500,2270820844778,0), (123984000,478018583528,0), (125550119,10046019304564,0), (128347319,10926244775689,0), (128425500,2452797014153,0), (128709000,1684453187903,1), 
  (129748500,12879357533528,1), (130126500,11854899098528,1), (130788000,10062096837278,1), (130974419,12036973394689,1), (130977000,9549867619778,1), (131824919,10884457655314,1), 
  (133091219,13839211457314,0), (133812000,1866429357278,1), (133941719,12686695717939,0), (134905619,11380511213314,0), (135132419,11073173682814,0), (135359219,10765836152314,1), 
  (137400419,7999798377814,0), (137702819,12260736684439,0), (139384919,5310594985939,0), (139765500,13755539089778,1), (140805000,10938278393528,1), (141501719,7112833048564,1), 
  (146286000,10095796127903,0), (146604719,197738612314,0), (146982719,9026952756064,1), (147663119,8104940164564,1), (147798000,5997962387903,1), (147833219,7874437016689,1), 
  (147984419,2998823649064,1), (147987000,5485733170403,0), (148459500,4205160126653,1), (148648500,3692930909153,0), (148837500,3180701691653,1), (150349500,13095032993528,1), 
  (151672500,9509428471028,0), (152142419,2035023937189,1), (152766119,1189845728314,1), (153087419,10095894254689,0), (153219719,575170667314,1), (153373500,4899365513528,1), 
  (153657000,4131021687278,1), (154882919,2992083790939,1), (154920719,12282304230439,0), (155563319,2070071199439,0), (155641500,12764779945403,1), (155960219,1532230521064,0), 
  (157245419,9132094542814,0), (157626000,7386373161653,1), (158190419,3180799818439,1), (158662919,7211234977189,1), (158665500,4569112465403,0), (159362219,10934332605439,1), 
  (159815819,10319657544439,0), (159985919,10089154396564,0), (160817519,4291528437439,1), (161028000,12178412288528,1), (161441219,3446350228564,0), (162729000,7568349331028,0), 
  (163614719,5171753908564,1), (164146500,3726630199778,0), (164238419,4326575699689,1), (164465219,4019238169189,0), (164673119,13078955460814,0), (164713500,2189942547278,0), 
  (164899919,12771617930314,0), (165410219,12080108486689,0), (165469500,141025677278,1), (165844919,6820323205939,1), (165920519,11388599043064,1), (166320000,11848159240403,0), 
  (166509000,11335930022903,1), (166544219,10543420834189,1), (166698000,10823700805403,0), (167359500,9030898544153,1), (168021000,7238096282903,1), (169155000,4164720977903,0), 
  (169662719,6317529789814,1), (169776119,6163861024564,1), (169816500,2371918716653,1), (170856000,13566823062278,1), (170947919,13917393811564,0), (171234000,12542364627278,1), 
  (171517500,11774020801028,1), (172557000,8956760104778,0), (172781219,2091638745439,0), (173121419,1630632449689,0), (173218500,7163957843528,0), (173820719,5353730077939,1), 
  (174255419,93944797189,1), (174765719,13414600395439,0), (175486500,1017207233528,0), (176050919,7002299375314,1), (176523419,11032734534064,0), (176526000,12212111579153,0), 
  (176995919,1051004650939,0), (177660000,9138736274153,0), (178678019,8113027994314,0), (179301719,7267849785439,0), (182007000,11369629313528,1), (182290500,10601285487278,1), 
  (182533619,2888289975814,1), (182574000,9832941661028,0), (182930519,2350449297439,1), (183330000,7784024791028,1), (183519000,7271795573528,1), (184180500,5478993312278,1), 
  (184275000,5222878703528,0), (184369500,4966764094778,1), (184404719,352755349189,0), (184688219,13980748477939,1), (185406419,8336791284064,0), (187015500,11807720091653,0), 
  (187523219,10139029346689,0), (187677000,10014917830403,0), (188716500,7197657134153,0), (188940719,8218169781064,0), (189094500,6173198699153,1), (190417500,2587594176653,1), 
  (190981919,5452132006564,1), (192059219,3992278736689,1), (192626219,3223934910439,1), (192780000,10196893999778,1), (194686319,5103007355689,0), (196182000,976768084778,0), 
  (196368419,12165030699064,1), (196465500,208424258528,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (25221897075375, 1217061651037, [
  (1275059,10058944460681,1), (1598940,6096449339212,0), (3061800,7877389450162,1), (4234799,15379927653206,1), (4592700,23818501887412,0), (5187359,5206246610681,1), 
  (5919480,22500994421137,0), (6021540,18519355835212,0), (7296599,6099143015081,1), (7382340,24281934532087,1), (9899820,18548472022312,1), (11310959,11866574409806,1), 
  (11430720,9267687384187,0), (12399599,7445766668456,0), (14644919,14091536374031,0), (15615180,22573784888887,1), (17146080,13293000250762,1), (17604659,19412519566556,0), 
  (18523199,14106094467581,0), (19543799,19419798613331,0), (20207880,19953328049887,0), (20666459,10131734928431,1), (22095299,7482161902331,0), (22147020,19967886143437,1), 
  (22503539,24740781805856,0), (23558159,25187230008056,0), (24816899,21652039624331,0), (28508760,7183453657612,1), (29953919,18131407334156,0), (30940499,3090470348081,1), 
  (31026240,1449991147837,1), (32557140,17391103585087,1), (32811599,12832261281956,1), (33219839,4868984110106,0), (33747840,12975148541587,1), (34104359,4429814954681,0), 
  (34274459,5315432312306,0), (35278740,3694363903462,0), (35346780,17854536229762,0), (36281639,20810096547356,1), (36741600,5475304014412,1), (37166159,20370927391931,1), 
  (37336259,21256544749556,0), (38068380,4157796548137,1), (38272500,21416416451662,1), (39803400,12135631813537,1), (41486699,7554952370081,0), (42507299,12868656515831,1), 
  (42593040,12599064458212,1), (42865200,18795959612662,1), (44123940,3318279820087,0), (45110520,6865601948437,0), (46691759,19521705268181,0), (48630899,19528984314956,0), 
  (49583459,9355303272431,1), (49805280,263506523512,0), (50638079,9801751474631,0), (50842199,5820112888706,1), (53887680,17551242614137,0), (53903999,21761225325956,0), 
  (54244199,23532460041206,1), (55979219,2299480598531,0), (56949480,24211570413262,1), (57237959,23986187290181,0), (58480380,14930785775137,0), (59041019,18240593035781,0), 
  (60878099,7627742837831,0), (62000759,23561576228306,1), (62306939,4978169811731,0), (63175140,8328690350212,0), (65062559,14280791590181,0), (66236940,14989018149337,0), 
  (67495680,24733235432137,1), (68532599,22258626855581,1), (69212999,579199210706,0), (70217280,11036495750512,0), (70319340,7054857164587,0), (70489440,17233390904962,1), 
  (73551240,23893718704087,0), (74741940,19477763660587,1), (74809980,8416038911512,0), (75608759,18745273612181,1), (75728520,23025085788937,1), (75778859,19630890969806,1), 
  (76272840,10196979022462,0), (76663379,19191721814381,0), (77973840,11094728124712,0), (78942719,20970235576406,1), (82991099,21870411027581,1), (86036580,24429941816512,1), 
  (89098380,5868372540262,1), (90629280,21809484977512,1), (92278559,4648186357931,0), (93026999,23678040976706,0), (94337460,11660067424237,1), (95238299,9969169550456,1), 
  (95868360,2379282786112,0), (96446700,21853159258162,1), (97721759,7766044726556,0), (98113680,15670822197262,0), (98385840,21867717351712,1), (98572259,12194131514681,0), 
  (99626879,12640579716881,0), (99644580,6390037559137,0), (100375319,6448537260281,1), (100579439,2466898674356,0), (101634059,2913346876556,1), (102638340,24112090107337,1), 
  (102978540,19247260512712,1), (104237280,3769580720137,0), (104509440,9966475874587,1), (105700140,5550520831087,1), (105784499,14433651572456,1), (107163000,7331460942037,1), 
  (107587559,8688057318056,0), (108421740,17075678224837,0), (108761940,12210848630212,1), (110122740,17973427327087,1), (111091619,11798636639906,0), (112061880,17987985420637,0), 
  (114103080,14020904928262,0), (114935879,16680450677006,0), (115990499,17126898879206,1), (118541999,5189262168206,1), (118950239,22447882071731,0), (121247280,12747071742637,0), 
  (122778180,3466287104512,1), (123338819,25119292238156,1), (125601840,11009805912337,0), (126196499,19820146185956,0), (126400619,15838507600031,0), (128595600,3509961385162,0), 
  (129360359,21159490792556,0), (129870659,23816342865431,1), (130551059,2136915220556,0), (130721159,3022532578181,0), (133324380,3987952123387,1), (134004780,19480190009512,0), 
  (135127440,904062639712,1), (135535680,10199405371387,0), (136386180,10648279922512,1), (138953999,10575756781706,1), (140910840,19089547832587,1), (142271640,24852126529462,0), 
  (144022979,16789636378631,1), (144210780,24866684623012,1), (145077599,17236084580831,0), (146030159,7062403538306,0), (146149920,24881242716562,0), (149364119,9287365502531,1), 
  (150350699,19468325591831,0), (150690899,21239560307081,1), (150742620,22260785877562,1), (152511660,12096810230737,1), (154262999,14615627741831,0), (157324799,5334843103706,0), 
  (157750740,17888505114712,0), (158090940,13023675520087,1), (160540380,18351937759387,1), (160744500,10388660587537,1), (161509259,11987891856056,0), (162343440,15268048275712,1), 
  (163874340,5987263637587,0), (164673119,13327236462656,1), (164979299,19965727121456,0), (165659699,23508196551956,0), (166153680,1136992136512,0), (166595940,17512421031337,1), 
  (166868100,23709316185787,1), (167276340,7782761842087,0), (167684580,17078104573762,1), (168041099,10684942483331,1), (168126840,8231636393212,0), (168807240,23723874279337,0), 
  (171102899,1404157845206,1), (171596880,24187306924012,0), (174062639,6725141037731,1), (174828780,15804271388137,1), (175389419,18677335842281,1), (179267699,18691893935831,1), 
  (180288299,24005598081581,1), (180952380,3903029911012,0), (181410959,14717534396681,0), (182891520,3917588004562,0), (185663459,11636071261931,1), (186411899,5444028805331,0), 
  (189253260,16355052594112,1), (189899640,24767204317087,1), (190239840,19902374722462,1), (190784160,7074267955987,1), (191684999,7676269816331,1), (193556099,17418060750206,0), 
  (194168459,5473144992431,0), (194560380,11085022729012,1), (195018959,9901231780556,0), (196023240,12865962839962,1), (196073579,10347679982756,1), (196822019,4155637526156,1), 
  (197128199,10794128184956,0), (197486100,14646902950912,1), (197910659,24956726860181,1), (198080759,620447142431,1), (199017000,5366118312787,0), (199085040,19526290639087,1), 
  (199833480,23956803776137,1), (200547900,21307230750037,1), (202231199,12140751838331,0), (203609700,2745661473787,0), (203745780,5844109051012,1), (205292999,2859967200206,0), 
  (207436259,24107504736431,1), (207538319,9505736905781,0), (208320779,23668335581006,1), (210039480,4121401314262,0), (210498059,14826720098306,0), (211382579,14387550942881,1), 
  (214632180,1500944475262,0), (214648499,1125127718831,0), (214988699,2896362434081,1), (216451559,20601430539806,0), (216723719,6885280066781,1), (217982459,3350089683056,1), 
  (219785519,22826392504031,1), (221402160,23233751796487,1), (222643199,17527246451831,0), (222745259,2925478621181,0), (222933060,13952967158362,0), (224463960,4672182520237,1), 
  (225450540,8219504648587,1), (225704999,8246461813706,0), (226641240,3803549605087,0), (228172140,19744662042337,1), (228240180,8682937293262,1), (229957499,5164998678956,1), 
  (230059559,15785127923681,0), (230961780,20208094687012,0), (231063840,16226456101087,1), (232338899,17563641685706,0), (232492680,10927310048887,1), (232696800,2964032877037,1), 
  (234295740,7843420565212,0), (234380099,2969152901831,1), (235554480,17587637848012,1), (235758600,9624360676162,0), (236353259,23331073080431,1), (236473020,6974787650062,1), 
  (236523359,24216690438056,0), (237407879,23777521282631,1), (238360439,13603840240106,0), (242476859,4769503804181,1), (242698680,16313804662387,0), (243157259,8311973234681,1), 
  (246781080,8379643677637,1), (246797399,17175425857706,1), (250131359,19400387821931,1), (251373780,5759186838637,0), (253771499,3041943369581,0), (254281799,5698795442456,0), 
  (254792099,8355647515331,1), (254894159,18975776760056,1), (255081960,20831666360737,1), (256612860,11550881722612,0), (257191200,5802861119287,0), (257599440,15098203850962,0), 
  (258858180,24842421133762,0), (259130340,5817419212837,1), (262600380,21773089743637,1), (263110680,1864896814012,1), (264641580,17806009251262,1), (264981780,12941179656637,0), 
  (266444640,14722119767587,1), (267635340,10306164724087,0), (267703380,24466337050387,0), (268332059,13273856786306,1), (268774319,443323670906,0), (269506440,21382447566712,0), 
  (270152820,4572702214312,1), (271275480,11218471919887,1), (271836119,16384436108156,1), (272228040,7685707885087,1), (274745520,1952245375312,1), (274847580,23192503864762,1), 
  (275306159,24362271373556,0), (275714399,16398994201706,1), (276734999,21712698347456,1), (277857659,12424634662556,0), (282008099,23944939358456,1), (282110159,9343171527806,0), 
  (283522680,12637886041012,0), (287145119,20424307068281,0), (287553359,12461029896431,0), (288131699,5383370082206,0), (289340100,12681560321662,0), (290411039,7161883844231,0), 
  (290615159,3180245258306,0), (292520279,8054780248631,1), (293268719,1862737792031,0), (294068880,13159551059887,0), (296280180,19371004307887,1), (297130680,19819878859012,0), 
  (297402840,794876938087,0), (298593540,21600818969962,0), (298677899,9847852104206,1), (299852280,6123139177387,0), (301485240,18082613028712,0), (303016140,8801828390587,0), 
  (303424380,18097171122262,0), (304376940,14564407087462,1), (304767479,21375435846881,1), (305822099,21821884049081,1), (306486180,24757498921387,0), (306774659,11648203006556,1), 
  (306894420,8830944577687,1), (306944759,12533820364181,0), (306996480,4849305991762,0), (308033399,8113012622831,1), (311843639,17862082603481,1), (312898259,18308530805681,0), 
  (313170419,4592380332656,0), (313256160,21268409167237,0), (314429159,1057189948931,0), (315671580,19516585243387,1), (318069299,9920642571956,1), (319089899,15234346717706,1), 
  (319191959,632578887056,0), (319958100,3619147086787,0), (321489000,19560259524037,0), (322151699,5953562079581,0), (322559939,23212181983106,0), (323444459,22773012827681,0), 
  (326898180,10308591073012,1), (327340440,1462122892462,1), (328020840,16954360778587,0), (331847399,5989957313456,1), (332341380,8137008785137,1), (332970059,21923790703931,1), 
  (333854579,21484621548506,0), (334807139,11310940505981,0), (335165040,15680527592962,1), (335573280,24975870324637,1), (336133919,23263135310531,0), (336916379,12203836910381,1), 
  (338635080,6414301048387,1), (338923559,2476604070056,1), (339603959,6019073500556,0), (340012199,23277693404081,0), (341696880,13074628847512,1), (345405060,2925211294237,1), 
  (347156399,10029828273581,1), (349469759,6941086092056,0), (350218199,749043635456,1), (350644140,8716906178212,0), (350728499,3405895708331,0), (350984340,3852076583587,1), 
  (353433780,9180338822887,0), (353637900,1217061651037,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (42036495125625, 41080599113933, [
  (1377119,22549477840579,0), (2041200,28451452959308,1), (2211300,16889900331683,0), (2891700,12680184946808,0), (3572100,8470469561933,0), (3928619,40929070947454,0), 
  (4082400,15822306804683,1), (5783400,26316265905308,1), (6480119,17272168928704,0), (7654500,25248672378308,1), (9865800,1057973596058,0), (14134619,30374453123704,1), 
  (17350200,38824094613683,1), (19237619,25097144211829,0), (19391400,26194948459058,1), (21092400,36688907559683,0), (21789119,1440242193079,0), (22963500,35621314032683,0), 
  (24340619,19819835299954,0), (25855200,7220899865558,1), (26892119,38199428406829,1), (28746900,20856980824058,0), (31995119,32922119494954,1), (32659200,7160241142433,0), 
  (34546619,9265217476204,1), (42014700,1822273507433,0), (42201119,22367501671204,0), (47968200,17532882796808,0), (48138300,5971330169183,1), (48818700,1761614784308,1), 
  (49855619,35469785866204,0), (52407119,11812883847454,0), (53071200,6978264973058,0), (54958619,30192476954329,1), (56473200,27966183174308,0), (57510119,6535574935579,0), 
  (60061619,24915168042454,0), (63447300,16343971823558,1), (65164619,19637859130579,0), (72819119,32740143325579,0), (72972900,41480946686558,0), (77922119,27462834413704,0), 
  (80473619,3805932394954,0), (85576619,40565118608704,0), (93895200,6614312634308,0), (95782619,30010500784954,0), (103437119,1076289854329,1), (109204200,16986954288683,0), 
  (110735100,39042466016933,0), (111091619,14178574049329,0), (116348400,35839685435933,1), (117028800,31629970051058,1), (118746119,27280858244329,1), (123849119,22003549332454,0), 
  (126400619,40383142439329,0), (126554400,14730449788433,0), (131503619,35105833527454,1), (132337800,42002611705433,0), (134055119,11448931508704,0), (141709619,24551215703704,1), 
  (152069400,3993855795308,1), (157018619,8719288968079,0), (160234200,37550261428058,1), (160744500,2865603545183,0), (162275400,24921115273433,0), (164486700,730416491183,0), 
  (164673119,21821573163079,0), (169776119,16544264251204,0), (171290700,669757768058,0), (174879119,11266955339329,1), (177430619,29646548446204,0), (177584400,35293756927808,1), 
  (178945200,26874326158058,1), (179795700,11103058145558,0), (179982119,5989646427454,0), (182533619,24369239534329,0), (183197700,32090976346808,1), (185238900,19461830192183,1), 
  (187636619,19091930622454,1), (192893400,3629903456558,0), (195291119,32194214817454,0), (197996400,35111780758433,1), (202945619,3260003886829,0), (205497119,21639596993704,1), 
  (205650900,19279854022808,1), (209563200,5583114341183,1), (210600119,16362288081829,0), (214326000,18151601772683,1), (215703119,11084979169954,1), (215856900,40207113500933,1), 
  (216367200,5522455618058,1), (217217700,31787682731183,0), (217898100,27577967346308,1), (218254619,29464572276829,0), (220109400,3387268564058,1), (220959900,29652495677183,1), 
  (221980500,2319675037058,0), (223357619,24187263364954,0), (224872200,15955755995558,1), (225722700,184487983058,0), (225909119,530361346204,1), (228460619,18909954453079,1), 
  (231165900,8543260029683,0), (232526700,123829259933,0), (233207100,37950609000683,1), (233563619,13632645541204,0), (233717400,3265951117808,0), (236115119,32012238648079,1), 
  (236779200,5340479448683,0), (238666619,8355336629329,0), (238820400,34747828419683,0), (240181200,26328397649933,0), (241218119,26734929736204,1), (246321119,21457620824329,0), 
  (246985200,26267738926808,1), (248872619,39837213931204,1), (251577900,8361283860308,0), (252598500,23064958345808,1), (253975619,34559905019329,1), (256527119,10903003000579,1), 
  (259078619,29282596107454,1), (259232400,34565852250308,0), (260253000,7233031610183,0), (264181619,24005287195579,1), (266036400,34505193527183,0), (266733119,348385176829,1), 
  (267907500,33437600000183,0), (269284619,18727978283704,1), (269438400,13456616602808,1), (270118800,9246901217933,0), (270799200,5037185833058,0), (271836119,37107571390579,1), 
  (271989900,8179307690933,1), (274387619,13450669371829,0), (274541400,2901998779058,1), (275562000,17605673264558,1), (278453700,31241754223058,1), (279134100,27032038838183,1), 
  (279304200,15470486210558,1), (279490619,8173360459954,1), (284593619,2896051548079,1), (284747400,23829258257183,0), (286108200,15409827487433,0), (287145119,21275644654954,0), 
  (290871000,27978314918933,1), (292248119,15998335743079,0), (293762700,41614395877433,0), (294799619,34377928849954,1), (299902619,29100619938079,0), (302454119,5443717919329,1), 
  (305159400,23647282087808,0), (308221200,25721810418683,0), (310108619,18546002114329,1), (311963400,23586623364683,1), (313834500,22519029837683,0), (315875700,9889883683058,1), 
  (316045800,40364826181058,0), (317576700,20383842783683,1), (317763119,31648286309329,0), (319617900,7754696629058,0), (323019900,28742614830308,0), (323530200,36094452073058,1), 
  (323700300,24532899445433,0), (325061100,16113468675683,1), (325417619,2714075378704,0), (325571400,23465305918433,0), (332885700,30756484438058,1), (333072119,15816359573704,1), 
  (335623619,34195952680579,1), (338175119,10539050661829,0), (338328900,39115256484683,1), (340726619,28918643768704,1), (340880400,33837947572808,1), (342581400,2295411547808,1), 
  (345829619,23641334856829,1), (346663800,19073614364183,1), (347344200,14863898979308,1), (348381119,42020927963704,0), (350235900,28499979937808,1), (353484119,36743619051829,0), 
  (353637900,7451403013433,1), (356035619,13086717033079,0), (361138619,7809408121204,0), (361802700,41007808646183,1), (369627300,13614329282933,1), (371344619,39291285423079,0), 
  (375070500,21973101329558,0), (376601400,1992117932183,1), (378999119,10357074492454,1), (384255900,28196686322183,0), (386653619,23459358687454,1), (391756619,18182049775579,1), 
  (391910400,12364759586558,0), (394308119,36561642882454,1), (394461900,7087450674683,0), (397523700,9161979005558,1), (399411119,31284333970579,0), (400245300,34359612591683,1), 
  (401962619,7627431951829,0), (403817400,1749483039683,1), (407219400,22737401240933,0), (409617119,20729716146829,0), (415384200,14257311748058,0), (416915100,36312823476308,0), 
  (417271619,33832000341829,0), (422374619,28554691429954,0), (428141700,29907262314308,0), (428652000,37259099557058,0), (430029119,41656975624954,0), (430182900,17278116159683,1), 
  (432580619,18000073606204,1), (437683619,12722764694329,1), (437837400,1446189424058,0), (438517800,39272969164808,1), (440235119,31102357801204,1), (445491900,27650757814058,0), 
  (447533100,15021611659433,1), (448043400,22373448902183,1), (451105200,24447977233058,0), (453146400,11818831078433,0), (455544119,15270431065579,1), (460800900,38023399468433,1), 
  (463198619,28372715260579,1), (465903900,27468781644683,1), (470853119,41474999455579,0), (472707900,27408122921558,0), (473404619,17818097436829,0), (475956119,36197690543704,0), 
  (478507619,12540788524954,0), (482233500,10508602658933,1), (483610619,7263479613079,1), (484274700,39915951629933,0), (485125200,24144683617433,1), (485805600,19934968232558,0), 
  (485975700,8373415604933,0), (486315900,27286805475308,0), (488016900,37780764575933,0), (489377700,29361333806183,0), (491265119,20365763808079,0), (493460100,4103041496933,1), 
  (493816619,38745356914954,1), (499073400,900260915933,1), (501284700,18746057259308,1), (504686700,39733975460558,0), (506727900,27104829305933,0), (509125619,22913430179329,0), 
  (514228619,17636121267454,0), (516780119,36015714374329,1), (519485400,718284746558,0), (521883119,30738405462454,1), (524434619,7081503443704,1), (526986119,25461096550579,0), 
  (527139900,26922853136558,0), (529537619,1804194531829,1), (531902700,39491340568058,1), (532089119,20183787638704,0), (533943900,26862194413433,1), (534640619,38563380745579,1), 
  (535815000,25794600886433,0), (537856200,13165454731808,1), (539387100,35220966460058,0), (539743619,33286071833704,1), (541598400,11030267677808,1), (542295119,9629169814954,0), 
  (546361200,23598755109308,0), (547041600,19389039724433,0), (547398119,4351860903079,1), (549949619,22731454009954,0), (552501119,41111047116829,0), (552654900,16186259143433,0), 
  (553165200,23538096386183,0), (554015700,7766828373683,1), (555052619,17454145098079,0), (555206400,10908950231558,1), (558778500,20335315805183,0), (561670200,33971396763683,0), 
  (562707119,30556429293079,1), (566433000,4503389069558,0), (567810119,25279120381204,0), (568474200,33910738040558,1), (570361619,1622218362454,0), (575464619,38381404576204,0), 
  (577829700,28572770405558,1), (578016119,14724502557454,1), (579870900,15943624250933,0), (580567619,33104095664329,0), (580721400,172356238433,1), (581742000,14876030723933,1), 
  (583783200,2246884569308,1), (584633700,28512111682433,0), (585484200,12740843669933,1), (585670619,27826786752454,0), (587525400,111697515308,1), (588222119,4169884733704,0), 
  (589396500,41080599113933,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (54970801318125, 1944428193766, [
  (340200,54567270321391,1), (1377119,35719557606608,0), (4779119,23979761654108,0), (9185400,48491132686516,1), (14515200,30030039141391,1), (16119119,39817909797233,1), 
  (19391400,33023158289641,0), (29710800,53419731708016,1), (31428119,41959629329108,0), (39916800,37951757311141,1), (40500119,10653506789108,0), (45927000,14794745385016,0), 
  (52407119,24535022273483,0), (54545400,46931114755891,0), (55809119,12795226320983,1), (56133000,54297572306266,0), (57510119,6925328344733,0), (60215400,26122062020266,1), 
  (60442200,42880356332641,0), (64314119,38416537757858,0), (68720400,22393883575891,1), (70081200,13002046813891,1), (70761600,8306128432891,0), (80967600,47808955354141,0), 
  (85843800,50802074502391,1), (85860119,19035298043483,1), (89829119,5338869432233,1), (92097119,52483140115358,1), (94932119,42699976821608,1), (96163200,16227846602641,1), 
  (106142400,38972379211516,0), (106272119,3567323646608,1), (112606200,49331955910141,0), (114647400,35244200767141,1), (116688600,21156445624141,0), (117612119,19405471789733,0), 
  (118179119,17448839130983,0), (120884400,28845483153391,0), (126554400,8036430417766,1), (127251119,41113517909108,0), (134055119,17633926004108,1), (136873800,28433003836141,0), 
  (143694119,39341972123483,0), (151065119,13905747559733,0), (153430200,42430859640766,1), (154467119,2165951607233,1), (156265200,4540932613891,1), (157869119,45396956972858,0), 
  (158873400,4863512592766,0), (161708400,21944386884016,0), (164106119,23873997726608,0), (166471200,44043759535141,0), (166811400,41695800344641,1), (168739200,46714298704516,1), 
  (171477119,53408574480983,0), (173745119,45582043845983,0), (177244200,42986120260141,1), (178848119,27972349917233,1), (187920119,51637028695358,0), (196992119,20330906155358,0), 
  (205497119,45952217592233,1), (207198119,40082319615983,1), (208899119,34212421639733,1), (213532200,30743945652016,0), (214326000,6941773768141,1), (215703119,10732829734733,0), 
  (218635200,50495359112641,0), (219105119,53963835100358,1), (223851600,51140519070391,1), (224208119,36354141171608,0), (228614400,18269090403391,1), (230445119,14831181925358,1), 
  (233377200,40368463054516,0), (240084119,36539228044733,0), (243583200,24900488657641,1), (245624400,10812733514641,0), (250857119,54334008846608,0), (255150000,40677498766,1), 
  (266733119,54519095719733,0), (269438400,11367994134016,1), (271836119,36909401790983,0), (273974400,16709072472766,0), (275238119,25169605838483,1), (284180400,1241098075891,0), 
  (295066800,36048006616141,0), (295650119,9701631441608,1), (300186119,49019371489733,1), (302454119,41192840854733,0), (311283000,52393821611266,0), (311623200,50045862420766,0), 
  (314361119,103555020983,0), (315592200,40976605637641,1), (321489000,36925847214391,1), (321732119,29638131775358,0), (321829200,34577888023891,1), (325798200,25508631240766,0), 
  (332505119,47432912577233,1), (335777400,48253163849641,0), (336004200,10040656843891,1), (340880400,13033775992141,1), (347247119,51531264767858,1), (348381119,47617999450358,1), 
  (351199800,33430349410516,0), (353484119,30008305521608,1), (357210000,10273337484391,0), (358587119,12398611592858,1), (361405800,17962375013641,0), (368793119,32150025053483,1), 
  (373896119,14540331124733,1), (377962200,31960230818266,1), (381704400,6132679722766,1), (381931200,22890974035141,0), (383535119,36248377244108,1), (388071119,20595315974108,1), 
  (390209400,2404501278391,1), (391570200,47983465834516,0), (392250600,43287547453516,1), (392607119,4942254704108,1), (393174119,2985622045358,0), (393741119,1028989386608,1), 
  (400415400,41907328199641,1), (402229800,11061278744266,1), (407916119,7083974235983,1), (411318119,50314979601608,1), (413586119,42488448966608,0), (414720119,38575183649108,1), 
  (416421119,32705285672858,1), (418786200,25059134548891,1), (423225119,9225693767858,0), (427631400,18982996914016,1), (427858200,35741291226391,1), (430029119,40716903180983,1), 
  (431827200,26672034443266,1), (436136400,15254818469641,0), (437837400,3515022517141,1), (438534119,11367413299733,1), (442373400,8856100855891,1), (444771119,44815255371608,1), 
  (458589600,25201915851016,0), (459950400,15810079089016,0), (460080119,46956974903483,0), (465183119,29347280974733,0), (468585119,17607485022233,1), (472651200,19770938173891,1), 
  (474579000,24789436533766,0), (474919200,22441477343266,1), (483197400,1955004586516,0), (485125200,6973502946391,1), (486162119,11922673919108,1), (489094200,52875047481391,1), 
  (493403400,41457831507766,0), (497372400,32388574724641,0), (498733200,22996737962641,0), (499413600,18300819581641,0), (501471119,14064393450983,1), (509976119,39685704887858,0), 
  (514495800,5825964333016,0), (521883119,53567220372233,1), (528687119,30087628467233,0), (530712000,22171779328141,0), (531392400,17475860947141,1), (534794400,48967070360266,0), 
  (535021200,10754563354516,0), (536058119,4651403903483,0), (540594119,43969143951608,1), (546264119,24402817364108,1), (550103400,53250509424016,1), (550800119,8749756094108,0), 
  (555903119,46110863483483,1), (562707119,22631271578483,1), (567113400,45794152535266,1), (567810119,5021577649733,1), (576639000,35022096519391,1), (583119119,7163297181608,1), 
  (586521119,50394302547233,1), (587525400,14858203741516,0), (588222119,44524404570983,0), (590927400,46349413154641,1), (591624119,32784608618483,1), (592758119,28871343300983,0), 
  (595463400,51690491493391,1), (597391200,1738188535141,0), (597861119,11261649372233,1), (600129119,3435118737233,1), (612036119,17316634221608,0), (613170119,13403368904108,0), 
  (616572119,1663572951608,0), (621675119,39024680340983,1), (622242119,37068047682233,1), (625644119,25328251729733,0), (627912119,17501721094733,1), (629046119,13588455777233,0), 
  (630747119,7718557800983,1), (632772000,32404439313766,0), (637081200,20987223340141,1), (637551119,39209767214108,0), (642654119,21600073285358,0), (642978000,16936464916891,1), 
  (644355119,15730175309108,0), (654561119,35481588769733,1), (657493200,45022075864516,1), (667812600,10447847964766,0), (682911119,47591558468483,0), (692080200,44519697208891,0), 
  (693684119,10415537952233,1), (700488119,41906747365358,0), (709560119,10600624825358,0), (711698400,37385920299016,1), (712832400,11235789224641,0), (713399400,25646124346516,1), 
  (714663119,47961732214733,0), (723945600,7830190759141,1), (731106119,46190186429108,0), (736209119,28580492500358,1), (739935000,7417711441891,1), (743013119,5100900595358,0), 
  (744244200,50971296786391,0), (745718400,22473206521516,1), (748213200,41902040003266,0), (750141000,46920538363141,0), (750481200,44572579172641,1), (754450200,35503322389516,1), 
  (759326400,38496441537766,0), (761157119,52430258151608,0), (762728400,15016849632766,1), (764656200,20035347992641,0), (765126119,38733829540358,0), (770229119,21124135611608,1), 
  (774975600,40431921411016,1), (775899119,1557809024108,1), (781569119,36962283754733,1), (785862000,20268028633141,1), (790057800,27957066162391,0), (790641119,5656161214733,0), 
  (794043119,48887166580358,0), (794140200,54752357194516,1), (796068000,4800054236266,1), (796408200,2452095045766,1), (797445119,37147370627858,0), (801851400,19855549315891,0), 
  (805950119,7797880746608,0), (806614200,41954921967016,0), (807651119,1927982770358,1), (810356400,16127370871516,1), (812187119,41245722818483,0), (815589119,29505926865983,1), 
  (818861400,12399192427141,1), (820562400,659396474641,1), (821259119,9939600278483,1), (826362119,47300707667858,0), (827496119,43387442350358,1), (829067400,51902019348391,0), 
  (830898119,31647646397858,1), (831108600,37814264205391,0), (836568119,12081319810358,1), (839970119,341523857858,1), (842238119,47485794540983,0), (843372119,43572529223483,1), 
  (846304200,6233155453891,0), (852881400,52457279967766,1), (856283400,28977688062766,1), (858681119,45714248755358,1), (860479200,36666725592016,0), (864788400,25249509618391,0), 
  (867186119,16364758874108,1), (867753119,14408126215358,0), (868887119,10494860897858,0), (871025400,18850792004641,0), (876695400,53012540587141,1), (886561200,39892525380766,1), 
  (887014800,18438312687391,1), (888602400,25804770237766,1), (893025000,50252102079391,1), (893835119,34344626549108,0), (897237119,22604830596608,0), (901206119,8908401985358,0), 
  (903571200,32436168492016,1), (908010119,40399611398483,1), (909014400,49839622762141,1), (912416400,26360030857141,0), (914814119,16920019493483,0), (916612200,34049068386391,0), 
  (918880200,36719607555766,1), (922055400,51452522656516,0), (922752119,44497963589108,0), (923886119,40584698271608,0), (926721119,30801534977858,0), (927158400,16233134799016,1), 
  (927385200,32991429111391,1), (928989119,22975004342858,1), (930123119,19061739025358,0), (943147800,15820655481766,1), (950535119,3593764628483,0), (953467200,36217228900141,0), 
  (959040119,29215076065358,1), (963446400,3990960190891,1), (964467000,51917883937516,1), (965844119,5735484160358,1), (969246119,48966489525983,1), (969910200,14350536889516,0), 
  (971951400,262781746516,1), (973992600,41145827921641,0), (978188400,48834865450891,1), (993724200,14905797508891,1), (995765400,818042365891,0), (996462119,10018923224108,0), 
  (1004967119,35640234660983,0), (1005291000,45016787668141,1), (1013569200,24530314911391,1), (1016874119,49521750145358,1), (1021977119,31912056216608,1), (1024115400,6714381324016,1), 
  (1028781119,8432464311608,1), (1034888400,5656742049016,1), (1037286119,34053775748483,0), (1050327119,44022025915358,0), (1061764200,40051171272016,1), (1065733200,30981914488891,0), 
  (1066203119,44207112788483,1), (1069702200,21912657705766,1), (1070739119,28554051518483,0), (1071306119,26597418859733,1), (1071630000,26931156065641,1), (1071873119,24640786200983,1), 
  (1075939200,15513940092016,1), (1082079119,44392199661608,1), (1083213119,40478934344108,1), (1084217400,49998268653391,0), (1085918400,38258472700891,0), (1086615119,28739138391608,1), 
  (1107351000,278646335641,1), (1111563119,52588904042858,0), (1115532119,38892475431608,0), (1122336119,15412883526608,1), (1128573119,48860725598483,0), (1131845400,51108789892141,0), 
  (1132072200,12896282886391,0), (1137078119,19511235717233,1), (1138212119,15597970399733,1), (1143882119,51002445130358,1), (1152370800,1066587595516,1), (1152954119,19696322590358,0), 
  (1159758119,51187532003483,0), (1164861119,33577838074733,1), (1171665119,10098246169733,1), (1172896200,5995186617016,1), (1174370400,32467897670266,1), (1176865200,51896731152016,1), 
  (1177772400,8988305765266,0), (1178793000,1944428193766,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (79402268570625, 47713194507604, [
  (340200,74730589787479,1), (680400,22345716496729,0), (1377119,15999358264202,1), (2381400,78030424325479,0), (3078119,43841712178577,1), (3402000,278073023854,1), 
  (3742200,27295468303729,0), (4779119,71684066092952,1), (5103000,55962780852604,0), (6463800,5227824830854,0), (6480119,20124151436702,0), (7484400,6877742099854,0), 
  (8181119,47966505351077,0), (8845200,35545054648729,0), (9185400,62562449928604,0), (9525600,10177576637854,0), (9882119,75808859265452,1), (10546200,11827493906854,1), 
  (10886400,38844889186729,0), (11583119,24248944609202,0), (11907000,40494806455729,0), (12247200,67512201735604,0), (12587400,15127328444854,1), (13284119,52091298523577,0), 
  (13948200,43794640993729,1), (14985119,531383867327,0), (15989400,47094475531729,1), (16686119,28373737781702,1), (17350200,75761788080604,1), (17690400,23376914789854,1), 
  (18387119,56216091696077,0), (19731600,26676749327854,1), (20088119,4656177039827,1), (21092400,55344061876729,1), (21432600,2959188585979,0), (21789119,32498530954202,0), 
  (22453200,4609105854979,0), (22793400,31626501134854,1), (23490119,60340884868577,0), (23814000,33276418403854,1), (24154200,60293813683729,0), (25191119,8780970212327,1), 
  (25855200,36576252941854,0), (26195400,63593648221729,1), (26892119,36623324126702,0), (27556200,12858692199979,1), (29597400,16158526737979,0), (30294119,12905763384827,1), 
  (31298400,71843234566729,0), (31995119,40748117299202,0), (32659200,21108278544979,0), (33339600,75143069104729,0), (33696119,68590471213577,1), (34700400,24408113082979,1), 
  (35397119,17030556557327,1), (36061200,53075425631854,1), (36401400,690552341104,1), (37098119,44872910471702,1), (37762200,29357864889979,0), (38799119,72715264386077,0), 
  (39463200,5640304148104,0), (40143600,59675094707854,1), (40500119,21155349729827,1), (40824000,34307616696979,0), (41504400,8940138686104,1), (42201119,48997703644202,0), 
  (42525000,10590055955104,0), (43205400,64624846514854,1), (43902119,76840057558577,0), (44226000,66274763783854,1), (44566200,13889890493104,0), (44906400,40907285772979,0), 
  (45246600,67924681052854,1), (45603119,25280142902327,0), (46267200,69574598321854,1), (46607400,17189725031104,0), (46947600,44207120310979,0), (47287800,71224515590854,1), 
  (47304119,53122496816702,0), (47628000,18839642300104,1), (48308400,72874432859854,1), (48988800,47506954848979,0), (49005119,1562582160452,0), (49669200,22139476838104,1), 
  (50009400,49156872117979,1), (50706119,29404936074827,0), (51710400,25439311376104,1), (52050600,52456706655979,1), (52407119,57247289989202,1), (54091800,55756541193979,0), 
  (54432000,3371667903229,0), (54772200,30389063183104,0), (55112400,57406458462979,0), (55809119,33529729247327,0), (57510119,61372083161702,1), (58174200,62356210269979,1), 
  (58514400,9971336979229,1), (58854600,36988732259104,1), (59211119,9812168505452,1), (59535000,11621254248229,0), (60912119,37654522419827,0), (61916400,41938484066104,0), 
  (64314119,13936961677952,1), (65318400,73905631152979,0), (66015119,41779315592327,1), (66679200,23170675131229,1), (67019400,50188070411104,0), (67716119,69621669506702,1), 
  (68380200,78855382959979,1), (69417119,18061754850452,1), (70081200,55137822218104,0), (70421400,2752948927354,1), (71118119,45904108764827,0), (72122400,58437656756104,0), 
  (72802800,33070178745229,0), (72819119,73746462679202,0), (74503800,9352618003354,0), (74520119,22186548022952,0), (75184200,63387408563104,0), (76221119,50028901937327,1), 
  (77225400,66687243101104,1), (77922119,77871255851702,0), (78586200,15952287079354,1), (79623119,26311341195452,1), (80287200,71636994908104,1), (80967600,46269516897229,1), 
  (81324119,54153695109827,1), (81988200,47919434166229,0), (82328400,74936829446104,1), (83008800,49569351435229,1), (83025119,2593780453577,0), (84029400,51219268704229,0), 
  (84709800,25851790693354,1), (84726119,30436134367952,0), (85390200,484312682479,1), (85730400,27501707962354,0), (86410800,2134229951479,1), (86427119,58278488282327,1), 
  (87091200,56169020511229,0), (87431400,3784147220479,0), (87771600,30801542500354,1), (88128119,6718573626077,1), (88452000,5434064489479,1), (89812800,34101377038354,1), 
  (89829119,34560927540452,0), (90153000,61118772318229,0), (90493200,8733899027479,1), (90833400,35751294307354,1), (91530119,62403281454827,0), (91854000,37401211576354,0), 
  (92194200,64418606856229,0), (92534400,12033733565479,1), (92874600,39051128845354,0), (93231119,10843366798577,1), (93555000,13683650834479,1), (93895200,40701046114354,1), 
  (94932119,38685720712952,1), (95256000,69368358663229,0), (95596200,16983485372479,0), (95936400,44000880652354,1), (96633119,66528074627327,0), (97297200,72668193201229,0), 
  (97637400,20283319910479,0), (98334119,14968159971077,1), (99338400,75968027739229,1), (100035119,42810513885452,0), (100699200,25233071717479,0), (101039400,52250466997354,1), 
  (102400200,1515510975604,0), (103437119,19092953143577,0), (104101200,57200218804354,1), (105138119,46935307057952,0), (105802200,33482658062479,0), (106142400,60500053342354,0), 
  (106839119,74777660972327,0), (107163000,62149970611354,0), (107843400,36782492600479,0), (108540119,23217746316077,1), (109204200,65449805149354,0), (110241119,51060100230452,1), 
  (110905200,41732244407479,0), (111942119,78902454144827,1), (112946400,45032078945479,1), (113643119,27342539488577,1), (115344119,55184893402952,0), (116008200,49981830752479,0), 
  (117709200,26264270010604,0), (118049400,53281665290479,1), (118746119,31467332661077,1), (119070000,54931582559479,0), (120430800,4196626537729,1), (120447119,59309686575452,1), 
  (121111200,58231417097479,1), (122131800,59881334366479,0), (122148119,7749771919202,1), (122812200,34513856355604,1), (123849119,35592125833577,1), (124853400,37813690893604,1), 
  (125550119,63434479747952,1), (127251119,11874565091702,1), (127575000,15746047420729,1), (127915200,42763442700604,1), (128255400,69780837980479,1), (128952119,39716919006077,0), 
  (129616200,19045881958729,0), (129956400,46063277238604,1), (130636800,20695799227729,1), (130653119,67559272920452,0), (130977000,47713194507604,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (126109485376875, 56103533620252, [
  (5273100,89684202742252,1), (5459519,37634967136826,0), (6633900,94282133955127,1), (8164800,83691120897502,1), (8521319,27043954079201,0), (16175819,63621164123576,0), 
  (19747919,30246734660201,1), (25361219,31848124950701,0), (25871519,9064708544951,1), (31128300,50935410410002,1), (32659200,40344397352377,0), (38102400,58736122203877,1), 
  (39139319,47243308879826,0), (59041019,41456466693701,0), (61065900,25980411716377,1), (69570900,23190110452627,0), (70931700,27788041665502,0), (71798519,102418483434326,0), 
  (74350019,114610886782451,0), (76545000,30990822246502,1), (88638419,107222654305826,0), (97467300,54392957628127,1), (99168300,28613000300002,1), (106142400,36413712093877,0), 
  (111091619,113628215467826,1), (117879300,123361925821252,1), (120787319,59071759889201,0), (122131800,121966775189377,0), (130993319,107841373281701,0), (133188300,17451795245002,1), 
  (137440800,16056644613127,0), (150708600,92413845282877,1), (150895019,102054531095576,0), (160574400,94221475232002,0), (163652519,36907062459326,0), (166017600,112613200083502,0), 
  (168909300,106620118238752,1), (179115300,78049859646877,1), (198846900,81665119545127,0), (207351900,78874818281377,1), (208712700,83472749494252,0), (210753900,27314903625127,0), 
  (214326000,86675530075252,0), (219785519,52920965364326,1), (225909119,31738939249076,1), (226419419,8955522843326,1), (227440019,89498175408701,1), (232543019,113882982104951,1), 
  (235604819,103291969047326,1), (237289500,53919819587752,1), (240707819,1567290366701,1), (251577900,39143354634502,1), (254996219,120288543266951,1), (258211800,77321954969377,1), 
  (268774319,9574241819201,0), (272346419,102309297732701,0), (273367019,56742464921201,0), (275391900,56552408171377,1), (278623800,20181437785627,1), (286634819,94921065256076,0), 
  (288489600,21989067734752,1), (292912200,5404972832377,1), (293932800,40380792586252,1), (296330519,40364609677451,1), (300923219,87532832779451,1), (301433519,64749416373701,1), 
  (309598319,78543210012326,1), (311639519,113519029766201,1), (319447800,32009888795002,0), (321318900,117150472573252,0), (329823900,114360171309502,1), (330010319,49972951420451,1), 
  (332561819,62165354768576,1), (337664819,86550161464826,1), (344112300,99583706356252,1), (345132900,8450040733252,0), (346493700,13047971946127,1), (346850219,54777122291951,0), 
  (347360519,31993705886201,1), (368096400,101803815622627,1), (370324019,15615850642451,0), (374049900,74628707662627,0), (380530019,64385464034951,0), (383591819,53794450977326,1), 
  (393441300,108621856101877,1), (395839019,11430398746826,1), (412322400,62072351975752,0), (416404800,75866145614377,0), (432580619,10447727432201,0), (436816800,18725628430627,0), 
  (438704219,115375186693826,0), (439368300,43110435126877,0), (442276319,82000757230451,1), (454677300,63309789927502,0), (467604900,43935393761377,1), (467791319,77815305334826,0), 
  (471006900,118484964482002,1), (472537800,107893951424377,1), (478507619,103801502321576,0), (482233500,124890525644002,0), (487693019,72028463148701,0), (488203319,49245046742951,0), 
  (493306319,73629853439201,1), (497542500,18980395067752,0), (505877400,31379038074502,1), (507594719,66241620962576,0), (516269819,57251998195451,1), (520506000,112334169957127,0), 
  (534130319,16489336255451,1), (535815000,6424039380877,0), (541274519,75849962705576,1), (543129300,109956348010627,1), (547908419,31884520184576,1), (548929019,112427172749951,0), 
  (554185800,5441368066252,1), (556583519,22894897417451,0), (558608400,114966758540752,0), (562196819,24496287707951,1), (566262900,62011693252627,1), (577149300,98795142955627,0), 
  (590263319,32503239160451,1), (593325119,21912226102826,1), (593835419,125238295073951,1), (602510519,116248672306826,0), (613226819,16125383916701,0), (614401200,51262967514877,1), 
  (616442400,121214607022627,0), (625474019,99870817063076,0), (628349400,66864391102627,0), (631087319,101472207353576,0), (631751400,15304476446377,0), (633282300,4713463388752,1), 
  (640936800,77867883477502,1), (642978000,21710037608377,0), (648437519,83492961819326,0), (649611900,59888637943252,1), (651499319,72901948761701,1), (658287000,41909392409002,1), 
  (659153819,109479158806076,1), (661348800,20727366293752,1), (662725919,76104729342701,1), (665601300,19332215661877,1), (668849519,54922703227451,1), (671401019,67115106575576,1), 
  (672575400,27132927455752,1), (681080400,24342626192002,0), (691813019,38544847983701,0), (704043900,117696401081377,1), (705080819,76723448318576,1), (713909700,119504031030502,1), 
  (714930300,28370365407502,1), (717328019,34359396088076,0), (719352900,11786270505127,0), (722584800,101524785496252,1), (727007400,84940690593877,0), (740445300,19999461616252,0), 
  (754069619,33376724773451,0), (765109800,87573279177502,0), (768868319,3205075891076,1), (777033119,16998869529701,1), (780418800,107772633978127,1), (780759000,77394745437127,1), 
  (789093900,89793388443877,0), (794026800,27642460730002,0), (795047400,62618280483877,0), (799129800,76412074122502,0), (799996619,621014285951,0), (803722500,44639034949627,1), 
  (810356400,82817635284502,0), (811887300,72226622226877,0), (812243819,84366447432326,0), (822093300,43656363635002,1), (829083719,89170618303826,0), (834850800,39470911739377,0), 
  (837758819,80180995536701,0), (851690700,49079253482377,0), (862763519,98778960046826,0), (864788400,14515913045752,0), (869397419,54813517525826,0), (870231600,32907637897252,1), 
  (870418019,9246684714326,1), (873293400,11725611782002,1), (878582819,23040478352951,0), (887751900,107869687935127,0), (892360919,38435662282076,1), (902890800,17148501629377,1), 
  (904097819,18855026457326,1), (909864900,24949213423252,0), (915324419,22057807038326,0), (916345019,102600459603701,1), (923999519,13068184271201,0), (929612819,14669574561701,1), 
  (934715819,39054381257951,0), (941503500,100323742778377,0), (944411519,110607411056201,1), (954431100,80949346612252,1), (955791900,85547277825127,1), (959874300,99341071463752,1), 
  (967375019,94229555812451,1), (969926519,106421959160576,0), (971100900,105746632625752,0), (984214919,99033726683951,1), (989471700,104763961311127,1), (992890019,90044103916826,1), 
  (995595300,62399909080627,0), (1012435200,72008250823627,0), (1018048500,75211031404627,0), (1023508019,110243458717451,1), (1026569819,99652445659826,0), (1029631619,89061432602201,1), 
  (1038817019,57288393429326,0), (1044430319,58889783719826,0), (1055300400,27678855963877,1), (1058718719,51501551243201,1), (1063635300,40077498970627,0), (1075558619,56305722114701,1), 
  (1077089519,114064958274326,0), (1090357319,26134073232326,1), (1092212100,10524569064127,1), (1095103800,4531487219377,1), (1095460319,50518879928576,0), (1098522119,39927866870951,1), 
  (1104645719,18745840755701,0), (1113320819,9756217988576,1), (1113984900,84091468470127,0), (1115175600,103878343953502,0), (1121485619,23550011627201,1), (1125041400,105685973902627,1), 
  (1130484600,124077698754127,0), (1130671019,117886457831201,1), (1131181319,95103041425451,0), (1144959419,110498225354576,0), (1150216200,1583473275502,0), (1150572719,112099615645076,0), 
  (1159247819,103109992877951,0), (1164350819,1385314197326,0), (1177108319,62347330937951,1), (1177772400,63164208992002,0), (1178793000,98140028745877,0), (1191907019,32175682055576,1), 
  (1199561519,68752892099951,0), (1201756500,65384318258377,0), (1204818300,44202292143127,1), (1231353900,70807208105752,0), (1233241319,78361233842951,0), (1236303119,67770220785326,0), 
  (1239858900,68016906842002,1), (1240539300,7261129760002,1), (1245488519,35997181612451,1), (1252956600,33453566405377,0), (1255848300,27460484560627,0), (1259420400,86821111010752,1), 
  (1268452019,19619326368701,0), (1274729400,107020465811377,0), (1276106519,56196536413076,1), (1276260300,96429452753752,0), (1285956000,113426026973377,0), (1288864019,117158553153701,0), 
  (1294290900,125824669980127,1), (1311317219,123564114315701,0), (1314379019,112973101258076,1), (1314889319,90189684852326,0), (1332563400,113268314293252,0), (1338516900,86093206333252,1), 
  (1344997019,7062970681826,0), (1346851800,98491849340002,1), (1347192000,68113960799002,1), (1352465100,101694629921002,1), (1352651519,43640180726201,0), (1357908300,120086354772502,1), 
  (1360306019,80217390770576,0), (1360816319,57433974364826,0), (1362330900,103502259870127,0), (1365562800,67131289484377,0), (1374084119,95612574699701,1), (1380871800,87330644285002,1), 
  (1397047619,79234719455951,0), (1398578519,10884470238701,0), (1400603400,90945904183252,1), (1403835300,54574933797502,0), (1416949319,73447877269826,0), (1418123700,39798468844252,1), 
  (1420011119,62856864212201,1), (1421542019,120616100371826,0), (1426645019,18891421691201,1), (1432258319,20492811981701,1), (1434809819,32685215329826,1), (1435473900,3839977775752,1), 
  (1444659300,66403384806877,1), (1446700500,10245538937752,1), (1452670319,118032038766701,1), (1455221819,4114956737951,1), (1457773319,16307360086076,0), (1462009500,30444893738377,1), 
  (1472572019,112245196580576,0), (1476297900,15668428785127,0), (1477828800,5077415727502,1), (1507766400,106231902410752,0), (1508803319,7936456294826,0), (1513209600,124623627262252,0), 
  (1518499019,79489486093076,0), (1518652800,16905866736877,1), (1523075400,321771834502,1), (1526307300,90060286825627,1), (1535338919,84293656964576,1), (1541616300,110259641626252,0), 
  (1557792119,90699218126576,1), (1568832300,76108780506877,0), (1580909400,6569620316377,0), (1589941019,42548323709951,1), (1597595519,79125533754326,0), (1597749300,16177962059377,1), 
  (1605403800,89332382148127,0), (1607445000,33174536279002,0), (1612904519,26170468466201,1), (1615609800,60762123556252,1), (1630068300,30796714332502,0), (1635868019,9792613222451,0), 
  (1636378319,113118682193576,0), (1637042400,38597426126377,0), (1638573300,28006413068752,0), (1641481319,11394003512951,1), (1649646119,25187797151576,1), (1666486019,29991968023076,1), 
  (1672609619,8809941907826,0), (1673954100,21443139226627,1), (1679397300,39834864078127,1), (1681795019,103146388111826,1), (1683819900,23250769175752,1), (1687408319,104747778402326,1), 
  (1691474400,96405189264502,1), (1704912300,31463960286877,1), (1706613300,5684002958752,0), (1720067519,33813467579951,0), (1729576800,99037777848127,0), (1733335319,71992067914826,1), 
  (1738438319,96376874611076,1), (1744885800,119237132648752,1), (1745226000,88859244107752,0), (1747623719,64603835438201,1), (1748134019,41820419032451,0), (1750685519,54012822380576,1), 
  (1753747319,43421809322951,1), (1756298819,55614212671076,1), (1763596800,87876572793127,1), (1768019400,71292477890752,0), (1768189500,56103533620252,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (126109485376875, 85793927981239, [
  (4949219,101977646238707,1), (9695700,61736678389864,0), (13778100,111343382161489,1), (16856219,84993203763707,1), (18727319,114752373328832,0), (20258219,116171787449957,1), 
  (21278819,75081568405082,1), (22963500,2266866238114,0), (32505419,1417615042082,0), (32659200,104319102023614,1), (39479519,77944660136582,1), (57510119,66637874146082,0), 
  (59705100,70398744052114,1), (68890500,87431713505614,0), (69400800,46341494460739,1), (74860319,124761062644457,1), (79606800,107303511201364,0), (85066319,92187328326332,0), 
  (89148719,53935937523707,0), (91700219,14265132599957,0), (91854000,3904651762489,0), (97467300,56350183776364,0), (102926819,66710664613832,1), (104457719,68130078734957,1), 
  (113286600,43648247153989,1), (123679019,29902951421582,1), (128595600,72036529576489,1), (139311900,91908327272239,1), (143904600,100424811998989,1), (151559100,114618953210239,0), 
  (153956819,29951478400082,0), (158039219,117809572974332,0), (160744500,5542437286864,1), (165693719,124906643579957,0), (168245219,85235838656207,0), (169946219,100825130499332,0), 
  (174522600,31091891467114,1), (177600719,107922201104957,1), (179471819,11571885293207,1), (181002719,12991299414332,1), (200224019,100873657477832,0), (207181800,49617065509489,0), 
  (207878519,107970728083457,1), (218254619,89566871487332,1), (220449600,116256738734614,1), (232696800,12857879295739,0), (242238719,69767864259332,0), (249893219,76864934864957,0), 
  (252444719,37194129941207,0), (253108800,8672427400114,1), (258211800,102208178458864,0), (269114519,38637807551582,1), (274031100,89506241836489,1), (281175300,18681116715739,1), 
  (286278300,112216867774489,1), (287145119,27331021561082,0), (304138800,61263540349489,1), (304649100,20173321304614,1), (307046819,45783405135707,1), (312149819,92551280665082,0), 
  (314701319,52880475741332,0), (318783719,14629084938707,0), (319958100,48561603727114,1), (321489000,51400431969364,1), (323036219,116657057234957,0), (324907319,20306741423207,0), 
  (327102300,103845963983239,1), (327612600,62755744938364,0), (330690719,123754127840582,1), (340216319,34500882634457,0), (341747219,35920296755582,0), (358230600,119532309783364,0), 
  (360968519,123802654819082,0), (368623019,4790240047832,1), (371344619,105398798222957,1), (391246319,123851181797582,0), (393441300,58715873978239,0), (396349319,44509571950082,0), 
  (410637719,99793932206207,0), (418956300,21956687764489,0), (424569600,74402219778364,1), (429859019,61566804892832,0), (432580619,36065877691082,0), (441919800,64539111398239,0), 
  (443126819,31831898816957,1), (445168019,75760946104082,0), (447022800,31965377080114,1), (447533100,116984643412114,1), (460800900,57514831260364,1), (462331800,60353659502614,1), 
  (464883300,107121535031989,1), (467791319,68712402476957,1), (472894319,115480278006332,0), (474425219,116899692127457,0), (476126219,6379498593707,0), (480702600,94419598409614,1), 
  (482233500,97258426651864,0), (485651819,43235738764457,0), (487182719,44655152885582,1), (487846800,23594473288864,1), (488357100,108613739620864,0), (491435219,20573639804957,0), 
  (491929200,73201177060489,1), (493460100,76040005302739,0), (499089719,27670710410582,1), (510810300,66176896922614,1), (516423600,118622428936489,1), (532089119,2218310187332,1), 
  (539387100,35095367193364,1), (561840300,118768009871989,0), (563727719,115625858941832,1), (584803800,35240948128864,1), (590603519,84495802234082,0), (593325119,58994875032332,0), 
  (595520100,55112745824614,1), (598581900,60790402309114,0), (602664300,110397106080739,1), (603871319,54760896158207,0), (605912519,98689943445332,1), (606746700,33894324475489,1), 
  (607767300,77823371762614,0), (608634119,73189016243582,1), (611525819,61857966763832,1), (620524800,59443778655739,0), (621545400,103372825942864,1), (625627800,26870044337614,0), 
  (633638819,12299789970707,0), (635169719,13719204091832,1), (642978000,17006935957489,1), (652179719,43502637146207,0), (654204600,121897999985239,1), (672761819,118634531608832,1), 
  (677168100,38370938242114,0), (685179119,18050236922957,1), (692833619,25147307528582,0), (698600700,78114533633614,0), (700488119,32244378134207,0), (713415719,100279201991207,1), 
  (717838319,90367566632582,1), (749306819,63495752288207,1), (754069619,81923872373582,1), (758305800,62719349704489,0), (759326400,106648396991614,0), (764615819,77689893499457,0), 
  (767491200,79752319157989,0), (769378619,96118013584832,0), (772270319,84786964105082,0), (781269300,105301773338239,0), (782289900,23121335248489,1), (782646419,66383107508957,0), 
  (783820800,25960163490739,1), (791475300,40154304701989,0), (797615219,52237493276207,1), (805269719,59334563881832,0), (812924219,66431634487457,0), (814949100,41646509290864,1), 
  (817500600,88414384820239,0), (819898319,16849194205082,0), (826686000,105447354273739,1), (833506319,15454043573207,1), (836381700,81390104682364,1), (845923619,40979234264207,0), 
  (859345200,123972528316114,0), (860876100,701871181489,1), (874160219,123208199332457,1), (883329300,84374513860114,1), (895576500,107085139798114,1), (897107400,109923968040364,0), 
  (914814119,104852869714832,1), (917009100,20719249812739,1), (919050300,108577344386989,0), (922468619,111949940320457,1), (925360319,100618890840707,1), (941503500,66140501688739,0), 
  (955281600,91689955868989,1), (958359719,75166490617457,0), (962612219,51084977536832,0), (964467000,108722925322489,1), (970080300,35058971959489,1), (970266719,58182048142457,1), 
  (970590600,120078238291489,1), (978245100,8162894125864,0), (980642819,39778191546332,1), (985745819,86546067075707,1), (987430500,25195863579364,1), (988961400,28034691821614,0), 
  (993043800,77641395593239,0), (994250819,38383040914457,0), (997126200,1138613987989,0), (1006668119,63908231605457,0), (1010394000,67778287213114,0), (1010904300,26688068168239,0), 
  (1012281419,27076254923957,0), (1056831300,111852915435739,0), (1057187819,110748897602582,0), (1061934300,79279181117614,1), (1062444600,38188962072739,0), (1067547600,5615227754614,0), 
  (1075048319,85272233890082,1), (1075558619,1672381679207,1), (1077753600,66577244495239,1), (1093062600,94965526917739,0), (1093759319,4535473410707,1), (1102248000,111998496371239,0), 
  (1103795219,83901346747457,1), (1104135419,112241102191457,1), (1108371600,123353809340239,1), (1116026100,11438465174614,0), (1119104219,98095487958707,0), (1125211500,28471434628114,1), 
  (1126078319,48513047676332,0), (1126758719,105192558564332,0), (1130824800,80916966641989,1), (1131335100,39826747597114,0), (1138989600,54020888808364,0), (1141387319,62707188887582,1), 
  (1146490319,109475064416957,1), (1153788300,123499390275739,0), (1157716919,35811111053957,1), (1161953100,96603312442114,1), (1184916600,13076250698989,0), (1192247219,11778124951832,0), 
  (1195649219,42956708638082,0), (1197163800,35786876636989,1), (1199901719,18875195557457,0), (1204818300,49981017848239,0), (1216911719,48658628611832,0), (1222678800,125137175800114,0), 
  (1223189100,84046956755239,0), (1228292100,51473222437114,0), (1229669219,102523574746832,0), (1235792819,108201231231332,0), (1236303119,24601379020457,1), (1238498100,112435239177739,1), 
  (1239194819,13270329540707,0), (1241916419,113878887715832,0), (1243090800,120951723904489,0), (1245642300,41610114056989,1), (1250745300,9036379738864,1), (1251255600,94055646070864,1), 
  (1253807100,14714036223364,1), (1264523400,34585833919114,0), (1264879919,9060614155832,0), (1268605800,84192537690739,0), (1268792219,82748831008082,0), (1269116100,43102318645864,1), 
  (1279168319,64344974411957,0), (1284101219,96942972219332,1), (1284425100,71490601068364,0), (1285956000,74329429310614,1), (1286822819,71442045017582,0), (1291755719,104040042824957,1), 
  (1292079600,85684742279614,0), (1299734100,99878883490864,0), (1302131819,85636186228832,1), (1304683319,45965381305082,1), (1312848119,95572085076707,1), (1315739819,84241035596957,1), 
  (1320146100,95693431595239,1), (1322697600,16351821747739,0), (1333770419,72934249606457,1), (1343109600,12166369852114,1), (1345661100,58934245381489,0), (1352991719,34707122293082,0), 
  (1355713319,9206195091332,0), (1356393719,65885705979332,1), (1357908300,81644871319489,1), (1371022319,23400336302582,1), (1378676819,30497406908207,0), (1388526300,12311950787614,0), 
  (1390413719,125452572088082,0), (1392284819,29102256276332,1), (1395006419,3601329074582,1), (1396537319,5020743195707,0), (1397047619,47530376361707,0), (1399242600,32183748483364,0), 
  (1399939319,36199326881957,1), (1402304400,37861404967864,1), (1410469200,10965327134239,1), (1414551600,60572030905864,0), (1425284219,3649856053082,1), (1426798800,83282656843864,0), 
  (1429536719,105677828349332,0), (1429860600,88960313328364,0), (1432258319,80176901147582,0), (1434453300,97476798055114,0), (1447567319,94371042358832,1), (1452313800,46523470630114,0), 
  (1456396200,96130174401739,0), (1460478600,19627392796489,1), (1462876319,108565183570082,1), (1466958719,70313792767457,0), (1467979319,29223573722582,0), (1480380300,56532159945739,1), 
  (1480890600,15441940900864,1), (1494514919,95863246947707,1), (1506405600,104792240063989,0), (1516101300,80734990472614,0), (1518652800,1393380625114,1), (1521390719,64733190239957,0), 
  (1526307300,15587521836364,1), (1531766819,46329333643832,1), (1538400719,94516623294332,1), (1540085400,41136976016614,1), (1549270800,58169945470114,0), (1549627319,20852669931332,1), 
  (1553029319,52031253617582,0), (1562028300,39790352363239,0), (1570379519,110154442115957,0), (1586012400,192337907239,1), (1586028719,26578853394332,0), (1595197800,17225307360739,1), 
  (1598105819,23764288641332,0), (1600657319,110202969094457,0), (1605590219,16691481524957,0), (1605914100,37097105056489,1), (1617140700,15878683707364,1), (1618671600,18717511949614,0), 
  (1621223100,65485387478989,1), (1623620819,5384695534457,0), (1626172319,91823375987582,0), (1628723819,52152571063832,0), (1639950419,104598103077707,0), (1641124800,102390154628239,1), 
  (1654579019,62112733400957,0), (1663067700,101043530974864,1), (1664955119,43708876804832,0), (1667150100,24540749369614,0), (1676845800,483499778239,1), (1677202319,55064189773832,1), 
  (1682135219,87662187581207,1), (1682305319,101832065303207,0), (1687051800,61445516518864,0), (1692511319,69258330985082,1), (1699145219,117445620635582,0), (1699299000,84156142456864,1), 
  (1700165819,76355401590707,0), (1718026319,50878737878207,0), (1720731600,123899737848364,1), (1724149919,56556394362707,1), (1745226000,43211504347489,0), (1746773219,49507850735582,0), 
  (1753747319,126034895830082,0), (1759004100,68760958527739,1), (1760381219,48112700103707,1), (1765484219,94880575633082,0), (1768189500,85793927981239,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (126109485376875, 33427408905692, [
  (11907000,21538299173192,1), (22299419,108802904480671,0), (29767500,3704634574442,1), (36587819,781850339671,0), (45076500,60481199419442,0), (50365919,76775098670671,0), 
  (53581500,106035900486317,0), (75694500,47924843732567,0), (75880919,82052407582546,0), (80797500,24813870221942,1), (89302500,70368571288817,0), (89659019,31936170536671,1), 
  (91189919,110440690005046,0), (96292919,35830460561296,1), (107009219,80924155332421,1), (109560719,43619040610546,1), (111091619,122123560078921,1), (117215219,57813181821796,1), 
  (121621500,92145052890692,0), (122472000,109311471535067,1), (135229500,114588780446942,1), (137781000,39978551003192,0), (142033500,125810644225067,0), (155641500,22144886404442,1), 
  (160744500,125143398270692,1), (163296000,50533168826942,1), (165847500,102032424760067,0), (168399000,27422195316317,0), (172651500,113254288538192,0), (178605000,107309733671942,0), 
  (181156500,32699504228192,0), (190698419,42745554997546,0), (211774500,20143148541317,0), (213661919,85327978631296,0), (214326000,71642404474442,1), (219429000,48531430963817,0), 
  (224378219,4312188025546,0), (227083500,76919713386317,0), (227440019,35211741585421,0), (236625419,1800916888171,0), (239841000,82197022298192,0), (242392500,7586792854442,1), 
  (243243000,24753211498817,1), (250403519,77794165219171,1), (257701500,64363357699442,0), (267753719,672664638046,1), (271836119,41872069384546,0), (275562000,46529693100692,1), 
  (278113500,98028949033817,1), (280665000,23418719590067,0), (290717219,43255088271796,0), (304479000,125749985501942,1), (315721919,106437214278796,1), (319788000,56417064970067,1), 
  (321489000,90749902258817,0), (336798000,21416981726942,0), (359607719,44892873796171,1), (365715000,100637274128192,1), (381874500,48470772240692,1), (382571219,87475297429921,0), 
  (388184519,81069736267921,0), (397183500,105247337085692,1), (411148019,123652159901671,1), (412678919,76047193993171,0), (420333419,90241335204421,1), (443110500,23358060866942,0), 
  (443961000,40524479511317,1), (446358719,37613827021171,0), (449930819,10608563485921,0), (455544119,4203002323921,0), (463522500,57023652201317,1), (466074000,108522908134442,1), 
  (476466419,26185723584421,0), (478831500,113800217046317,1), (481383000,39189987602567,1), (484785000,107855662180067,0), (489888000,84744688669442,0), (494140500,44467296514442,0), 
  (494991000,61633715158817,1), (495857819,95773410753421,1), (499429919,68768147218171,1), (502645500,90021997581317,1), (505197000,15411768137567,0), (512187419,8352058985671,0), 
  (517954500,20689077049442,0), (520352219,90750868478671,1), (522393419,111350570851921,0), (524434619,5840787848296,0), (525609000,49077359471942,0), (525965519,84345307316671,0), 
  (534114000,94632060538817,1), (535815000,2855412450692,0), (540918000,105853924316942,1), (545356919,27823509108796,1), (545867219,96028177390546,0), (548572500,8132721362567,0), 
  (551124000,59631977295692,0), (555562919,4712535598171,0), (564732000,82075704851942,1), (566433000,116408542140692,1), (570361619,91005635115796,1), (581742000,47075621608817,0), 
  (584139719,40889398069921,0), (584293500,98574877541942,0), (593325119,7478573372671,1), (597051000,103852186453817,0), (599448719,69277680492421,1), (601489919,89877382865671,0), 
  (607103219,83471821703671,1), (612360000,34519265921942,0), (616288619,50060997006421,1), (617819519,2456031097921,0), (637210919,72043718266921,0), (639252119,92643420640171,0), 
  (641277000,113739558323192,0), (642978000,21962910235067,1), (656602319,15521920059046,0), (658133219,94026439527421,0), (660174419,114626141900671,0), (683137919,31099080157546,0), 
  (688054500,49016700748817,0), (691302719,113497889650546,0), (702529319,100686767326546,0), (706101419,73681503791296,1), (706611719,15776686696171,0), (716307419,50570530280671,1), 
  (718672500,36460345061942,1), (721920719,44164969118671,1), (723775500,13349371551317,0), (729064919,116263927425046,1), (731106119,10754144421421,0), (737229719,72553251541171,1), 
  (744884219,86747392752421,0), (754069619,53336568055171,0), (754393500,793015864442,0), (756945000,52292271797567,1), (760193219,115135675174921,0), (764599500,80680554220067,1), 
  (765450000,97846972864442,1), (767847719,3220331009296,1), (780759000,28514052332567,1), (790811219,45802754643046,1), (798619500,10680387733817,0), (802872000,96512480955692,1), 
  (806274000,39068670156317,1), (813774719,88385178276796,1), (816480000,118956208511942,0), (817346819,61379914741546,0), (820918919,34374651206296,0), (826021919,85873907139421,0), 
  (826686000,72734261490692,0), (833676419,100068048350671,0), (840310319,103962338375296,1), (843882419,76957074840046,1), (847948500,123566271469442,0), (852047219,33246398956171,1), 
  (855603000,25845068515067,0), (867356219,61634681378671,1), (870061500,65455214715692,1), (871948919,44929269030046,1), (877051919,96428524963171,1), (879603419,59123410241296,1), 
  (882665219,90022963801171,1), (885370500,122231779560692,0), (886221000,13288712828192,0), (887922000,47621550116942,0), (893025000,24510576606317,0), (893381519,9007173195421,0), 
  (897974219,118411246223671,1), (900679500,52898859028817,0), (903231000,104398114961942,0), (905782500,29787885518192,0), (913283219,20690043269296,0), (914814119,99194562737671,1), 
  (915988500,109675423873817,1), (916839000,732357141317,0), (918540000,35065194430067,0), (920937719,34884184480546,0), (928592219,49078325691796,0), (938952000,68730785764442,0), 
  (947457000,114285486831317,0), (951555719,91660749325546,0), (964467000,79285403588192,1), (974519219,8133687582421,0), (984879000,112950994922567,1), (986766419,5622416445046,0), 
  (1000188000,43618074390692,0), (1014832919,99704096011921,0), (1017384419,62398981290046,1), (1024852500,37006273570067,0), (1028100719,107492676061171,1), (1031162519,12282744244171,1), 
  (1043409719,9771473106796,1), (1045264500,70671864904442,0), (1055656919,7260201969421,1), (1058718719,38159755529296,0), (1060759919,58759457902546,1), (1063311419,21454343180671,0), 
  (1066527000,121503874883192,0), (1075882500,58115509217567,1), (1077583500,92448346506317,0), (1086939000,29059980840692,0), (1089336719,94936320374296,0), (1109052000,97058409463817,0), 
  (1109238419,106619190448171,1), (1120108500,68002881086942,1), (1121809500,102335718375692,1), (1123510500,10559070287567,0), (1130314500,21780934065692,0), (1135263719,53991682264921,0), 
  (1137969000,50169216488192,0), (1145623500,78557498910692,1), (1147510919,51480411127546,1), (1148175000,3947269466942,1), (1155165419,65674552338796,1), (1168943519,15558315292921,1), 
  (1169437500,54779279445692,0), (1178128919,108256975972546,1), (1178793000,117500399156942,1), (1183896000,94389425646317,0), (1185597000,2612777558192,0), (1188334919,85146002461921,0), 
  (1194102000,48167478625067,1), (1204308000,1945531603817,0), (1206859500,53444787536942,0), (1209411000,104944043470067,1), (1211298419,1618940718796,1), (1214514000,81833069959442,1), 
  (1214870519,100723162560421,1), (1224055919,67312337863171,1), (1232220719,23601661979296,1), (1234772219,112406032634296,1), (1237477500,40888431850067,1), (1242580500,17777458339442,0), 
  (1247683500,120775970205692,1), (1250081219,14684829679921,1), (1255184219,66184085613046,1), (1260441000,126053279117567,0), (1262992500,51443049673817,0), (1269982919,26367699753796,1), 
  (1280188919,3256726243171,1), (1280853000,33609385075067,1), (1285956000,10498411564442,1), (1293610500,38886693986942,0), (1296008219,99849676947421,0), (1299580319,72844413412171,0), 
  (1301111219,25239447503671,1), (1315909919,111532547021296,1), (1321677000,100940567743817,0), (1324074719,67821871137421,1), (1328157119,109021275883921,0), (1339537500,83106903145067,1), 
  (1344640500,59995929634442,1), (1347038219,110404294771171,1), (1349079419,4894511767546,1), (1349589719,73099180049296,1), (1354846500,13773982613192,1), (1368454500,36217710169442,1), 
  (1370155500,70550547458192,1), (1372042919,47476935401296,1), (1374084119,68076637774546,0), (1387862219,17960400728671,1), (1397047619,110659061408296,0), (1397371500,115438002570692,1), 
  (1399923000,40827773126942,0), (1403325000,109493447704442,1), (1410825719,60542824362421,1), (1414397819,33537560827171,0), (1420011119,27131999665171,1), (1428175919,109530809158171,0), 
  (1429690500,11104998795692,1), (1440933419,49114720925671,1), (1443298500,33548726351942,1), (1444999500,67881563640692,0), (1445850000,85047982285067,0), (1449252000,27604171485692,1), 
  (1451803500,79103427418817,0), (1456752719,19598186253046,0), (1461855719,71097442186171,1), (1463896919,91697144559421,1), (1465938119,112296846932671,1), (1476468000,72491626598192,1), 
  (1476654419,31281056326921,0), (1484819219,113679865819921,1), (1486860419,8170082816296,1), (1488901619,28769785189546,1), (1490926500,112101772798817,0), (1491777000,3158706066317,1), 
  (1500282000,48713407133192,1), (1506251819,77757769985296,0), (1507086000,59935270911317,0), (1510334219,118957174731796,0), (1525643219,21235971777421,1), (1536359519,66329666548546,1), 
  (1540952219,49624254199921,0), (1546209000,92933616291317,1), (1548606719,63818395411171,1), (1557792119,30407570713921,1), (1558966500,98210925203192,0), (1565956919,112806380206921,0), 
  (1569172500,51988978181942,0), (1571570219,106400819044921,0), (1575142319,79395555509671,1), (1588920419,29279318463796,1), (1602342000,90931878428192,1), (1607445000,67820904917567,0), 
  (1609996500,119320160850692,1), (1615099500,96209187340067,0), (1617497219,65456180935546,1), (1620202500,73098213829442,0), (1622600219,116955436868671,0), (1627857000,101486496251942,1), 
  (1629744419,62944909798171,1), (1644032819,81033341034046,0), (1650820500,60541858142567,0), (1659325500,106096559209442,0), (1661026500,14319911121317,0), (1666129500,117318422987567,1), 
  (1666996319,123615764667796,1), (1668527219,76010798759296,0), (1670568419,96610501132546,1), (1671078719,38705684037421,0), (1683325919,36194412900046,0), (1686541500,24874528945067,0), 
  (1689943500,93540203522567,0), (1691644500,1763555434442,0), (1701696719,95482248882421,1), (1709505000,110039376212567,0), (1717005719,123870531304921,1), (1718536619,76265565396421,0), 
  (1718860500,46651010546942,1), (1720561500,80983847835692,1), (1724660219,11955187139296,0), (1724814000,40706455680692,0), (1726701419,32554889512546,1), (1727365500,92205711613817,0), 
  (1751179500,68427492148817,1), (1752030000,85593910793192,0), (1755278219,68731751984296,0), (1764787500,90871219705067,0), (1768189500,33427408905692,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (238206805711875, 202106664360308, [
  (1474200,189801031395683,0), (3191519,120154187628829,0), (4649400,181620191603558,1), (5216400,103592854090433,1), (6026519,44189246701954,1), (7954319,173570259212704,0), 
  (8618400,111842440435433,0), (8807400,165235596501683,1), (9844319,122926965261454,0), (13397519,132528567146329,0), (13721400,124216819952933,0), (14985119,70931655770329,1), 
  (15438719,87362081907454,0), (17614800,128364528643058,0), (18824400,136591199470433,1), (21789119,79181242115329,0), (23641319,86720447413954,0), (24397319,114104490975829,0), 
  (26665319,196256621661454,0), (26989200,13466123271308,0), (27345719,101798858011204,1), (28517519,203795826960079,1), (30618000,38146135753433,1), (30920400,218857907744183,1), 
  (30974519,233242267108204,1), (31978800,136728692576183,1), (31995119,91555621632829,0), (32675519,235304663694454,1), (34867919,195614987167954,1), (35721000,50520515270933,0), 
  (35947800,66950941408058,1), (38253600,194292472850183,0), (38912519,163464515940079,1), (39123000,58770101615933,1), (39425400,1275067894808,0), (39916800,235379995951808,1), 
  (40483800,157352658438683,0), (41747519,87499575013204,0), (42352319,109406809862704,1), (44528400,13649447412308,1), (45149519,91624368185704,1), (47228519,226482189408829,1), 
  (47930400,21899033757308,0), (47984519,15659427258829,0), (48232800,202610805748058,0), (49118519,175838895457579,1), (53335800,214985185265558,1), (53578919,218301349616704,0), 
  (54032519,234731775753829,1), (56435400,42522999619808,1), (56489519,25971410190079,1), (56737800,223234771610558,1), (56926800,38421121964933,0), (64238519,8899349559454,0), 
  (65129400,116540121548558,1), (65998800,219224556026183,1), (66695519,38345789707579,0), (67678319,193048449193954,0), (67716119,134865949944079,1), (68396519,40408186293829,0), 
  (68871600,30331944243308,1), (68963519,120497920393204,0), (70232400,128914501066058,0), (70588919,718509767329,1), (71101800,231598935543683,1), (72932519,204712447665079,0), 
  (77376600,50955910105808,0), (78073319,152717138173954,1), (78375719,163670755598704,1), (79606800,14016095694308,0), (80870519,134934696496954,1), (81286319,209547621883954,1), 
  (82949519,31585712008204,1), (83349000,166014724100933,0), (84709800,26390475211808,0), (85352400,112644483552308,0), (87544800,112667399069933,0), (88279319,165091517691454,0), 
  (89299919,23404872216079,1), (91303319,36420886227079,1), (91492319,221922001401454,1), (95747400,190786398653558,1), (99959519,52209677870704,0), (100715519,79593721432579,1), 
  (101719800,67638406936808,0), (101849519,1566383919454,0), (102664800,96397381556183,1), (103399319,236358777505204,1), (103437119,178176278255329,0), (104684519,163808248704454,0), 
  (105289319,185715483553954,0), (106309919,44028838078579,1), (107163000,223761828515933,1), (108653519,9815970264454,0), (111169800,117021347418683,1), (111812400,203275355759183,0), 
  (115781400,133497604591058,1), (115970400,186890760657308,1), (117007319,14651144483329,0), (119426519,102280083881329,0), (120409319,18775937655829,1), (120560519,24252746368204,0), 
  (120997800,34983794321183,1), (121073400,199265140174808,1), (125323319,77668817952079,1), (127213319,27025524000829,1), (128179800,158269279143683,1), (130653119,211174623635329,1), 
  (131106719,227605049772454,0), (133979519,93457609595704,1), (134152200,35121287426933,0), (135680519,95520006181954,1), (137781000,59801299909058,1), (137894400,187119915833558,1), 
  (138083400,2306266187933,1), (139141800,158383856731808,1), (139255200,47495666944433,1), (142884000,72175679426558,0), (145416600,215947637005808,1), (146286000,80425265771558,1), 
  (147533400,51689206669808,0), (147646800,179007822594308,1), (148343519,137340825847579,1), (148818600,224197223350808,1), (150481800,27077940740558,1), (152312519,221555353119454,0), 
  (152728319,57961472794579,0), (154391519,118206368630704,0), (155017800,117479657771183,1), (155093400,43554197912933,1), (155395800,224265969903683,0), (156130319,62086265967079,0), 
  (158684400,105196940324183,1), (158986800,47701906603058,1), (159721319,13505368602079,0), (159894000,113423611151558,1), (161044319,120979146263329,0), (161254800,212006167974308,0), 
  (162426600,18988763018933,1), (164089800,60076286120558,1), (169246919,120337511769829,1), (172157519,166214378055079,0), (173140319,82710231829579,1), (173161800,2672914469933,1), 
  (173291519,88187040541954,1), (174841319,84772628415829,0), (174862800,6797707642433,1), (176126519,12222099615079,1), (176731319,34129334464579,1), (177395400,150569665221683,0), 
  (178054319,141603112125829,1), (178264800,15047293987433,0), (179852400,130060276947308,1), (183367800,27421673504933,1), (183821400,60282525779183,0), (185538719,55394934820579,1), 
  (188033519,26658875718829,0), (190738800,204100314393683,0), (190868519,188900740503829,1), (191851319,105396594278329,1), (191872800,48045639367433,1), (192326400,80906491641683,1), 
  (192515400,134299647707933,0), (193687200,179489048464433,0), (194405400,191817596946683,0), (194707800,134322563225558,1), (195744719,67769314338079,1), (196765319,164289474574579,1), 
  (197429400,93280871159183,0), (198655319,113646180623329,0), (200394119,57526077959704,1), (202095119,59588474545954,1), (205934400,113904837021683,0), (206971319,176663854092079,0), 
  (208882800,89293571092433,1), (208899119,67838060890954,0), (209336400,122154423366683,1), (209806319,100698913165204,0), (209827800,118052545711808,0), (210697200,220736980189433,0), 
  (210751319,75377266189579,0), (211507319,102761309751454,0), (212301119,71962854063454,1), (214326000,7210186959683,1), (214552800,23640613096808,0), (215573400,216680933569808,0), 
  (218030400,196171545295433,0), (218332800,138676511574308,0), (218975400,224930519914808,0), (219785519,223961482470079,1), (222831000,27834152822183,0), (223754519,69969204030079,0), 
  (224132519,202764628666954,0), (225871319,146644526003329,1), (226589519,232211068815079,0), (227572319,148706922589579,0), (228160800,56638958476808,0), (229408200,27902899375058,1), 
  (231336000,48458118684683,0), (231940800,171674856954308,0), (232696800,147040675507433,0), (233868600,192230076263933,0), (234376319,156956508934579,1), (235531800,233317599365558,0), 
  (236115119,100836406270954,0), (236795519,6378642620704,0), (237816119,102898802857204,1), (238723319,135759655131454,1), (240688919,206958168392329,0), (243599519,14628228965704,0), 
  (245057400,208775079989183,1), (245548800,204673202334308,0), (246472319,118687594500829,1), (247476600,225228421643933,1), (247568519,98842756237579,1), (248022119,115273182374704,1), 
  (248173319,120749991087079,1), (249496319,228223768748329,1), (249706800,188288607232433,1), (250047000,93830843582183,1), (250273800,110261269719308,0), (252579600,237602801161433,0), 
  (253238519,185119680095704,1), (253449000,102080429927183,0), (255981600,7645581794558,0), (256073519,109154739168829,1), (258211800,208912573094933,1), (259853519,7868151266329,1), 
  (261954000,122704395789683,0), (262180800,139134821926808,1), (262256400,65209362068558,1), (262558800,7714328347433,0), (263293319,192017250900829,1), (263881800,143259615099308,1), 
  (265485719,152327574374329,1), (267186719,154389970960579,1), (270761400,85833327931058,1), (270815519,47626574345704,1), (270950400,139226483997308,0), (271836119,144146734582204,0), 
  (272516519,49688970931954,0), (274352400,147476070342308,1), (276863519,28492117128829,1), (278413319,25077705002704,1), (279320519,57938557276954,0), (279455400,159850449859808,0), 
  (280303319,212641216763329,0), (280324800,24328078625558,1), (282722519,62063350449454,1), (283743119,158583510685954,0), (287015400,151715441102933,1), (290547119,166833097030954,1), 
  (291227519,72375333380704,1), (293932800,57326424005558,0), (294386400,90187276279808,0), (297313319,233265182625829,1), (297901800,225755478549308,1), (299376000,213449845584683,0), 
  (299489400,102561655797308,1), (299678400,155954811863558,0), (300850200,201144212620058,1), (302907719,197700299271829,1), (304025400,192963372827933,1), (304079519,61490462508829,1), 
  (304592400,114936035314808,1), (307557119,187457062893454,0), (308237519,92999299243204,1), (310165319,222380311753954,0), (310429919,53309622716704,1), (312130919,55372019302954,0), 
  (312433319,66325636727704,0), (312584519,71802445440079,1), (313097400,135560001177308,0), (313113719,210074678789329,0), (314134319,68388033313954,0), (314458200,234142558000058,0), 
  (316386000,16490971597808,0), (316688400,197202743588558,0), (316969319,230629898098954,1), (317860200,4185338633183,0), (318443519,105373678760704,1), (321489000,28865351115308,0), 
  (322963200,16559718150683,0), (324680519,33533531006329,1), (325684800,213724831796183,0), (326138400,8378878358558,1), (329443319,86949602590204,1), (330107400,176807932902308,0), 
  (330296400,230201088968558,1), (333034319,38368705225204,1), (333396000,57738903322808,0), (333698400,243869601683,1), (334000800,180955641592433,0), (335323800,78294122632433,0), 
  (336474119,222517804859704,0), (338499000,70113282840308,0), (339103800,193330021109933,1), (339800519,104800790820079,1), (341031600,213885240419558,1), (341350319,101386378693954,0), 
  (342257519,134247230968204,0), (342505800,201579607454933,0), (342694800,16765957809308,0), (343278119,230767391204704,1), (343958519,136309627554454,1), (345886319,27483834353329,1), 
  (346150919,96619951027954,1), (347851919,98682347614204,0), (348154319,109635965038954,0), (348478200,78431615738183,0), (349855319,111698361625204,1), (350897400,94884957392933,0), 
  (351745319,61055067673954,1), (352409400,45616594499183,0), (352690319,35733420698329,0), (353467800,201694185043058,1), (354164519,148684007071954,1), (354639600,8676780087683,1), 
  (356869800,209943771388058,0), (357436800,131916433874933,0), (360401519,76843859317579,0), (360914400,66240560361683,0), (361972800,222318150905558,1), (363236519,878918390704,1), 
  (363841319,22786153240204,0), (364807800,70388269051808,1), (365164319,130259930901454,0), (368755319,81679033536454,0), (369117000,144359559945308,1), (369343800,160789986082433,0), 
  (369419400,86864526224183,1), (370477800,4735311056183,1), (370607519,89218238835079,0), (372195119,27621327459079,0), (372648719,44051753596204,0), (373010400,148507268635433,0), 
  (373312800,91012234914308,0), (375067919,131680692994204,1), (375521519,148111119131329,1), (375580800,17109690573683,1), (376752600,62299091330183,0), (377071319,144696707005204,1), 
  (377924400,107488492086683,0), (378113400,160881648152933,0), (378415800,103386614431808,0), (378999119,35870913804079,1), (380851319,43410119102704,1), (381607319,70794162664579,1), 
  (381871919,139930279339204,1), (384539400,70594508710433,1), (384555719,58488529699954,0), (387487800,45983242781183,1), (388184519,189931938796954,1), (389885519,191994335383204,0), 
  (390906119,50307689907829,1), (392931000,202106664360308,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (2143861251406875, 1659349922789906, [
  (3758519,1979723210219428,0), (29953919,344036477664553,1), (30958200,1041455905549406,0), (45246600,426449243529656,0), (56489519,1304288328222553,1), (62256600,2042336968856531,0), 
  (64994519,1886915363838178,0), (72462600,1296780602927156,1), (75864600,333641397148406,0), (80303519,791782776539428,0), (80983919,1695937439951428,0), (101395919,950381074022053,0), 
  (106498919,1299957295391428,0), (107163000,1334522460455531,0), (117725519,1211480481841303,1), (118405919,2115635145253303,0), (135739800,104509136416031,0), (136096319,2041182628489678,1), 
  (142219919,1603129593570178,0), (154110600,1763913429712781,0), (170780400,1761026074492031,0), (175543200,841403436683156,1), (180646200,1540555879421906,1), (194950919,927694711573303,0), 
  (227593800,1969946848679156,0), (236779200,655787743920656,0), (240877919,1930019452490803,0), (245300519,1375441010448178,1), (246985200,2054092629398156,0), (248702519,1608491824694428,1), 
  (260609519,280308423149428,0), (267397200,562979897539406,1), (269794919,1767090122177053,1), (271836119,191831609599303,1), (272500200,1262132340278156,0), (284763719,219880203172303,0), 
  (301433519,933056942697553,1), (303118200,1169324493896906,1), (317422919,742079018810803,0), (319447800,1691523309535406,1), (319804319,1762759089345928,0), (321489000,684867535786781,1), 
  (329313600,1471053114465281,0), (350065800,1598715463154156,1), (354148200,1729265167063781,0), (362669519,840249096316303,0), (364354200,983708801134406,1), (377978519,1888977760424428,1), 
  (386483519,327743544633178,1), (389869200,191748512014406,1), (394972200,890900954753156,0), (423905519,747441249935053,1), (425590200,798093108371906,0), (428652000,360040073452406,1), 
  (439214519,1796169914043178,1), (451785600,1099821728940281,0), (457585319,482010809284678,0), (482403600,1007013882559031,0), (486162119,2010865398671803,1), (501130919,463655479667053,0), 
  (503512319,1484335550202178,0), (551124000,2132669939334281,0), (562350600,1955716312234031,1), (564748319,1391527703820928,1), (574257600,728590343415281,0), (591283919,207918302972053,0), 
  (592968600,1862908465852781,1), (596370600,899769260074031,1), (599092200,986802396013781,1), (606252719,804569635374178,1), (612700200,1421968075712531,0), (641293319,203587270140928,1), 
  (642978000,1854246400190531,1), (643318200,1329160229331281,0), (667488719,711761788992928,1), (673596000,1761438553809281,0), (673936200,1236352382950031,1), (675637200,754782780060656,1), 
  (684158519,1424938528518178,1), (685859519,1541463935641303,1), (688224600,621345720930281,1), (715440600,1491677080327781,1), (718842600,528537874549031,1), (731106119,1639634013146803,0), 
  (744373919,2119759938425803,1), (778717800,299405613816656,1), (783140400,2048730398273906,0), (797088600,1958809907113406,0), (806630519,1239322835755678,0), (807651119,451693579466803,1), 
  (813758400,1955922551892656,0), (823624200,1735452356822531,1), (825001319,2069024982404053,1), (826021919,1281395726115178,1), (827706600,1866002060732156,1), (851196719,433338249849178,0), 
  (854242200,1642644510441281,0), (858324600,1773194214350906,0), (870571800,20982074672906,0), (887257919,1188587879733928,1), (888942600,1680386367969656,0), (910375200,757876374940031,1), 
  (911055600,1851565284628406,0), (914814119,1361210474003053,0), (920581200,12320009010656,0), (922298519,587605514500678,1), (922978919,1491760177912678,0), (930123119,266077886704303,1), 
  (946096200,1364220971297531,0), (947473319,1883409289641553,0), (972291600,1665949591865906,0), (976050119,1268402627621803,1), (993043800,1793611940554781,1), (1009729919,1002972186971428,0), 
  (1032847200,386644989415031,1), (1044770519,401989821738178,1), (1045450919,1306144485150178,0), (1106686919,1213336638768928,1), (1125381600,1201910359959656,1), (1132866000,369320858090531,0), 
  (1133206200,1988095938638156,0), (1147510919,1866085158317053,1), (1163484000,276513011709281,1), (1167242519,216374128975678,0), (1194102000,183705165328031,1), (1194442200,1802480245875656,0), 
  (1205328600,6751538227781,0), (1213169519,1218698869893178,1), (1224720000,90897318946781,0), (1225076519,2034376719755053,1), (1234261919,1377297167375803,0), (1236303119,1945899906204928,1), 
  (1243787519,1172294946702553,1), (1244467919,2076449610114553,0), (1285956000,2049142877591156,0), (1286312519,1941568873373803,0), (1289714519,30758436213178,1), (1317594600,381076518632156,1), 
  (1318615200,949679257461281,0), (1348212600,288268672250906,1), (1351630919,842105253243928,0), (1366259519,986679253940053,0), (1392454919,1494853772792053,0), (1403681519,1406376959241928,0), 
  (1404361919,166670371247053,1), (1422052319,92217854483428,1), (1426118400,99765624267656,0), (1461499200,1231196391484406,1), (1465597919,73862524865803,0), (1466602200,1930348834223156,0), 
  (1470684600,2060898538132781,0), (1487354400,2058011182912031,0), (1488731519,801063561177553,0), (1494514919,2054794445958928,1), (1509483719,507584526954178,1), (1514926919,1309238080029553,0), 
  (1522735200,1045580698721906,0), (1526833919,2124915929891428,1), (1531256519,1570337487848803,1), (1531920600,1875282845370281,0), (1532941200,300024332792531,0), (1538724600,2092865685219656,1), 
  (1553353200,952772852340656,1), (1554033600,2046461762029031,1), (1560837600,120183350471531,1), (1563559200,207216486411281,1), (1570719719,414776680572928,1), (1576162919,1216430233648303,1), 
  (1579208400,1779587643768281,1), (1587389519,1127953420098178,1), (1589074200,1559117448698156,1), (1591455600,27375504090281,1), (1603378919,936975496211428,1), (1605760319,1957655566746553,0), 
  (1611203519,615447868415053,0), (1615269600,1860846069266531,0), (1637398919,1123622387267053,0), (1650310200,1373501755935656,0), (1650326519,1151670980840053,0), (1663934519,2083874237825053,0), 
  (1676505600,1675230376504031,1), (1680928200,1280693909554406,1), (1711546200,1187886063173156,1), (1711562519,1058863134458803,0), (1737741600,1489614683741531,1), (1775844000,564217335491156,1), 
  (1776184200,39131164631906,0), (1787086919,658551957067678,0), (1788091200,955866447220031,1), (1790488919,891602771313928,0), (1806462000,471409489109906,1), (1818709200,863058600838781,1), 
  (1830972719,1092273959156053,0), (1837080000,378601642728656,1), (1837420200,1997376723276281,1), (1848306600,201648015628406,1), (1849343519,1921976105804428,0), (1850704319,1586424181221553,0), 
  (1851724919,798794924932678,0), (1852745519,11165668643803,0), (1879945200,677442908076281,1), (1894590119,2020146183309928,0), (1928934000,100178103584906,1), (1929274200,1718953184132531,1), 
  (1953444719,906658266393553,0), (1955826119,1927338336928678,1), (1960572600,575972996032781,0), (1961593200,1144575734861906,1), (1971799200,399019368932531,0), (1974196919,613179232170178,0), 
  (1997994600,700747989500906,0), (2002417200,306211522551281,1), (2017062119,1834530490547428,0), (2030329919,170795164419553,1), (2033035200,213403676170031,0), (2033051519,1643552566660678,0), 
  (2064673800,689198568617906,0), (2078298119,1741722644166178,0), (2089848600,422324450357156,1), (2092586519,1434219313156303,0), (2093607119,646590056867428,1), (2099714400,201854255287031,0), 
  (2104477200,1426092868885031,0), (2111977919,1476292203515803,1), (2130332400,109046408905781,0), (2131709519,1970442425581303,0), (2137152719,628234727249803,1), (2142579600,500695520634656,1), 
  (2155523519,1457936873898178,1), (2156527800,410775029474156,1), (2157904919,334755693026428,1), (2172193319,27252362016553,1), (2174898600,2070179322770906,0), (2181702600,143900911213406,1), 
  (2200770119,1556106951403678,0), (2206537200,402112963811906,0), (2216759519,1365129027516928,0), (2219140919,241947846645178,0), (2222186400,1974484121168906,0), (2234433600,222271981490906,0), 
  (2248381800,132351490330406,1), (2277315119,368166517723678,1), (2280376919,149140000263928,0), (2295685919,1197868664372053,1), (2309617800,2090597048974781,0), (2312679600,1652544014055281,1), 
  (2315417519,1692018886437553,0), (2330726519,596886299138803,0), (2351818919,755484596621428,1), (2356921919,1105060817990803,0), (2357586000,944729505654281,1), (2368148519,1016584004440678,1), 
  (2392642919,1408233116169553,1), (2418822000,759113812891781,0), (2431069200,1150762924620656,1), (2445373919,732798234172678,1), (2458981919,1665001491157678,1), (2479393919,919445125228303,1), 
  (2480398200,48411949270031,0), (2499125519,1413595347293803,1), (2511032519,85411945748803,0), (2520217919,1572193644776428,1), (2522259119,2140796383605553,0), (2522923200,872339385476906,1), 
  (2530423919,127484836108303,0), (2540629919,826637278847053,0), (2567845919,547182541410178,1), (2571912000,295074580985531,0), (2572252200,1913849661533156,1), (2575670519,225654913613803,1), 
  (2579736600,1081260159664031,0), (2601865919,733829432465803,0), (2614777200,593915846333156,0), (2636906519,132847067232553,1), (2637586919,1037001730644553,1), (2644374600,2076366512529656,1), 
  (2676013200,408300153570656,0), (2702208600,710028774139031,1), (2712074400,489558579068906,0), (2714131919,1992922548371428,1), (2732826600,617220927757781,1), (2747455200,1620989346285656,0), 
  (2773310400,303942886306406,1), (2780470919,105829671952678,0), (2795439719,702481004354803,1), (2813810519,1532183151003178,1), (2818897200,689817287593781,1), (2820614519,1998284779495678,0), 
  (2824680600,338797388614031,0), (2832521519,670101377950678,0), (2839309200,1342565807141906,0), (2846793600,509976305272781,0), (2865164400,25519347162656,1), (2873345519,1322849897498803,1), 
  (2889334919,1131871973612053,1), (2917911719,516865311592303,0), (2921977800,234440121349781,0), (2925039600,1940248337837156,1), (2934581519,1230042051117553,0), (2955657600,1847440491455906,0), 
  (2995817519,1137234204736303,1), (2997518519,1253759611859428,1), (3000564000,1139625983054906,0), (3047511600,1569016952312156,0), (3057053519,1044426358355053,0), (3073042919,853448434468303,1), 
  (3074047200,1345659402021281,0), (3076444919,1086499248714553,0), (3078129600,1476209105930906,1), (3092418000,861202443911156,0), (3101619719,238441772448553,1), (3104665200,1252851555640031,0), 
  (3108747600,1383401259549656,0), (3123376200,243308426670656,0), (3134262600,591440970429656,0), (3134278919,760640588087053,0), (3160798200,368083420138781,1), (3161478600,1461772329827156,1), 
  (3165237119,1166313996602428,0), (3165901200,1067235862877531,0), (3178164719,1194362590175428,0), (3180546119,71181409303678,0), (3214890000,489971058386156,0), (3215230200,2108746138933781,0), 
  (3222714600,1276156637064656,0), (3241782119,2122234814329303,0), (3245848200,2015938292552531,0), (3247549200,1534368689663156,1), (3257771519,1931256890442553,1), (3260152919,808075709570803,0), 
  (3283950600,1090540944302156,1), (3295193519,207093344337553,1), (3303018119,2029426967948053,1), (3316285919,365691641820178,0), (3345186600,904925251539656,1), (3357109919,1018440161368303,1), 
  (3379563119,841486534268053,0), (3383629200,1598302983836906,0), (3385670400,591647210088281,1), (3397933919,1671188680916428,1), (3409840919,343005279371428,1), (3423448919,1275208536356428,1), 
  (3428535600,890488475435906,0), (3441479519,1652833351298803,1), (3443860919,529652170427053,0), (3455751600,1760819834833406,1), (3459169919,1578380834535178,0), (3461875200,884713764994406,0), 
  (3475499519,1839480242354428,1), (3486726119,1751003428804303,0), (3494210519,977398469301928,0), (3494890919,1881553132713928,0), (3502715519,1560025504917553,1), (3506101200,1227071598311906,0), 
  (3520389600,612064936292156,0), (3536379000,1659349922789906,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (2143861251406875, 1, [
  (356519,1941186383924288,0), (2397719,1077454693602788,0), (19747919,167319080090663,1), (26211719,1719891230219663,1), (33015719,984646847221538,0), (55468919,59043259312538,1), 
  (57510119,1339172820397913,1), (68736719,876371026443413,0), (89488919,670543847135663,0), (92210519,1662762844780538,1), (94251719,799031154459038,1), (113983319,1025069820312038,1), 
  (120106919,577736000754413,0), (133714919,1251108486165038,1), (148683719,1348659844694663,1), (172837919,1847141099591288,1), (179982119,967941434872913,1), (184064519,1384339305636788,1), 
  (186105719,520607615315288,1), (196311719,489671666521538,0), (209919719,1163044151932163,0), (214682519,1291531459255538,0), (216723719,427799768934038,1), (225568919,972684947021288,1), 
  (247341719,334991922552788,1), (271836119,689517895729163,0), (302454119,596710049347913,0), (313680719,133908255393413,0), (317422919,694261407877538,1), (643334519,2136082861324913,0), 
  (645375719,1272351171003413,0), (662725919,362215557491288,0), (667828919,346747583094413,1), (671230919,1051056017298788,0), (693343919,269407711110038,0), (698446919,253939736713163,0), 
  (711714719,1071267503844038,0), (715456919,1631620656328163,1), (726343319,1312774144093913,1), (735188519,1857659322181163,0), (737229719,993927631859663,1), (747435719,962991683065913,1), 
  (756961319,1219966297712663,1), (761724119,1348453605036038,0), (763084919,772632478155038,0), (790300919,2119377448976288,1), (791661719,1543556322095288,0), (792342119,1255645758654788,1), 
  (808671719,777375990303413,0), (815815919,2042037576991913,0), (820918919,2026569602595038,1), (822279719,1450748475714038,1), (822960119,1162837912273538,0), (829083719,715504092715913,1), 
  (837928919,1260389270803163,1), (839289719,684568143922163,1), (851536919,1933761756213788,0), (852897719,1357940629332788,0), (853578119,1070030065892288,0), (857660519,1486427936656163,1), 
  (868546919,1167581424421913,1), (890319719,529888399953413,1), (914814119,884414373129788,0), (926040719,421612579175288,1), (956658719,328804732794038,0), (960400919,889157885278163,1), 
  (961761719,313336758397163,0), (1288353719,1467247648404038,0), (1297198919,2012132826491288,1), (1305703919,557112034891913,0), (1312167719,2109684185020913,0), (1318971719,1374439802022788,0), 
  (1341424919,448836214113788,0), (1354692719,1266163981244663,1), (1358434919,1826517133728788,0), (1369321319,1507670621494538,1), (1373403719,1924068492258413,1), (1375444919,1060336801936913,1), 
  (1380207719,1188824109260288,1), (1404702119,1543350082436663,1), (1419670919,1640901440966288,1), (1430557319,1322054928732038,0), (1433278919,170412674970038,0), (1435320119,1450542236055413,1), 
  (1465938119,1357734389674163,1), (1480906919,1455285748203788,0), (1482267719,879464621322788,1), (1522411319,1043631389588288,0), (1557792119,1079310850530413,0), (1599636719,523701210194663,1), 
  (1604739719,508233235797788,0), (1929290519,382014564719288,0), (1931331719,1662144125804663,1), (1948681919,752008512292538,0), (1955145719,160719411014663,0), (1957186919,1440848972100038,1), 
  (1986444119,1923862252599788,1), (2001412919,2021413611129413,1), (2016381719,2118964969659038,1), (2021144519,103591025575538,0), (2023185719,1383720586660913,1), (2033391719,1352784637867163,1), 
  (2042917319,1609759252513913,1), (2047680119,1738246559837288,0), (2049040919,1162425432956288,1), (2053803719,1290912740279663,1), (2073535319,1516951406132663,1), (2076256919,365309152370663,0), 
  (2094627719,1167168945104663,1), (2106874919,272501305989413,0), (2108235719,1840541430515288,0), (2110276919,976809740193788,0), (2112998519,1969028737838663,1), (2115039719,1105297047517163,0), 
  (2123884919,1650182225604413,0), (2125245719,1074361098723413,1), (2137492919,179693459608163,0), (2140894919,884001893812538,1), (2145657719,1012489201135913,0), (2154502919,1557374379223163,1), 
  (2165389319,1238527866988913,0), (2168110919,86885613226913,0), (2174234519,1783413045076163,1), (2176275719,919681354754663,1), (2200770119,1274207327931038,1), (2211996719,811405533976538,1), 
  (2246356919,1278950840079413,0), (2574309719,1857040603205288,0), (2583154919,258064529885663,0), (2596762919,931437015296288,1), (2604927719,1764232756824038,0), (2627380919,838629168915038,1), 
  (2629422119,2118758730000413,0), (2640648719,1655956936045913,1), (2644390919,72448837123163,1), (2655277319,1897463576295788,0), (2659359719,170000195652788,0), (2661400919,1450129756738163,1), 
  (2676369719,1547681115267788,0), (2696781719,1485809217680288,1), (2716513319,1711847883533288,1), (2721276119,1840335190856663,0), (2744749919,482865757786913,0), (2749852919,467397783390038,0), 
  (2751213719,2035437907915913,0), (2753254919,1171706217594413,0), (2783872919,1078898371213163,0), (2786594519,2071117368858038,0), (2797480919,1752270856623788,1), (2808367319,1433424344389538,0), 
  (2811088919,281782090627538,0), (2843748119,1469103805331663,0), (2854974719,1006302011377163,1), (3165237119,494621418328538,0), (3176463719,31819624374038,1), (3210823919,499364930476913,0), 
  (3217287719,2051937080605913,1), (3226132919,452961007286288,1), (3234637919,1141801467093788,0), (3239740919,1126333492696913,0), (3272400119,169793955994163,1), (3283626719,1850853413446538,0), 
  (3287368919,267345314523788,1), (3302337719,364896673053413,0), (3319347719,1742577592668413,1), (3328873319,1999552207315163,1), (3339759719,1680705695080913,0), (3348604919,81729621761288,0), 
  (3394191719,86473133909663,0), (3400995719,1495090002318413,1), (3409840919,2039975180405663,0), (3411201719,1464154053524663,0), (3424809719,2137526538935288,0), (3431613719,1402282155937163,0), 
  (3454066919,476678568028163,1), (3462231719,1309474309555913,0), (3486726119,1664000282732288,1), (3528570719,1108390642396538,1), (3536379000,1,1)
])

private def orbList_0 : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15]
private lemma orbList_0_ok : ∀ o ∈ orbList_0, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_1 : List Orbit := [orb16, orb17, orb18, orb19, orb20]
private lemma orbList_1_ok : ∀ o ∈ orbList_1, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbitTable : List Orbit := orbList_0 ++ (orbList_1)

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok (orbList_1_ok)

private lemma rowChunk_0 : checkRows orbitTable [976925, 980390, 990995, 1091585, 1092215, 1097570, 1099565, 1101665, 1108595, 1109225, 1112690, 1119095, 1119935, 1120565, 1126655, 1128545, 1132745, 1137365, 1144820, 1147025, 1148285, 1148915, 1152065, 1156265, 1157735, 1158365, 1161095, 1167815, 1175375, 1184825, 1188290, 1189445] [
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,0,41),(14,0,36),(6,0,24),(12,0,94),(15,0,277),(11,0,341),(3,0,123),(4,0,137),(7,0,115),(8,0,121),(16,0,275),(17,0,263),(9,0,46),(10,0,40),(13,0,243),(18,0,16),(19,0,319),(20,0,154),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,48,41),(14,129,185),(6,109,158),(12,41,150),(15,54,324),(11,205,192),(3,249,84),(4,249,63),(7,280,74),(8,106,243),(16,201,139),(17,199,125),(9,345,55),(10,117,176),(13,161,55),(18,185,215),(19,29,342),(20,0,155),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,23,70),(14,109,8),(6,79,174),(12,137,264),(15,184,118),(11,188,222),(3,203,213),(4,6,19),(7,329,133),(8,303,115),(16,57,342),(17,155,87),(9,29,148),(10,13,139),(13,5,266),(18,76,127),(19,162,128),(20,0,156),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,68,2),(14,52,53),(6,143,144),(12,164,165),(15,77,78),(11,24,25),(3,111,116),(4,311,313),(7,250,251),(8,315,317),(16,242,243),(17,167,168),(9,153,154),(10,55,57),(13,69,70),(18,20,21),(19,17,18),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,62,10),(14,57,60),(6,88,92),(12,142,144),(15,327,328),(11,322,323),(3,131,139),(4,349,1),(7,180,181),(8,218,220),(16,319,320),(17,235,236),(9,344,346),(10,166,174),(13,296,298),(18,56,60),(19,189,190),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,7,33),(14,202,28),(6,45,75),(12,109,120),(15,131,137),(11,339,1),(3,66,177),(4,353,125),(7,253,264),(8,22,32),(16,46,49),(17,307,313),(9,202,237),(10,264,310),(13,57,60),(18,3,18),(19,346,349),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,69,70),(14,114,164),(6,104,142),(12,200,209),(15,31,35),(11,209,234),(3,53,198),(4,17,172),(7,138,151),(8,150,165),(16,198,203),(17,10,15),(9,99,147),(10,229,270),(13,50,59),(18,107,128),(19,338,341),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,48,41),(14,129,185),(6,109,158),(12,129,150),(15,94,101),(11,126,155),(3,335,165),(4,288,116),(7,124,142),(8,33,54),(16,328,337),(17,239,245),(9,34,91),(10,153,213),(13,80,88),(18,227,253),(19,192,199),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,60,41),(14,186,63),(6,73,149),(12,203,225),(15,201,209),(11,170,226),(3,141,87),(4,40,342),(7,26,52),(8,262,293),(16,55,71),(17,312,323),(9,13,114),(10,22,124),(13,45,63),(18,255,311),(19,246,252),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,53,47),(14,190,74),(6,20,97),(12,187,211),(15,110,122),(11,114,164),(3,159,113),(4,80,38),(7,293,330),(8,158,198),(16,129,137),(17,35,47),(9,204,309),(10,141,238),(13,273,293),(18,291,355),(19,54,59),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,19,47),(14,112,13),(6,138,228),(12,218,248),(15,164,177),(11,315,23),(3,54,72),(4,317,337),(7,240,279),(8,272,311),(16,339,7),(17,242,256),(9,197,319),(10,244,21),(13,76,91),(18,129,192),(19,78,85),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,36,55),(14,56,199),(6,94,215),(12,167,206),(15,163,183),(11,116,201),(3,142,259),(4,286,54),(7,308,23),(8,21,75),(16,298,315),(17,72,98),(9,21,181),(10,320,131),(13,204,231),(18,133,217),(19,165,179),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,28,10),(14,62,3),(6,207,59),(12,138,186),(15,41,65),(11,149,249),(3,44,189),(4,102,250),(7,93,146),(8,110,164),(16,278,296),(17,180,192),(9,274,86),(10,4,173),(13,154,179),(18,180,262),(19,25,41),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,21,18),(14,68,11),(6,154,14),(12,111,168),(15,306,318),(11,90,181),(3,55,208),(4,147,300),(7,31,79),(8,9,64),(16,344,18),(17,244,262),(9,111,283),(10,122,281),(13,18,46),(18,219,305),(19,201,210),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,42,63),(14,115,94),(6,8,163),(12,214,269),(15,180,202),(11,95,213),(3,304,218),(4,76,343),(7,123,195),(8,147,216),(16,103,119),(17,221,246),(9,194,47),(10,304,161),(13,42,77),(18,202,308),(19,21,36),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,22,2),(14,128,113),(6,114,13),(12,158,212),(15,263,291),(11,272,36),(3,353,287),(4,217,156),(7,255,326),(8,182,249),(16,308,331),(17,75,108),(9,58,276),(10,300,167),(13,348,37),(18,312,68),(19,172,184),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,61,26),(14,169,172),(6,125,39),(12,30,76),(15,39,73),(11,108,245),(3,211,225),(4,10,31),(7,232,311),(8,285,25),(16,187,212),(17,201,227),(9,272,159),(10,142,28),(13,64,101),(18,187,313),(19,211,226),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,14,26),(14,198,20),(6,194,123),(12,174,239),(15,112,147),(11,137,287),(3,201,284),(4,91,201),(7,275,25),(8,100,189),(16,240,277),(17,23,51),(9,260,174),(10,177,88),(13,284,321),(18,95,228),(19,354,16),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,21,18),(14,159,11),(6,154,119),(12,63,168),(15,309,343),(11,77,252),(3,71,290),(4,354,238),(7,6,91),(8,129,230),(16,90,128),(17,324,13),(9,51,4),(10,200,156),(13,75,127),(18,153,315),(19,8,28),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,80,2),(14,64,145),(6,103,80),(12,155,241),(15,194,227),(11,41,221),(3,291,207),(4,161,62),(7,82,184),(8,107,214),(16,159,190),(17,48,70),(9,7,332),(10,81,50),(13,145,200),(18,277,89),(19,62,84),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,67,18),(14,77,166),(6,1,248),(12,105,205),(15,17,53),(11,277,106),(3,322,250),(4,248,185),(7,281,48),(8,246,10),(16,304,340),(17,185,216),(9,44,17),(10,311,279),(13,229,295),(18,1,156),(19,40,61),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,61,26),(14,85,172),(6,212,204),(12,80,189),(15,280,310),(11,214,48),(3,338,276),(4,289,232),(7,213,323),(8,139,248),(16,27,61),(17,252,293),(9,228,215),(10,77,60),(13,98,158),(18,37,195),(19,209,231),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,30,63),(14,104,208),(6,222,221),(12,287,79),(15,205,240),(11,268,113),(3,59,57),(4,150,148),(7,194,310),(8,306,84),(16,29,70),(17,253,295),(9,124,123),(10,303,301),(13,152,205),(18,204,33),(19,317,336),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,68,2),(14,136,53),(6,231,247),(12,154,250),(15,317,18),(11,100,316),(3,260,340),(4,309,21),(7,174,294),(8,77,199),(16,262,307),(17,29,60),(9,338,8),(10,144,164),(13,209,285),(18,87,272),(19,3,27),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,53,47),(14,153,74),(6,20,43),(12,93,211),(15,126,173),(11,83,294),(3,187,274),(4,182,279),(7,230,19),(8,63,188),(16,310,9),(17,187,229),(9,79,112),(10,288,327),(13,24,86),(18,164,13),(19,44,64),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,46,55),(14,160,86),(6,236,262),(12,72,194),(15,38,86),(11,16,238),(3,202,302),(4,223,324),(7,158,286),(8,295,87),(16,37,76),(17,257,302),(9,270,308),(10,65,102),(13,248,315),(18,201,51),(19,212,238),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,20,33),(14,179,116),(6,192,227),(12,4,102),(15,15,60),(11,231,102),(3,147,295),(4,167,318),(7,77,208),(8,83,208),(16,213,266),(17,208,255),(9,41,90),(10,98,150),(13,150,211),(18,8,203),(19,219,247),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,34,2),(14,19,200),(6,255,54),(12,65,202),(15,154,200),(11,178,74),(3,60,329),(4,151,60),(7,106,249),(8,113,260),(16,45,92),(17,259,309),(9,310,50),(10,47,135),(13,39,109),(18,26,245),(19,215,243),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,39,10),(14,80,95),(6,168,3),(12,127,262),(15,168,216),(11,160,88),(3,226,271),(4,302,348),(7,267,86),(8,244,60),(16,178,233),(17,55,105),(9,128,266),(10,35,169),(13,220,311),(18,93,346),(19,73,104),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,25,41),(14,155,5),(6,191,60),(12,118,273),(15,267,323),(11,326,275),(3,89,299),(4,233,90),(7,217,50),(8,61,235),(16,191,257),(17,56,114),(9,170,5),(10,16,211),(13,16,106),(18,258,176),(19,76,112),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,72,41),(14,72,161),(6,33,197),(12,166,31),(15,313,33),(11,167,130),(3,341,258),(4,118,30),(7,167,13),(8,174,13),(16,63,127),(17,266,329),(9,160,20),(10,134,340),(13,176,276),(18,103,38),(19,105,131),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,60,41),(14,186,63),(6,249,149),(12,265,134),(15,331,51),(11,352,321),(3,75,20),(4,307,260),(7,260,102),(8,213,56),(16,244,311),(17,217,285),(9,155,24),(10,52,253),(13,226,326),(18,163,99),(19,234,260),(20,0,29),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [1290035, 1290665, 1296020, 1297595, 1298645, 1305470, 1307045, 1311140, 1312295, 1315655, 1318385, 1319015, 1322165, 1325105, 1326575, 1326995, 1335395, 1335815, 1336025, 1341065, 1343270, 1344845, 1345265, 1345475, 1347365, 1350095, 1350515, 1354295, 1354715, 1354925, 1356185, 1359545] [
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,24,55),(14,126,110),(6,42,117),(12,5,36),(15,233,8),(11,184,125),(3,331,263),(4,255,195),(7,185,219),(8,226,259),(16,89,206),(17,228,12),(9,286,28),(10,85,186),(13,302,136),(18,111,351),(19,86,146),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,17,63),(14,132,118),(6,259,67),(12,270,14),(15,151,271),(11,127,67),(3,349,293),(4,292,242),(7,114,147),(8,123,156),(16,157,291),(17,301,68),(9,121,221),(10,198,296),(13,162,2),(18,144,28),(19,255,308),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,45,2),(14,71,89),(6,217,47),(12,244,284),(15,288,72),(11,144,99),(3,282,332),(4,299,339),(7,188,238),(8,269,309),(16,224,20),(17,26,150),(9,327,109),(10,306,89),(13,289,124),(18,96,348),(19,63,130),(20,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,30,63),(14,187,208),(6,222,57),(12,48,79),(15,244,29),(11,174,133),(3,154,221),(4,47,131),(7,17,57),(8,12,59),(16,226,24),(17,27,152),(9,100,243),(10,71,214),(13,128,330),(18,177,80),(19,298,5),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,19,47),(14,196,13),(6,223,66),(12,26,54),(15,105,237),(11,308,274),(3,283,34),(4,350,85),(7,12,51),(8,292,4),(16,124,252),(17,136,270),(9,71,218),(10,29,181),(13,144,340),(18,242,135),(19,228,286),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,32,33),(14,147,204),(6,239,111),(12,238,6),(15,42,187),(11,305,291),(3,157,1),(4,229,75),(7,137,200),(8,90,146),(16,237,35),(17,30,160),(9,19,203),(10,282,128),(13,73,287),(18,263,182),(19,67,136),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,15,10),(14,51,120),(6,242,122),(12,45,83),(15,3,149),(11,333,325),(3,7,240),(4,328,222),(7,302,28),(8,170,234),(16,239,40),(17,31,162),(9,142,336),(10,59,243),(13,277,129),(18,7,275),(19,300,15),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,56,18),(14,188,69),(6,36,206),(12,56,116),(15,312,111),(11,121,124),(3,269,228),(4,263,215),(7,178,246),(8,183,253),(16,170,322),(17,305,95),(9,322,193),(10,272,151),(13,305,159),(18,230,157),(19,139,214),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,44,18),(14,96,189),(6,252,161),(12,177,227),(15,329,130),(11,302,312),(3,9,336),(4,95,65),(7,269,11),(8,222,290),(16,22,155),(17,258,53),(9,321,196),(10,204,79),(13,346,207),(18,292,233),(19,271,332),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,9,2),(14,117,26),(6,156,74),(12,58,128),(15,229,21),(11,97,122),(3,316,354),(4,83,132),(7,113,198),(8,238,313),(16,279,74),(17,288,69),(9,282,172),(10,2,242),(13,122,335),(18,124,79),(19,87,155),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,65,63),(14,141,58),(6,107,37),(12,266,47),(15,206,340),(11,313,338),(3,257,345),(4,32,127),(7,36,116),(8,19,102),(16,116,261),(17,238,39),(9,52,311),(10,38,293),(13,23,241),(18,280,236),(19,99,174),(20,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,58,70),(14,148,66),(6,50,254),(12,245,39),(15,120,261),(11,253,285),(3,270,15),(4,71,178),(7,304,49),(8,258,3),(16,175,334),(17,308,103),(9,238,150),(10,154,69),(13,244,108),(18,319,267),(19,264,330),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,27,26),(14,174,108),(6,58,11),(12,151,223),(15,37,190),(11,304,346),(3,352,148),(4,294,78),(7,289,40),(8,86,172),(16,181,338),(17,310,107),(9,133,69),(10,31,314),(13,301,165),(18,134,102),(19,22,107),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,78,33),(14,191,149),(6,180,139),(12,52,141),(15,326,141),(11,261,309),(3,186,30),(4,9,224),(7,66,163),(8,55,155),(16,289,86),(17,291,80),(9,320,268),(10,339,277),(13,271,142),(18,299,270),(19,91,167),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,64,77),(14,201,170),(6,234,203),(12,18,81),(15,138,283),(11,240,290),(3,99,313),(4,237,105),(7,120,225),(8,42,140),(16,336,135),(17,100,251),(9,60,15),(10,143,105),(13,78,310),(18,34,12),(19,120,202),(20,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,59,55),(14,205,175),(6,17,253),(12,291,68),(15,80,231),(11,80,135),(3,223,104),(4,152,12),(7,192,295),(8,89,192),(16,142,300),(17,144,300),(9,185,144),(10,336,285),(13,219,97),(18,55,39),(19,240,302),(20,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,56,18),(14,61,69),(6,36,40),(12,28,116),(15,320,139),(11,101,183),(3,288,312),(4,133,153),(7,140,261),(8,298,80),(16,270,79),(17,38,189),(9,261,269),(10,6,14),(13,1,234),(18,162,168),(19,304,37),(20,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,51,77),(14,65,79),(6,90,100),(12,16,98),(15,266,81),(11,298,27),(3,69,103),(4,23,58),(7,214,332),(8,7,126),(16,88,235),(17,71,237),(9,38,49),(10,206,215),(13,151,32),(18,188,193),(19,71,145),(20,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,49,26),(14,67,83),(6,251,260),(12,10,87),(15,242,45),(11,45,128),(3,303,344),(4,168,207),(7,76,191),(8,202,312),(16,341,146),(17,102,261),(9,97,110),(10,127,137),(13,215,104),(18,199,207),(19,123,206),(20,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,80,2),(14,107,145),(6,103,137),(12,135,241),(15,251,64),(11,269,14),(3,70,193),(4,155,280),(7,183,312),(8,58,185),(16,197,23),(17,315,122),(9,217,256),(10,348,42),(13,225,118),(18,125,145),(19,26,117),(20,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,58,70),(14,22,66),(6,50,95),(12,207,39),(15,127,286),(11,237,345),(3,289,105),(4,301,111),(7,274,62),(8,38,167),(16,282,94),(17,41,195),(9,177,229),(10,228,274),(13,304,193),(18,251,279),(19,82,159),(20,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,43,47),(14,135,192),(6,55,105),(12,24,124),(15,87,245),(11,264,18),(3,161,342),(4,49,244),(7,90,227),(8,119,255),(16,286,99),(17,42,198),(9,300,9),(10,346,61),(13,148,40),(18,350,19),(19,309,46),(20,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,38,26),(14,140,197),(6,110,165),(12,8,110),(15,28,195),(11,104,218),(3,272,132),(4,315,162),(7,159,299),(8,163,296),(16,104,258),(17,74,247),(9,75,139),(10,191,246),(13,303,188),(18,14,49),(19,74,149),(20,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,36,55),(14,143,199),(6,9,51),(12,288,101),(15,339,167),(11,200,319),(3,175,14),(4,88,297),(7,27,154),(8,15,153),(16,8,162),(17,106,269),(9,137,206),(10,116,183),(13,12,267),(18,23,59),(19,125,213),(20,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,16,77),(14,163,17),(6,116,181),(12,222,50),(15,92,253),(11,17,142),(3,210,92),(4,226,103),(7,145,290),(8,47,191),(16,202,31),(17,317,128),(9,3,83),(10,113,189),(13,329,214),(18,122,159),(19,273,345),(20,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,71,55),(14,181,50),(6,70,141),(12,143,258),(15,70,235),(11,232,6),(3,162,82),(4,177,93),(7,65,211),(8,169,310),(16,54,209),(17,271,81),(9,125,220),(10,145,232),(13,222,125),(18,278,328),(19,278,1),(20,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,66,33),(14,183,55),(6,124,200),(12,122,246),(15,10,181),(11,76,207),(3,273,215),(4,72,3),(7,130,278),(8,217,18),(16,207,39),(17,318,132),(9,253,347),(10,338,83),(13,21,278),(18,303,2),(19,32,118),(20,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,29,77),(14,1,105),(6,78,170),(12,13,140),(15,197,13),(11,70,211),(3,11,13),(4,331,335),(7,45,196),(8,276,91),(16,294,111),(17,45,205),(9,339,102),(10,331,103),(13,300,197),(18,155,218),(19,313,52),(20,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,24,55),(14,4,110),(6,135,224),(12,285,119),(15,142,301),(11,265,58),(3,144,151),(4,251,261),(7,107,259),(8,321,135),(16,109,272),(17,78,254),(9,116,233),(10,179,283),(13,84,338),(18,179,243),(19,77,158),(20,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,22,2),(14,6,113),(6,27,118),(12,278,113),(15,108,275),(11,3,150),(3,35,41),(4,15,29),(7,316,119),(8,175,324),(16,14,172),(17,110,281),(9,179,299),(10,101,218),(13,160,61),(18,191,252),(19,129,218),(20,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,8,18),(14,16,127),(6,196,21),(12,234,67),(15,282,106),(11,246,34),(3,56,91),(4,115,146),(7,170,328),(8,307,124),(16,149,323),(17,249,63),(9,209,335),(10,326,111),(13,254,156),(18,261,335),(19,113,198),(20,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,57,2),(14,43,178),(6,89,205),(12,131,268),(15,178,336),(11,35,195),(3,12,107),(4,98,200),(7,20,177),(8,325,148),(16,67,223),(17,274,94),(9,167,315),(10,130,262),(13,19,290),(18,98,170),(19,281,7),(20,0,61),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [1366265, 1373825, 1377290, 1386740, 1387895, 1388315, 1489115, 1491845, 1494470, 1496465, 1498565, 1505495, 1509590, 1510745, 1514105, 1515365, 1515995, 1517465, 1525025, 1529645, 1533005, 1533845, 1534475, 1543925, 1548545, 1548965, 1561355, 1572275, 1585190, 1586765, 1686935, 1687565] [
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,71,55),(14,97,50),(6,162,32),(12,210,60),(15,304,135),(11,340,165),(3,275,143),(4,74,293),(7,47,218),(8,23,201),(16,221,59),(17,326,146),(9,85,273),(10,80,249),(13,269,177),(18,116,210),(19,277,2),(20,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,75,63),(14,158,154),(6,68,243),(12,259,132),(15,314,157),(11,327,179),(3,102,90),(4,240,227),(7,210,55),(8,149,1),(16,33,200),(17,116,298),(9,258,135),(10,68,287),(13,93,17),(18,184,304),(19,135,235),(20,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,42,63),(14,76,94),(6,188,106),(12,15,182),(15,22,208),(11,171,33),(3,355,49),(4,126,171),(7,152,15),(8,263,116),(16,234,78),(17,328,158),(9,252,146),(10,182,78),(13,260,184),(18,31,148),(19,161,257),(20,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,28,10),(14,152,3),(6,207,171),(12,7,186),(15,133,311),(11,331,225),(3,214,77),(4,44,266),(7,101,322),(8,85,291),(16,249,93),(17,334,173),(9,293,242),(10,163,121),(13,49,333),(18,197,5),(19,166,262),(20,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,15,10),(14,51,120),(6,155,122),(12,99,9),(15,155,330),(11,157,64),(3,294,184),(4,245,135),(7,201,75),(8,118,333),(16,91,281),(17,287,120),(9,290,248),(10,84,44),(13,99,36),(18,260,72),(19,289,30),(20,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,11,70),(14,54,124),(6,210,185),(12,82,281),(15,90,278),(11,355,258),(3,73,308),(4,158,35),(7,265,139),(8,162,39),(16,253,98),(17,336,178),(9,63,25),(10,265,235),(13,252,185),(18,285,94),(19,50,141),(20,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,54,33),(14,2,180),(6,166,41),(12,103,172),(15,302,211),(11,289,156),(3,220,106),(4,228,119),(7,54,117),(8,30,97),(16,3,255),(17,20,267),(9,251,93),(10,227,76),(13,31,66),(18,248,354),(19,307,94),(20,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,28,10),(14,25,3),(6,113,10),(12,35,70),(15,279,192),(11,143,26),(3,168,98),(4,184,110),(7,317,43),(8,154,223),(16,179,105),(17,316,222),(9,16,227),(10,251,126),(13,294,324),(18,50,146),(19,318,106),(20,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,82,55),(14,151,142),(6,120,26),(12,77,153),(15,97,5),(11,306,193),(3,169,145),(4,235,219),(7,126,206),(8,180,251),(16,77,335),(17,76,2),(9,104,333),(10,341,216),(13,153,190),(18,189,306),(19,127,261),(20,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,62,10),(14,57,60),(6,184,92),(12,179,231),(15,338,258),(11,176,75),(3,152,167),(4,258,269),(7,22,89),(8,301,41),(16,230,147),(17,129,46),(9,2,246),(10,291,188),(13,147,187),(18,302,73),(19,121,256),(20,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,42,63),(14,76,94),(6,188,106),(12,90,182),(15,63,315),(11,91,349),(3,81,135),(4,160,210),(7,10,83),(8,194,268),(16,13,269),(17,22,278),(9,292,186),(10,217,119),(13,178,213),(18,70,190),(19,312,100),(20,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,52,63),(14,125,182),(6,147,99),(12,184,251),(15,169,84),(11,139,68),(3,231,51),(4,275,79),(7,241,1),(8,79,171),(16,87,6),(17,82,9),(9,271,212),(10,90,25),(13,146,196),(18,97,244),(19,6,144),(20,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,11,70),(14,54,124),(6,210,185),(12,195,281),(15,132,44),(11,282,219),(3,153,42),(4,199,73),(7,111,216),(8,92,197),(16,25,293),(17,24,292),(9,98,66),(10,315,267),(13,171,216),(18,330,126),(19,208,334),(20,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,81,70),(14,173,39),(6,160,136),(12,20,84),(15,153,67),(11,112,55),(3,234,149),(4,25,298),(7,212,319),(8,127,231),(16,196,130),(17,325,241),(9,96,70),(10,231,208),(13,217,286),(18,43,196),(19,325,116),(20,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,46,55),(14,194,86),(6,52,46),(12,198,1),(15,36,305),(11,262,216),(3,195,166),(4,16,344),(7,53,166),(8,144,257),(16,120,43),(17,5,268),(9,57,48),(10,36,23),(13,341,51),(18,225,48),(19,147,285),(20,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,35,70),(14,203,101),(6,219,216),(12,160,247),(15,215,143),(11,141,96),(3,222,212),(4,117,97),(7,254,32),(8,279,53),(16,259,173),(17,135,57),(9,84,80),(10,255,248),(13,82,143),(18,293,112),(19,126,267),(20,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,29,77),(14,1,105),(6,169,170),(12,139,228),(15,129,49),(11,85,42),(3,235,236),(4,157,159),(7,182,300),(8,179,288),(16,329,248),(17,204,126),(9,278,280),(10,32,33),(13,309,9),(18,336,149),(19,292,80),(20,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,13,41),(14,12,122),(6,225,233),(12,78,191),(15,276,204),(11,59,20),(3,155,180),(4,2,37),(7,242,24),(8,160,280),(16,30,302),(17,28,297),(9,14,26),(10,190,196),(13,111,174),(18,65,241),(19,320,114),(20,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,19,47),(14,70,13),(6,138,179),(12,145,248),(15,294,222),(11,46,29),(3,315,134),(4,179,326),(7,63,197),(8,286,82),(16,167,108),(17,166,88),(9,187,240),(10,178,225),(13,308,13),(18,120,334),(19,186,322),(20,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,53,47),(14,106,74),(6,202,258),(12,290,108),(15,12,293),(11,78,82),(3,301,196),(4,252,140),(7,105,245),(8,101,241),(16,218,154),(17,332,260),(9,176,257),(10,207,273),(13,163,230),(18,35,247),(19,331,124),(20,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,20,33),(14,130,116),(6,98,178),(12,185,23),(15,250,189),(11,224,248),(3,256,209),(4,241,192),(7,296,95),(8,120,265),(16,136,73),(17,8,290),(9,134,231),(10,3,109),(13,292,6),(18,214,92),(19,152,296),(20,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,11,70),(14,139,124),(6,210,18),(12,156,281),(15,145,74),(11,266,286),(3,171,133),(4,55,8),(7,81,234),(8,206,14),(16,112,48),(17,96,34),(9,39,140),(10,43,148),(13,221,307),(18,259,137),(19,20,170),(20,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,4,77),(14,146,134),(6,159,237),(12,136,256),(15,50,325),(11,203,223),(3,185,156),(4,100,64),(7,18,160),(8,103,256),(16,174,122),(17,171,101),(9,226,334),(10,158,250),(13,89,172),(18,296,172),(19,191,326),(20,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,73,26),(14,9,48),(6,182,30),(12,123,267),(15,162,99),(11,5,62),(3,43,179),(4,22,170),(7,303,121),(8,264,93),(16,185,134),(17,177,111),(9,267,76),(10,146,302),(13,237,327),(18,113,27),(19,194,333),(20,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,27,26),(14,46,108),(6,240,115),(12,272,126),(15,228,175),(11,38,107),(3,32,239),(4,107,320),(7,9,179),(8,78,252),(16,238,176),(17,337,280),(9,255,92),(10,180,10),(13,96,191),(18,24,290),(19,335,137),(20,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,22,2),(14,47,113),(6,27,175),(12,253,113),(15,174,114),(11,236,303),(3,160,26),(4,4,243),(7,73,244),(8,122,294),(16,58,5),(17,36,327),(9,30,222),(10,12,212),(13,247,334),(18,53,321),(19,102,253),(20,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,60,41),(14,144,63),(6,164,93),(12,163,42),(15,226,179),(11,348,103),(3,200,277),(4,18,122),(7,135,7),(8,254,108),(16,161,113),(17,19,314),(9,254,165),(10,308,222),(13,10,113),(18,32,349),(19,169,311),(20,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,32,33),(14,21,204),(6,239,218),(12,88,6),(15,134,89),(11,132,279),(3,321,242),(4,180,92),(7,141,33),(8,57,275),(16,210,169),(17,183,134),(9,35,6),(10,104,72),(13,323,81),(18,282,266),(19,203,350),(20,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,65,63),(14,15,58),(6,107,146),(12,133,47),(15,289,255),(11,138,324),(3,88,233),(4,333,139),(7,44,288),(8,328,232),(16,96,60),(17,49,16),(9,67,115),(10,195,240),(13,279,44),(18,294,324),(19,236,33),(20,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,48,41),(14,129,185),(6,109,158),(12,224,150),(15,248,217),(11,159,353),(3,292,127),(4,81,272),(7,207,109),(8,73,314),(16,101,66),(17,50,18),(9,189,249),(10,307,11),(13,121,250),(18,36,66),(19,115,275),(20,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,16,77),(14,73,17),(6,116,69),(12,261,50),(15,203,234),(11,153,317),(3,79,238),(4,130,287),(7,64,155),(8,40,134),(16,125,150),(17,11,44),(9,184,122),(10,149,86),(13,35,265),(18,310,274),(19,217,57),(20,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,9,2),(14,81,26),(6,64,19),(12,242,40),(15,115,152),(11,92,257),(3,94,255),(4,165,334),(7,3,88),(8,277,31),(16,182,216),(17,67,109),(9,27,318),(10,247,205),(13,261,132),(18,352,317),(19,23,224),(20,0,93),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [1692920, 1694915, 1695545, 1704575, 1709195, 1713815, 1715285, 1715915, 1719065, 1722005, 1723475, 1723895, 1725365, 1731455, 1732295, 1737965, 1741745, 1742165, 1742795, 1743635, 1744265, 1746995, 1747415, 1751195, 1752245, 1753715, 1756445, 1759805, 1760645, 1762535, 1763165, 1770725] [
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,38,26),(14,14,197),(6,23,5),(12,219,27),(15,254,292),(11,118,295),(3,37,296),(4,175,77),(7,68,176),(8,88,193),(16,267,303),(17,145,186),(9,232,208),(10,19,343),(13,22,256),(18,286,268),(19,196,31),(20,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,17,63),(14,132,118),(6,81,67),(12,22,89),(15,161,199),(11,335,166),(3,23,320),(4,196,142),(7,298,61),(8,211,318),(16,81,123),(17,194,231),(9,131,118),(10,328,312),(13,14,253),(18,52,42),(19,187,24),(20,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,11,70),(14,139,124),(6,28,18),(12,283,71),(15,76,109),(11,280,115),(3,38,350),(4,230,198),(7,222,334),(8,105,221),(16,148,180),(17,265,304),(9,323,312),(10,95,82),(13,236,120),(18,82,78),(19,343,197),(20,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,0,41),(14,0,36),(6,0,24),(12,0,94),(15,239,277),(11,244,105),(3,125,237),(4,253,355),(7,104,236),(8,224,8),(16,0,44),(17,219,263),(9,235,281),(10,233,261),(13,232,126),(18,229,250),(19,251,90),(20,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,37,41),(14,37,99),(6,56,108),(12,147,252),(15,303,344),(11,271,148),(3,109,298),(4,321,174),(7,144,284),(8,35,168),(16,51,102),(17,43,73),(9,225,295),(10,256,335),(13,92,339),(18,130,160),(19,43,248),(20,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,72,41),(14,72,161),(6,121,197),(12,293,114),(15,23,79),(11,300,191),(3,96,19),(4,41,322),(7,189,4),(8,190,329),(16,107,144),(17,200,250),(9,216,306),(10,294,39),(13,312,203),(18,45,83),(19,195,39),(20,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,57,2),(14,88,178),(6,186,256),(12,240,62),(15,176,223),(11,281,177),(3,5,306),(4,267,221),(7,250,56),(8,173,317),(16,143,193),(17,21,61),(9,305,56),(10,107,203),(13,117,15),(18,117,167),(19,230,72),(20,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,50,10),(14,93,184),(6,129,209),(12,220,53),(15,88,144),(11,217,123),(3,24,337),(4,304,274),(7,180,331),(8,72,220),(16,208,268),(17,77,133),(9,143,250),(10,219,322),(13,336,239),(18,152,206),(19,35,244),(20,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,19,47),(14,112,13),(6,138,228),(12,117,248),(15,4,57),(11,273,180),(3,97,115),(4,166,191),(7,162,321),(8,237,50),(16,214,274),(17,79,137),(9,42,162),(10,97,220),(13,34,299),(18,337,46),(19,148,352),(20,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,71,55),(14,133,50),(6,246,85),(12,38,170),(15,300,7),(11,227,145),(3,267,347),(4,247,310),(7,283,99),(8,207,27),(16,317,26),(17,59,117),(9,224,10),(10,56,193),(13,8,274),(18,139,209),(19,222,70),(20,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,56,18),(14,150,69),(6,36,153),(12,275,116),(15,104,160),(11,206,131),(3,194,279),(4,109,208),(7,8,165),(8,200,17),(16,21,75),(17,226,286),(9,316,113),(10,209,1),(13,173,79),(18,224,295),(19,254,108),(20,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,51,77),(14,156,79),(6,90,208),(12,255,98),(15,40,102),(11,49,330),(3,314,68),(4,7,129),(7,72,229),(8,242,65),(16,171,225),(17,275,335),(9,89,241),(10,48,199),(13,320,224),(18,246,325),(19,355,216),(20,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,37,41),(14,168,99),(6,151,6),(12,213,59),(15,198,249),(11,21,310),(3,232,6),(4,236,352),(7,124,297),(8,229,54),(16,220,287),(17,83,142),(9,183,343),(10,202,8),(13,135,41),(18,332,57),(19,38,250),(20,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,57,2),(14,207,178),(6,4,152),(12,29,180),(15,61,123),(11,28,337),(3,140,16),(4,181,51),(7,233,69),(8,26,204),(16,326,41),(17,62,123),(9,265,103),(10,37,226),(13,157,72),(18,318,64),(19,225,75),(20,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,48,41),(14,7,185),(6,109,261),(12,289,150),(15,296,6),(11,72,22),(3,39,278),(4,345,246),(7,26,202),(8,114,293),(16,305,19),(17,159,218),(9,164,12),(10,75,260),(13,95,11),(18,11,105),(19,88,294),(20,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,73,26),(14,49,48),(6,182,84),(12,96,267),(15,220,284),(11,239,210),(3,170,164),(4,11,5),(7,60,247),(8,210,62),(16,229,306),(17,89,156),(9,120,348),(10,67,290),(13,328,249),(18,326,86),(19,157,11),(20,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,35,70),(14,84,101),(6,133,53),(12,280,159),(15,52,121),(11,229,215),(3,244,305),(4,282,336),(7,314,168),(8,273,130),(16,312,34),(17,164,230),(9,205,105),(10,62,313),(13,242,169),(18,173,309),(19,95,299),(20,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,31,47),(14,87,103),(6,189,112),(12,263,146),(15,335,66),(11,73,60),(3,28,95),(4,197,262),(7,38,237),(8,316,178),(16,131,188),(17,207,279),(9,329,236),(10,245,159),(13,38,316),(18,200,339),(19,204,60),(20,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,24,55),(14,92,110),(6,135,62),(12,243,119),(15,259,319),(11,10,350),(3,40,118),(4,231,308),(7,308,161),(8,219,75),(16,192,264),(17,282,6),(9,171,77),(10,15,266),(13,263,186),(18,239,17),(19,4,229),(20,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,15,10),(14,98,120),(6,242,183),(12,217,83),(15,150,214),(11,52,40),(3,286,36),(4,48,149),(7,93,301),(8,304,164),(16,168,236),(17,31,90),(9,73,336),(10,59,321),(13,202,129),(18,283,69),(19,241,93),(20,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,8,18),(14,102,127),(6,196,128),(12,201,67),(15,59,128),(11,343,334),(3,300,61),(4,86,206),(7,31,224),(8,203,64),(16,241,314),(17,92,163),(9,263,182),(10,175,91),(13,71,344),(18,323,100),(19,47,258),(20,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,64,77),(14,119,170),(6,145,91),(12,104,294),(15,34,107),(11,196,202),(3,245,47),(4,36,203),(7,282,143),(8,322,196),(16,84,153),(17,52,119),(9,33,317),(10,210,140),(13,325,257),(18,115,256),(19,56,270),(20,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,59,55),(14,121,175),(6,201,150),(12,85,277),(15,321,47),(11,44,47),(3,29,188),(4,305,121),(7,14,215),(8,28,236),(16,246,321),(17,93,169),(9,156,94),(10,51,337),(13,115,48),(18,140,284),(19,163,19),(20,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,21,18),(14,159,11),(6,154,119),(12,271,168),(15,165,236),(11,31,53),(3,112,334),(4,211,70),(7,258,131),(8,94,302),(16,324,47),(17,170,240),(9,245,201),(10,45,349),(13,33,322),(18,4,151),(19,98,301),(20,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,9,2),(14,167,26),(6,156,127),(12,235,128),(15,16,93),(11,168,185),(3,246,146),(4,163,46),(7,255,125),(8,34,249),(16,194,283),(17,288,14),(9,213,172),(10,2,319),(13,52,335),(18,63,213),(19,9,237),(20,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,76,47),(14,177,45),(6,211,195),(12,193,75),(15,172,241),(11,146,172),(3,172,85),(4,13,295),(7,318,190),(8,20,239),(16,254,330),(17,97,179),(9,301,277),(10,155,132),(13,210,155),(18,138,301),(19,51,266),(20,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,49,26),(14,193,83),(6,167,157),(12,92,12),(15,148,218),(11,2,37),(3,114,76),(4,323,290),(7,232,110),(8,141,25),(16,100,165),(17,54,124),(9,72,59),(10,192,185),(13,112,58),(18,289,106),(19,58,274),(20,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,15,10),(14,10,120),(6,61,71),(12,3,197),(15,32,113),(11,154,197),(3,67,93),(4,314,338),(7,78,309),(8,159,49),(16,10,82),(17,66,153),(9,31,40),(10,342,347),(13,233,183),(18,119,307),(19,239,96),(20,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,6,47),(14,18,131),(6,176,187),(12,260,178),(15,264,337),(11,189,247),(3,319,2),(4,143,183),(7,209,96),(8,250,138),(16,333,62),(17,175,248),(9,289,297),(10,27,41),(13,182,123),(18,169,6),(19,101,305),(20,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,69,70),(14,32,164),(6,16,34),(12,204,106),(15,11,91),(11,11,69),(3,10,83),(4,270,329),(7,2,226),(8,281,177),(16,186,273),(17,33,112),(9,149,175),(10,24,49),(13,139,83),(18,276,109),(19,245,110),(20,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,64,77),(14,38,170),(6,234,250),(12,188,81),(15,274,2),(11,307,4),(3,31,110),(4,306,26),(7,263,153),(8,181,74),(16,263,343),(17,100,184),(9,341,15),(10,143,170),(13,7,310),(18,316,142),(19,53,272),(20,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,68,2),(14,100,53),(6,143,198),(12,230,165),(15,290,25),(11,293,15),(3,199,58),(4,113,319),(7,82,5),(8,300,214),(16,64,141),(17,243,330),(9,161,230),(10,133,201),(13,198,149),(18,30,240),(19,268,132),(20,0,125),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_4 : checkRows orbitTable [1774190, 1784795, 1886015, 1888745, 1892945, 1895465, 1902395, 1903025, 1906490, 1907645, 1911005, 1912265, 1912895, 1917515, 1923815, 1929905, 1931375, 1938620, 1940195, 1940615, 1941245, 1950695, 1951535, 1954895, 1958255, 1959095, 1969175, 1972640, 2084465, 2087195, 2089820, 2091395] [
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,34,2),(14,19,200),(6,255,54),(12,274,202),(15,332,83),(11,140,230),(3,101,18),(4,340,268),(7,35,291),(8,81,334),(16,276,16),(17,104,191),(9,152,244),(10,236,334),(13,347,313),(18,221,90),(19,287,154),(20,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,7,33),(14,202,28),(6,226,75),(12,69,37),(15,119,212),(11,129,255),(3,45,150),(4,123,225),(7,77,16),(8,271,208),(16,126,205),(17,58,154),(9,191,342),(10,147,292),(13,201,166),(18,104,9),(19,65,288),(20,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,46,55),(14,160,86),(6,236,262),(12,72,194),(15,270,86),(11,256,351),(3,309,74),(4,94,212),(7,271,58),(8,187,308),(16,37,183),(17,139,302),(9,151,190),(10,284,333),(13,130,199),(18,85,281),(19,92,340),(20,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,20,33),(14,179,116),(6,192,227),(12,4,102),(15,247,60),(11,117,220),(3,251,63),(4,43,209),(7,186,324),(8,305,98),(16,213,38),(17,91,255),(9,275,324),(10,329,30),(13,30,94),(18,237,88),(19,103,351),(20,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,59,55),(14,205,175),(6,201,253),(12,162,277),(15,24,193),(11,301,71),(3,121,351),(4,218,82),(7,169,307),(8,76,212),(16,110,271),(17,209,32),(9,132,214),(10,165,239),(13,90,168),(18,114,342),(19,138,48),(20,0,130),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,34,2),(14,19,200),(6,255,54),(12,65,202),(15,30,200),(11,63,186),(3,178,100),(4,20,303),(7,220,29),(8,5,145),(16,45,195),(17,141,309),(9,195,288),(10,269,17),(13,280,343),(18,254,123),(19,97,347),(20,0,131),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,45,2),(14,71,89),(6,217,47),(12,152,284),(15,136,299),(11,109,260),(3,325,22),(4,144,193),(7,112,268),(8,233,46),(16,121,292),(17,212,40),(9,173,307),(10,152,271),(13,238,319),(18,288,174),(19,140,55),(20,0,132),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,39,10),(14,80,95),(6,168,3),(12,127,262),(15,43,216),(11,50,198),(3,346,46),(4,194,239),(7,46,203),(8,128,284),(16,178,12),(17,289,105),(9,11,145),(10,257,54),(13,105,192),(18,329,216),(19,303,221),(20,0,133),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,3,10),(14,206,33),(6,15,132),(12,173,25),(15,98,265),(11,251,61),(3,241,3),(4,57,187),(7,333,150),(8,245,69),(16,53,217),(17,143,322),(9,1,158),(10,26,187),(13,272,345),(18,158,71),(19,328,249),(20,0,134),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,74,10),(14,111,157),(6,230,83),(12,276,121),(15,117,287),(11,79,250),(3,327,117),(4,264,33),(7,85,252),(8,283,104),(16,228,69),(17,99,272),(9,349,163),(10,295,115),(13,318,56),(18,231,132),(19,111,10),(20,0,135),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,40,77),(14,137,195),(6,130,2),(12,176,34),(15,1,185),(11,228,57),(3,280,136),(4,257,84),(7,270,100),(8,297,132),(16,145,325),(17,121,303),(9,314,141),(10,106,268),(13,85,180),(18,67,338),(19,279,193),(20,0,136),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,28,10),(14,152,3),(6,25,171),(12,125,279),(15,186,9),(11,110,292),(3,310,183),(4,330,205),(7,127,305),(8,96,267),(16,295,118),(17,264,86),(9,340,178),(10,330,168),(13,181,275),(18,131,54),(19,259,173),(20,0,137),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,21,18),(14,159,11),(6,241,119),(12,100,254),(15,95,272),(11,51,235),(3,328,205),(4,14,256),(7,59,239),(8,331,166),(16,15,177),(17,338,161),(9,180,22),(10,99,278),(13,47,141),(18,165,91),(19,68,329),(20,0,138),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,56,18),(14,188,69),(6,36,206),(12,249,116),(15,170,334),(11,81,284),(3,311,262),(4,96,50),(7,98,287),(8,143,327),(16,68,232),(17,147,333),(9,168,36),(10,129,345),(13,264,3),(18,77,10),(19,223,134),(20,0,139),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,74,10),(14,30,157),(6,48,244),(12,51,221),(15,345,191),(11,182,54),(3,108,176),(4,176,234),(7,67,262),(8,136,330),(16,72,251),(17,151,339),(9,313,219),(10,230,138),(13,4,102),(18,75,25),(19,109,13),(20,0,140),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,12,55),(14,78,24),(6,173,126),(12,157,44),(15,219,56),(11,187,86),(3,4,181),(4,114,285),(7,172,37),(8,274,142),(16,163,11),(17,127,319),(9,43,326),(10,70,5),(13,25,138),(18,61,29),(19,283,205),(20,0,141),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,79,18),(14,91,42),(6,229,193),(12,97,292),(15,20,210),(11,169,66),(3,266,122),(4,325,173),(7,228,97),(8,261,131),(16,204,56),(17,296,131),(9,129,78),(10,223,172),(13,194,306),(18,136,108),(19,310,242),(20,0,142),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,5,63),(14,41,31),(6,29,22),(12,33,215),(15,252,96),(11,8,283),(3,253,227),(4,108,68),(7,87,315),(8,99,320),(16,151,345),(17,224,64),(9,211,199),(10,324,317),(13,270,29),(18,186,178),(19,276,200),(20,0,143),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,72,41),(14,162,161),(6,33,31),(12,115,31),(15,213,55),(11,32,314),(3,128,119),(4,220,214),(7,248,132),(8,184,71),(16,152,1),(17,225,65),(9,330,328),(10,93,92),(13,110,228),(18,273,271),(19,151,79),(20,0,144),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,67,18),(14,165,166),(6,86,87),(12,95,19),(15,158,341),(11,233,151),(3,243,248),(4,134,136),(7,320,205),(8,227,111),(16,318,160),(17,273,118),(9,106,108),(10,275,276),(13,268,26),(18,297,298),(19,269,188),(20,0,145),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,61,26),(14,169,172),(6,35,39),(12,74,282),(15,71,262),(11,173,93),(3,254,268),(4,169,190),(7,243,129),(8,125,11),(16,42,222),(17,3,188),(9,298,303),(10,53,58),(13,133,251),(18,344,347),(19,81,344),(20,0,146),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,46,55),(14,29,86),(6,52,102),(12,66,1),(15,182,27),(11,332,288),(3,130,297),(4,89,281),(7,192,94),(8,282,192),(16,50,245),(17,5,197),(9,337,48),(10,36,96),(13,282,51),(18,150,181),(19,83,353),(20,0,147),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,39,10),(14,35,95),(6,168,213),(12,49,262),(15,62,260),(11,13,329),(3,25,219),(4,276,120),(7,327,231),(8,29,278),(16,28,219),(17,85,294),(9,239,304),(10,73,136),(13,212,342),(18,198,235),(19,297,232),(20,0,148),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,4,77),(14,59,134),(6,65,131),(12,233,169),(15,298,159),(11,162,136),(3,333,230),(4,265,164),(7,171,80),(8,48,299),(16,288,138),(17,115,321),(9,200,287),(10,224,305),(13,337,119),(18,40,81),(19,119,49),(20,0,149),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,52,63),(14,90,182),(6,235,44),(12,130,57),(15,196,46),(11,320,296),(3,285,247),(4,259,216),(7,21,277),(8,70,326),(16,189,52),(17,138,4),(9,157,262),(10,20,125),(13,107,245),(18,222,269),(19,293,227),(20,0,150),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,44,18),(14,96,189),(6,76,161),(12,91,43),(15,82,281),(11,354,336),(3,197,173),(4,66,42),(7,140,71),(8,157,80),(16,166,32),(17,233,84),(9,61,169),(10,64,171),(13,54,189),(18,265,327),(19,160,89),(20,0,151),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,24,55),(14,176,110),(6,42,172),(12,64,36),(15,100,307),(11,98,119),(3,65,216),(4,39,202),(7,27,306),(8,209,153),(16,250,114),(17,306,174),(9,294,101),(10,162,325),(13,65,206),(18,118,205),(19,323,263),(20,0,152),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,71,55),(14,97,50),(6,162,32),(12,107,60),(15,156,14),(11,299,328),(3,317,182),(4,284,141),(7,313,257),(8,323,270),(16,115,332),(17,172,37),(9,285,117),(10,259,114),(13,218,20),(18,320,62),(19,348,284),(20,0,153),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,1,26),(14,23,138),(6,140,238),(12,216,55),(15,85,19),(11,65,94),(3,190,229),(4,24,69),(7,213,34),(8,95,248),(16,215,158),(17,202,140),(9,284,64),(10,323,112),(13,349,262),(18,175,249),(19,150,122),(20,0,157),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,57,2),(14,43,178),(6,89,205),(12,131,268),(15,58,336),(11,276,318),(3,137,224),(4,332,67),(7,122,292),(8,215,36),(16,67,4),(17,157,94),(9,54,198),(10,7,157),(13,259,164),(18,343,58),(19,164,133),(20,0,158),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,31,47),(14,171,103),(6,96,220),(12,196,46),(15,225,171),(11,87,134),(3,138,261),(4,34,189),(7,285,108),(8,240,67),(16,299,227),(17,276,213),(9,136,302),(10,87,241),(13,116,27),(18,121,208),(19,315,290),(20,0,159),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,14,26),(14,75,20),(6,101,232),(12,2,148),(15,188,125),(11,111,161),(3,343,163),(4,154,312),(7,103,276),(8,319,151),(16,301,231),(17,277,215),(9,264,82),(10,197,18),(13,317,227),(18,211,300),(19,207,180),(20,0,160),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_5 : checkRows orbitTable [2101475, 2104940, 2106095, 2110715, 2115965, 2118905, 2122265, 2124995, 2139065, 2141165, 2143895, 2144315, 2148515, 2150615, 2157545, 2160065, 2167625, 2180540] [
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,75,63),(14,158,154),(6,68,243),(12,259,132),(15,207,157),(11,208,297),(3,217,206),(4,128,112),(7,325,173),(8,37,225),(16,33,327),(17,7,298),(9,138,23),(10,297,184),(13,331,258),(18,74,183),(19,14,337),(20,0,161),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,42,63),(14,76,94),(6,188,106),(12,15,182),(15,256,208),(11,56,152),(3,120,174),(4,347,45),(7,266,118),(8,152,6),(16,234,184),(17,206,158),(9,130,32),(10,63,309),(13,140,62),(18,257,41),(19,45,12),(20,0,162),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,30,63),(14,187,208),(6,134,57),(12,112,286),(15,273,224),(11,241,344),(3,204,264),(4,204,271),(7,30,221),(8,195,44),(16,80,36),(17,165,113),(9,127,37),(10,332,234),(13,195,114),(18,331,101),(19,176,142),(20,0,163),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,65,63),(14,15,58),(6,199,146),(12,257,149),(15,333,295),(11,270,30),(3,191,339),(4,277,61),(7,70,272),(8,2,205),(16,133,85),(17,331,284),(9,119,53),(10,9,286),(13,53,332),(18,232,22),(19,314,295),(20,0,164),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,11,70),(14,54,124),(6,210,185),(12,82,281),(15,316,278),(11,243,19),(3,192,80),(4,27,283),(7,41,256),(8,52,266),(16,253,199),(17,211,178),(9,296,259),(10,160,123),(13,134,68),(18,166,333),(19,282,265),(20,0,165),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,64,77),(14,82,170),(6,49,38),(12,11,192),(15,268,232),(11,190,342),(3,21,307),(4,124,53),(7,157,42),(8,24,247),(16,2,309),(17,190,148),(9,126,107),(10,120,100),(13,103,43),(18,341,141),(19,339,321),(20,0,166),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,30,63),(14,104,208),(6,222,221),(12,190,79),(15,166,124),(11,347,147),(3,326,324),(4,106,104),(7,10,235),(8,43,268),(16,260,211),(17,214,182),(9,88,87),(10,254,252),(13,223,170),(18,161,353),(19,171,143),(20,0,167),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,0,41),(14,123,36),(6,177,190),(12,86,17),(15,146,103),(11,204,12),(3,265,318),(4,52,101),(7,260,149),(8,161,56),(16,106,65),(17,176,130),(9,210,223),(10,298,316),(13,131,74),(18,322,143),(19,181,153),(20,0,168),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,23,70),(14,27,8),(6,257,63),(12,237,175),(15,308,285),(11,39,254),(3,124,62),(4,56,346),(7,254,175),(8,133,53),(16,156,132),(17,340,311),(9,234,331),(10,318,66),(13,137,87),(18,47,264),(19,324,306),(20,0,169),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,0,41),(14,44,36),(6,0,77),(12,181,94),(15,26,342),(11,311,175),(3,48,33),(4,316,296),(7,242,164),(8,16,280),(16,280,247),(17,219,193),(9,166,281),(10,233,344),(13,167,126),(18,154,44),(19,178,156),(20,0,170),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,56,18),(14,61,69),(6,214,40),(12,73,32),(15,346,322),(11,163,43),(3,348,17),(4,273,291),(7,156,84),(8,137,68),(16,117,95),(17,181,149),(9,291,62),(10,258,46),(13,67,28),(18,314,194),(19,185,175),(20,0,171),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,51,77),(14,65,79),(6,7,100),(12,61,21),(15,297,269),(11,7,242),(3,126,158),(4,186,213),(7,223,148),(8,186,109),(16,284,256),(17,220,196),(9,65,192),(10,118,237),(13,208,175),(18,345,223),(19,291,280),(20,0,172),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,8,18),(14,102,127),(6,12,128),(12,226,183),(15,75,48),(11,194,89),(3,330,86),(4,341,87),(7,204,134),(8,289,228),(16,164,140),(17,1,320),(9,279,74),(10,299,108),(13,288,246),(18,212,110),(19,327,316),(20,0,173),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,69,70),(14,114,164),(6,16,142),(12,171,106),(15,140,116),(11,120,9),(3,252,50),(4,254,28),(7,187,128),(8,176,112),(16,290,265),(17,223,203),(9,207,18),(10,221,34),(13,314,291),(18,340,238),(19,182,168),(20,0,174),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,81,70),(14,173,39),(6,245,136),(12,232,199),(15,238,221),(11,158,84),(3,64,323),(4,351,278),(7,81,39),(8,66,14),(16,17,346),(17,299,283),(9,188,45),(10,94,289),(13,283,255),(18,15,287),(19,233,220),(20,0,175),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,56,18),(14,188,69),(6,36,206),(12,161,116),(15,243,230),(11,278,199),(3,129,78),(4,188,138),(7,136,92),(8,332,287),(16,297,285),(17,226,210),(9,247,113),(10,209,74),(13,100,79),(18,147,84),(19,183,177),(20,0,176),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,61,26),(14,40,172),(6,212,148),(12,208,189),(15,257,246),(11,263,212),(3,281,27),(4,327,59),(7,303,273),(8,117,93),(16,97,83),(17,25,17),(9,68,325),(10,194,110),(13,297,281),(18,220,171),(19,42,34),(20,0,177),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,12,55),(14,34,24),(6,82,72),(12,236,229),(15,69,68),(11,267,259),(3,52,8),(4,145,99),(7,199,193),(8,51,45),(16,316,313),(17,234,232),(9,95,81),(10,280,263),(13,240,235),(18,234,226),(19,69,66),(20,0,178),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (forall_append (checkRows_sound orbitTable_ok rowChunk_4) (checkRows_sound orbitTable_ok rowChunk_5)))))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 :=
  A249609OrbitProof.all_rows
