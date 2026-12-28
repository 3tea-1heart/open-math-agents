import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Tactic

/- Binary long-division shared-orbit parity certificate for column 22 (110 rows, 21 orbits). -/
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
private def orb1 : Orbit := (3556553, 965506, [
  (360,1288829,0), (720,1612152,1), (1080,1935475,0), (1440,2258798,0), (1535,35670,0), (1800,2582121,0), 
  (2160,2905444,1), (2520,3228767,0), (2880,3552090,0), (3240,318860,0), (3600,642183,0), (3960,965506,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 1042598621, [
  (6935,9724019428,0), (7560,1959219326,1), (14495,8807398723,0), (15120,2875840031,1), (22055,7890778018,0), (22680,3792460736,1), 
  (29615,6974157313,1), (30240,4709081441,1), (37175,6057536608,0), (37800,5625702146,1), (44735,5140915903,0), (45360,6542322851,0), 
  (52295,4224295198,1), (52920,7458943556,1), (59855,3307674493,0), (60480,8375564261,0), (67415,2391053788,0), (68040,9292184966,0), 
  (74975,1474433083,1), (75600,125977916,1), (82535,557812378,1), (83160,1042598621,0)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (1058696914275, 277699990184, [
  (22680,140206884434,0), (45360,2713778684,1), (52295,694660540837,0), (113400,648931375709,0), (136080,511438269959,0), (158760,373945164209,1), 
  (204120,98958952709,0), (211055,598415366812,0), (226800,1020162761234,0), (249480,882669655484,1), (272160,745176549734,1), (294840,607683443984,1), 
  (317520,470190338234,1), (362880,195204126734,0), (369815,502170192787,1), (385560,57711020984,1), (408240,978914829509,0), (453600,703928618009,1), 
  (476280,566435512259,1), (498960,428942406509,0), (521640,291449300759,0), (528575,405925018762,1), (544320,153956195009,1), (567000,16463089259,1), 
  (612360,800173792034,0), (635040,662680686284,0), (657720,525187580534,0), (680400,387694474784,1), (687335,309679844737,0), (703080,250201369034,0), 
  (725760,112708263284,1), (748440,1033912071809,1), (771120,896418966059,1), (793800,758925860309,0), (816480,621432754559,1), (839160,483939648809,0), 
  (846095,213434670712,1), (861840,346446543059,1), (884520,208953437309,0), (907200,71460331559,0), (952560,855171034334,1), (1004855,117189496687,0), 
  (1020600,442691717084,0), (1043280,305198611334,1), (1065960,167705505584,1), (1088640,30212399834,1), (1111320,951416208359,1), (1134000,813923102609,0), 
  (1156680,676429996859,1), (1163615,20944322662,0), (1202040,401443785359,0), (1224720,263950679609,1), (1270080,1047661382384,0), (1315440,772675170884,1), 
  (1322375,983396062912,1), (1338120,635182065134,0), (1360800,497688959384,1), (1406160,222702747884,1), (1428840,85209642134,0), (1451520,1006413450659,0), 
  (1474200,868920344909,0), (1481135,887150888887,1), (1496880,731427239159,1), (1564920,318947921909,1), (1587600,181454816159,1), (1632960,965165518934,0), 
  (1639895,790905714862,1), (1655640,827672413184,1), (1678320,690179307434,1), (1701000,552686201684,1), (1723680,415193095934,0), (1746360,277699990184,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (1077858849375, 730699539949, [
  (850500,768027984949,1), (3352235,118379521607,1), (3862535,619513895732,1), (5103000,954670209949,1), (5903735,468333693482,1), (5953500,991998654949,0), 
  (6414035,969468067607,1), (7654500,1066655544949,1), (8505000,26125140574,0), (10496435,667107663107,1), (11006735,90383187857,0), (11056500,138110475574,1), 
  (13047935,1017061834982,0), (14578835,364747258607,1), (15309000,324752700574,0), (15599435,289157157482,1), (16109735,790291531607,1), (16159500,362081145574,0), 
  (17130335,714701430482,0), (17860500,436738035574,0), (18661235,62386854107,0), (19681835,1064655602357,1), (20192135,487931127107,1), (21723035,913475400107,0), 
  (23764235,762295197857,0), (23814000,698037150574,0), (24274535,185570722607,1), (26365500,810022485574,1), (28356935,961069167482,0), (28867235,384344692232,0), 
  (30618000,996664710574,1), (30908435,233164489982,1), (31418735,734298864107,0), (31468500,1033993155574,1), (31929035,157574388857,0), (33169500,30791196199,0), 
  (33970235,6394186607,1), (34020000,68119641199,0), (35721000,142776531199,1), (36011435,933072833732,1), (36571500,180104976199,0), (38052635,781892631482,0), 
  (38272500,254761866199,1), (38562935,205168156232,0), (39123000,292090311199,1), (40093835,630712429232,0), (42135035,479532226982,0), (43375500,478732536199,0), 
  (43665935,905076499982,0), (44176235,328352024732,0), (44226000,516060981199,0), (45927000,590717871199,1), (46777500,628046316199,1), (48478500,702703206199,0), 
  (49279235,1028260368482,0), (49329000,740031651199,1), (49789535,451535893232,0), (50810135,375945792107,0), (51830735,300355690982,0), (53581500,926673876199,0), 
  (54432000,964002321199,1), (56423435,499129660607,1), (56933735,1000264034732,0), (56983500,1075987656199,1), (57444035,423539559482,1), (57954335,924673933607,0), 
  (58684500,72785696824,0), (61236000,184771031824,0), (62036735,622313529107,1), (62086500,222099476824,1), (64638000,334084811824,0), (66339000,408741701824,1), 
  (67139735,244363023482,1), (67650035,745497397607,0), (69691235,594317195357,0), (70711835,518727094232,1), (71442000,632712371824,1), (72292500,670040816824,1), 
  (73773635,291956790857,1), (73993500,744697706824,0), (74283935,793091164982,0), (74844000,782026151824,0), (75814835,140776588607,1), (76545000,856683041824,0), 
  (77856035,1067455235732,1), (79096500,968668376824,0), (79947000,1005996821824,1), (82448735,188370355982,1), (82498500,40123307449,0), (86020835,462734426732,1), 
  (86531135,963868800857,1), (86751000,226765532449,1), (87601500,264093977449,1), (90153000,376079312449,0), (91854000,450736202449,0), (97757735,132377688482,0), 
  (102060000,898677542449,0), (102910500,936005987449,1), (103371035,255561556982,0), (103881335,756695931107,0), (104901935,681105829982,1), (105412235,104381354732,0), 
  (105462000,1047991322449,1), (106432835,28791253607,0), (107163000,44789363074,0), (107963735,454335526607,0), (108013500,82117808074,1), (109714500,156774698074,0), 
  (111025535,227565223232,1), (111535835,728699597357,1), (115107935,1003063668107,0), (115668000,418073813074,0), (118219500,530059148074,1), (118680035,199568889482,0), 
  (119190335,700703263607,1), (119920500,604716038074,1), (120771000,642044483074,1), (121741835,1050657435482,1), (122762435,975067334357,1), (123272735,398342859107,0), 
  (123322500,754029818074,0), (123783035,899477233232,0), (124293335,322752757982,1), (125023500,828686708074,1), (125824235,748297030982,1), (125874000,866015153074,1), 
  (127865435,597116828732,0), (131437535,871480899482,0), (133528500,124112308699,0), (136080000,236097643699,1), (136540535,493530393857,0), (137050835,994664767982,1), 
  (140622935,191169989357,1), (141133235,692304363482,1), (141183000,460068313699,0), (141643535,115579888232,0), (142884000,534725203699,0), (143684735,1042258535357,1), 
  (143734500,572053648699,1), (145725935,891078333107,0), (146746535,815488231982,1), (147987000,758695873699,0), (148787735,664308029732,1), (149298035,87583554482,0), 
  (150538500,870681208699,0), (151389000,908009653699,0), (153090000,982666543699,1), (155641500,16793029324,1), (156442235,636311695982,0), (157462835,560721594857,0), 
  (158483435,485131493732,0), (159043500,166106809324,1), (160744500,240763699324,1), (161545235,258361190357,1), (161595000,278092144324,1), (163586435,107180988107,0), 
  (165117335,532725261107,0), (166648235,958269534107,0), (168689435,807089331857,0), (169249500,614048149324,1), (170950500,688705039324,0), (172771835,504728927357,0), 
  (174813035,353548725107,0), (175323335,854683099232,0), (176343935,779092998107,1), (176904000,950004154324,0), (177364535,703502896982,1), (178605000,1024661044324,1), 
  (178895435,51188320607,1), (179455500,1061989489324,1), (182467535,325552391357,0), (183708000,170772864949,1), (184508735,174372189107,1), (186259500,282758199949,1), 
  (186549935,23191986857,0), (189661500,432071979949,1), (191362500,506728869949,1), (194204435,1073054502482,0), (194714735,496330027232,1), (194764500,656042649949,0), 
  (196465500,730699539949,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1077858849375, 989429720933, [
  (94500,417578681558,1), (384935,349900410844,1), (434700,83489098808,0), (2721600,472430757683,1), (3862535,384325532344,1), (4517100,385849503308,0), 
  (5953500,532156269683,0), (6414035,1042239375469,0), (7018835,767045783719,0), (7264535,183685140469,0), (8334900,349246889183,1), (9060035,646661548594,1), 
  (11611535,226716542344,1), (11661300,914980211183,1), (14238635,41837049469,0), (14288400,969832287308,1), (16884635,724118071969,0), (17955000,123617177183,0), 
  (19145700,32162486933,0), (21186900,183342689183,0), (21723035,678287036719,0), (22063235,119293572844,0), (22283100,663739038308,0), (22377600,91887998933,1), 
  (22913735,338598187219,1), (23518535,63404595469,0), (23688635,322837288219,1), (23814000,238194765308,1), (23858735,582269980969,0), (26195400,55285384808,1), 
  (26800200,60158820683,1), (27941135,341501510719,1), (28236600,206465587058,1), (28697135,536438945719,1), (30738335,416054710594,0), (31343135,140861118844,0), 
  (31903200,438109326308,0), (32148900,675870782933,0), (32533835,879031118719,0), (32659200,174736408808,1), (33093900,346654636058,1), (33339600,584416092683,0), 
  (34140335,215414318719,1), (34915235,199653419719,0), (35135100,497834838308,1), (35645400,1074559313558,0), (36325800,406380148058,1), (36691835,873328161844,1), 
  (39337835,477750334969,1), (40188335,697054949344,0), (40358435,956487642094,0), (41674500,1022092110308,1), (42739835,277109943094,0), (43470000,935510855933,0), 
  (43590335,496414557469,0), (44055900,839182729808,0), (44346335,691351992469,0), (45196835,910656606844,0), (45537035,351663142969,1), (47332535,814639551094,1), 
  (51464700,629417606933,1), (51975000,128283232808,1), (54696600,689143118933,0), (56858135,252846453844,0), (57323700,743995195058,0), (58559135,691455682594,0), 
  (59239535,651327604219,1), (59409635,910760296969,1), (59705100,561085814558,1), (60165635,27838882594,0), (60555600,803720707058,0), (61236000,135541541558,0), 
  (61791035,231382597969,1), (64588235,305935797844,1), (64682735,330302977219,1), (65923200,442775381933,1), (68084735,129662585344,1), (69861335,803337327469,1), 
  (70081200,72083185058,1), (70636235,787576428469,1), (71271900,1058487344183,0), (71876700,1063360780058,0), (72412835,383392321219,0), (72557100,395181614558,0), 
  (72727200,228136823183,0), (75058835,1065673343719,1), (76495235,142623850969,1), (77490000,940176911558,1), (77565600,267124310183,0), (78460835,865032951844,0), 
  (79361100,180543055808,1), (80067335,201416151844,1), (80917835,420720766219,0), (81988200,235395131933,0), (83783700,148813877558,0), (85220100,295120643933,1), 
  (86675400,542628972308,1), (87015600,208539389558,0), (87601500,112211263433,1), (89132400,764525839808,1), (89737200,769399275683,1), (92024100,80482085183,1), 
  (92579135,840769462594,1), (92628900,85355521058,0), (93165035,776274204844,0), (93819600,1071759680183,0), (94960535,161391763594,0), (95716535,356329198594,1), 
  (95886635,615761891344,1), (97512035,819305606719,1), (97731900,463306026683,0), (98362535,1038610221094,1), (98922600,371851336433,1), (99118535,155688806719,1), 
  (99848700,1019292476933,1), (100403735,918225985969,0), (102834900,841256532308,1), (103345200,340122158183,0), (104781600,486428924558,0), (107163000,303519544058,0), 
  (107257500,809527354058,1), (107767800,308392979933,0), (107793635,452449944469,1), (108133835,971315329969,1), (108448200,718072663808,0), (110439635,56872117594,0), 
  (110489400,869252866058,1), (111365735,511242245344,0), (111680100,777798175808,1), (112216235,730546859719,1), (112606200,347380466933,1), (114912000,837523687808,1), 
  (116102700,746068997558,1), (116783100,77889832058,1), (117539100,892375763933,1), (118264235,134328640969,0), (120040835,808003383094,0), (121836335,193120941844,0), 
  (122906700,531430438808,0), (123442835,607362991219,0), (124437600,105886165808,0), (125023500,9558039683,0), (125408435,251913242719,1), (125628300,14431475558,1), 
  (127745100,570417925808,0), (129446100,1055687710808,0), (129660935,270577465219,0), (131437535,944252207344,1), (131607635,125826050719,0), (132678000,37554373433,0), 
  (132772500,543562183433,1), (133358400,447234057308,0), (135009635,1003044508219,0), (135104135,1027411687594,0), (135399600,598414259558,0), (135860135,144490273219,0), 
  (138506135,826771295719,0), (139262135,1021708730719,1), (139311900,1067819455433,1), (139822200,566685081308,0), (140502600,976364765183,0), (141908135,626130903844,0), 
  (142078235,885563596594,0), (142298100,889783510808,1), (142884000,793455384683,1), (143999100,297194446433,1), (146160635,644795126344,0), (146626200,352046522558,1), 
  (147306600,761726206433,0), (147861635,5545505719,1), (147937235,240611019094,1), (149732735,703587427219,1), (150538500,821451718433,0), (150658835,80098705594,0), 
  (150753335,104465884969,1), (150803100,82555887683,1), (152359835,518707934344,0), (153304835,762379728094,1), (153890735,697884470344,0), (157387235,521611257844,0), 
  (157557335,781043950594,0), (159383700,757993361933,0), (160574400,666538671683,0), (164361335,379763166844,0), (164486700,58085018183,1), (164607035,874261372969,0), 
  (165211835,599067781219,1), (165381935,858500473969,0), (166402535,259378931719,0), (167718600,117810530183,1), (168009035,673620981094,1), (168954035,917292774844,0), 
  (170560535,253675974844,1), (170730635,513108667594,1), (173086200,834724054433,0), (174276900,743269364183,0), (174983135,531772890094,0), (176904000,798121440308,0), 
  (176998500,226270400933,1), (177244200,464031857558,0), (177629135,136195063219,0), (178699500,711540185933,0), (179235635,550437112594,0), (179890200,620085495683,1), 
  (182807735,609229413469,0), (183582635,593468514469,0), (184048200,249393298808,0), (184653000,254266734683,1), (184728600,659072982683,0), (186379835,668021714344,0), 
  (187230335,887326328719,1), (189611735,207948629719,1), (190266300,131082866183,0), (190632335,686685936844,1), (191482835,905990551219,1), (192137400,449307859808,0), 
  (193108235,31675417219,0), (193278335,291108109969,0), (193838400,934577644808,0), (196465500,989429720933,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 439634563759, [
  (1178735,55292674937,0), (2759400,781604596009,1), (3219935,422044647062,0), (3862535,796988139062,1), (3912300,555352743259,0), (4410635,546161726687,0), 
  (6584135,926704485437,0), (7182000,443782168759,1), (7692300,1068100411384,0), (8833235,83289008687,0), (9563400,842263319134,1), (9816035,339714687812,0), 
  (11056500,672937345009,0), (11944800,162885620134,0), (12197435,587948847062,0), (13936235,461239514312,1), (14496300,50900285134,1), (15126935,585356593937,1), 
  (15479100,335114917759,0), (17168135,952108566062,1), (17678435,235402422062,1), (17690400,166203704134,1), (18150935,130675395812,0), (18358835,1076225645687,0), 
  (25212600,227277187759,0), (25503035,743069274062,0), (26145635,40153916687,0), (26195400,511491820384,1), (27676535,45753183437,1), (27764100,115291852759,1), 
  (29465100,399921245884,1), (30057935,293987342687,1), (30315600,3306517759,1), (30618000,173669393134,0), (31506300,741476517634,0), (32099135,660739314812,0), 
  (33497735,652547794937,0), (34008035,1013700500312,0), (34908300,232876454509,0), (36011435,914572740812,0), (36521735,197866596812,1), (36729635,65557997312,1), 
  (37202135,1038689820437,1), (39633300,65416902634,1), (41202000,747075784384,0), (41504400,917438659759,0), (42903000,1031705177509,0), (44055900,805453324759,0), 
  (45537035,829650528437,1), (47835900,240342143509,0), (47918435,25838312,0), (47956235,465905569937,0), (48138300,410705018884,0), (50217300,638823293884,0), 
  (50387400,128356808509,1), (52088400,412986201634,1), (52768800,526837958884,0), (53581500,243660227509,0), (53909735,8632118687,1), (54590135,849455342312,0), 
  (54760235,251267011187,0), (54980100,357926745259,0), (57021300,699482017009,1), (59523035,747735329687,1), (61186235,767125383062,0), (61394135,634816783562,1), 
  (63144900,646288982884,1), (63567635,1015359542312,0), (64418135,180135585437,1), (65098535,1020958809062,0), (65816735,171944065562,0), (66036600,591229526509,1), 
  (66339000,761592401884,1), (67227300,251540677009,1), (67907700,365392434259,0), (68708435,781330930187,0), (69048635,662813117312,1), (70761600,423769974634,1), 
  (71271900,1048088217259,0), (71442000,537621731884,1), (71770235,792529463687,0), (73943735,95213373062,1), (74661935,324057478937,1), (75014100,596414032759,0), 
  (75134435,219330452687,0), (75852635,448174558562,0), (76412700,710680550509,1), (76923000,257139943759,1), (77395500,994895183134,1), (78075900,30888091009,0), 
  (79764935,702007984562,1), (80955635,826125064187,0), (81428135,721398037937,1), (83727000,317798666884,0), (84867935,2099640812,1), (85378235,363252346187,1), 
  (85850735,258525319937,0), (86410800,886642692634,1), (88489800,36902118259,0), (89082635,749394371687,0), (89290535,617085772187,0), (89680500,775072118134,1), 
  (89800835,978238477562,0), (90481235,741202851812,1), (91464035,997628530937,1), (92522435,30095974562,0), (92742300,209546176384,0), (92994935,1003227797687,0), 
  (93713135,154213054187,1), (94915800,154071959509,1), (95766300,835316080759,1), (95886635,534755812937,0), (96945035,645082105937,0), (96994800,382190234509,1), 
  (97164900,949582598509,0), (98135735,769199185562,0), (98816135,532163559812,1), (101417400,44367807259,1), (101719800,214730682634,0), (103711235,1042422664937,0), 
  (104781600,727063590259,1), (104939735,554560626812,1), (106350300,330863622634,1), (106470635,560159893562,1), (106482600,1011692983384,1), (107661335,684276973187,1), 
  (108561600,161952409009,0), (108644135,940702652312,1), (111025535,111077962187,1), (114805535,351120601562,1), (116468735,370510654937,0), (118049400,791455157884,0), 
  (121401635,268790642312,1), (121489200,169418098009,1), (124331135,266198389187,1), (126032135,751468174187,0), (126422100,455913913384,1), (128595600,400439696509,1), 
  (128886035,894975307187,0), (130806900,231528482884,1), (131607635,1024691653562,1), (131657400,912772604134,0), (132375600,913187364634,0), (132836135,536829615437,0), 
  (132885900,459646757884,1), (133308635,432102589187,0), (135059400,404172541009,0), (135909900,7557812884,0), (136540535,922971640937,1), (137138400,632290816009,0), 
  (137220935,685936015187,1), (137308500,121824330634,0), (139262135,1052687987312,0), (139689900,520305481009,0), (139992300,690668356384,1), (143174435,228662563937,0), 
  (143262000,579097781884,1), (143684735,589815269312,0), (144365135,352779643562,0), (146746535,601013802812,0), (148497300,1035956472634,1), (150066000,639756505009,1), 
  (150488735,375176710562,1), (150576300,186215898259,1), (151169135,138141084812,1), (152447400,1038237655384,1), (153940500,868911681259,1), (154401035,629010136562,0), 
  (154828800,358859956384,0), (155119235,857854242437,0), (156309935,981971322062,0), (157210200,757341106759,1), (158363100,531089254009,0), (159031535,33828819062,0), 
  (159251400,21037529134,1), (160064100,815718647134,0), (160732535,519098604062,1), (160744500,929570404384,0), (161923235,643215683687,0), (163246235,781123549937,1), 
  (164316600,988362705259,1), (164436935,905240629562,0), (165715200,24770373634,1), (166686035,61825152812,1), (166698000,308985006259,0), (167378400,422836763509,0), 
  (168349235,81215206187,0), (171581135,572084257937,0), (171630900,595480821634,0), (172299335,800928363812,0), (173029500,709747339384,1), (173199600,199280854009,0), 
  (173502000,369643729384,0), (174170435,688009817687,0), (174390300,937450853884,0), (175871435,95420753312,1), (178434900,656139544759,1), (178593035,225137099687,0), 
  (178933235,106619286812,0), (180135900,940768937884,1), (180766535,605679858437,1), (181106735,487162045562,1), (183015635,840123231062,0), (184388400,35554146634,1), 
  (184558500,602946510634,0), (185068800,149405903884,1), (185957100,717213028384,0), (186939900,1001427661009,1), (187910735,272523486812,1), (188591135,35487861062,0), 
  (188640900,208198204759,0), (190159835,506966859437,1), (190719900,436316479759,0), (190890000,1003708843759,1), (191022300,606679355134,1), (193573800,494694020134,0), 
  (194084100,41153413384,1), (194972400,608960537884,1), (196453535,1009034444687,1), (196465500,439634563759,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (3233576548125, 1686971414311, [
  (290435,513973548323,1), (3862535,1415455495073,1), (6350400,2311911797686,1), (7144200,1177438140061,1), (8965535,2703286847573,0), (13494600,1802378523436,1), 
  (14288400,667904865811,0), (16506635,3169270269323,0), (21609635,1223525073698,1), (24210900,1038078612061,0), (24784835,228410944073,0), (25004700,3137181502561,1), 
  (26202335,2382573290948,1), (27222935,2640139561448,1), (34927200,273778700686,1), (37428935,1982225718323,0), (37939235,2111008853573,1), (42531935,36480522698,0), 
  (43155635,1631027264948,1), (51207035,2225793821948,0), (52787700,2233522063186,1), (53581500,1099048405561,1), (56359800,1978755426061,1), (63504000,1469222151811,0), 
  (64297800,334748494186,1), (70088135,523616729948,0), (78366335,816333952823,1), (79783835,2970496299698,1), (82335335,380835427823,1), (88508700,2919432240061,0), 
  (89302500,1784958582436,1), (91010435,2570148727073,0), (92080800,2664665602936,0), (96113435,624403531448,0), (96446700,1275425308186,0), (99225000,2155132328686,0), 
  (103590900,765892033936,1), (107163000,511125396811,1), (109891535,867971635073,0), (109941300,1390832417311,1), (131373900,3095809142686,0), (132167700,1961335485061,0), 
  (135739800,1706568847936,1), (135916835,968758436573,0), (138518100,2586275868436,0), (141643535,617559983198,0), (142090200,2331509231311,0), (144081635,3029288600573,1), 
  (146746535,1905391335698,0), (147256835,2034174470948,0), (150318635,2806873282448,1), (152806500,1567209319936,0), (159950700,1057676045686,1), (161034935,2277742574573,1), 
  (163522800,802909408561,0), (166137935,331997378948,0), (167094900,548142771436,0), (167888700,2647245661936,1), (170667000,293376134311,1), (177811200,3017419408186,0), 
  (185749200,1373412476311,1), (188988035,1427898310073,0), (195225035,1205482991948,0), (195671700,1743586222561,1), (197152835,254851925948,1), (199243800,1488819585436,0), 
  (200838335,2622097479698,1), (202255835,1542683278448,0), (208379435,3088080901448,0), (210753900,2823622564561,1), (214326000,2568855927436,0), (218698835,662354117198,1), 
  (224248500,2939029673686,0), (226239935,1128337538948,0), (227820600,2684263036561,0), (228614400,1549789378936,1), (229925435,262006544573,1), (231853235,2544952026698,0), 
  (238536900,1919963125186,1), (240528335,1500688777823,0), (242569535,2015821318823,0), (242682935,248008377698,0), (243079835,2144604454073,1), (245681100,1410429850936,1), 
  (252825300,900896576686,1), (253909535,3081237353198,1), (254419835,3210020488448,0), (257191200,2745232830061,1), (259522835,1264275292823,1), (260763300,2490466192936,1), 
  (264335400,2235699555811,0), (266553635,1601475579323,0), (267907500,1980932918686,0), (274257900,2605873302061,0), (275051700,1471399644436,0), (277830000,2351106664936,1), 
  (282195900,961866370186,1), (282996635,721146418073,0), (283506935,849929553323,0), (285434735,3132875035448,0), (294109835,2088611786573,0), (296264435,835931386448,1), 
  (296484300,3176376369811,1), (302388035,2381329009448,0), (303628500,2666843095561,0), (306406800,312973567936,1), (309978900,58206930811,0), (310772700,2157309821311,0), 
  (313104335,1852198301573,1), (320135135,2189398588073,0), (325351535,1709416999448,1), (325861835,1838200134698,1), (327839400,2017950293311,0), (328633200,883476635686,1), 
  (331411500,1763183656186,1), (332205300,628709998561,0), (333402935,2304183556448,1), (337088435,1437852562073,0), (338505935,358438360823,1), (338555700,1253650381936,0), 
  (345699900,744117107686,1), (346784135,651155583698,0), (349732535,3191667336323,0), (354948935,2711685747698,0), (356416200,3213393744436,0), (357897335,2018620952198,0), 
  (359988300,2958627107311,0), (360051935,765940552073,0), (361072535,1023506822573,1), (363000335,72875756573,0), (368103335,1360707109073,0), (371498400,1059853538311,1), 
  (390159635,1896992435573,1), (391577135,817578234323,0), (392597735,1075144504823,1), (394752335,3056040652823,0), (400075200,2255296989436,1), (400365635,1239078592448,1), 
  (400875935,1367861727698,0), (403427435,2011777403948,0), (403647300,2000530352311,0), (408417035,1833845149448,1), (417141900,2115937461436,0), (420714000,1861170824311,1), 
  (421684835,1948630117823,0), (426277535,3107678335073,0), (427298135,131668057448,0), (427858200,1351637550061,1), (428652000,217163892436,0), (432514535,2885263016948,1), 
  (435002400,842104275811,0), (435796200,2941207166311,0), (438574500,587337638686,0), (439368300,2686440529186,0), (443741135,2484915444323,0), (450261635,2693332595573,1), 
  (452862900,2801847638311,0), (454457435,1955784736448,0), (455874935,876370535198,1), (460007100,2292314364061,0), (460800900,1157840706436,1), (461998535,2421768158198,1), 
  (462111935,653955217073,0), (463579200,2037547726936,1), (464373000,903074069311,0), (475089300,138774157936,1), (475266335,2536553126573,0), (478661400,3117584068936,0), 
  (479859035,462024795698,0), (482233500,2862817431811,1), (485472335,1878639283448,0), (488583900,254181267061,0), (489377700,2353284157561,0), (492156000,3232991178061,1), 
  (499250435,2122207387073,1), (499300200,2723457903811,0), (503843135,47679056198,0), (507238200,1079450971936,1), (507528635,2414924609948,1), (509456435,1464293543948,1), 
  (510810300,824684334811,1), (515693435,1241878225823,1), (517160700,1449624718186,1), (517954500,315151060561,0), (519662435,806379700823,0), (520172735,935162836073,1), 
  (520732800,1194858081061,0), (520796435,2529709578323,0), (524304900,940091443936,0), (525389135,455181247448,1), (533440535,1049947804448,0), (536105435,3159627087698,0), 
  (538543535,2337779156948,0), (538593300,3154601443561,1), (539053835,2466562292198,0), (539677535,827532486323,1), (542959200,1765361148811,0), (544667135,649600231823,0), 
  (544780535,2115363838823,1), (555496835,1586233130948,0), (560599835,2874064483448,1), (563037935,2052216552698,1), (567963900,3215571237061,0), (570742200,861701709436,0), 
  (571536000,2960804599936,1), (574314300,606935072311,0), (574377935,3117632587073,0), (578346935,2682134062073,1), (578680200,2451271325686,0), (578970635,1043104256198,0), 
  (581458500,97401798061,0), (582252300,2196504688561,0), (585824400,1941738051436,0), (589396500,1686971414311,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 537850979164, [
  (290435,2961684202352,0), (1530900,2494794708289,1), (3862535,982343406227,0), (10609835,2273596532852,1), (10716300,1302150890539,1), (18150935,2765709866102,1), 
  (25004700,165499740289,1), (27045900,2774758045789,1), (28470335,2077622196602,0), (32042435,98281400477,0), (39186635,2606752904477,1), (41787900,780796942039,0), 
  (46437300,1694099563039,1), (47911500,2141418762289,0), (49902935,3135883612352,1), (50299835,1119525441602,1), (53475035,1156542816227,0), (56076300,2877722339914,0), 
  (57444035,394420397477,1), (59648400,976771278289,1), (61016135,1648656149477,0), (67763435,2939909276102,0), (70875000,2393385766039,0), (75304535,198446061227,1), 
  (76545000,1377740991664,0), (78586200,753422749039,0), (79039800,3129689343664,1), (82051835,1489699187852,1), (85163400,1256734615789,0), (85623935,2743934939852,1), 
  (89196035,764594143727,0), (93328200,1993038193414,0), (95936400,297082508914,1), (96340235,39489099602,1), (98998200,977393419039,1), (99912335,1293724851602,1), 
  (101493000,2729341771039,0), (104101200,1033386086539,0), (107163000,1713696996664,1), (107453435,1785838184852,0), (111025535,3040073936852,0), (113796900,493056845164,1), 
  (116858700,1173367755289,0), (117772835,1097750515352,1), (122415300,372050469289,0), (125313935,1589863848602,1), (128886035,2844099600602,1), (131600700,2412983199664,1), 
  (132061235,2881116975227,0), (134208900,717027515164,0), (136703700,2468975867164,1), (139205435,2156011931102,1), (143174435,1393889512352,0), (146349635,1430906886977,1), 
  (147476700,1509323760289,0), (153600300,2869945580539,1), (155641500,2245627337914,1), (157462835,3177255972227,1), (162218700,2748939204664,1), (166811400,2152617295789,1), 
  (168342300,875984476789,1), (178038000,335655235414,0), (178895435,1001940839852,1), (180079200,2944913540914,1), (182467535,2256176591852,1), (182687400,1248957856414,0), 
  (185749200,1929268766539,0), (186039635,276835795727,0), (186202800,1071958813039,0), (189214835,313853170352,0), (192786935,1568088922352,0), (193183835,2785307299727,0), 
  (196359035,2822324674352,1), (196755935,805966503602,0), (199470600,1864255058164,1), (199931135,842983878227,0), (202532400,2544565968289,0), (203900135,80861459477,0), 
  (207075335,117878834102,0), (208656000,671611240414,1), (210647435,1372114586102,0), (210697200,47292997789,1), (211264200,2209232104039,1), (214219535,2626350338102,0), 
  (214616435,609992167352,0), (218188535,1864227919352,1), (221760635,3118463671352,1), (221923800,1463907485539,1), (222944400,2768536638289,1), (224935835,3155481045977,1), 
  (228904835,2393358627227,1), (232186500,3085517350414,1), (232476935,414017831102,1), (234227700,2461199107789,1), (237289500,3141510017914,1), (243866700,411245336539,1), 
  (245907900,3020503642039,0), (246368435,980165913602,1), (246765335,2197384290977,1), (249940535,2234401665602,1), (253512635,255060869477,0), (254072700,523230671539,1), 
  (254639700,2685169777789,0), (264625835,2001409954727,1), (268197935,22069158602,1), (271770035,1276304910602,1), (274541400,2256825871414,0), (276525900,122883098914,1), 
  (277603200,2937136781539,0), (285768000,439863811039,0), (286058435,3059671370477,0), (286221600,2816130405664,0), (288829800,1120174721164,0), (289233635,3096688745102,1), 
  (289630535,1080330574352,1), (292345200,943175677789,1), (299949935,392242904852,0), (303522035,1646478656852,0), (306633600,3040101075664,0), (307094135,2900714408852,0), 
  (308221200,39516238414,0), (311063135,2138591990102,0), (314238335,2175609364727,0), (314344800,1400138058664,1), (317860200,1223139015289,0), (319901400,598820772664,0), 
  (320978700,179497907164,1), (321382535,1450504320602,1), (327555900,682809773914,0), (328923635,1942617653852,0), (332098835,1979635028477,0), (332205300,1596112394914,1), 
  (335670935,294232352,0), (336067835,1217512609727,1), (338782500,2099424261664,1), (343431900,3012726882664,1), (346947300,2835727839289,0), (349959335,1783660692227,1), 
  (357103535,1058555648102,1), (361235700,1699076689039,1), (363276900,1074758446414,0), (363843900,3121004539,1), (369400500,2435380266664,0), (371788835,825563937227,0), 
  (372008700,739424582164,0), (374964035,862581311852,0), (375070500,1419735492289,1), (377565300,3171683844289,1), (382668300,3227676511789,0), (383688900,1298729116414,0), 
  (387261000,2631354602914,0), (396396635,1920842727602,0), (399968735,3175078479602,1), (417879000,2967310607914,1), (420487200,1271354923414,1), (425370335,237640928477,0), 
  (427064400,1774666790164,0), (428652000,2007658501039,0), (430126200,2454977700289,1), (430182900,731025682039,1), (432514535,2746112432477,0), (436086635,766771636352,1), 
  (437270400,1886652125164,0), (438347700,1467329259664,1), (439261835,803789010977,1), (439368300,2771958412414,1), (446802935,1295902344227,1), (449574300,2883943747414,0), 
  (449978135,1332919718852,0), (453947135,570797300102,0), (457122335,607814674727,0), (460694435,1862050426727,1), (464266535,3116286178727,0), (464663435,1099928007977,0), 
  (467378100,1570293553789,0), (467838635,1136945382602,0), (471410735,2391181134602,0), (475542900,2306597131414,1), (478554935,1666076090477,1), (481723200,1943266933414,0), 
  (482523935,903953671727,1), (484728300,1113953313664,1), (486096035,2158189423727,0), (503559635,744996710102,0), (503956535,1962215087477,1), (504176400,1542919360789,1), 
  (507131735,1999232462102,1), (510703835,19891665977,1), (517848035,2528363169977,0), (521420135,549022373852,0), (521980200,229269167164,1), (525042000,909580077289,0), 
  (532533335,2295371459102,0), (542448900,1962864367039,0), (548005500,1161547081039,0), (549996935,882178745477,1), (553675500,145902306664,1), (553965935,120056326727,0), 
  (554129100,2522168901289,1), (556737300,826213216789,0), (558778500,201894974164,1), (560252700,649214173414,0), (561110135,2628527830727,0), (565355700,705206840914,0), 
  (567857435,686204409227,0), (568254335,1903422786602,1), (571826435,3157658538602,0), (576582300,2121821328664,1), (578970635,2432553494477,0), (581231700,3035123949664,1), 
  (582252300,1106176554289,0), (582705900,248866600789,0), (584293500,481858311664,0), (589396500,537850979164,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (14012165041875, 13246798001834, [
  (460535,9195629827537,1), (933035,3237595245037,1), (1783535,3722865030037,0), (3484535,4693404600037,1), (3862535,11136708967537,0), (3874500,4363664993084,0), 
  (4214700,8573380377959,1), (5745600,6498852047084,0), (7264535,13077788107537,1), (7314300,12676606004459,1), (7616700,8634039101084,1), (8115035,13563057892537,1), 
  (8637300,7251020213834,0), (8965535,36162635662,0), (9865800,9219058786334,0), (10168200,5176491882959,0), (10666535,1006702205662,0), (11566800,2243305626959,1), 
  (11869200,12212903765459,0), (12077100,1551796183334,1), (13097700,168777296084,0), (13740300,335925777584,1), (14080500,4545641162459,0), (15391535,11487181590037,0), 
  (17860500,3056132516834,1), (17943035,12942990945037,0), (18321035,5374130270662,1), (18843300,7432996383209,1), (19644035,13913530515037,0), (21602700,7326506624834,1), 
  (21723035,7315209410662,1), (24834600,12288390176459,1), (25125035,9256288550662,1), (26448035,3783523753162,0), (27298535,4268793538162,1), (27726300,13040558343209,1), 
  (30228035,12167907260662,1), (32401535,7180412248162,0), (33642000,1391387559959,0), (35803535,9121491388162,1), (36231300,6186122630084,0), (37882535,2523170283787,0), 
  (39463200,11148006181709,1), (39583535,3493709853787,0), (40994100,9073477850834,0), (41757035,12518379883162,0), (45159035,447293981287,1), (45537035,6890598348787,0), 
  (47238035,7861137918787,0), (47628000,83855083709,1), (50262035,3358912691287,1), (51112535,3844182476287,1), (52390800,2971210304459,0), (55282500,3723378471209,0), 
  (55925100,3890526952709,0), (57456000,1815998621834,0), (57493800,10068280910084,1), (58854600,12894977407709,1), (59617535,8696880326287,0), (60468035,9182150111287,0), 
  (60725700,1017999419834,0), (61696535,2098559221912,0), (62547035,2583829006912,1), (63397535,3069098791912,1), (65098535,4039638361912,0), (66421535,12579038606287,0), 
  (66679200,11633275966709,1), (66981600,7590709063334,1), (67321800,11800424448209,1), (68122535,13549578176287,1), (70251300,6792709861334,0), (71052035,7436526856912,1), 
  (71442000,508466145584,0), (72084600,675614627084,0), (72424800,4885330011959,0), (74076035,2934301629412,0), (75316500,5637498178709,0), (77187600,7772685232709,1), 
  (77478035,4875380769412,0), (78416100,9740723805209,0), (78756300,13950439190084,0), (79557035,12289224706912,1), (80029535,6331190124412,1), (81258035,13259764276912,0), 
  (81307800,10492891971959,0), (81648000,690442314959,1), (81950400,10660040453459,0), (82581035,7786999479412,0), (83519100,2825629368959,1), (84282035,8757539049412,1), 
  (84539700,1442610481709,0), (84842100,11412208620209,0), (87211535,2644487730037,1), (88244100,11472867343334,0), (88584300,1670417686334,1), (89385035,11669157759412,0), 
  (89945100,4497114183959,0), (93044700,8600339810459,1), (96567035,7982455365037,1), (98740535,2994960352537,1), (99470700,10271824625459,0), (100441535,3965499922537,1), 
  (101670035,10894074075037,1), (103553100,4739749076459,0), (103843535,5906579062537,0), (105084000,2665220745584,0), (105544535,6877118632537,0), (106104600,1282201858334,0), 
  (106444800,5491917243209,1), (107245535,7847658202537,0), (109324535,1249337098162,0), (109506600,1342860581459,1), (109846800,5552575966334,1), (113199035,11244546697537,1), 
  (114049535,11729816482537,0), (114307200,12482498090459,0), (115327800,11099479203209,0), (116979035,5616765163162,1), (118680035,6587304733162,1), (118729800,11160137926334,0), 
  (120941100,3492875323334,1), (121704035,2085079505662,1), (122554535,2570349290662,0), (123405035,3055619075662,1), (124475400,4412191971584,1), (125193600,7071739987709,1), 
  (125956535,4511428430662,0), (128508035,5967237785662,0), (128886035,12410542153162,0), (128935800,11342114095709,0), (129238200,7299547192334,1), (131059535,7423047140662,1), 
  (132167700,2291832605459,0), (133138535,824726036287,1), (134839535,1795265606287,0), (135191700,3902658697334,1), (135229500,12154940985584,0), (135531900,8112374082209,0), 
  (135690035,2280535391287,0), (136892700,10939070579834,0), (136930500,5179187826209,0), (137863535,11305205420662,1), (138763800,13074257633834,0), (139104000,3271807976834,1), 
  (140415035,12761014775662,1), (140793035,5192154101287,0), (141643535,5677423886287,0), (141693300,8066543046959,1), (142494035,6162693671287,1), (143344535,6647963456287,1), 
  (143817035,689928873787,1), (143866800,6159163197584,0), (144667535,1175198658787,0), (145518035,1660468443787,0), (146368535,2145738228787,0), (146746535,8589042596287,1), 
  (146758500,6911331364334,0), (148920035,3601547583787,0), (149858100,11014556990834,1), (151471535,5057356938787,1), (151521300,9798686585084,0), (152322035,5542626723787,1), 
  (153090000,1964275500584,0), (153172535,6027896508787,1), (153392400,11933873639084,0), (154961100,4099462554584,1), (155981700,2716443667334,0), (156284100,12686041805834,1), 
  (157134600,2192082705209,0), (160026300,2944250871959,1), (160744500,5603798888084,0), (164607035,4767543039412,1), (166320000,3757077761834,0), (168909300,8551812831959,1), 
  (171033035,2206396951912,0), (171082800,6644432982584,1), (171411035,8649701319412,0), (173112035,9620240889412,0), (174995100,6013582262084,0), (176136035,5118015661912,0), 
  (178056900,1864525600334,1), (178775100,4524073616459,0), (180306000,2449545285584,1), (180766535,13987668954412,1), (180948600,2616693767084,0), (182467535,946043482537,1), 
  (182517300,8794447724459,0), (182819700,4751880821084,1), (184180500,7578577318709,1), (184641035,9970713511912,1), (185491535,10455983296912,1), (186769800,12373312388834,1), 
  (187570535,3857662192537,0), (188421035,4342931977537,0), (188943300,10465932539459,0), (189271535,4828201762537,0), (190171800,12433971111959,0), (190474200,8391404208584,0), 
  (190512000,2631521454959,1), (192005100,6316875877709,0), (192295535,325976535037,1), (192345300,10526591262584,1), (192383100,4766708508959,1), (192685500,724141605584,1), 
  (194374535,7739820472537,0), (195577200,1476309772334,0), (196075535,8710360042537,0), (196465500,13246798001834,1)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (14012165041875, 7838744772253, [
  (82535,2424117306854,0), (472500,991048917253,0), (800735,5083665322979,0), (850500,12327490283503,0), (1323000,5479794428503,1), (2463935,3867794917229,1), 
  (2671835,7218852376979,1), (3692435,5835833489729,0), (3862535,934608661229,1), (5575500,13911356942878,1), (5953500,11235633267253,1), (6804000,1712213736628,1), 
  (7737035,6063640694354,1), (8127000,13365428434753,1), (8795435,12932904095354,0), (10118435,7507318304729,0), (10458635,11717033689604,1), (11907000,620356720378,1), 
  (13520435,7567977027854,1), (14458500,74428212253,0), (15221435,592223868479,0), (15781500,11727642910378,1), (16632000,2204223379753,0), (16960235,1868752997354,0), 
  (17860500,4017245215378,1), (17943035,6245616863729,1), (19561500,12994736237878,1), (21515135,1405050758354,1), (21723035,4756108218104,0), (21735000,1112366363503,0), 
  (22063235,8965823602979,0), (24664500,11902879221628,0), (28829435,834858760979,0), (29509835,9254289530729,1), (31380935,11389476584729,1), (31891235,10697967141104,1), 
  (31941000,12940817372878,0), (33642000,7906143353503,0), (34782935,11450135307854,1), (34820735,5690252554229,0), (36994235,3782872704854,1), (37164335,12893812918229,0), 
  (37504535,3091363261229,0), (39375635,5226550315229,1), (39595500,11303031848503,0), (40824000,13116053684128,0), (42267335,5978718481979,0), (42525000,8081379664753,1), 
  (43325735,12847981882979,1), (45877235,9390434664854,1), (46217435,13600150049729,1), (47370335,13075789087604,0), (47628000,6989522648503,1), (50469935,3166849672229,1), 
  (50772335,13136447810729,0), (51490535,1783830784979,1), (53153735,567960379229,0), (53323835,9678900592604,0), (53581500,10386411143503,0), (54904500,8027460799753,0), 
  (55024835,2703147433229,1), (56253335,4671186005729,0), (57456000,7481532291628,1), (59145035,5423354172479,1), (60385500,4259880107878,0), (61318535,3515974323104,1), 
  (62559000,6389675275378,0), (64040135,9169367318354,0), (64758335,11828915334479,1), (67662000,5297818259128,1), (68040000,2622094583503,1), (68890500,7110840094753,0), 
  (70213500,4751889751003,1), (71014235,4389459936104,0), (73615500,8694706754128,0), (74416235,4450118659229,1), (75134435,7109666675354,1), (75304535,2208441846854,0), 
  (75316500,3660032734753,0), (76545000,5473054570378,1), (79179035,7337473879979,0), (79897235,9997021896104,0), (80237435,194572239104,0), (81560435,8781151490354,0), 
  (82410935,12299357431604,1), (82618835,1638249849479,0), (82971000,2022247210378,1), (83299235,10057680619229,1), (83349000,13358688576628,1), (83821500,6510992721628,0), 
  (85510535,2390418016229,0), (85522500,1476318702253,0), (88924500,5419135705378,0), (89302500,2743412029753,0), (91854000,2197483521628,0), (93177000,13850698219753,0), 
  (93505235,10239656788604,1), (94405500,1651555013503,0), (95256000,6140300524753,1), (95728500,13304769711628,1), (97429500,8270095692253,0), (100271435,2108691946604,0), 
  (100831500,12212912695378,1), (101682000,2689493164753,1), (103333235,11971800326729,0), (103881335,5520408129479,0), (104051435,619183300979,1), (104611500,13480006022878,0), 
  (105462000,3956586492253,0), (106224935,12723968493479,1), (106262735,6964085739854,0), (107163000,12934077514753,1), (108436235,5056705890479,1), (108946535,4365196446854,0), 
  (109336500,1051707640378,1), (109834835,2123519634479,1), (115290000,4448596135378,1), (116090735,8696229277979,1), (117281435,2411985562229,1), (117659435,861818193479,1), 
  (118692000,8391413138503,0), (119542500,12880158649753,0), (122094000,12334230141628,1), (122472000,9658506466003,0), (123322500,135086935378,0), (124595735,1841793564854,1), 
  (124645500,11788301633503,1), (127197000,11242373125378,1), (127487435,2593961731604,1), (127695335,5945019191354,0), (130977000,12509466452878,0), (131449500,5661770597878,0), 
  (133478735,7449355524854,1), (133818935,11659070909729,1), (135652235,5541975675479,0), (135702000,81168070378,1), (136080000,11417609436628,1), (136200335,13102748520104,0), 
  (139092035,13854916686854,0), (139954500,8512730584753,1), (140793035,6879163527479,1), (142506000,7966802076628,0), (142626335,762068293229,0), (142884000,5291078401003,1), 
  (142966535,4971783678104,1), (143356500,12455547587878,0), (145057500,7420873568503,0), (146576435,8383499860979,0), (147086735,7691990417354,0), (148837500,8687966896003,1), 
  (149310000,1840271041003,0), (150621035,8611307065604,1), (151339235,11270855081729,0), (153512735,9363475232354,1), (153940500,7596109879753,1), (154741235,11331513804854,1), 
  (156492000,7050181371628,0), (156914735,9424133955479,1), (156952535,3664251201854,0), (157342500,11538926882878,0), (157462835,2972741758229,0), (158665500,9179976539128,0), 
  (160744500,1469578844128,0), (161595000,5958324355378,0), (162445500,10447069866628,0), (162735935,5168587535354,0), (164399135,3952717129604,0), (164607035,7303774589354,1), 
  (164619000,12576865034128,1), (166698000,4866467339128,1), (168349235,11574148697354,0), (168871500,6996262506628,1), (169672235,6148562906729,1), (170182535,5457053463104,0), 
  (170900735,8116601479229,1), (171801000,3774610322878,0), (172393835,11801955901979,1), (172601735,1140848319854,1), (174352500,3228681814753,0), (174775235,13245633512354,0), 
  (175203000,7717427326003,0), (175323335,6794241315104,0), (175675500,869731471003,0), (176526000,5358476982253,1), (176904000,2682753306628,1), (177666935,13997801679104,1), 
  (178227000,323802962878,0), (178347335,8405067406979,1), (179077500,4812548474128,0), (179455500,2136824798503,0), (179878235,6330539076104,1), (180048335,1429314247604,1), 
  (180306000,6625570309753,0), (180596435,8990087092229,1), (182479500,8755365477253,0), (184168535,4149520986854,1), (184180500,3720691457878,1), (184558500,1044967782253,1), 
  (186732000,3174762949753,0), (188043035,9278553019979,0), (188723435,3685818747854,1), (188761235,11938101036104,0), (189283500,2628834441628,1), (192213000,13419347299753,1), 
  (193826435,10782889353479,1), (194374535,4331497156229,0), (196087500,10514468447878,1), (196465500,7838744772253,0)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (25221897075375, 19208809960663, [
  (918540,16391818858738,0), (1530900,14513824790788,1), (1701000,13992159771913,0), (3182135,18949232181359,0), (3231900,9297174602038,0), (3538080,8358177568063,1), 
  (3862535,2619903916109,1), (4781075,18408156371084,1), (6924335,4803617948609,0), (8436960,18556122099838,0), (8693375,12791158609709,1), (9797760,14382801948838,1), 
  (10274040,12922139895988,0), (12859560,4992831609088,1), (13165740,4053834575113,0), (16722095,21880261682759,0), (17266415,8816799070559,1), (18559175,3012972441959,0), 
  (22233335,15722188111109,0), (24002375,23709728772209,0), (25295135,17905902143609,0), (27064175,671545729334,1), (27438395,4301363721134,1), (28663115,130469919059,1), 
  (29513615,17551655200559,1), (29869560,3270123872338,0), (33849900,16285059506038,1), (33868175,13931542604459,0), (34598340,13989733422988,1), (36129240,9294748253113,0), 
  (38748780,1261106962438,0), (40585860,20849021833963,1), (41334300,18553695750913,1), (41640480,17614698716938,0), (42747395,15219933883634,0), (42865200,13858710581038,0), 
  (43597895,7419222089759,0), (45008460,7285731343213,0), (48376440,22178661044863,1), (50027675,17049400973084,0), (50946215,7615756352684,1), (55538915,10891327401434,1), 
  (56457455,1457682781034,1), (56831675,5087500772834,0), (61712280,6502020640438,0), (63549360,868038436588,0), (65030495,22705220317259,0), (66441060,17221630191088,1), 
  (66747240,16282633157113,0), (67479935,14363432713109,0), (68466515,3296855266184,1), (68754420,10126985934388,0), (75014100,16151610315163,1), (75184200,15629945296288,0), 
  (75202475,18189784967834,1), (75746795,5126322355634,0), (75796560,13751951228338,0), (78382080,5822642941438,1), (78552180,5300977922563,0), (80713715,12031711396184,0), 
  (81564215,4230999602309,0), (82856975,23649070049084,1), (85850735,2243819832734,1), (85918775,610887006209,0), (94167360,7855923340588,1), (95698260,3160938170713,1), 
  (96446700,865612087663,0), (96567035,9886818946484,0), (97535340,22748853042238,0), (98165975,9345743136209,0), (99814680,15758541789313,1), (99935015,17333283797309,1), 
  (100309235,20963101789109,1), (100427040,13880547721363,1), (100597140,13358882702488,1), (100903320,12419885668513,0), (103302995,24779748648134,0), (103658940,3968912362738,0), 
  (105019740,25017489287113,0), (107163000,18444510049288,1), (108508055,13358924258159,1), (110530980,8115542675563,1), (112061880,3420557505688,0), (113713115,1938099868184,0), 
  (114937835,22989103141484,0), (120449075,16831029569834,0), (122048015,16289953759559,1), (123510875,19014743602334,0), (123885095,22644561594134,1), (125960315,10672955998184,0), 
  (126010080,11087820108688,0), (128595600,3158511821788,1), (129328295,18119420849009,1), (130314875,7052843402084,1), (131963580,18051441523438,0), (132439860,16590779470588,1), 
  (132458135,18670202054984,1), (132746040,15651782436613,1), (135807840,6261812096863,1), (137338740,1566826926988,1), (139175820,21154741798513,1), (141012900,15520759594663,1), 
  (143106395,2724236919884,0), (146474375,10170701770709,0), (147392915,737057150309,0), (150216575,21246984613334,0), (160744500,5451411555913,0), (161220780,3990749503063,0), 
  (162275400,756426386038,1), (162445500,234761367163,1), (162751680,24517661408563,1), (164282580,19822676238688,0), (169181460,4798723695088,0), (171324720,23447641532638,0), 
  (173604060,16457330279713,0), (173910240,15518333245738,0), (177160415,5153012193809,0), (184440695,6982479283259,1), (186039635,6441403472984,1), (188182895,18058762125884,0), 
  (192451140,9100640339113,1), (193013735,3008119744109,0), (193811940,4927320188113,1), (196381715,10454584594934,0), (196431480,22115575972813,0), (199493280,12725605633063,1), 
  (200854080,8552285482063,0), (201586775,24255657280334,0), (202384980,3857300312188,0), (202691160,2918303278213,0), (204954755,6480225055784,0), (206059140,17811232979863,1), 
  (206247515,676398427184,1), (209615495,8122863278009,0), (209921675,13385614096334,0), (211384535,16110403939109,0), (211690715,21373154757434,0), (215126735,1964789706359,0), 
  (217201955,15215081185784,0), (218188535,4148503738859,0), (218494715,9411254557184,0), (220331795,15765862391759,1), (222407015,3794256795809,0), (224293860,12332537107213,1), 
  (224600040,11393540073238,1), (225960840,7220219922238,0), (226130940,6698554903363,0), (227185560,3464231786338,0), (228274200,125575665538,1), (229211015,17054253670934,0), 
  (229498920,21591484605013,1), (234227700,7089197080288,0), (234533880,6150200046313,1), (235640795,1462535478884,1), (235946975,6725286297209,1), (239553095,21067434792884,1), 
  (241269840,10714162374238,0), (242921075,3292002568334,0), (246663275,14368285410959,1), (251494115,24539540104559,0), (254605680,20259419045188,0), (257311535,23644217351234,0), 
  (259334460,5757131520463,0), (259640640,4818134486488,1), (261171540,123149316613,1), (261341640,24823381373113,0), (264115535,11682317150984,0), (265764240,11260090882363,0), 
  (266376600,9382096814413,1), (268077600,4165446625663,1), (268946375,21853571844584,0), (269252555,1894425587534,1), (270545315,21312496034309,1), (271275480,19580041346188,0), 
  (271445580,19058376327313,0), (275682335,11524604470859,1), (275750375,9891671644334,0), (284255375,7550244931709,1), (285854315,7009169121434,0), (287060760,21613321745338,0), 
  (289460435,21351317617109,0), (289816380,13162348439563,0), (291347280,8467363269688,0), (291483360,8050031254588,1), (293202635,7205703384359,0), (293490540,1894384031863,1), 
  (298083240,13031325597613,1), (299938595,22098633086009,0), (300226500,6458346359788,0), (300789095,14297921292134,0), (303594480,21351276061438,0), (303850895,16481635324634,0), 
  (304955280,17177955910438,1), (306062195,1244164075634,0), (306368375,6506914893959,0), (307218875,23928100175459,1), (311573435,20307987579359,1), (313342475,3073631165084,1), 
  (314022875,11966199975209,1), (314941415,2532555354809,0), (315791915,19953740636309,1), (318903480,24845218513438,1), (322221695,4362022444259,0), (323190000,11699260037788,0), 
  (328701240,20019210501613,1), (329449680,17723884418563,0), (330062040,15845890350613,1), (330232140,15324225331738,1), (331286760,12089902214713,0), (331592940,11150905180738,1), 
  (332393675,25068484170209,1), (333244175,17267772376334,1), (333906300,4056260924038,1), (337904915,18910410598559,1), (338755415,11109698804684,0), (343041935,9122519035109,1), 
  (344879015,15477126869684,1), (346171775,9673300241084,0), (351614975,5148159495959,1), (353637900,19208809960663,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (42036495125625, 18350897216303, [
  (3862535,36297062741629,1), (6414035,12640160722879,0), (7994700,17610860794178,1), (10716300,8414998368428,0), (11517035,7362851811004,1), (12247200,19006011426053,0), 
  (14068535,25742444917879,0), (17180100,39120444014303,0), (19171535,20465136006004,0), (27896400,29184545166428,0), (34480535,4633209270379,0), (40143600,29839659376178,0), 
  (42135035,17735493465379,0), (49789535,30837777660379,1), (52341035,7180875641629,1), (56643300,31889924217803,0), (57444035,1903566729754,1), (61576200,9967861680428,0), 
  (64638000,31149887795678,0), (65098535,15005850924754,1), (67650035,33385444031629,1), (71952300,11690569417178,0), (75304535,4451233101004,0), (80407535,41210419314754,0), 
  (81477900,21541546052678,1), (89132400,32460116215178,0), (93725100,22196660262428,1), (95716535,25378492579129,1), (99848700,22524217367303,0), (105922535,14823874755379,0), 
  (110224800,24246925104053,0), (111025535,9546565843504,1), (113577035,27926158950379,1), (117879300,35165495266553,1), (118219500,23506888681928,1), (139652100,3635090986178,0), 
  (142713900,24817117101428,1), (143904600,5030241618053,1), (144195035,38298800604754,1), (144244800,35408130159053,0), (150028200,5357798722928,1), (151849535,9364589674129,0), 
  (156492000,36063244368803,0), (156952535,4087280762254,1), (159213600,26867381943053,0), (159504035,22466873869129,1), (160744500,37458395000678,1), (163806300,16603925990303,0), 
  (164607035,17189564957254,1), (171801000,15863889568178,1), (174813035,6634947133504,1), (174862800,37045915683428,0), (185579100,27110016835553,0), (187110000,37701029893178,1), 
  (187570535,14459922416629,1), (190122035,32839515523504,1), (194424300,18241711514678,0), (195225035,27562206611629,0), (205140600,8305812666803,0), (205431035,17007588787879,1), 
  (213085535,30109872982879,1), (214326000,29815395886928,0), (218188535,24832564071004,0), (220449600,30142952991803,0), (220740035,1175662052254,0), (220789800,18484346407178,1), 
  (226573200,30470510096678,0), (228394535,14277946247254,1), (228444300,29402916569678,1), (233497535,9000637335379,0), (246815100,30385587884303,1), (248806535,35205205725379,0), 
  (254469600,41304158046803,0), (255660300,21517282563428,0), (257191200,32108295621053,1), (259012535,24650587901629,1), (259062300,31040702094053,1), (260593200,41631715151678,0), 
  (266667035,37752872096629,1), (267907500,22172396773178,1), (270969300,1317927762803,0), (271770035,32475563184754,1), (274321535,8818661166004,0), (275902200,21432360351053,1), 
  (277433100,32023373408678,1), (278964000,577891340678,0), (279424535,3541352254129,1), (280154700,22827510982928,0), (281976035,21920945361004,0), (283216500,1973041972553,0), 
  (285087600,905448445553,1), (287079035,16643636449129,1), (289630535,35023229556004,1), (289680300,32678487618428,1), (295803900,33006044723303,0), (297285035,6089018625379,1), 
  (302388035,811709713504,0), (304939535,19191302820379,0), (306180000,34728752460053,1), (308051100,33661158933053,1), (309241800,13874283449678,1), (310042535,13913993908504,1), 
  (310772700,24465296507303,0), (312303600,35056309564928,1), (312594035,32293587015379,1), (320248535,3359376084754,0), (321489000,14529397659428,0), (324550800,35711423774678,1), 
  (325351535,40118562298504,0), (327903035,16461660279754,0), (332205300,4593498811553,0), (339859800,15512068974053,0), (348315035,37388919757879,1), (355969535,8454708827254,0), 
  (358230600,16494740288678,1), (359761500,27085753346303,0), (365885100,27413310451178,1), (367756200,26345716924178,1), (371278535,34659277217254,0), (373830035,11002375198504,0), 
  (375070500,6886398545678,0), (375410700,37264287086678,0), (378933035,5725066286629,0), (381484535,24104659393504,1), (386127000,27328388238803,0), (386587535,18827350481629,0), 
  (389139035,37206943588504,1), (396843300,17392489390928,0), (401095800,18787640022803,1), (401436000,7129033438178,0), (401896535,2995423746004,1), (417935700,9179298279803,1), 
  (421337700,18702717810428,1), (427121100,30688881499928,1), (427411535,18645374312254,1), (431713800,20425425547178,1), (432514535,13368065400379,0), (435066035,31747658507254,1), 
  (440169035,26470349595379,0), (442720535,2813447576629,1), (450424800,9749490277178,1), (455478035,10638422859754,0), (461141100,41850086554928,1), (462331800,22063211071553,0), 
  (463132535,23740707054754,0), (470787035,36842991249754,0), (471517200,1536299166053,0), (473048100,12127312223678,0), (473338535,13186089231004,1), (473388300,468705639053,1), 
  (474919200,11059718696678,1), (477981000,32241744811928,0), (480702600,23045882386178,1), (488647535,39390657621004,0), (488697300,22305845964053,1), (491759100,1451376953678,0), 
  (496302035,10456446690379,0), (496351800,33224416126553,1), (505537200,12697504221053,0), (511611035,36661015080379,0), (516714035,31383706168504,0), (519265535,7726804149754,1), 
  (519315300,23943631488428,0), (523567800,25338782120303,0), (525098700,35929795177928,0), (526629600,4484313109928,1), (526920035,20829088344754,1), (526969800,34862201650928,0), 
  (531562500,24598745698178,0), (534574535,33931372539754,0), (539677535,28654063627879,0), (541938600,26321453434928,0), (542229035,4997161609129,1), (542278800,14662846850303,1), 
  (546871500,4399390897553,0), (547332035,41756347822879,0), (549883535,18099445804129,1), (549933300,25581417012803,1), (551124000,5794541529428,1), (554185800,26976567644678,1), 
  (560649600,15645518164928,1), (565192535,2267519068504,0), (568304100,26564088327428,0), (574087500,38550252016928,0), (575958600,37482658489928,0), (580501535,28472087458504,1), 
  (588156035,41574371653504,0), (589396500,18350897216303,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (54970801318125, 21399792137656, [
  (226800,3731928048781,1), (3862535,40410510260408,0), (7144200,42055487178406,0), (7831535,41150857752908,1), (12474000,39141690975781,0), (14515200,45043318130281,1), 
  (18037535,50907580064783,1), (23140535,28300540561658,0), (29377535,37316915381033,1), (29824200,34334720470906,1), (35721000,14736664705156,0), (38449535,15450223370408,1), 
  (44686535,24466598189783,1), (46153800,26576936388781,0), (47968200,50146427632156,1), (53758535,2599906179158,0), (62256600,36487016395531,0), (74170535,22113350802908,1), 
  (75304535,53736765125408,1), (80407535,31129725622283,1), (84376535,31870073114783,1), (89479535,9263033611658,0), (91854000,12119007499531,1), (95716535,18279408431033,1), 
  (100245600,18057652028656,0), (100819535,50643170246033,0), (102286800,23959279183156,1), (111025535,5429091239783,1), (112492800,53467414955656,0), (126334535,47549575366658,1), 
  (128822400,45709630873531,1), (136987200,14345338173406,0), (140509535,3075843852908,0), (146746535,12092218672283,0), (150028200,15402977448406,1), (151275600,685926936781,0), 
  (161481600,30194062709281,1), (168625800,50849757750031,0), (177364535,41362385607908,1), (181333535,42102733100408,1), (186769800,11690663593156,0), (186996600,48993600822406,0), 
  (196975800,41198799365656,1), (199017000,47100426520156,0), (206848535,39009138221033,1), (207408600,53039071049281,0), (209449800,3969896885656,0), (211491000,9871524040156,0), 
  (214326000,36391828860781,0), (218188535,25418473537283,0), (219655800,33478032658156,1), (223738200,45281286967156,0), (227260535,3551781526658,1), (240861600,3171379233031,1), 
  (242569535,45672265653533,1), (243703535,22324878657908,1), (253108800,38581142160031,0), (257191200,50384396469031,0), (265356000,19020103768906,1), (268084535,42578670774158,1), 
  (273187535,19971631271033,1), (286788600,26016387573031,1), (288496535,7121314079783,0), (294733535,16137688899158,0), (298702535,16878036391658,0), (300283200,46709099988406,1), 
  (314011535,4027719200408,0), (315145535,35651133522908,1), (321715800,53705383792531,1), (324217535,13784441512283,1), (327612600,34107328026781,1), (336004200,40045972555906,0), 
  (337818600,8644662481156,0), (339526535,934124321033,0), (345763535,9950499140408,0), (354835535,43054608447908,1), (357210000,9739319130781,0), (369457200,45149082057781,0), 
  (375807600,45186099432406,0), (383745600,31489670821156,0), (390096000,31526688195781,0), (391690535,26370348884783,1), (393951600,6027005275531,0), (395659535,27110696377283,1), 
  (395992800,11928632430031,1), (396793535,3763309381658,0), (418672800,4207865722531,0), (421174535,24017101497908,0), (427411535,33033476317283,0), (428878800,33716001495031,0), 
  (435796200,17068759306531,1), (442720535,20183159126033,1), (456895535,30680228930408,1), (458029535,7332841934783,1), (458476200,9347992599031,0), (460517400,15249619753531,1), 
  (472764600,50659382680531,0), (474805800,1590208516906,0), (476620200,25159699760281,1), (497259000,11537305898281,0), (514609200,6730335393406,0), (520506000,42103080945781,1), 
  (528337535,44006483795408,0), (538543535,53763206107283,0), (539677535,30415819111658,0), (542959200,52050178327156,1), (543646535,31156166604158,1), (553852535,40912888916033,1), 
  (558955535,18305849412908,1), (562350600,53144834976781,1), (564391800,4075660813156,0), (567680400,50231038774156,0), (574264535,5455532221658,1), (574597800,33583796585656,0), 
  (575398535,37078946544158,1), (578680200,45387050894656,1), (589113000,2256521260156,1), (604882535,34725699157283,1), (605215800,12166601266906,1), (611119535,43742073976658,1), 
  (611566200,12203618641531,1), (630730800,30966139380031,1), (635500535,9025064774783,1), (640143000,39855597486406,0), (641737535,18041439594158,0), (646840535,50405201409158,0), 
  (655912535,28538509398533,1), (659307600,3647316906781,0), (662149535,37554884217908,1), (681760800,13594414288156,1), (681987600,50897351517406,0), (691633535,35201636831033,1), 
  (696276000,37237940280781,1), (737893800,10976757082531,1), (743797535,5667060076658,1), (750141000,46386520009531,1), (750367800,28718655920656,0), (752869535,38771169384158,1), 
  (754003535,15423782388533,0), (756264600,9120600154906,1), (764209535,25180504700408,0), (783487535,13070535001658,0), (794827535,54450671636033,1), (796294800,51563664260656,1), 
  (804459600,20199371560531,1), (809002535,9976940122283,0), (812397600,6502942949281,0), (818748000,6539960323906,0), (824644800,41912705876281,0), (825445535,28750037253533,1), 
  (830548535,6142997750408,1), (834517535,6883345242908,1), (839953800,31204108216906,0), (856063535,3049402871033,0), (864448200,47052832752781,0), (870238535,13546472675408,0), 
  (881578535,54926609309783,1), (885547535,696155484158,0), (889169400,45233693199781,0), (893025000,19734010279531,0), (901416600,25672654808656,1), (905959535,20209600107908,0), 
  (911622600,209989263031,1), (927505535,16375657736033,1), (937137600,19009527376156,1), (947116800,11214725919406,1), (956989535,14022410349158,1), (959590800,28956624757531,0), 
  (978535535,10188467977283,1), (982504535,10928815469783,0), (986126400,50706976447906,0), (988741535,19945190289158,0), (993043800,34059734259406,0), (1002916535,30442260093533,0), 
  (1004050535,7094873097908,1), (1009153535,39458634912908,0), (1013682600,20437340397406,0), (1015497000,44006831640781,0), (1017765000,32240594706406,0), (1018225535,17591942902283,0), 
  (1025929800,876302006281,0), (1033867800,42150674713156,1), (1038637535,37105387526033,1), (1039771535,13758000530408,0), (1044300600,53990946396781,1), (1050424200,16725026542156,0), 
  (1053946535,24255070334783,0), (1059382800,5979411508156,0), (1071630000,41389174435156,0), (1074358535,43768514958533,1), (1075492535,20421127962908,1), (1084104000,4160271955156,0), 
  (1086145200,10061899109656,0), (1087959600,33631390353031,0), (1089667535,30918197767283,0), (1090801535,7570810771658,0), (1095904535,39934572586658,1), (1099873535,40674920079158,1), 
  (1100206800,14070351961906,1), (1110639600,25910623645531,0), (1120285535,5217563384783,1), (1120845600,447958099906,0), (1140237000,1542614749531,0), (1141831535,1383621012908,0), 
  (1146133800,36915360301906,0), (1146934535,33747382827908,1), (1171315535,54001174944158,1), (1178793000,21399792137656,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (79402268570625, 62147426113489, [
  (1020600,56578955330614,0), (1360800,54722798402989,0), (1701000,52866641475364,0), (2161535,63971790942827,1), (3862535,5193488234702,0), (4082400,39873542981989,0), 
  (5563535,25817454097202,1), (6123600,28736601416239,1), (6804000,25024287560989,0), (7264535,46441419959702,0), (8505000,15743502922864,0), (9865800,8318875212364,0), 
  (10546200,4606561357114,0), (10666535,8287083114077,0), (11907000,76584202217239,1), (14068535,49535014839077,0), (15649200,56166476013364,1), (15769535,70158980701577,0), 
  (18030600,43173377519989,0), (19171535,32004643855952,1), (19731600,33892592881864,1), (20412000,30180279026614,1), (21092400,26467965171364,0), (21772800,22755651316114,0), 
  (23473800,13474866677989,1), (24274535,14474272872827,1), (24834600,6050238967489,1), (25975535,35098238735327,0), (26875800,74315565972364,0), (27556200,70603252117114,0), 
  (27676535,55722204597827,0), (29377535,76346170460327,0), (30277800,55753996696114,0), (31078535,17567867752202,0), (31978800,46473212057989,1), (32659200,42760898202739,1), 
  (33679800,37192427419864,0), (34020000,35336270492239,0), (36181535,37496769077,0), (36741600,20487015071239,1), (37081800,18630858143614,0), (37882535,20661462631577,1), 
  (38782800,9350073505489,1), (39463200,5637759650239,1), (39583535,41285428494077,0), (40143600,1925445794989,1), (41284535,61909394356577,1), (41844600,72046929727489,1), 
  (42525000,68334615872239,0), (42865200,66478458944614,1), (42985535,3131091648452,0), (44686535,23755057510952,0), (45246600,53485360451239,0), (45586800,51629203523614,1), 
  (45927000,49773046595989,1), (46387535,44379023373452,1), (46947600,44204575813114,1), (47628000,40492261957864,0), (48088535,65002989235952,0), (48648600,34923791174989,1), 
  (49329000,31211477319739,1), (49789535,6224686527827,0), (51490535,26848652390327,1), (52390800,14506064971114,0), (54091800,5225280332989,0), (54432000,3369123405364,1), 
  (54892535,68096584115327,0), (56473200,71634450410239,0), (56813400,69778293482614,0), (57153600,67922136554989,1), (58294535,29942247269702,1), (58854600,58641351916864,1), 
  (59194800,56785194989239,0), (59995535,50566213132202,0), (60895800,47504410351114,0), (61696535,71190178994702,1), (63277200,34511311857739,1), (63397535,12411876286577,1), 
  (64297800,28942841074864,0), (65098535,33035842149077,0), (65658600,21518213364364,1), (65998800,19662056436739,0), (66679200,15949742581489,0), (67699800,10381271798614,1), 
  (68040000,8525114870989,1), (68380200,6668957943364,1), (68500535,74283773874077,0), (68720400,4812801015739,1), (69400800,1100487160489,1), (70201535,15505471165952,1), 
  (71101800,71221971092989,0), (71902535,36129437028452,0), (72462600,63797343382489,0), (73603535,56753402890952,1), (75304535,77377368753452,0), (77905800,34098832540489,0), 
  (78586200,30386518685239,1), (78706535,39223031907827,0), (79606800,24818047902364,0), (79947000,22961890974739,0), (80287200,21105734047114,1), (80407535,59846997770327,1), 
  (82108535,1068695062202,0), (83349000,4400321698489,1), (83809535,21692660924702,0), (84369600,78234119486239,0), (84709800,76377962558614,0), (85510535,42316626787202,0), 
  (87211535,62940592649702,1), (87771600,59672550209989,0), (88912535,4162289941577,0), (89472600,50391765571864,1), (92314535,45410221666577,1), (93214800,29974039367989,0), 
  (93555000,28117882440364,0), (93895200,26261725512739,0), (94015535,66034187529077,0), (95716535,7255884820952,0), (99118535,48503816545952,0), (99338400,75965483241364,0), 
  (100819535,69127782408452,0), (102400200,59260070892739,0), (102520535,10349479700327,1), (103080600,55547757037489,0), (103761000,51835443182239,0), (104221535,30973445562827,0), 
  (105121800,44410815471739,1), (105462000,42554658544114,1), (105922535,51597411425327,0), (106822800,35130030833614,1), (107163000,33273873905989,0), (107503200,31417716978364,0), 
  (107623535,72221377287827,0), (109324535,13443074579702,1), (111025535,34067040442202,0), (111925800,7287676919239,0), (113286600,79265317779364,1), (113626800,77409160851739,1), 
  (114307200,73696846996489,1), (114427535,75314972167202,1), (116128535,16536669459077,0), (117028800,58847591575489,0), (117829535,37160635321577,0), (118389600,51422963864989,1), 
  (118729800,49566806937364,1), (119070000,47710650009739,0), (119530535,57784601184077,0), (120090600,42142179226864,1), (121231535,78408567046577,1), (122932535,19630264338452,1), 
  (124633535,40254230200952,0), (126214200,8731354529614,0), (126334535,60878196063452,0), (127575000,1306726819114,1), (127915200,78852838462114,1), (129276000,71428210751614,1), 
  (129616200,69572053823989,1), (129736535,22723859217827,0), (130296600,65859739968739,1), (130977000,62147426113489,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (79402268570625, 1535734801291, [
  (233735,74080254024713,0), (347135,70436686722338,0), (453600,22915912745416,0), (460535,66793119419963,0), (687335,59505984815213,1), (1380335,54884688760838,0), 
  (1493735,51241121458463,0), (1701000,22159700663791,0), (1814400,7654178007166,0), (2608200,64920056552041,0), (3068735,62393340035963,0), (3862535,36888368919338,0), 
  (7383600,36359683085416,0), (8391600,39758818199791,1), (8524535,63546754423088,0), (8845200,61138996143916,0), (9998735,16180379492213,0), (11800535,20045463464963,1), 
  (11907000,66501227268166,0), (12380135,19067734712963,1), (12486600,18829312102291,0), (12493535,15424167410588,1), (12594335,73942760918963,0), (13167000,11198444733166,1), 
  (13967735,47460061050338,1), (14288400,92057190916,1), (14295335,19289251383338,0), (14868000,31822410595666,1), (15202535,69542981534963,0), (15429335,62255846930213,1), 
  (18597600,4698076233541,0), (18610200,29553774350791,0), (18723600,15048251694166,1), (19731600,18447386808541,0), (19751135,20442665770463,1), (19845000,3941864151916,1), 
  (20998535,59765694014963,1), (21111935,56122126712588,0), (22359335,16042886386463,1), (22460135,74561479894838,0), (22913735,59987210685338,0), (23379935,62653049235713,1), 
  (23493335,59009481933338,1), (23606735,55365914630963,0), (23707535,34482239568713,1), (24047735,23551537661588,0), (24053400,47909103968416,0), (24627335,22573808909588,0), 
  (25288200,22297193769541,1), (25300800,47152891886791,0), (25874735,61896837154088,1), (26202335,33726027487088,1), (26422200,36046504344541,0), (26429135,26438892882338,1), 
  (27115200,53271335092666,1), (27676535,65761921126838,0), (30164400,33777868099666,1), (30744000,65508221504416,0), (31197600,7486130877916,1), (31651200,28866308822041,0), 
  (31991400,64752009422791,0), (32445000,6729918796291,0), (32659200,32265443936416,1), (33573335,35100958544588,0), (33699335,48697499002088,0), (35740535,62515556129963,0), 
  (36068135,34344746462963,1), (36194135,47941286920463,1), (36408335,23414044555838,0), (36754200,11335937838916,0), (37094400,47221638439666,0), (38001600,10579725757291,0), 
  (38341800,46465426358041,1), (38676335,29944967078963,0), (38682000,2948858388166,1), (38789735,26301399776588,0), (42197400,29691267456541,0), (43565135,49316217977963,1), 
  (44812535,9236977651838,1), (47193935,12124332872588,1), (47867400,19035551760916,0), (48441335,51447361117088,1), (48542135,30563686054838,1), (49442400,29309342162791,0), 
  (49802135,7724553488588,1), (50236200,7172952137041,0), (50923535,33451041275588,0), (50929200,24397782885166,1), (53751600,33915361205416,1), (53764200,58771059322666,1), 
  (55011600,58014847241041,1), (55339200,69044849724541,1), (55465200,79395025185166,0), (55578600,64889502528541,0), (58080335,59353214697713,1), (58521335,27538837728338,0), 
  (58634735,23895270425963,1), (59214335,22917541673963,1), (59441135,15630407069213,1), (59535000,8754122853166,1), (59554535,11986839766838,1), (59655335,70505433275213,1), 
  (59774400,4598775657166,1), (59988600,30134300797291,1), (60114600,40484476257916,0), (60915335,47666300708963,0), (61122600,43883611372291,0), (61236000,29378088715666,1), 
  (61595735,25804896894713,1), (61709135,22161329592338,0), (61815600,61108442120416,1), (65772000,4973062445041,0), (65885400,69869808359041,0), (66011400,817715249041,1), 
  (66465000,22197893193166,0), (66805200,58083593793916,1), (67473000,25597028307541,1), (69420335,12605558742713,1), (69521135,71124152251088,0), (71902535,74011507471838,0), 
  (72028535,8205779358713,0), (72356135,59437238262338,0), (72702000,18416832785041,0), (72935735,58459509510338,0), (73256400,435789955291,1), (73823400,7310445242791,1), 
  (74397335,73255295390213,1), (77565600,5041808997916,0), (77578200,29897507115166,0), (78019200,26421986942041,1), (78145200,36772162402666,1), (79153200,40171297517041,0), 
  (79286135,13224277718588,0), (80400600,39415085435416,1), (80533535,52547305963088,1), (81440735,23398767544088,1), (81894335,8824498334588,0), (81995135,67343091842963,0), 
  (82914935,55434661183838,0), (83028335,51791093881463,1), (83242535,27263851516838,0), (83935535,22642555462463,1), (84835800,54371279938666,0), (85050000,504536508166,1), 
  (85523135,51034881799838,1), (85629600,32234889912916,1), (85964135,19220504830463,0), (85969800,68120590513666,0), (86871335,69474234982088,1), (87211535,58543533074963,0), 
  (89485200,15460731011416,0), (89586000,55501778808166,1), (89699400,40996256151541,1), (90039600,76881956752291,1), (90165600,7829863642291,0), (90279000,72726609556291,0), 
  (90619200,29210041586416,0), (91526400,71970397474666,1), (91740600,18103654044166,1), (91866600,28453829504791,0), (91980000,13948306848166,1), (92553935,63340514764463,0), 
  (92667335,59696947462088,1), (94028135,15974139833588,1), (94242335,70849166039588,0), (95162135,58940735380463,0), (95489735,30769925713463,1), (95603135,27126358411088,0), 
  (95716535,23482791108713,0), (96296135,22505062356713,1), (96730200,15078805717666,1), (96749735,7930793147213,0), (96843600,573283061041,0), (97430135,65471657903588,1), 
  (97637400,57839161605916,1), (98211335,22726579027088,0), (98324735,19083011724713,0), (98557200,46052947040791,0), (99118535,72980309178713,1), (102967200,11297745309541,0), 
  (103206600,7142398113541,1), (103780535,20236426111838,1), (104214600,10541533227916,1), (105141335,55915887053963,1), (105242135,35032211991713,0), (105254735,52272319751588,0), 
  (107163000,30409287008791,1), (107616600,51789464952916,1), (107749535,51516107669963,0), (108196200,4117549787041,1), (108649800,25497727731166,1), (110231735,33519787828463,0), 
  (110685335,18945518618963,1), (113299200,65989447374541,1), (113513400,12122703944041,1), (113639400,22472879404666,0), (113853600,48008404544791,0), (114093000,43853057348791,0), 
  (114433200,336489378916,1), (114546600,65233235292916,0), (115101000,47252192463166,1), (115340400,43096845267166,1), (115554600,68632370407291,1), (115794000,64477023211291,1), 
  (116027735,23742500308463,1), (117716135,31251151583588,1), (118749335,15699153622088,0), (120110135,51378614564213,1), (120657600,51101999424166,1), (121458335,69817967746463,1), 
  (125193600,26696973153541,0), (125647200,48077151097666,0), (127020600,57671114476666,0), (127814400,35534724450916,0), (128829335,71192898803963,0), (129749135,59284468144838,0), 
  (129963335,34757225780213,0), (130076735,31113658477838,1), (130883135,22848795121088,0), (130977000,1535734801291,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (126109485376875, 3201927279487, [
  (3862535,43514044537841,0), (15599435,12468910042466,0), (15649200,103846880688487,1), (21772800,50018329787362,1), (24834600,86158797025237,0), (29377535,96651085995341,1), 
  (46267200,86923096936612,1), (47748335,124820997014591,1), (59705100,14338868845237,1), (90323100,123524570470237,1), (93675335,69136289185841,0), (97977600,24711510499612,0), 
  (102910500,61919571264487,1), (114087335,86424025276466,1), (148787735,27536536866716,1), (154620900,125817470204362,0), (157973135,41621492376341,1), (161084700,118041021899737,1), 
  (162565835,111718712819591,1), (164607035,100836537890966,1), (176393700,46524387335362,1), (180936635,13779138461966,1), (185579100,28836303672112,1), (195955200,46221093719737,0), 
  (200888100,83429154484612,1), (211264200,100813944532237,1), (212795100,55829435462737,0), (214326000,10844926393237,0), (220449600,83125860868987,0), (224312135,3224520638216,1), 
  (235758600,11609226304612,0), (240641735,42276606586091,0), (259012535,70446517605341,0), (260253000,48513993453862,0), (261053735,59564342676716,1), (274831835,17637033252716,0), 
  (284017235,31721988762341,1), (300396600,59954228635237,0), (316166135,17964590357591,0), (323310335,42931720795841,1), (323360100,15734019477112,1), (324891000,96858995784487,0), 
  (325351535,32049545867216,1), (343722335,60219456886466,0), (346273835,15089366881466,0), (350866535,85186587324716,0), (362093135,88389367905716,1), (364644635,43259277900716,0), 
  (369237335,113356498343966,0), (373539600,124616427486487,0), (375070500,79631918416987,0), (378422735,1331968476716,0), (378472500,35715002874487,0), (392200835,85514144429591,0), 
  (415164335,57671790515216,1), (419757035,1659525581591,0), (421798235,116886836029841,0), (430983635,4862306162591,1), (433535135,85841701534466,0), (435576335,74959526605841,1), 
  (444301200,119132878915987,0), (445832100,74148369846487,1), (456208200,91533159894112,0), (461141100,2631735282112,1), (470276735,16072038196091,0), (476910635,75287083710716,1), 
  (479462135,30156993705716,1), (482233500,83453417973862,0), (484104600,84521011500862,0), (485635500,39536502431362,1), (487166400,120661478738737,0), (496011600,56921292478987,1), 
  (502425635,2314639791341,0), (514382400,21545125152487,1), (527430335,89699596325216,0), (535815000,22309425063862,1), (543759935,2642196896216,0), (545801135,117869507344466,1), 
  (548402400,86813911234987,0), (554986535,5844977477216,1), (562130735,30812107915466,1), (577950035,104112108939716,1), (580501535,58982018934716,0), (593989200,78430875699112,1), 
  (600453000,70654427394487,1), (605506235,20257490091716,0), (616952700,34210666540987,1), (641447100,71115433690237,1), (642978000,26130924620737,0), (646380000,108323494455112,0), 
  (649392035,101564442568466,0), (664750800,72947327128612,0), (665211335,48754958215841,1), (689245200,109852094277862,0), (690726335,101891999673341,1), (701152200,82252375255987,1), 
  (709097135,3952425315716,1), (711138335,119179735763966,1), (722875235,88134601268591,1), (727517700,120224735932237,0), (741246035,116304512287841,1), (743287235,105422337359216,1), 
  (745888500,84848568605737,0), (752472635,119507292868841,1), (754733700,21108382345987,1), (757065335,63495027935216,0), (782289900,94153616733112,0), (785691900,50236701190612,0), 
  (797598900,22636982168737,1), (798399635,63822585040091,0), (803722500,94917916644487,1), (807585035,77907540549716,1), (819371700,69453384676612,1), (837692735,75032317073591,0), 
  (838933200,69150091060987,1), (843866100,106358151825862,0), (848919335,78235097654591,1), (861896700,24929881902862,0), (863427600,106054858210237,1), (876475535,120489964183466,1), 
  (878736600,34538223645862,0), (882138600,116730793480237,1), (883619735,19347609244841,1), (899439035,92647610269091,1), (901700100,116427499864612,1), (904031735,36635345335466,0), 
  (917809835,120817521288341,1), (918540000,126035841607612,0), (923472900,37134416995612,1), (943034400,36831123379987,1), (958343400,91423974192487,0), (959144135,121145078393216,0), 
  (968329535,9120548525966,0), (987770700,39427316729737,1), (989251835,118269854917091,1), (993844535,62257589983466,0), (1004610600,49035658472737,0), (1010734200,121316592948487,1), 
  (1012215335,90427501002716,0), (1014986700,66420448520362,0), (1030586135,118597412021966,0), (1030635900,40955916552487,0), (1054790100,31808581105237,1), (1055590835,79872883178966,1), 
  (1063975500,14120497441987,0), (1064776235,93957838688591,1), (1073961635,108042794198216,1), (1079284500,68713348254487,0), (1084217400,105921409019362,0), (1103778900,105618115403737,1), 
  (1113254735,119252526231716,1), (1119888635,52358086369466,1), (1125551700,26325032534737,0), (1127082600,107450008842112,1), (1140810935,35397907383716,0), (1145403635,105495127826966,0), 
  (1147444835,94612952898341,0), (1177262100,90222931474612,0), (1182195000,1321506862612,0), (1191330635,49810419998216,1), (1193371835,38928245069591,1), (1195923335,119907640441466,0), 
  (1223479535,36053021593466,1), (1223529300,47834615754862,1), (1237257635,120235197546341,0), (1239298835,109353022617716,1), (1248023700,84739382904112,0), (1264863600,94347724647112,1), 
  (1284425100,94044431031487,1), (1287827100,50127515488987,1), (1289358000,5143006419487,0), (1306148135,36708135803216,0), (1310740835,106805356246466,0), (1326560135,53995871893841,0), 
  (1329111635,8865781888841,0), (1347482435,37035692908091,1), (1352124900,52420415223112,0), (1370495700,17044247896612,0), (1377079835,68408384508341,1), (1384273800,116621607778612,0), 
  (1408768200,27416889550987,0), (1409228735,54650986103591,0), (1420675200,125926655905987,1), (1445169600,36721937678362,0), (1448521835,65860718137091,0), (1450563035,54978543208466,0), 
  (1451633400,28945489373737,0), (1453114535,9848453203466,0), (1478849400,55938621164362,0), (1491897335,55306100313341,1), (1492967700,75458598265987,1), (1512819635,38345921327591,1), 
  (1514860835,27463746398966,0), (1526597735,122528097280466,1), (1540375835,80600787856466,0), (1542417035,69718612927841,0), (1544678100,13247011828987,1), (1558456200,112824371710987,1), 
  (1564920000,105047923406362,0), (1571043600,51219372505237,1), (1583751335,70046170032716,0), (1612377900,97732481397487,1), (1627637135,25243637132591,1), (1629217800,107340823140487,1), 
  (1630748700,62356314070987,1), (1639593900,124725613188112,0), (1668971435,25571194237466,0), (1682459100,144727633987,0), (1705713035,81911016275966,1), (1707754235,71028841347341,1), 
  (1722262500,91642345595737,0), (1725664500,47725430053237,1), (1727195400,2740920983737,1), (1746756900,2437627368112,1), (1765467900,13113562638112,1), (1768189500,3201927279487,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (126109485376875, 83403671698279, [
  (3862535,4520759858672,1), (27556200,42786590693779,0), (45927000,99781526942029,1), (46947600,74923582205404,0), (53021435,10610895660422,0), (60505835,45574583669672,0), 
  (69911100,83112509827279,1), (74283935,1026817406672,0), (75814835,94162220892797,1), (108133835,84638801362172,1), (109664735,51664719471422,0), (111245400,22186888320529,1), 
  (114817500,124348309807654,1), (119410200,75542301181279,1), (123442835,7116953208422,1), (124002900,26736292554904,1), (132458135,9106559326922,1), (152579700,87370752190654,1), 
  (170950500,18256203062029,1), (199987835,123945653947172,0), (211264200,108298011668779,0), (212284800,83440066932154,1), (216877500,34634058305779,0), (230655600,14325517803529,1), 
  (244433700,120126462678154,1), (249026400,71320454051779,1), (264285635,129068304422,1), (270409235,120451711495172,0), (284187335,75903945232172,0), (285548135,116654475427547,1), 
  (285718235,42929863341422,0), (304138800,116195777419654,1), (316896300,120745181654029,1), (334707035,122744611229297,0), (336287700,26772687788779,0), (359251200,34961615410654,0), 
  (386807400,120454019783029,1), (394972200,47699947266904,0), (399564900,125003424017404,0), (417935700,55888874888779,0), (425030135,68916060328172,1), (432514535,103879748337422,0), 
  (437277335,57342375955922,1), (440899200,64077802510654,0), (445491900,15271793884279,0), (453947135,20571057997547,0), (464883300,47408785395904,1), (486826200,80455657754404,1), 
  (495451535,65422117876172,1), (497032200,84095181141904,1), (507528635,1463560213172,1), (538366500,23169559635154,1), (546531300,76524972495904,0), (547551900,51667027759279,1), 
  (562811135,1766853828797,1), (583272900,64405359615529,1), (588886200,116850891629404,1), (590367335,38780806679672,0), (591898235,5806724788922,1), (593429135,98942128275047,1), 
  (601643700,121400295863779,1), (602664300,96542351127154,1), (607037135,2009488721297,1), (616442400,76233810624904,1), (625627800,104731278749029,0), (629199900,80783214859279,0), 
  (639356135,118595554567547,0), (642978000,60474674357029,1), (647570700,11668665730654,0), (654665135,41073706413797,1), (668273135,70250552236922,1), (669804035,37276470346172,0), 
  (688905000,76852529600779,1), (707275800,7737980472154,1), (708296400,108989521112404,0), (723555635,70553845852547,0), (731259900,117178448734279,0), (740395535,86167401184922,1), 
  (746519135,80380558998797,1), (751111835,107567798703422,0), (754003535,115344247008047,0), (754223400,125367376356154,0), (767781635,70796480745047,0), (793977035,67059903400547,0), 
  (795507935,34085821509797,0), (803722500,117797167710154,0), (813928500,121436691097654,1), (816940535,76886616546797,1), (829017635,12928058883797,0), (830548535,106063462369922,1), 
  (831278700,77180086705654,0), (849649500,8065537577029,0), (859855500,11705060964529,0), (868020300,65060473825279,0), (872052935,24805036871672,0), (873583835,117940440357797,0), 
  (878176535,19018194685547,1), (893315435,15220958617922,1), (901140035,28844907831797,1), (901189800,76888924834654,1), (905782500,28082916208279,1), (918540000,32632320442654,0), 
  (923132700,109935797193154,1), (947116800,93266780078404,1), (954721535,9737410047422,1), (956252435,102872813533547,1), (960894900,72958239576154,1), (964467000,49010175686404,1), 
  (968329535,38914255870547,0), (985169435,54527811202922,0), (992823935,15766887126047,1), (1020600000,69027554317654,0), (1034328335,60617947004672,0), (1045044635,82018344523172,0), 
  (1052748900,105713950063654,0), (1054059935,84007950641672,0), (1060913700,32959877547529,1), (1075492535,699260301797,1), (1083877200,41148805169404,1), (1115466035,78524402071172,1), 
  (1116996935,45550320180422,1), (1122950435,113488090080422,1), (1125211500,106332669039529,0), (1140010200,61166183800654,1), (1145913935,123314803226672,1), (1150506635,24392557554422,1), 
  (1152037535,117527961040547,1), (1153568435,84553879149797,0), (1162973700,69355111422529,0), (1181344500,240562293904,0), (1185887435,75030459619172,1), (1189509300,53595975154654,0), 
  (1193541935,36269535542297,0), (1195122600,106041507168529,0), (1198694700,82093443278779,0), (1201196435,123618096842297,1), (1203287400,33287434652404,0), (1208900700,85732966666279,0), 
  (1231864200,93921894288154,0), (1244621700,98471298522529,0), (1249214400,49665289896154,1), (1254777935,104510599057922,1), (1276040435,94926520804172,1), (1277571335,61952438913422,1), 
  (1281363300,86351685642154,1), (1282334135,15415066531922,0), (1285956000,37545677015779,0), (1289818535,50378754541172,0), (1292880335,110540076136547,1), (1299003935,104753233950422,0), 
  (1300754700,118488677153779,1), (1306658435,65992309873547,0), (1323718200,568119398779,1), (1338977435,56468890342922,0), (1346631935,17707966266047,1), (1350253800,110918468507779,1), 
  (1354286435,105056527566047,1), (1355817335,72082445675297,0), (1360239935,46884812089172,0), (1360410035,99269685379922,1), (1369645200,16945974642529,1), (1374018035,2337045826172,1), 
  (1377079835,62498367421547,1), (1382402700,21495378876904,0), (1386995400,98798855627404,0), (1409958900,106987783249279,0), (1429350300,13015289384029,1), (1436784935,37604027451047,1), 
  (1436955035,89988900741797,1), (1438535700,41512757508154,1), (1442107800,17564693618404,1), (1443078635,84202058555672,0), (1453624835,53217582783422,0), (1485943835,43694163252797,0), 
  (1502833500,114885549000154,0), (1507206335,34110084999047,0), (1507376435,86494958289797,1), (1512018900,17273531747404,0), (1520183700,70628944608154,0), (1522515335,82697722222172,0), 
  (1534762535,71124037849922,0), (1536293435,38149955959172,1), (1537824335,5175874068422,1), (1544167800,53959927493404,0), (1547739900,30011863603654,1), (1548760500,5153918867029,0), 
  (1576266935,115975097728547,1), (1577797835,83001015837797,0), (1580909400,41840314613029,0), (1599280200,98835250861279,1), (1603872900,50029242234904,1), (1605183935,67630095397922,1), 
  (1611307535,61843253211797,0), (1612037700,103384655095654,0), (1614369335,122004574807172,0), (1654392600,17601088852279,0), (1668120935,29172464936672,0), (1671742800,99453969837154,1), 
  (1672763400,74596025100529,0), (1681728935,58349310759797,0), (1683259835,25375228869047,1), (1695726900,82784952722404,0), (1704912300,111282420846529,1), (1709505000,62476412220154,1), 
  (1715578835,15851809338422,0), (1723233335,103200370638422,1), (1730887835,64439446561547,0), (1731447900,95523284578654,1), (1732418735,31465364670797,0), (1738542335,25678522484672,1), 
  (1739903135,66429052680047,0), (1754411400,103712212200529,0), (1758273935,49068526121672,0), (1759804835,16094444230922,0), (1765928435,10307602044797,0), (1768189500,83403671698279,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (126109485376875, 19765081085642, [
  (3862535,12348923612881,0), (6414035,55295299585381,0), (11056500,51853545618767,0), (20192135,85430553233881,0), (31418735,72619430909881,0), (33970235,115565806882381,0), 
  (34020000,79695899533142,1), (49329000,56220973683767,0), (49789535,28726778856631,1), (56933735,123754734504256,1), (56983500,107538253447517,0), (64638000,32746047834392,1), 
  (72292500,84063327598142,1), (79947000,9271121985017,1), (87601500,60588401748767,0), (107163000,107659570893767,1), (118219500,13638550050017,1), (118680035,53293561722256,0), 
  (123272735,105375141397381,1), (125824235,22212031993006,0), (125874000,64955829813767,0), (127865435,31347235695631,1), (133528500,116273109577517,0), (141183000,41480903964392,1), 
  (148787735,30400959614881,1), (153090000,37234793345642,0), (160744500,88552073109392,0), (183708000,116394427023767,1), (191362500,41602221410642,1), (194714735,46778814858631,0), 
  (214326000,69444575325017,1), (215126735,12021366508006,1), (229635000,45969649475642,0), (240691500,78058114008767,0), (254419835,93291923750881,0), (263605235,71345597724256,0), 
  (301927500,110267895988142,0), (306180000,54704505605642,1), (320758835,74912330644006,1), (321489000,31229579756267,0), (327903035,43830800914756,0), (337088435,21884474888131,0), 
  (355509000,91160398203767,1), (369237335,8127076483381,1), (373830035,60208656158506,0), (393781500,95527826268767,0), (398834735,77532787483006,0), (401436000,20735620655642,1), 
  (403427435,3504881781256,1), (405978935,46451257753756,1), (409090500,72052900419392,0), (421798235,85721715104881,1), (424349735,2558605700506,0), (424399500,48577974570017,0), 
  (428942435,54640185375631,1), (432054000,99895254333767,0), (439708500,25103048720642,0), (444761735,93910642726756,0), (449354435,19882737025006,1), (455017500,1628122871267,0), 
  (466924500,123491497629392,1), (479462135,123099620294506,0), (490688735,110288497970506,0), (497832935,79206968241256,1), (512851500,53066720081267,1), (520796435,87395895863131,0), 
  (529981835,65449569836506,0), (534574535,117531149511631,1), (543469500,6116868382517,1), (550393835,30692121485881,0), (562180500,89522612679392,0), (587135435,69016302756256,0), 
  (589396500,61801576211267,0), (605506235,25123650703006,1), (627669000,66169004276267,0), (633062435,85394158000006,0), (635323500,117486284040017,0), (640206635,54312628270756,1), 
  (646840535,115529411648506,1), (650632500,94011358190642,0), (651433235,41501505946756,1), (654034500,74782542960017,1), (663170135,62501555892631,1), (676998000,102624896874392,1), 
  (692307000,79149971025017,0), (692767535,5797781515381,0), (704504435,26797831461256,1), (711138335,88014614839006,1), (722925000,32200119326267,1), (745838735,117203592406756,1), 
  (764209535,73310940353506,1), (768852000,87884827155017,0), (784161000,64409901305642,1), (791815500,115727181069392,0), (803722500,111481070450642,0), (805543835,37607215922131,0), 
  (807585035,46742419624756,1), (810136535,89688795597256,0), (822433500,68777329370642,1), (823914635,119824049245756,1), (834340500,64531218751892,0), (835141235,107012926921756,1), 
  (837692735,23849817517381,0), (842285435,75931397192506,0), (853512035,63120274868506,0), (857304000,92373572666267,0), (860706000,73144757435642,1), (864958500,17581367053142,1), 
  (868360500,124462037199392,0), (871882835,19227622815256,0), (872613000,68898646816892,0), (876015000,49669831586267,1), (887922000,45423720967517,0), (895576500,96741000731267,0), 
  (897397835,70362926409631,1), (910885500,73266074881892,0), (922402535,87687057734131,1), (926995235,13659152032381,0), (929546735,56605528004881,1), (933849000,101108428796267,1), 
  (952510235,64794455626756,0), (956812500,2841297333767,1), (964467000,54158577097517,1), (968329535,104064912977881,0), (972121500,105475856861267,1), (975523500,86247041630642,1), 
  (980066435,125064962923756,0), (987430500,82000931011892,1), (1058142335,1575934385881,0), (1064776235,62792717763631,1), (1087739735,70981645385506,0), (1090291235,113928021358006,0), 
  (1090341000,99349325825642,1), (1097995500,24557120212517,0), (1105650000,75874399976267,1), (1125211500,122945569121267,1), (1129074035,35277920954131,0), (1131625535,78224296926631,1), 
  (1140810935,56277970900006,1), (1143922500,80241828041267,0), (1182145235,20574246468631,1), (1186447500,29045865723767,0), (1193371835,7763124144631,0), (1194102000,80363145487517,1), 
  (1195923335,50709500117131,1), (1202557235,111926283494881,0), (1205158500,112451610020642,1), (1207149935,37898377793131,0), (1209411000,56888219638142,0), (1209701435,80844753765631,0), 
  (1218886835,58898427739006,0), (1232374500,84730573552517,1), (1235776500,65501758321892,0), (1248484235,2194653361756,0), (1253076935,54276233036881,1), (1255338000,112572927466892,0), 
  (1270647000,89098001617517,1), (1285225835,40518834632131,0), (1289818535,92600414307256,1), (1301555435,113600464253131,1), (1304667000,22919334688142,0), (1324518935,121789391875006,1), 
  (1347482435,3868834120006,0), (1354116335,65085617497756,1), (1386265235,51328219093006,1), (1390857935,103409798768131,1), (1407187535,50381943012256,1), (1413821435,111598726390006,0), 
  (1419484500,36021618883142,1), (1445970335,97841327985256,1), (1453114535,66759798256006,1), (1465411500,91706326711892,0), (1494448835,31056073824631,1), (1496029500,44756475013142,1), 
  (1499041535,83137653499756,1), (1500282000,115302570007517,1), (1511338500,21281549163767,1), (1518993000,72598828927517,1), (1524046235,100461784824256,0), (1526647500,123916108691267,1), 
  (1530900000,68352718308767,1), (1540375835,47433929068381,1), (1551602435,34622806744381,1), (1553863500,96195072223142,0), (1554153935,77569182716881,0), (1564920000,2174051379392,1), 
  (1576827000,124037426137517,1), (1595538000,81333685057517,1), (1607445000,77087574438767,0), (1613859035,124082291609131,0), (1615099500,2295368825642,1), (1615900235,7108009934881,0), 
  (1626156000,34383833358767,1), (1630408500,104929928353142,0), (1638063000,30137722740017,0), (1646007935,110324893204381,1), (1675605335,53621118827131,1), (1714608000,38872578870017,1), 
  (1733269235,90999024016756,0), (1735310435,100134227719381,1), (1748628000,98803397317517,0), (1756232735,99187951638631,0), (1758273935,108323155341256,0), (1768189500,19765081085642,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (2143861251406875, 441656317126826, [
  (3862535,765309086313718,0), (16449935,1185831750250093,0), (55913135,939787837510468,1), (59315135,68425279819843,0), (82328400,573237219329576,0), (128595600,363697726166576,0), 
  (152749800,632634241013576,1), (174182400,2048881976791451,0), (197096135,151952341562968,0), (232696800,2036095117956701,1), (235418400,888783897025826,0), (238480200,2009902681311326,1), 
  (239621135,1051157253167968,1), (244603800,2108278998475451,0), (254129400,1308481602327701,0), (258332135,1618316314386718,1), (287469000,653051967217451,0), (315365400,148383522562076,1), 
  (324550800,1367878624011701,1), (325351535,960205563714343,1), (337938935,1380728227650718,0), (342921600,1663007575504076,0), (360952200,1833567773186951,1), (376601400,1132146694203326,1), 
  (400755600,1401083209050326,0), (423329135,1162526668825468,0), (428652000,896414764394951,1), (435916535,1583049332761843,0), (445101935,731073302981968,0), (447022800,1191543715887326,0), 
  (459270000,1388296350215576,0), (484565135,485029390242343,0), (497152535,905552054178718,0), (499073400,955811786078951,1), (529691400,1447693371899576,0), (536615735,659508141439093,1), 
  (540017735,1932006835155343,1), (560309400,1939574957720201,0), (561110135,1246053730568593,1), (564512135,374691172877968,1), (566092800,1913382521074826,1), (585944735,1959849189069718,1), 
  (597851735,2125872114262843,0), (612360000,1703843027911826,0), (637995335,2134327940266468,1), (642978000,51863362325576,0), (662489735,577012277989093,1), (705354935,1603467058965718,1), 
  (725306400,183444264528326,0), (746739000,1599692000306201,0), (755924400,675325850348951,0), (781559735,93380278513468,1), (806054135,679925867642968,0), (818641535,1100448531579343,1), 
  (842795735,1559744251337218,0), (860025600,203861990732201,1), (861166535,1999653443184343,1), (867290135,2428589059843,0), (882939335,1568200077340843,1), (899829000,1915238678002451,1), 
  (909014400,990872528045201,1), (922402535,1322156164601218,1), (930447000,263259012416201,0), (946896935,1908701753730718,1), (951879600,1679506748194076,1), (958343400,1902451819167701,1), 
  (1086598800,1699924474397951,1), (1147834800,539826394632326,1), (1154298600,762771465605951,1), (1161563135,736641773764843,1), (1164284735,1754640728737843,1), (1186057535,1323187362894343,1), 
  (1204428335,1763096554741468,0), (1209070800,1523589566273576,0), (1219397135,930507052872343,0), (1222799135,59144495181718,1), (1228582535,78531023092468,1), (1243891535,1517052642001843,0), 
  (1255338000,1314050073110576,0), (1289818535,1544894995916218,1), (1307388600,1078318143302201,0), (1341869135,1719373747112968,0), (1345271135,848011189422343,1), (1347992735,1866010144395343,1), 
  (1389717000,1209899045504951,1), (1464341135,364379189946718,1), (1503003600,1957930287337826,1), (1515250800,10821670259201,1), (1519793735,1811356634859718,0), (1524436200,1230316771708826,1), 
  (1528979135,959380605079843,0), (1573425000,2017327309021826,0), (1605183935,1593155076034468,1), (1626956735,1161701710190968,1), (1641124800,1080174300229826,0), (1646908200,1053981863584451,1), 
  (1668340800,326368347955451,0), (1669821935,44295239760718,0), (1686711600,621497299447826,0), (1693175400,844442370421451,0), (1709285135,1942112578427968,1), (1714608000,116828854792451,1), 
  (1729576800,1310131519596701,0), (1732978800,411957806284826,0), (1736040600,1533076590570326,1), (1745226000,608710440613076,1), (1749428735,1950568404431593,0), (1760194800,1802013105417326,0), 
  (1770521135,1264615299844843,1), (1781627400,1074399589788326,1), (1797276600,372978510804701,1), (1804200935,999184859194468,1), (1815647400,668107462297076,0), (1831757135,587118021261718,0), 
  (1842863400,2058162761429576,1), (1846265400,1159989048117701,0), (1847066135,2025639640171093,0), (1871900735,595573847265343,0), (1883807735,761596772458468,1), (1911363935,349529934525718,1), 
  (1926672935,1788051553435093,1), (1928934000,1416138704129951,0), (1991310935,239191717161343,1), (2030774135,2137009055828593,0), (2052546935,1705555689985093,0), (2067515735,872966188115968,0), 
  (2070917735,1603630425343,0), (2150524535,1907876795096218,0), (2153246135,782014498662343,1), (2193389735,790470324665968,0), (2232852935,544426411926343,1), (2289886200,664188908783201,1), 
  (2302133400,860941543111451,1), (2309738135,1432700621624218,0), (2311318800,2080436644561076,1), (2312459735,306838325190343,0), (2323566000,133328027482451,0), (2329689600,231704344646576,0), 
  (2336153400,454649415620201,1), (2360307600,723585930467201,1), (2363369400,1844704714752701,0), (2372554800,920338564795451,1), (2388204000,218917485811826,0), (2424605400,684606634987076,1), 
  (2428007400,1930294173082076,1), (2432210135,77706064457968,0), (2447519135,1516227683367343,0), (2452501800,179938190331701,0), (2468611535,830274578780593,1), (2483119800,671819776152326,1), 
  (2484260735,252184815654718,0), (2489243400,770196093316451,1), (2507274000,940756290999326,0), (2514538535,858116932694968,1), (2537892000,1432637876819951,1), (2574973800,3603282207326,0), 
  (2588361935,601142318048218,0), (2593344600,298732233699701,0), (2627825135,355098405308593,0), (2631227135,1627597099024843,0), (2681796600,528689453066576,1), (2686339535,803463423159343,1), 
  (2695524935,2095348644786343,0), (2753699135,272602541858593,0), (2768667935,1583874291396343,1), (2772069935,712511733705718,0), (2787038735,2023783483243468,1), (2790440735,1152420925552843,0), 
  (2801206800,1375097012063576,1), (2805749735,447081293055343,1), (2848274735,1346286204660343,1), (2891139935,228879734230093,1), (2897263535,375516131512468,1), (2912912735,1941287619793468,1), 
  (2966544000,1887396324088076,0), (2974148735,1263790341210343,1), (2975729400,963030174130826,1), (2997162000,235416658501826,0), (3000564000,1481104196596826,1), (3006347400,1454911759951451,1), 
  (3021996600,753490680967826,0), (3031982735,1457655620317843,1), (3049212600,2143545980100326,1), (3053755535,1026202254474343,0), (3067583400,294813680185826,1), (3069064535,320862621976843,0), 
  (3076768800,1514308781635451,0), (3083232600,1737253852609076,0), (3090156935,1778770768796968,0), (3095479800,1934006486937326,0), (3110448600,983447900334701,0), (3114991535,348704975891218,1), 
  (3126097800,282026821351076,1), (3138004800,354210701869826,1), (3147530400,1698274557128951,1), (3159437400,1770458437647701,1), (3208766400,538176477363326,1), (3209907335,1549638508064593,1), 
  (3214890000,636552794527451,0), (3217951800,1757671578812951,1), (3236322600,2052800530305326,0), (3248569800,105691913226701,1), (3295637735,1458686818610968,1), (3300620400,2013821234825201,0), 
  (3324774600,138896498265326,1), (3350750135,634553142745468,0), (3375244535,1221098731874968,1), (3392474400,1345604740880201,0), (3423092400,1837486326700826,1), (3430356935,396965056009468,0), 
  (3433078535,1414964010982468,1), (3436480535,543601453291843,1), (3444184800,985304057262326,1), (3454851335,983510645138968,1), (3469820135,150921143269843,1), (3473222135,1423419836986093,0), 
  (3479345735,1570056234268468,0), (3494314535,737466732399343,0), (3518808935,1324012321528843,0), (3536379000,441656317126826,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (2143861251406875, 1, [
  (3862535,643427792920868,1), (13728335,301688678579243,0), (19851935,828837246024743,1), (322289735,184957031797493,1), (334536935,1239254166688493,1), (362773535,335099503276493,0), 
  (365154935,1731135752509118,1), (381144335,1916545205612993,1), (383525735,1168720203438743,0), (399515135,1354129656542618,0), (432514535,1098186240188993,0), (442380335,756447125847368,1), 
  (450885335,535770691118618,0), (457008935,1062919258564118,1), (463132535,1590067826009618,0), (475379735,500503709493743,1), (521987135,1177794748418243,0), (528110735,1704943315863743,0), 
  (540357935,615379199347868,0), (546481535,1142527766793368,0), (567233735,1976148466955618,0), (577099535,1634409352613993,1), (589346735,544845236098118,1), (597851735,324168801369368,1), 
  (601593935,1599142370989118,1), (603975335,851317368814868,0), (616222535,1905614503705868,0), (646840535,253634838119618,1), (656706335,2055756975184868,0), (662829935,439044291223493,1), 
  (965267735,1939025328403118,1), (969009935,1070137646615993,0), (977514935,849461211887243,1), (1005751535,2089167799882118,0), (1008132935,1341342797707868,1), (1026503735,778927248637493,1), 
  (1032627335,1306075816082993,1), (1036369535,437188134295868,1), (1048616735,1491485269186868,1), (1087739735,1762690420278743,1), (1093863335,145977736317368,0), (1099986935,673126303762868,0), 
  (1109852735,331387189421243,1), (1122099935,1385684324312243,1), (1130604935,1165007889583493,0), (1171088735,1315150361062493,1), (1183335935,225586244546618,0), (1210211735,1586355512154368,1), 
  (1213953935,717467830367243,1), (1240829735,2078237097974993,1), (1259200535,1515821548904618,0), (1269066335,1174082434562993,0), (1271447735,426257432388743,1), (1651110935,951549842906618,0), 
  (1669481735,389134293836243,1), (1685471135,574543746940118,1), (1718470535,318600330586493,0), (1722212735,1593573900206243,1), (1728336335,2120722467651743,1), (1742964935,283333348961618,0), 
  (1749088535,810481916407118,0), (1752830735,2085455486026868,1), (1765077935,995891369510993,1), (1807943135,398208838815743,0), (1814066735,925357406261243,0), (1820190335,1452505973706743,1), 
  (1826313935,1979654541152243,0), (1863055535,854823443011493,1), (1865436935,106998440837243,1), (1889931335,71731459212368,0), (1905920735,257140912316243,1), (1932796535,1617910179923993,1), 
  (2254965935,290551737013493,0), (2318583335,526489906480493,0), (2322325535,1801463476100243,0), (2365190735,1203780945404993,1), (2371314335,1730929512850493,1), (2379819335,1510253078121743,0), 
  (2392066535,420688961605868,1), (2404313735,1474986096496868,1), (2450921135,8415884014493,1), (2457044735,535564451459993,0), (2475415535,2117010153796493,0), (2506033535,465030488210243,0), 
  (2518280735,1519327623101243,1), (2526785735,1298651188372493,1), (2530527935,429763506585368,0), (2532909335,1825799755817993,1), (2555022335,394496524960493,0), (2557403735,1790532774193118,0), 
  (2591763935,1413526678226618,1), (2897943935,2044620033619118,1), (2961561335,136696951679243,1), (2965303535,1411670521298993,0), (3004426535,1682875672390868,1), (3008168735,813987990603743,0), 
  (3038786735,1305869576424368,1), (3047291735,1085193141695618,0), (3059538935,2139490276586618,1), (3139145735,416976647750618,1), (3142887935,1691950217370368,0), (3149011535,75237533408993,0), 
  (3151392935,1471273782641618,0), (3175887335,1436006801016743,1), (3191876735,1621416254120618,1), (3198000335,4703570159243,1), (3200381735,1400739819391868,1), (3218752535,838324270321493,0), 
  (3228618335,496585155979868,0), (3234741935,1023733723425368,0), (3536379000,1,1)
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

private lemma rowChunk_0 : checkRows orbitTable [1092667, 1095712, 1097602, 1190947, 1194727, 1203442, 1204177, 1209112, 1209847, 1214782, 1224967, 1228012, 1230637, 1232527, 1234417, 1238197, 1252582, 1254472, 1258252, 1260142, 1266547, 1269592, 1273372, 1275997, 1277152, 1277887, 1281667, 1291117, 1294162, 1296052, 1389397, 1390552] [
  [(0,0,0),(0,0,1),(1,0,5),(2,0,9),(3,0,15),(14,0,5),(4,0,3),(12,0,1),(16,0,1),(11,0,7),(5,0,5),(6,0,4),(7,0,2),(8,0,3),(17,0,1),(18,0,1),(9,0,5),(10,0,9),(13,0,2),(15,0,12),(19,0,1),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,17),(3,46,37),(14,101,117),(4,51,66),(12,29,33),(16,79,81),(11,180,190),(5,97,116),(6,62,76),(7,23,26),(8,149,152),(17,167,172),(18,34,35),(9,136,158),(10,169,188),(13,66,67),(15,81,109),(19,161,163),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,3),(3,28,55),(14,112,134),(4,126,140),(12,183,187),(16,138,141),(11,202,215),(5,85,103),(6,39,61),(7,94,101),(8,163,171),(17,77,80),(18,161,162),(9,200,24),(10,101,119),(13,37,40),(15,129,174),(19,41,42),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,7),(3,61,29),(14,107,16),(4,116,55),(12,57,161),(16,143,179),(11,157,135),(5,71,210),(6,147,69),(7,42,158),(8,180,85),(17,91,128),(18,65,102),(9,10,134),(10,48,171),(13,182,39),(15,183,64),(19,195,215),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,1),(3,27,67),(14,124,52),(4,92,29),(12,172,92),(16,26,78),(11,193,179),(5,40,194),(6,110,41),(7,203,109),(8,2,134),(17,137,183),(18,111,148),(9,121,63),(10,108,51),(13,140,196),(15,63,185),(19,148,167),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,11),(3,21,3),(14,100,62),(4,170,144),(12,86,15),(16,53,101),(11,213,216),(5,88,60),(6,102,64),(7,36,162),(8,195,128),(17,52,99),(18,92,138),(9,39,4),(10,70,43),(13,124,174),(15,75,15),(19,137,162),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,19),(3,14,22),(14,19,149),(4,97,81),(12,166,97),(16,105,152),(11,82,87),(5,182,149),(6,215,180),(7,168,87),(8,107,16),(17,141,195),(18,113,155),(9,20,184),(10,164,134),(13,17,89),(15,86,40),(19,150,171),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,13),(3,44,62),(14,132,118),(4,34,22),(12,159,96),(16,215,52),(11,57,77),(5,46,29),(6,31,21),(7,55,198),(8,45,184),(17,22,60),(18,54,96),(9,11,201),(10,67,55),(13,52,118),(15,214,205),(19,183,210),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,21),(3,39,8),(14,54,39),(4,145,134),(12,48,176),(16,50,106),(11,132,155),(5,135,124),(6,140,133),(7,197,118),(8,164,93),(17,103,152),(18,69,118),(9,187,178),(10,157,149),(13,149,9),(15,14,217),(19,197,3),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,15),(3,64,50),(14,6,14),(4,87,91),(12,37,173),(16,180,2),(11,114,139),(5,213,2),(6,183,190),(7,75,17),(8,112,34),(17,196,31),(18,14,62),(9,181,190),(10,63,68),(13,171,45),(15,148,162),(19,12,45),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,19),(3,47,22),(14,146,31),(4,20,65),(12,121,63),(16,76,133),(11,80,119),(5,7,59),(6,185,12),(7,184,129),(8,110,47),(17,68,118),(18,31,79),(9,50,93),(10,18,56),(13,160,34),(15,201,45),(19,27,57),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,5),(3,18,42),(14,86,143),(4,70,110),(12,151,110),(16,149,194),(11,32,93),(5,104,163),(6,25,83),(7,206,147),(8,27,190),(17,32,79),(18,60,115),(9,188,40),(10,184,34),(13,6,93),(15,61,136),(19,191,2),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,21),(3,66,8),(14,17,94),(4,72,123),(12,6,145),(16,16,86),(11,130,188),(5,183,22),(6,125,182),(7,212,155),(8,168,122),(17,33,83),(18,195,39),(9,30,82),(10,12,69),(13,99,164),(15,125,1),(19,69,93),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,7),(3,52,29),(14,27,111),(4,142,16),(12,153,113),(16,87,147),(11,153,214),(5,168,15),(6,98,163),(7,70,27),(8,186,144),(17,165,9),(18,120,166),(9,80,149),(10,137,8),(13,73,143),(15,180,67),(19,156,182),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,15),(3,35,50),(14,38,126),(4,36,99),(12,116,70),(16,148,196),(11,169,19),(5,150,8),(6,73,149),(7,149,104),(8,201,161),(17,73,127),(18,33,86),(9,137,14),(10,72,139),(13,44,129),(15,8,120),(19,31,62),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,9),(3,0,15),(14,64,5),(4,0,88),(12,34,1),(16,31,98),(11,207,70),(5,119,211),(6,28,128),(7,95,54),(8,26,198),(17,117,182),(18,73,130),(9,53,135),(10,131,24),(13,199,86),(15,107,23),(19,204,13),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,21),(3,16,8),(14,69,67),(4,135,79),(12,25,7),(16,4,77),(11,76,172),(5,122,51),(6,172,103),(7,160,135),(8,75,49),(17,7,59),(18,24,83),(9,138,70),(10,93,28),(13,112,195),(15,50,42),(19,23,59),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,7),(3,71,29),(14,82,90),(4,28,154),(12,178,154),(16,69,139),(11,98,196),(5,106,39),(6,150,86),(7,30,14),(8,102,71),(17,124,197),(18,147,199),(9,202,132),(10,30,158),(13,90,167),(15,91,98),(19,110,134),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,1),(3,40,67),(14,106,121),(4,176,133),(12,100,76),(16,181,22),(11,125,25),(5,76,17),(6,114,52),(7,189,167),(8,141,123),(17,178,29),(18,186,42),(9,112,60),(10,90,39),(13,36,132),(15,199,219),(19,67,94),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,9),(3,20,15),(14,115,141),(4,82,35),(12,54,39),(16,13,91),(11,149,50),(5,62,12),(6,88,38),(7,52,39),(8,154,146),(17,87,160),(18,107,167),(9,173,124),(10,23,174),(13,5,109),(15,24,66),(19,153,184),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,19),(3,38,22),(14,73,123),(4,52,25),(12,22,14),(16,12,93),(11,74,199),(5,102,78),(6,132,112),(7,4,207),(8,121,111),(17,135,215),(18,77,146),(9,120,99),(10,109,88),(13,43,141),(15,197,52),(19,208,26),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,5),(3,7,42),(14,11,76),(4,94,85),(12,50,46),(16,90,163),(11,27,162),(5,202,189),(6,191,177),(7,24,20),(8,37,31),(17,93,169),(18,112,171),(9,56,47),(10,75,66),(13,100,190),(15,58,142),(19,155,192),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,21),(3,48,8),(14,29,113),(4,64,63),(12,163,162),(16,200,54),(11,69,212),(5,176,175),(6,145,144),(7,176,175),(8,82,81),(17,139,5),(18,153,10),(9,176,175),(10,136,135),(13,51,146),(15,155,48),(19,115,146),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,15),(3,24,50),(14,127,59),(4,68,75),(12,16,20),(16,88,166),(11,164,106),(5,23,35),(6,22,27),(7,178,182),(8,210,1),(17,140,8),(18,80,154),(9,15,27),(10,165,175),(13,130,26),(15,3,127),(19,209,32),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,15),(3,13,50),(14,53,150),(4,26,40),(12,85,93),(16,100,175),(11,108,42),(5,139,154),(6,107,122),(7,121,126),(8,126,131),(17,191,43),(18,188,55),(9,94,102),(10,5,19),(13,202,107),(15,32,170),(19,68,107),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,1),(3,6,67),(14,139,78),(4,137,150),(12,165,171),(16,150,210),(11,184,120),(5,11,25),(6,217,15),(7,43,51),(8,13,21),(17,53,126),(18,198,70),(9,67,84),(10,99,116),(13,106,206),(15,57,192),(19,81,120),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,17),(3,46,37),(14,3,117),(4,108,131),(12,90,102),(16,34,120),(11,2,167),(5,198,10),(6,167,201),(7,205,5),(8,57,65),(17,102,181),(18,38,117),(9,183,17),(10,160,196),(13,59,157),(15,152,87),(19,44,77),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,13),(3,34,62),(14,58,45),(4,124,171),(12,80,109),(16,111,186),(11,107,73),(5,120,186),(6,58,129),(7,170,196),(8,158,183),(17,108,193),(18,40,124),(9,73,129),(10,25,78),(13,136,50),(15,187,179),(19,46,80),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,21),(3,5,8),(14,155,158),(4,160,46),(12,118,138),(16,177,32),(11,65,37),(5,219,75),(6,127,196),(7,194,8),(8,88,114),(17,65,146),(18,71,151),(9,16,79),(10,195,58),(13,186,103),(15,47,51),(19,205,29),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,7),(3,61,29),(14,8,16),(4,61,127),(12,71,106),(16,7,97),(11,91,61),(5,204,64),(6,99,179),(7,57,80),(8,108,138),(17,202,58),(18,193,66),(9,68,145),(10,117,201),(13,163,84),(15,90,110),(19,74,118),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,11),(3,21,3),(14,2,62),(4,54,33),(12,144,72),(16,10,144),(11,39,195),(5,190,174),(6,211,188),(7,12,139),(8,127,40),(17,2,111),(18,101,5),(9,81,62),(10,65,49),(13,119,82),(15,134,215),(19,15,75),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,11),(3,11,3),(14,93,151),(4,12,178),(12,27,149),(16,21,156),(11,191,137),(5,82,66),(6,74,59),(7,157,83),(8,20,165),(17,37,158),(18,3,127),(9,169,151),(10,100,85),(13,185,152),(15,178,35),(19,88,151),(20,0,32),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [1393177, 1401892, 1402627, 1408297, 1410187, 1411342, 1415122, 1427197, 1429087, 1430977, 1434022, 1437802, 1440427, 1452922, 1456702, 1464997, 1466152, 1474447, 1480117, 1483162, 1483897, 1601077, 1606747, 1611682, 1621867, 1623022, 1624912, 1629427, 1631317, 1632472, 1636252, 1649482] [
  [(0,0,0),(0,0,1),(1,2,5),(2,14,5),(3,60,42),(14,21,102),(4,15,10),(12,64,9),(16,140,30),(11,83,24),(5,160,153),(6,161,158),(7,161,89),(8,160,91),(17,39,163),(18,144,49),(9,203,193),(10,124,120),(13,71,30),(15,16,119),(19,190,36),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,15),(3,54,50),(14,154,108),(4,107,128),(12,175,120),(16,159,56),(11,102,63),(5,208,13),(6,157,184),(7,211,142),(8,151,84),(17,175,78),(18,133,41),(9,106,128),(10,92,114),(13,48,12),(15,28,182),(19,175,28),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,1),(3,49,67),(14,81,28),(4,31,62),(12,59,11),(16,198,110),(11,174,141),(5,79,109),(6,53,82),(7,132,67),(8,42,193),(17,45,173),(18,149,59),(9,89,111),(10,190,15),(13,147,125),(15,53,206),(19,193,43),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,3),(3,69,55),(14,114,92),(4,86,120),(12,136,87),(16,158,60),(11,15,211),(5,33,83),(6,204,36),(7,152,99),(8,109,46),(17,14,125),(18,108,19),(9,57,103),(10,179,31),(13,85,56),(15,203,165),(19,18,82),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,11),(3,53,3),(14,122,109),(4,153,14),(12,103,49),(16,206,126),(11,38,16),(5,16,74),(6,181,23),(7,25,179),(8,132,68),(17,132,46),(18,27,143),(9,116,172),(10,112,161),(13,58,28),(15,26,218),(19,105,165),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,11),(3,43,3),(14,49,34),(4,121,167),(12,169,127),(16,212,136),(11,189,176),(5,132,192),(6,47,113),(7,174,123),(8,23,189),(17,186,88),(18,135,45),(9,204,51),(10,142,1),(13,133,108),(15,62,37),(19,178,33),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,5),(3,7,42),(14,75,76),(4,94,149),(12,94,46),(16,122,19),(11,13,219),(5,98,178),(6,2,77),(7,120,69),(8,64,15),(17,18,136),(18,172,90),(9,113,180),(10,14,76),(13,87,63),(15,160,163),(19,133,206),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,17),(3,46,37),(14,65,117),(4,108,21),(12,129,102),(16,72,201),(11,210,8),(5,96,214),(6,200,100),(7,88,56),(8,94,53),(17,21,150),(18,114,32),(9,41,147),(10,95,3),(13,41,24),(15,34,102),(19,24,86),(20,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,3),(3,28,55),(14,77,134),(4,177,104),(12,88,58),(16,131,37),(11,12,35),(5,81,205),(6,176,85),(7,166,133),(8,113,78),(17,145,63),(18,29,158),(9,98,12),(10,32,138),(13,15,204),(15,84,167),(19,111,172),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,11),(3,11,3),(14,93,151),(4,84,178),(12,45,24),(16,183,104),(11,34,60),(5,65,197),(6,155,65),(7,37,11),(8,136,104),(17,56,201),(18,156,72),(9,159,72),(10,155,77),(13,194,176),(15,132,2),(19,200,52),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,19),(3,57,22),(14,24,105),(4,117,59),(12,77,56),(16,25,173),(11,205,20),(5,166,86),(6,218,136),(7,53,32),(8,51,22),(17,25,157),(18,174,103),(9,95,29),(10,123,57),(13,47,33),(15,213,95),(19,141,216),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,13),(3,23,62),(14,46,140),(4,93,32),(12,8,177),(16,153,67),(11,31,72),(5,133,68),(6,169,116),(7,3,195),(8,97,70),(17,64,210),(18,15,150),(9,8,154),(10,197,129),(13,200,187),(15,93,216),(19,97,168),(20,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,7),(3,71,29),(14,144,90),(4,95,49),(12,38,28),(16,24,174),(11,127,173),(5,207,156),(6,44,209),(7,7,200),(8,8,206),(17,66,214),(18,157,76),(9,45,196),(10,20,166),(13,83,75),(15,171,83),(19,202,55),(20,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,11),(3,33,3),(14,138,129),(4,146,138),(12,69,65),(16,170,95),(11,186,40),(5,6,218),(6,213,203),(7,204,202),(8,32,30),(17,35,177),(18,180,119),(9,69,59),(10,45,36),(13,1,207),(15,59,43),(19,144,4),(20,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,5),(3,70,42),(14,1,7),(4,113,119),(12,185,186),(16,61,203),(11,6,90),(5,195,201),(6,164,170),(7,143,145),(8,77,79),(17,75,15),(18,17,160),(9,185,191),(10,104,110),(13,161,162),(15,157,166),(19,103,174),(20,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,1),(3,68,67),(14,130,10),(4,161,5),(12,112,119),(16,125,44),(11,165,44),(5,4,43),(6,189,7),(7,173,188),(8,55,63),(17,38,192),(18,122,47),(9,197,33),(10,125,156),(13,166,169),(15,154,210),(19,34,101),(20,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,1),(3,58,67),(14,57,103),(4,129,159),(12,181,2),(16,134,59),(11,111,201),(5,118,157),(6,54,96),(7,113,130),(8,178,188),(17,82,20),(18,23,163),(9,74,110),(10,162,205),(13,46,55),(15,190,20),(19,108,176),(20,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,19),(3,57,22),(14,24,105),(4,174,59),(12,108,126),(16,184,127),(11,49,159),(5,146,215),(6,79,146),(7,137,163),(8,155,181),(17,44,200),(18,125,58),(9,85,150),(10,193,50),(13,57,68),(15,188,74),(19,35,109),(20,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,21),(3,5,8),(14,61,158),(4,43,114),(12,179,13),(16,145,80),(11,109,9),(5,99,191),(6,13,105),(7,165,199),(8,213,24),(17,13,162),(18,75,18),(9,54,139),(10,181,64),(13,178,197),(15,112,29),(19,79,154),(20,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,7),(3,52,29),(14,157,111),(4,89,162),(12,18,42),(16,202,151),(11,66,192),(5,196,77),(6,72,171),(7,187,9),(8,148,176),(17,184,114),(18,109,44),(9,198,90),(10,146,42),(13,32,53),(15,196,124),(19,25,98),(20,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,15),(3,45,50),(14,84,32),(4,4,96),(12,101,131),(16,29,190),(11,146,62),(5,69,177),(6,186,68),(7,108,140),(8,38,74),(17,48,213),(18,128,63),(9,174,65),(10,46,133),(13,134,151),(15,211,149),(19,38,114),(20,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,5),(3,7,42),(14,137,76),(4,148,44),(12,148,114),(16,84,66),(11,58,200),(5,200,70),(6,119,202),(7,91,50),(8,194,156),(17,166,149),(18,181,168),(9,166,42),(10,4,83),(13,80,154),(15,10,138),(19,10,119),(20,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,7),(3,31,29),(14,12,133),(4,8,102),(12,31,5),(16,27,14),(11,116,55),(5,155,48),(6,46,153),(7,114,77),(8,43,6),(17,119,110),(18,142,131),(9,130,37),(10,204,97),(13,205,94),(15,159,96),(19,66,159),(20,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,1),(3,58,67),(14,120,103),(4,129,58),(12,26,2),(16,164,155),(11,101,43),(5,14,143),(6,87,212),(7,6,186),(8,199,177),(17,4,209),(18,89,78),(9,125,46),(10,96,17),(13,31,123),(15,73,38),(19,90,198),(20,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,5),(3,41,42),(14,104,119),(4,77,24),(12,107,82),(16,51,43),(11,53,21),(5,28,193),(6,89,29),(7,105,86),(8,197,185),(17,86,81),(18,106,97),(9,199,146),(10,53,206),(13,11,115),(15,117,141),(19,102,211),(20,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,5),(3,30,42),(14,25,51),(4,38,173),(12,174,157),(16,64,55),(11,208,178),(5,141,90),(6,166,124),(7,47,34),(8,116,98),(17,129,121),(18,7,202),(9,75,34),(10,87,41),(13,98,180),(15,146,184),(19,177,70),(20,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,13),(3,12,62),(14,36,71),(4,112,83),(12,133,124),(16,129,123),(11,10,203),(5,127,80),(6,143,106),(7,127,110),(8,137,120),(17,47,41),(18,134,129),(9,131,96),(10,22,177),(13,72,158),(15,202,17),(19,56,157),(20,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,15),(3,45,50),(14,148,32),(4,4,165),(12,134,131),(16,63,58),(11,129,117),(5,185,158),(6,216,187),(7,213,201),(8,66,58),(17,185,180),(18,187,183),(9,32,207),(10,176,148),(13,128,13),(15,92,168),(19,19,126),(20,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,1),(3,27,67),(14,156,52),(4,92,74),(12,99,92),(16,128,124),(11,152,138),(5,173,148),(6,193,168),(7,71,63),(8,95,86),(17,92,90),(18,111,105),(9,86,63),(10,108,91),(13,102,196),(15,144,4),(19,106,218),(20,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,1),(3,17,67),(14,89,147),(4,56,37),(12,168,160),(16,137,135),(11,99,86),(5,63,49),(6,56,42),(7,21,16),(8,204,196),(17,138,133),(18,8,6),(9,170,153),(10,140,126),(13,168,76),(15,181,39),(19,180,76),(20,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,17),(3,56,37),(14,110,20),(4,18,13),(12,91,89),(16,18,17),(11,126,124),(5,31,27),(6,14,10),(7,172,171),(8,29,28),(17,189,188),(18,51,50),(9,78,76),(10,10,6),(13,131,22),(15,60,164),(19,135,37),(20,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,7),(3,9,29),(14,23,153),(4,180,42),(12,10,21),(16,204,207),(11,52,81),(5,144,188),(6,75,126),(7,84,100),(8,175,187),(17,24,28),(18,93,100),(9,87,122),(10,127,167),(13,159,74),(15,191,139),(19,96,214),(20,0,64),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [1651372, 1653262, 1655152, 1666492, 1667227, 1674787, 1679722, 1688017, 1787452, 1807087, 1808242, 1821472, 1823362, 1825987, 1829767, 1833547, 1847932, 1849822, 1855492, 1864942, 1868722, 1871347, 1872502, 1873237, 1880062, 1880797, 1891402, 1985902, 2005537, 2006692, 2018767, 2019922] [
  [(0,0,0),(0,0,1),(1,9,5),(2,12,15),(3,64,50),(14,33,14),(4,87,125),(12,158,173),(16,41,49),(11,75,104),(5,129,181),(6,50,109),(7,164,180),(8,191,205),(17,151,155),(18,14,20),(9,143,190),(10,63,105),(13,137,45),(15,13,207),(19,185,83),(20,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,1),(3,49,67),(14,44,28),(4,155,19),(12,122,135),(16,108,114),(11,96,118),(5,111,172),(6,30,91),(7,33,48),(8,208,11),(17,62,70),(18,140,145),(9,206,52),(10,199,47),(13,121,18),(15,71,44),(19,65,166),(20,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,9),(3,32,15),(14,60,47),(4,53,101),(12,73,105),(16,167,172),(11,112,143),(5,95,162),(6,9,71),(7,107,131),(8,12,36),(17,199,207),(18,57,64),(9,55,115),(10,122,186),(13,97,201),(15,116,99),(19,142,47),(20,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,13),(3,2,62),(14,125,4),(4,139,47),(12,35,61),(16,70,83),(11,3,68),(5,1,107),(6,94,198),(7,153,191),(8,143,173),(17,112,120),(18,178,190),(9,6,100),(10,115,13),(13,148,70),(15,198,22),(19,17,128),(20,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,21),(3,66,8),(14,48,94),(4,72,156),(12,117,145),(16,118,132),(11,95,150),(5,94,203),(6,206,97),(7,76,112),(8,33,72),(17,208,6),(18,195,200),(9,182,82),(10,12,107),(13,54,164),(15,212,54),(19,30,136),(20,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,9),(3,0,15),(14,97,5),(4,0,118),(12,147,1),(16,130,146),(11,163,23),(5,30,171),(6,121,32),(7,181,19),(8,124,162),(17,74,89),(18,73,88),(9,21,135),(10,131,62),(13,155,86),(15,195,76),(19,158,64),(20,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,3),(3,28,55),(14,41,134),(4,126,73),(12,141,187),(16,23,40),(11,145,11),(5,113,50),(6,154,92),(7,64,117),(8,59,117),(17,170,187),(18,21,36),(9,13,155),(10,37,173),(13,181,113),(15,105,6),(19,196,91),(20,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,21),(3,26,8),(14,15,135),(4,168,141),(12,62,123),(16,89,112),(11,92,185),(5,142,105),(6,178,139),(7,93,150),(8,39,106),(17,123,148),(18,123,137),(9,25,186),(10,59,29),(13,189,126),(15,100,56),(19,122,20),(20,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,19),(3,4,22),(14,40,80),(4,71,151),(12,12,167),(16,3,73),(11,175,41),(5,101,206),(6,195,81),(7,79,44),(8,129,90),(17,54,113),(18,82,139),(9,104,2),(10,132,33),(13,42,21),(15,88,133),(19,169,89),(20,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,19),(3,47,22),(14,83,31),(4,20,164),(12,75,63),(16,189,35),(11,14,134),(5,38,212),(6,84,40),(7,154,138),(8,5,203),(17,156,17),(18,95,164),(9,61,31),(10,144,106),(13,116,105),(15,175,97),(19,181,112),(20,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,19),(3,38,22),(14,9,123),(4,166,136),(12,152,140),(16,199,46),(11,170,85),(5,151,110),(6,162,130),(7,96,81),(8,135,118),(17,204,49),(18,201,68),(9,144,105),(10,187,145),(13,179,170),(15,204,135),(19,50,186),(20,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,9),(3,63,15),(14,91,98),(4,152,158),(12,66,68),(16,168,11),(11,100,22),(5,45,53),(6,11,20),(7,15,18),(8,48,52),(17,36,106),(18,43,121),(9,152,160),(10,103,113),(13,14,16),(15,111,118),(19,5,147),(20,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,17),(3,46,37),(14,101,117),(4,51,66),(12,29,33),(16,213,81),(11,113,47),(5,20,44),(6,207,3),(7,85,92),(8,69,76),(17,167,27),(18,169,35),(9,7,26),(10,38,52),(13,193,198),(15,158,186),(19,87,21),(20,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,11),(3,21,3),(14,30,62),(4,54,76),(12,67,72),(16,109,182),(11,209,154),(5,100,128),(6,78,108),(7,90,98),(8,200,209),(17,171,30),(18,101,170),(9,43,62),(10,65,86),(13,78,82),(15,9,46),(19,188,121),(20,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,5),(3,60,42),(14,55,102),(4,15,57),(12,184,9),(16,211,82),(11,33,197),(5,72,108),(6,34,70),(7,38,46),(8,25,41),(17,3,72),(18,144,9),(9,163,193),(10,124,159),(13,23,30),(15,108,169),(19,143,78),(20,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,21),(3,26,8),(14,79,135),(4,168,30),(12,111,123),(16,121,193),(11,79,28),(5,42,92),(6,208,43),(7,197,1),(8,67,93),(17,40,116),(18,184,52),(9,71,118),(10,198,40),(13,173,184),(15,209,69),(19,100,39),(20,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,11),(3,43,3),(14,88,34),(4,121,23),(12,95,127),(16,92,176),(11,151,131),(5,47,147),(6,134,24),(7,45,78),(8,119,153),(17,134,11),(18,135,4),(9,165,51),(10,142,44),(13,96,108),(15,143,80),(19,132,73),(20,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,19),(3,25,22),(14,96,56),(4,9,106),(12,52,83),(16,154,8),(11,166,158),(5,24,138),(6,118,6),(7,125,159),(8,140,172),(17,50,131),(18,48,132),(9,22,114),(10,79,180),(13,69,88),(15,200,140),(19,8,160),(20,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,21),(3,48,8),(14,128,113),(4,64,163),(12,130,162),(16,103,188),(11,5,4),(5,199,112),(6,45,174),(7,144,193),(8,192,17),(17,19,97),(18,11,91),(9,189,107),(10,73,200),(13,192,8),(15,123,101),(19,60,207),(20,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,17),(3,36,37),(14,22,42),(4,78,27),(12,125,170),(16,171,33),(11,110,122),(5,121,67),(6,152,101),(7,115,169),(8,80,139),(17,23,105),(18,13,98),(9,77,35),(10,128,81),(13,81,104),(15,156,189),(19,63,212),(20,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,11),(3,1,3),(14,43,87),(4,45,2),(12,40,98),(16,62,162),(11,147,171),(5,91,55),(6,115,66),(7,60,119),(8,125,179),(17,57,154),(18,56,141),(9,195,164),(10,203,154),(13,29,61),(15,33,82),(19,11,164),(20,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,5),(3,51,42),(14,142,26),(4,48,17),(12,81,139),(16,169,36),(11,29,64),(5,169,137),(6,197,165),(7,61,124),(8,35,105),(17,61,159),(18,191,74),(9,36,1),(10,27,202),(13,114,135),(15,104,176),(19,113,53),(20,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,5),(3,41,42),(14,70,119),(4,6,169),(12,156,23),(16,178,48),(11,182,217),(5,61,32),(6,63,37),(7,10,65),(8,157,4),(17,107,206),(18,94,185),(9,108,88),(10,60,35),(13,177,4),(15,131,208),(19,187,127),(20,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,13),(3,34,62),(14,152,45),(4,124,100),(12,41,109),(16,214,102),(11,48,89),(5,152,130),(6,173,151),(7,141,210),(8,56,130),(17,198,71),(18,116,197),(9,91,64),(10,150,130),(13,91,120),(15,153,11),(19,201,131),(20,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,15),(3,45,50),(14,116,32),(4,130,132),(12,3,60),(16,187,65),(11,46,103),(5,216,217),(6,192,194),(7,106,177),(8,18,101),(17,203,76),(18,177,67),(9,140,142),(10,189,192),(13,95,127),(15,114,7),(19,99,48),(20,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,1),(3,40,67),(14,35,121),(4,67,69),(12,74,142),(16,9,117),(11,123,177),(5,89,93),(6,90,93),(7,35,102),(8,145,207),(17,69,168),(18,194,81),(9,117,119),(10,80,82),(13,188,20),(15,128,30),(19,116,58),(20,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,19),(3,14,22),(14,19,149),(4,41,81),(12,143,30),(16,94,192),(11,161,17),(5,125,167),(6,57,104),(7,151,28),(8,150,9),(17,115,10),(18,99,196),(9,92,123),(10,172,16),(13,145,183),(15,194,145),(19,194,130),(20,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,1),(3,40,67),(14,106,121),(4,176,133),(12,100,76),(16,113,22),(11,59,105),(5,3,170),(6,35,199),(7,41,29),(8,60,44),(17,178,96),(18,126,42),(9,179,127),(10,151,102),(13,165,65),(15,55,78),(19,213,170),(20,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,1),(3,6,67),(14,139,78),(4,137,150),(12,165,171),(16,74,210),(11,115,194),(5,159,179),(6,138,156),(7,116,122),(8,166,170),(17,53,211),(18,136,70),(9,133,156),(10,163,182),(13,35,139),(15,126,41),(19,6,189),(20,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,1),(3,68,67),(14,66,10),(4,103,122),(12,43,51),(16,85,6),(11,54,136),(5,54,73),(6,8,26),(7,59,62),(8,62,73),(17,101,34),(18,37,175),(9,23,38),(10,207,26),(13,117,7),(15,161,79),(19,85,54),(20,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,13),(3,34,62),(14,58,45),(4,124,171),(12,80,109),(16,28,186),(11,36,140),(5,52,114),(6,205,49),(7,31,49),(8,92,115),(17,108,42),(18,176,124),(9,141,205),(10,89,141),(13,77,175),(15,36,18),(19,179,149),(20,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,13),(3,23,62),(14,145,140),(4,93,143),(12,155,177),(16,38,195),(11,187,88),(5,164,9),(6,67,135),(7,183,208),(8,202,10),(17,153,85),(18,84,25),(9,28,83),(10,121,191),(13,144,60),(15,72,65),(19,49,9),(20,0,96),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [2029372, 2031997, 2035777, 2060347, 2061502, 2063392, 2064127, 2071687, 2076622, 2078512, 2079247, 2084917, 2087962, 2089852] [
  [(0,0,0),(0,0,1),(1,0,5),(2,0,9),(3,10,15),(14,37,74),(4,98,179),(12,150,182),(16,116,45),(11,78,198),(5,84,184),(6,175,60),(7,148,185),(8,96,133),(17,161,95),(18,85,30),(9,109,3),(10,183,74),(13,27,142),(15,94,137),(19,51,16),(20,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,3),(3,59,55),(14,136,18),(4,105,11),(12,4,32),(16,208,161),(11,168,94),(5,161,57),(6,48,159),(7,152,192),(8,7,46),(17,164,98),(18,16,165),(9,148,48),(10,11,111),(13,111,19),(15,173,5),(19,139,117),(20,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,19),(3,25,22),(14,159,56),(4,80,175),(12,115,146),(16,115,47),(11,206,133),(5,131,34),(6,5,131),(7,97,136),(8,50,99),(17,212,144),(18,61,203),(9,58,177),(10,71,194),(13,62,172),(15,49,122),(19,95,71),(20,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,13),(3,23,62),(14,145,140),(4,147,143),(12,180,44),(16,197,157),(11,30,218),(5,145,140),(6,148,141),(7,58,128),(8,103,167),(17,179,122),(18,26,179),(9,18,9),(10,185,178),(13,153,92),(15,31,27),(19,145,124),(20,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,13),(3,12,62),(14,72,71),(4,112,111),(12,53,124),(16,205,165),(11,183,160),(5,37,36),(6,17,16),(7,3,68),(8,212,70),(17,12,174),(18,134,87),(9,97,96),(10,22,21),(13,25,158),(15,70,68),(19,7,203),(20,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,21),(3,66,8),(14,85,94),(4,1,7),(12,19,79),(16,42,209),(11,204,181),(5,18,26),(6,214,219),(7,73,146),(8,14,100),(17,130,84),(18,46,2),(9,157,162),(10,147,152),(13,203,138),(15,115,121),(19,92,72),(20,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,7),(3,61,29),(14,8,16),(4,116,127),(12,104,161),(16,96,39),(11,71,51),(5,115,123),(6,111,120),(7,7,72),(8,142,206),(17,16,176),(18,65,22),(9,126,134),(10,48,54),(13,110,39),(15,130,147),(19,104,84),(20,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,17),(3,65,37),(14,50,95),(4,60,90),(12,132,17),(16,107,57),(11,148,142),(5,56,87),(6,19,51),(7,103,190),(8,211,87),(17,94,51),(18,152,110),(9,167,194),(10,170,7),(13,3,150),(15,113,177),(19,22,219),(20,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,11),(3,21,3),(14,2,62),(4,170,33),(12,128,15),(16,5,185),(11,121,128),(5,134,187),(6,55,117),(7,204,74),(8,159,30),(17,190,142),(18,92,53),(9,161,4),(10,70,118),(13,38,174),(15,21,106),(19,61,40),(20,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,19),(3,4,22),(14,13,80),(4,71,115),(12,84,167),(16,71,15),(11,144,156),(5,117,180),(6,33,95),(7,66,156),(8,182,54),(17,100,55),(18,12,173),(9,19,66),(10,2,61),(13,10,156),(15,77,172),(19,138,123),(20,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,5),(3,70,42),(14,99,7),(4,172,50),(12,164,55),(16,119,75),(11,1,18),(5,209,58),(6,142,210),(7,209,82),(8,83,174),(17,194,143),(18,28,192),(9,192,49),(10,98,153),(13,122,64),(15,89,193),(19,152,129),(20,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,7),(3,19,29),(14,131,63),(4,39,109),(12,47,137),(16,68,20),(11,67,97),(5,165,21),(6,80,160),(7,22,111),(8,147,19),(17,147,109),(18,189,159),(9,171,44),(10,94,168),(13,49,191),(15,19,150),(19,199,173),(20,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,15),(3,64,50),(14,68,14),(4,87,157),(12,78,173),(16,142,99),(11,26,56),(5,41,136),(6,137,18),(7,40,134),(8,61,169),(17,104,67),(18,14,182),(9,101,190),(10,63,143),(13,101,45),(15,103,25),(19,140,125),(20,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,1),(3,49,67),(14,81,28),(4,155,62),(12,36,135),(16,191,160),(11,45,84),(5,19,126),(6,123,1),(7,113,13),(8,89,188),(17,26,205),(18,140,104),(9,168,52),(10,199,84),(13,79,18),(15,151,85),(19,14,217),(20,0,110),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (checkRows_sound orbitTable_ok rowChunk_3)))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 :=
  A249609OrbitProof.all_rows
