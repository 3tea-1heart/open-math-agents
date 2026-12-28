import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- Binary long-division shared-orbit parity certificate for column 22 (154 rows, 25 orbits). -/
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
private def orb1 : Orbit := (3556553, 2453720, [
  (360,1807074,1), (720,1160428,0), (1080,513782,0), (1440,3423689,1), (1559,2945577,1), (1800,2777043,1), 
  (2160,2130397,1), (2520,1483751,1), (2880,837105,0), (3240,190459,1), (3600,3100366,1), (3960,2453720,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 6914971946, [
  (119,5693519773,0), (1080,3117543311,0), (7560,498627011,1), (7679,7526761183,1), (8640,6784026131,0), (15120,4165109831,1), 
  (15239,9360002593,1), (16200,367681196,0), (22680,7831592651,1), (22799,1110416248,0), (23760,4034164016,1), (30240,1415247716,0), 
  (30359,2943657658,1), (31320,7700646836,0), (37800,5081730536,0), (37919,4776899068,1), (38880,1284301901,0), (45360,8748213356,0), 
  (45479,6610140478,0), (46440,4950784721,1), (52920,2331868421,1), (53039,8443381888,1), (54000,8617267541,1), (60480,5998351241,1), 
  (60599,193795543,1), (61560,2200922606,0), (68040,9664834061,1), (68159,2027036953,0), (69120,5867405426,0), (75600,3248489126,0), 
  (75719,3860278363,0), (76680,9533888246,0), (83160,6914971946,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 140422152256, [
  (796320,133709944831,0), (928620,26286975331,1), (985439,323475566453,1), (1009379,149511187403,0), (1250039,216052596953,0), (1406279,347663016278,0), 
  (1927800,166240993381,1), (2268000,43990336006,1), (3047339,116964338453,0), (3082320,76433494831,0), (3763620,85390346581,0), (3820439,353027252078,1), 
  (3860039,300288479453,0), (4085039,245604282578,0), (4127879,217946669903,0), (4464839,311383322828,0), (4524779,56812215653,0), (4536000,306844802881,1), 
  (5350320,339287961706,1), (5898420,202209616456,0), (6182820,174149093581,1), (6463800,332663644006,0), (6749820,329684281081,1), (6767820,9553364206,0), 
  (7583339,20532522203,1), (8112539,164972866328,1), (8166420,105777800206,0), (8299620,251812997206,1), (8356439,256595435828,1), (8396039,203856663203,0), 
  (8621039,149172466328,0), (9000839,214951506578,0), (9035820,272407831081,1), (9060779,319666682528,1), (9583920,135329485831,0), (10081379,315933838028,1), 
  (10149300,265783513381,1), (10322039,23188964453,0), (10418339,50084207828,0), (10478279,154799383778,0), (11215379,112182742403,1), (11498879,151066539278,0), 
  (11739539,217607948828,1), (11851920,38897669581,0), (11907000,173084541631,0), (12417300,169351697131,1), (12632879,306601726778,1), (12984300,324886884631,1), 
  (13536839,118519690328,1), (13553820,40388832331,1), (13571820,79544198581,0), (13596779,223234866278,0), (14253120,88501050331,1), (14954339,312938674703,0), 
  (15014279,58367567528,0), (15751379,15750926153,1), (15821820,303243299206,0), (16034879,54634723028,1), (16275539,121176132578,0), (16387920,205320320206,0), 
  (16655339,186955172828,0), (17088120,147604421581,1), (17168879,210169910528,0), (17184539,331395516953,0), (17520300,132023252131,0), (18562439,219266990828,1), 
  (18586379,45302611778,1), (18602039,166528218203,1), (18674820,42215753581,0), (19490339,216506858453,0), (19507320,236363168581,0), (19550279,321222034403,1), 
  (20019539,1660919453,0), (20128500,272627061631,1), (20287379,278605393028,0), (20684279,117470938778,0), (20923920,12456687706,0), (20967779,156354735653,0), 
  (21205800,65143121506,1), (21490920,167991875206,0), (21720539,234963700703,1), (21775320,139931352331,1), (21793320,179086718581,0), (22229039,219163300703,0), 
  (22341420,42008373331,1), (22360320,334621906081,0), (22963500,331730432881,0), (23098439,122835174578,1), (23122379,308157078653,0), (23138039,70096401953,1), 
  (23473800,327997588381,1), (23892120,217595255956,1), (24026339,120075042203,1), (24043320,43499536081,1), (24609420,304862840206,0), (24610320,199034723581,0), 
  (24823379,182173576778,1), (25231500,235298616631,1), (25309620,247146941581,1), (26240879,17306278028,0), (26256539,138531884453,1), (26637779,215458106903,0), 
  (26649000,264850302256,1), (26878320,102602907331,0), (26896320,141758273581,0), (27577620,150715125331,0), (27634439,26403358328,1), (27658379,211725262403,1), 
  (27674039,332950868828,0), (28009800,135133955881,0), (28350000,12883298506,1), (28917000,168418486006,1), (29051939,220822342703,1), (29091539,168083570078,0), 
  (29146320,6171091081,1), (29316539,113399373203,0), (29359379,85741760528,1), (30792539,42100068203,0), (30844800,194237327131,0), (31173779,119026290653,0), 
  (31185000,71986669756,1), (31980420,171102578956,1), (32435039,181834855703,1), (32591279,313445275028,0), (32849820,337732609831,1), (33453000,334841136631,0), 
  (33627539,71651753828,1), (33852539,16967556953,0), (33895379,348596227403,0), (34248420,74670762706,1), (34381620,220705959706,1), (34948620,16954864081,0), 
  (35099820,202145427331,0), (35117820,241300793581,0), (35312879,183728928653,0), (35665920,104222448331,1), (35709779,22594474403,1), (36231300,234676475881,1), 
  (36730379,18861629903,1), (36971039,85403039453,1), (37127279,217013458778,0), (37216620,279809330956,1), (37385820,144868977331,0), (37933920,7790632081,1), 
  (37989000,141977504131,0), (38123939,27958710203,0), (38163539,334506220703,1), (38388539,279822023828,0), (38556000,297512691631,0), (39066300,293779847131,0), 
  (40201920,270645098956,1), (40245779,285448941278,0), (41242439,96394192703,1), (41266379,281716096778,1), (41334300,197348030881,0), (41507039,348257506328,0), 
  (41674500,75097373506,1), (42469920,174213282706,1), (42470820,68385166081,0), (42699539,238074404453,1), (42924539,183390207578,1), (43304339,249169247828,0), 
  (43321320,301687947331,0), (43602300,100916214631,0), (43942500,337951840381,1), (44342039,18522908828,0), (44509500,134200744756,0), (44721839,84301949078,0), 
  (44756820,11108716081,0), (45589320,205256131081,1), (46043039,251825690078,1), (46199279,24149826278,1), (46210500,241520024131,1), (46777500,37768928506,0), 
  (47195939,194381360828,1), (47706120,282920034706,0), (47840339,152737431578,0), (47857320,108824314831,1), (48353879,175952169278,0), (48369539,297177775703,1), 
  (48424320,264359502331,1), (48442320,303514868581,1), (48613439,29514062078,0), (49787039,132310476953,1), (49974120,186488218456,1), (50675339,182289117203,1), 
  (50692320,167927686081,1), (50735279,287004293153,1), (51313500,204191579131,1), (51823800,200458734631,1), (51996539,349812858203,0), (52731000,233743264756,0), 
  (52865939,253484732078,1), (52889879,79520353028,0), (52960320,71495869831,0), (52978320,110651236081,1), (53149439,292368528953,0), (53414039,184945559453,0), 
  (53659620,119608087831,1), (54091800,104026918381,0), (54323039,35878660703,1), (54999000,137311448506,1), (55246320,14219419831,0), (55700939,283036417703,0), 
  (55794420,236427357706,1), (55927620,23176271581,1), (56645820,4615739206,0), (56926800,163130289631,0), (57401939,157052915828,1), (57441539,104314143203,0), 
  (57514320,277073886706,0), (57666539,49629946328,0), (58081320,73322791081,0), (58931820,306625572331,0), (59084039,244048930703,0), (59463839,309827970953,0), 
  (59747339,348711767828,0), (61181820,171038389831,0), (62358779,84808549403,0), (62370000,3551187256,1), (62880300,359104625881,0), (63379379,81075704903,0), 
  (63467820,113761939831,1), (64015920,335969877706,0), (64283339,252279951578,0), (64638000,266405654131,0), (64716120,278253979081,1), (64772939,90172785203,0), 
  (64812539,37434012578,1), (65037539,342036098828,0), (65080379,314378486153,0), (65148300,262672809631,1), (65477279,153244031903,1), (65488500,140422152256,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 116816230918, [
  (205499,30802460459,1), (488999,228332148584,1), (611280,122776931818,1), (772499,66575553584,0), (897599,352202346959,1), (907200,87575615668,0), 
  (1134000,259908603418,1), (1181099,190445751959,1), (1887480,145801077193,0), (2268000,43714692793,1), (2324700,266441081293,0), (2710379,319779926159,1), 
  (3162780,85448486818,1), (3304980,324666542818,0), (3437280,6026788693,0), (4071179,118206323159,1), (4354679,315736011284,0), (4411379,67812922409,1), 
  (4495799,73937552459,0), (5166180,290340173818,1), (5357999,10854455459,0), (5641499,208384143584,0), (5705280,292211533693,1), (5924999,46627548584,0), 
  (5953500,149478620293,0), (6284099,153117306959,0), (6300180,74146263193,0), (6706980,35371094068,0), (6725999,262549889834,0), (7134599,27133805084,0), 
  (8256780,254883088693,1), (8568180,1044725068,0), (9230879,192241072409,1), (9514379,30484477409,1), (9797879,228014165534,0), (9882299,234138795584,1), 
  (10250280,261203248693,1), (10308179,152424064409,0), (10744499,171055698584,0), (10836180,287229470068,1), (11119680,323002563193,0), (11384280,45009338068,0), 
  (11828999,225221444834,1), (11878499,242601884834,0), (12518280,188101710568,1), (12521099,187335048209,1), (12814200,152900394418,0), (13246499,135011036084,0), 
  (13324500,1720192168,0), (13948200,295992766918,0), (14175000,109039471543,1), (14458500,144812564668,1), (14617379,352442315534,0), (15127679,276852214409,1), 
  (15365700,115571949418,1), (15411179,115095619409,1), (15552299,232583443709,0), (15592500,287904937168,1), (16203780,293865638068,0), (16726500,71711026543,0), 
  (16981499,205273439834,0), (17253299,339902723084,0), (17612280,357536312443,1), (18207180,139471041943,0), (18349499,97682591084,0), (18474599,24023101334,1), 
  (18613980,100695872818,0), (18746280,141342401818,0), (18758099,221552789459,1), (18994500,357895771543,0), (19041599,59796194459,1), (19278000,34382581543,0), 
  (19341180,282563414443,1), (19747980,243788245318,0), (19880280,284434774318,1), (20163780,320207867443,0), (20475180,66369503818,0), (20570879,189130368659,0), 
  (20854379,27373773659,0), (21297780,104013956818,1), (21364679,311069955659,0), (21609180,209461876318,1), (21648179,149313360659,1), (21988379,98919959909,0), 
  (22072799,105044589959,1), (22271879,296449648034,1), (22431780,247106329318,1), (22639799,140817683084,0), (22934999,41961492959,1), (23218499,239491181084,0), 
  (23291280,110334116818,0), (24721200,218225173168,1), (24869999,329430020459,0), (24995099,255770530709,0), (25559280,37232578693,1), (25855200,2031262543,0), 
  (26138700,37804355668,0), (26365500,210137343418,0), (26807879,223348109909,1), (27118980,96029817193,1), (27374879,259121203034,0), (27499500,353229715918,1), 
  (27885179,183531101909,1), (27969480,203349096568,0), (28110780,359190416818,1), (28321499,202162736084,0), (28406700,323989100668,1), (28593299,336792019334,0), 
  (28876799,175035424334,1), (29171999,76179234209,1), (29244780,142996506193,0), (29386980,22928279068,1), (29455499,273708922334,1), (29519280,63574808068,1), 
  (29689499,94571887334,0), (30539999,327874668584,1), (30653280,206667180568,1), (30823499,166118073584,1), (31185000,99707360293,1), (31232099,289988271959,1), 
  (31654980,309113024068,1), (31787280,349759553068,1), (32070780,26246363068,0), (32319000,242799732793,0), (32382180,131694282568,1), (32704679,307959251909,1), 
  (32988179,146202656909,1), (33204780,169338735568,1), (33412799,101933886209,0), (34122179,217748843159,1), (34338780,312431108068,1), (35642999,290546223584,1), 
  (35692499,307926663584,0), (35926499,128789628584,0), (36067680,237458210068,0), (36618599,90903231959,0), (37060499,200335814834,1), (37201680,21264299443,1), 
  (37466280,102557357443,0), (37749780,138330450568,1), (37762200,67356041293,1), (38431379,58480811159,1), (38941679,342176993159,0), (39179700,246221506918,0), 
  (39225179,180420398159,0), (39565379,130026997409,1), (39848879,327556685534,1), (40017780,65228912443,0), (40159980,304446968443,0), (40216799,171924720584,0), 
  (40313700,30027596293,0), (40511999,73068530459,0), (40795499,270598218584,1), (41078999,108841623584,0), (41293980,88253057818,0), (41447700,173119968793,1), 
  (42288599,89347880084,1), (42808500,129259045918,0), (43694280,55798048693,0), (43977780,91571141818,1), (44226000,308124511543,0), (44289180,197019061318,1), 
  (44668379,92698552409,1), (44695980,158243892193,1), (44951879,290228240534,0), (44979480,194016985318,0), (45360000,91930600918,0), (45423180,340111433818,0), 
  (46085879,2488143659,0), (46113480,337109357818,0), (46453799,206142461834,1), (46748999,107286271709,1), (47315999,143059364834,0), (47379780,161561976193,1), 
  (48400499,197225111084,1), (48513780,304654348693,1), (48809099,321095309459,0), (49092599,159338714459,1), (49108680,86589078193,1), (49376099,356868402584,1), 
  (50242680,229681450693,1), (50565179,177309694409,1), (50621879,288672888659,1), (50790780,346747601818,0), (50905379,126916293659,1), (51086700,311546285668,0), 
  (51273299,330570611834,0), (51699179,248855880659,0), (51982679,87099285659,0), (52220700,95352375043,1), (52407299,42830514959,1), (53058780,273646063693,1), 
  (53354700,238444747543,0), (53503499,159896666084,1), (53581500,51491452168,1), (54192780,57452153068,1), (54334980,296670209068,0), (54637499,231442852334,0), 
  (54715500,194583824668,0), (54920999,69686257334,0), (54999000,230356917793,0), (55326780,200544525568,1), (55468980,80476298443,1), (55610280,236317618693,1), 
  (55622700,165343209418,0), (55849500,337676197168,1), (56133000,14163007168,1), (57709379,196907128034,1), (58088999,104175567959,0), (58152780,83794382443,0), 
  (58401000,300347752168,0), (58655999,139948661084,0), (59456999,355871002334,0), (59740499,194114407334,1), (59865599,120454917584,0), (60023999,32357812334,0), 
  (60432599,156228010709,1), (61015680,151913856943,1), (61838280,189558309943,1), (62528879,321335278034,1), (62697780,52786097443,0), (62755679,48215488784,0), 
  (62993700,17584781293,0), (63039179,245745176909,1), (63322679,83988581909,0), (63379379,195351776159,0), (63463799,201476406209,1), (63662879,33595181159,1), 
  (63747299,39719811209,1), (63831780,195878469943,0), (64030799,237249499334,1), (64127700,160677153793,1), (64325999,138393309209,1), (65488500,116816230918,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 248964645931, [
  (4536000,56101013431,1), (5103000,211636200931,1), (6463800,81919854556,0), (6804000,318955480306,1), (7388939,226643144228,1), (7881300,111471540181,0), 
  (8126039,184026502853,0), (9543539,19159204103,0), (10149300,15039723931,0), (12662039,87594686603,0), (13058939,285746515478,0), (14685300,181462374556,1), 
  (15592500,214746904681,0), (17520300,240565745806,1), (21734039,254017337228,0), (22963500,80986643431,0), (23473800,77253798931,0), (24569039,283569022853,0), 
  (24664500,188305922806,0), (25741800,340108265806,0), (26270039,157585520978,0), (28009800,243676449556,1), (28084439,190870051103,0), (28350000,121425792181,0), 
  (28821539,148253409728,1), (29105039,187137206603,1), (31202939,259305533603,0), (32223539,255572689103,0), (32620439,94438234853,0), (33357539,51821593478,1), 
  (33453000,84097347181,0), (34775039,246240577853,0), (35721000,346951814056,1), (36231300,343218969556,1), (37156439,357292701728,0), (38573939,192425402978,1), 
  (39066300,43036057681,1), (39406500,280071683431,1), (40728539,344227745978,0), (41674500,183639867181,1), (41692439,260860885478,0), (45264539,247795929728,1), 
  (45870300,113026892056,0), (46777500,146311422181,0), (46965539,121812427853,1), (47362439,319964256728,1), (48383039,316231412228,1), (48478500,253630701556,1), 
  (48779939,155096957978,1), (49045500,49879605931,0), (51313500,312734072806,1), (51823800,309001228306,1), (51898439,223532440478,0), (52919039,219799595978,0), 
  (54336539,54932297228,0), (54432000,90318754681,0), (54733439,253084126103,0), (56037539,288235078478,0), (56359800,116137595806,0), (57851939,321519608603,1), 
  (58872539,317786764103,1), (59194800,175240967056,1), (59269439,156652309853,1), (59535000,52990309681,1), (60970439,30668807978,1), (61803000,315844776556,0), 
  (61991039,26935963478,1), (62313300,312111932056,0), (63805439,60220493603,0), (64071000,219412960306,0), (64542539,17603852228,1), (64638000,15661864681,0), 
  (65148300,11929020181,0), (65488500,248964645931,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 73609378768, [
  (755039,130441428734,1), (907200,44368763518,0), (1322039,166214521859,0), (2268000,507840643,0), (2551500,36280933768,1), (3402000,143600213143,1), 
  (5858039,93112983734,1), (6651839,215052570734,1), (7275539,2902574984,1), (7559039,200432263109,0), (12814200,109693542268,1), (12888839,249270311984,0), 
  (13512539,37120316234,1), (14175000,65832619393,0), (15082200,36592004143,0), (16499700,215457469768,0), (16726500,28504174393,0), (17860500,171596546893,0), 
  (18275339,50185271984,0), (18332039,161548466234,0), (18615539,359078154359,1), (23587200,31925948518,1), (23718539,321749709359,1), (24228839,246159608234,1), 
  (24569039,195766207484,1), (24721200,175018321018,1), (26989200,101916782893,1), (27216000,274249770643,1), (28406700,280782248518,0), (29672039,158437762484,1), 
  (29767500,236921325643,1), (29955539,355967450609,1), (30749339,118620754484,0), (30901500,20727415018,0), (31032839,316150442609,1), (31089539,68227353734,1), 
  (31373039,265757041859,0), (32035500,163819787518,0), (32319000,199592880643,0), (36192539,30898908734,1), (37269839,350368183859,0), (37762200,24149189143,1), 
  (39179700,203014654768,0), (40540500,159153731893,1), (41805839,277266645734,1), (42089339,115510050734,0), (42146039,226873244984,1), (42581700,273005489143,1), 
  (42713039,262646338109,0), (43223339,187056236984,0), (44226000,264917659393,0), (45076500,12950655643,0), (47532539,27788204984,0), (48042839,311484386984,0), 
  (48609839,347257480109,1), (49233539,135107484359,1), (50803200,232566340393,1), (52220700,52145522893,1), (52447500,224478510643,0), (53581500,8284600018,1), 
  (54053039,259535634359,1), (54279839,345702128234,0), (54563339,183945533234,1), (55622700,122136357268,1), (56133000,330242438143,0), (56983500,78275434393,1), 
  (57267000,114048527518,1), (58401000,257140900018,0), (60290039,293753375609,1), (60800339,218163274484,1), (61083839,56406679484,0), (64127700,117470301643,0), 
  (65261700,260562674143,0), (65488500,73609378768,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 219074135624, [
  (16200,313355122424,1), (22680,562806899999,0), (22799,142568341087,0), (84240,285856501274,0), (90720,535308278849,1), (106920,629589265649,1), 
  (113519,830033869837,1), (129600,973322030024,0), (136080,164076893324,1), (152280,258357880124,1), (158760,507809657699,0), (174960,602090644499,1), 
  (181440,851542422074,0), (181559,816284559262,1), (197640,945823408874,0), (204120,136578272174,1), (220320,230859258974,1), (226800,480311036549,1), 
  (243000,574592023349,0), (249480,824043800924,0), (265680,918324787724,1), (272279,445053173737,1), (288360,203360637824,0), (294840,452812415399,0), 
  (311040,547093402199,1), (317520,796545179774,1), (340200,81581029874,0), (340319,431303863162,1), (356400,175862016674,1), (362880,425313794249,1), 
  (379080,519594781049,1), (385560,769046558624,0), (408240,54082408724,1), (424440,148363395524,1), (430920,397815173099,0), (431039,60072477637,1), 
  (447120,492096159899,1), (469800,835828924274,1), (476280,26583787574,1), (492480,120864774374,1), (498960,370316551949,0), (499079,46323167062,1), 
  (515160,464597538749,0), (521640,714049316324,1), (544320,1057782080699,0), (560520,93366153224,1), (567000,342817930799,1), (589680,686550695174,0), 
  (589799,733788695812,0), (605880,780831681974,0), (651240,409600296449,1), (657720,659052074024,1), (657839,720039385237,1), (680400,1002784838399,0), 
  (696600,38368910924,1), (703080,287820688499,0), (725760,631553452874,1), (741960,725834439674,0), (748440,975286217249,0), (748559,348807999712,0), 
  (764640,10870289774,1), (771120,260322067349,1), (793800,604054831724,1), (810000,698335818524,0), (816480,947787596099,0), (816599,335058689137,0), 
  (839160,232823446199,0), (855360,327104432999,1), (861840,576556210574,1), (884520,920288974949,0), (900720,1014569961749,0), (907319,1022524217887,1), 
  (923400,299605811849,1), (929880,549057589424,1), (946080,643338576224,1), (952560,892790353799,1), (968760,987071340599,1), (975240,177826203899,0), 
  (975359,1008774907312,1), (997920,521558968274,1), (1014120,615839955074,0), (1020600,865291732649,0), (1036800,959572719449,0), (1043280,150327582749,0), 
  (1059480,244608569549,0), (1066079,637543521787,0), (1082160,588341333924,0), (1088640,837793111499,0), (1104840,932074098299,0), (1127520,217109948399,0), 
  (1134119,623794211212,0), (1150200,560842712774,1), (1172880,904575477149,1), (1195560,189611327249,1), (1224720,782795869199,0), (1224839,252562825687,0), 
  (1263600,162112706099,0), (1270080,411564483674,0), (1292760,755297248049,0), (1292879,238813515112,1), (1308960,849578234849,0), (1315440,40333098149,0), 
  (1331640,134614084949,0), (1338120,384065862524,0), (1354320,478346849324,0), (1360800,727798626899,0), (1383480,12834476999,1), (1383599,926279043862,0), 
  (1399680,107115463799,0), (1422360,450848228174,0), (1451639,912529733287,1), (1467720,79616842649,0), (1474200,329068620224,0), (1490400,423349607024,0), 
  (1496880,672801384599,0), (1513080,767082371399,0), (1519560,1016534148974,0), (1542240,301569999074,1), (1542359,541298347762,0), (1587600,989035527824,0), 
  (1603800,24619600349,0), (1610280,274071377924,1), (1610399,527549037187,0), (1632960,617804142299,0), (1649160,712085129099,1), (1655640,961536906674,0), 
  (1671840,1055817893474,0), (1678320,246572756774,0), (1694520,340853743574,0), (1701119,156317651662,1), (1739880,1028319272324,1), (1746360,219074135624,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 616868330149, [
  (218700,934426744399,1), (442379,637978022987,1), (860339,893517892187,1), (2381519,896104220162,1), (2891700,743785043149,0), (3547919,305781525662,1), 
  (3912419,929699820662,1), (4014479,716367757487,1), (5443200,855770378149,1), (5589119,350575659662,0), (6463919,985692488162,0), (7654500,952824335149,1), 
  (7873200,192523900024,0), (7994700,967755713149,0), (9460800,621489947149,1), (10036019,1064082222662,1), (10424700,304509235024,0), (12976200,416494570024,1), 
  (13617839,95622380312,1), (14220479,940338427487,0), (15139019,98208708287,0), (15527700,528479905024,1), (15795119,574546329662,0), (16669919,131804308787,0), 
  (17189939,174012114812,0), (18079200,640465240024,0), (18720839,207607715312,0), (20412000,434892160774,1), (21272339,263600382812,0), (21408419,697730198162,1), 
  (21772919,243789643787,0), (21874979,30457580612,1), (22963500,546877495774,1), (23182200,864435910024,0), (23303700,561808873774,1), (23449619,742524332162,0), 
  (24324419,299782311287,0), (24844439,341990117312,0), (25515000,658862830774,0), (27321300,327528442774,0), (28066500,770848165774,1), (29062919,865708200662,1), 
  (29872800,439513777774,0), (32080979,254428250612,0), (33169500,994818835774,1), (33655619,966495002162,1), (34975800,663484447774,1), (35050439,565960787312,1), 
  (35721000,28945321399,1), (36061200,43876699399,0), (38272500,140930656399,0), (38491200,458489070649,0), (39132839,655549055312,0), (39268919,11820021287,1), 
  (39633419,635738316287,1), (40078800,887455117774,0), (40824000,252915991399,1), (41042700,570474405649,1), (41310119,56614155287,1), (41684339,711541722812,0), 
  (42184919,691730983787,1), (42630300,999440452774,0), (43594200,682459740649,1), (45927000,476886661399,1), (46145700,794445075649,0), (46369379,567987188612,0), 
  (46923419,179798023787,0), (47287919,803716318787,1), (47733300,145552273399,1), (47807939,845924124812,0), (48478500,588871996399,0), (48697200,906430410649,1), 
  (48818700,603803374399,1), (48920879,623979856112,0), (49474919,235790691287,1), (50284800,257537608399,1), (51030000,700857331399,0), (51890339,935512392812,0), 
  (53921700,827774044399,1), (54023879,735965191112,0), (55387800,481508278399,1), (55963019,994091388287,1), (56351700,164527566274,1), (56619119,392570160287,1), 
  (56993339,1047497727812,1), (57493919,1027686988787,0), (58903200,276512901274,1), (59126879,847950526112,1), (59544839,25631545937,0), (60147479,870347593112,1), 
  (60565439,48028612937,0), (61236000,70939822024,0), (61576200,85871200024,1), (61722119,504555495287,0), (62232419,515754028787,1), (63787500,182925157024,1), 
  (64006200,500483571274,1), (64127700,197856535024,1), (64229879,959935861112,0), (65668439,160013947937,1), (66339000,294910492024,0), (66557700,612468906274,0), 
  (66679200,309841870024,0), (66781379,1015928528612,0), (68145300,1041434953399,1), (69376619,672533497787,1), (70251419,229791476912,0), (70771439,271999282937,0), 
  (71660700,836439576274,0), (71884379,50055014237,1), (73248300,187546774024,1), (74853839,361587550937,0), (74989919,795717366287,1), (75354419,341776811912,0), 
  (75874439,383984617937,1), (76375019,364173878912,0), (76763700,1060410246274,1), (76885200,757783210024,0), (78007979,184437416237,0), (79096500,854837167024,0), 
  (79315200,94536731899,1), (79436700,869768545024,0), (80457419,453762146912,1), (80902800,523502779024,1), (81648000,966822502024,1), (81988200,981753880024,1), 
  (82090379,274025684237,0), (83454300,635488114024,0), (84029519,532151881412,0), (84199500,948987649,0), (84539700,15880365649,0), (84641879,330018351737,1), 
  (86005800,747473449024,0), (86751000,112934322649,0), (88111919,621740149412,1), (88557300,859458784024,0), (88631939,663947955437,0), (89788619,42615988412,1), 
  (91108800,971444119024,1), (92072700,654463406899,1), (92194200,351836370649,1), (92296379,497996354237,0), (92850419,109807189412,1), (94405500,448890327649,0), 
  (94624200,766448741899,1), (94847879,553989021737,0), (95401919,165799856912,0), (95868479,576386088737,0), (96957000,560875662649,0), (97817339,865521558437,0), 
  (98763300,229541274649,0), (100971479,688371423737,0), (101314800,341526609649,0), (101389439,943911292937,1), (101890019,924100553912,1), (102400200,799777710649,0), 
  (104611500,896831667649,1), (105053879,777959691737,0), (106074479,800356758737,1), (106993019,1036085888912,1), (107381700,248516567524,1), (107503200,1023748380649,0), 
  (108523919,1069681489412,0), (108969300,677482614649,0), (109714500,42943488274,0), (110156879,889945026737,0), (112266000,154928823274,0), (112606200,169860201274,0), 
  (112708379,945937694237,0), (113728979,968334761237,0), (114072300,901453284649,0), (114647519,126205042037,1), (114817500,266914158274,1), (115157700,281845536274,1), 
  (115303619,602542663412,1), (115677839,179611381562,1), (115813919,613741196912,0), (116178419,159800642537,0), (116698439,202008448562,0), (117811379,1057923029237,0), 
  (119920500,490884828274,1), (120916919,725726531912,0), (121801439,313993783562,1), (122690700,920428577524,0), (122812200,617801541274,1), (124278300,271535775274,0), 
  (125023500,714855498274,0), (125363700,729786876274,1), (125883839,403582051562,0), (126019919,837711866912,0), (126384419,383771312537,0), (126829800,383521110274,1), 
  (130568879,260027517362,1), (132896700,290511068149,1), (133164119,994491335912,1), (133674419,1005689869412,1), (134038919,551749315037,0), (134484300,719477115274,1), 
  (135059519,574146382037,1), (135448200,402496403149,1), (135671879,372012852362,0), (136692479,394409919362,1), (137999700,514481738149,0), (138121200,211854701899,1), 
  (138267119,28617821537,1), (138641339,683545389062,1), (138777419,39816355037,1), (139587300,943447785274,0), (140162519,686131717037,1), (141795479,506395254362,0), 
  (142138800,1055433120274,1), (143880419,151801690037,0), (144690300,89559605899,1), (145775700,547810706899,1), (145877879,595983522362,1), (147316439,873920458562,0), 
  (147987000,644864663899,0), (148473119,252588491537,0), (149793300,313530275899,0), (150538500,756849998899,1), (150757200,1074408413149,0), (150878700,771781376899,0), 
  (150980879,707968857362,0), (151398839,963508726562,1), (151899419,943697987537,0), (152001479,730365924362,0), (152344800,425515610899,0), (152920019,966095054537,1), 
  (153090000,868835333899,0), (153308700,108534898774,1), (153430200,883766711899,0), (154086419,375772360037,0), (154552979,786358591862,1), (155641500,980820668899,0), 
  (155981700,995752046899,0), (156501839,1075494061562,0), (157522439,20032279187,1), (159655979,898343926862,0), (159999300,761471615899,0), (161604839,109620547187,1), 
  (161740919,543750362537,1), (162105419,89809808162,1), (162550800,873456950899,1), (163296000,238917824524,1), (163514700,556476238774,1), (163636200,253849202524,1), 
  (165677519,168199542662,0), (165847500,350903159524,1), (166066200,668461573774,0), (166843919,655735697537,0), (167653800,19568771524,1), (168399000,462888494524,0), 
  (168617700,780446908774,1), (169259339,277598549687,0), (170205300,131554106524,0), (170950500,574873829524,1), (171290700,589805207524,1), (172311419,313780478162,1), 
  (172413479,100448414987,0), (172756800,243539441524,0), (173842200,701790542524,1), (173988119,812515166537,0), (174362339,389583884687,0), (175382939,411980951687,0), 
  (175883519,392170212662,0), (176053500,798844499524,1), (176272200,38544064399,0), (176495879,190036682987,1), (177516479,212433749987,1), (178945200,925761212524,0), 
  (179091119,924500501537,0), (180986519,504155547662,0), (181156500,1022815169524,0), (181375200,262514734399,0), (181496700,1037746547524,1), (181598879,302022017987,1), 
  (182619479,324419084987,1), (184194119,1036485836537,0), (184568339,613554554687,1), (186599700,183858368149,1), (186701879,414007352987,0), (187722479,436404419987,1), 
  (188641019,672133550162,1), (188811000,280912325149,0), (189151200,295843703149,1), (189671339,725539889687,1), (189807419,81810855662,1), (190171919,705729150662,0), 
  (191362500,392897660149,0), (191581200,710456074399,0), (193168800,61563272149,0), (193243439,803929624187,0), (193914000,504882995149,0), (194356379,581985355487,0), 
  (194400119,182597657162,1), (195720300,173548607149,1), (196465500,616868330149,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 1143904466251, [
  (441299,330489073688,1), (635040,1033287840901,0), (2483579,414750631838,0), (2993879,543533767088,0), (6054599,1747103561438,1), (7586579,1702581984338,0), 
  (8096879,1831365119588,1), (9593640,165712565026,1), (10031159,2966229837113,1), (10572660,803572737976,0), (14356440,2569664423026,1), (15134159,1020484641488,1), 
  (15750299,960406583063,1), (17860500,457994289376,0), (18495540,347377664026,1), (21432600,2260958182876,1), (24861060,1548275215726,0), (25340159,362570798363,0), 
  (32103659,2069458384613,0), (32216940,1883754246151,1), (35845859,3013868043113,0), (38737440,863443416151,1), (39293100,1575048006001,0), (40948859,1068122847488,0), 
  (50962079,2948418836213,1), (53581500,2319750483751,1), (54022799,918412082438,0), (56065079,1002673640588,1), (56257859,1698040356863,1), (56597940,177533239276,1), 
  (59125799,2206243434938,0), (61168079,2290504993088,0), (61678379,2419288128338,1), (64228799,260498239313,1), (64739099,389281374563,1), (68715659,1608407650238,1), 
  (71374079,1632591149963,0), (71442000,1633840306876,0), (73818659,2896239002738,1), (74458440,2725199610526,0), (75014100,203227652251,1), (78442560,2724121233226,1), 
  (78921659,950493807113,0), (82014660,1293508578601,0), (84641879,1747376118338,0), (85798440,3059600263651,0), (87702599,2950945912688,0), (92874600,2750894023501,1), 
  (96303060,2038211056351,0), (99633359,2943877208738,0), (99875160,607598401726,1), (104543579,302765296838,0), (104736359,998132013113,0), (107798040,151403327776,0), 
  (109646579,1590596649338,1), (110179440,1353379256776,0), (110735100,2064983846626,0), (111921059,2811316790363,0), (113751659,39724187738,1), (116756640,2517404600026,1), 
  (117735660,3155264772976,0), (117810299,848421248063,0), (119852579,932682806213,1), (121519440,1687779909901,0), (127400159,250585463363,0), (128016299,190507404938,0), 
  (128039940,667469079901,1), (135596160,2469354596101,1), (137606159,2826248168363,0), (138223379,2335299127088,0), (141284099,305292373313,1), (142884000,2123776147501,1), 
  (143326379,389553931463,0), (149884560,3214057073851,1), (158317859,1586055021863,1), (166288799,148512904313,0), (167333159,627647196488,0), (167745060,2528146896976,1), 
  (170338140,459674069401,1), (171391799,1436344256813,1), (173434079,1520605814963,0), (175100940,2863625927401,1), (178537079,2808437167463,0), (178605000,751955793751,0), 
  (179240040,641339168401,1), (181597799,778430413688,1), (181621440,1843315097401,0), (182177100,2554919687251,1), (185605560,1842236720101,1), (191187659,180594628988,1), 
  (192961440,2177715750526,1), (194865599,893215382063,0), (196465500,66045616876,0), (196907879,977476940213,0), (199968599,2181046734563,0), (200037600,1869009510376,1), 
  (202010879,2265308292713,0), (205071599,235301538938,0), (206059140,2321430263776,1), (207038160,2959290436726,1), (214326000,2613711988126,1), (220914659,1215570205238,1), 
  (224187059,2041417612238,1), (226017659,2503401557738,1), (227015579,2108528823713,1), (229290059,95672416613,1), (230076299,78522069938,1), (231120659,557656362113,1), 
  (232118579,162783628088,1), (232186500,1927801811251,0), (232821540,1817185185901,1), (239187060,3018082737601,0), (241780140,949609910026,0), (245386379,277568596463,1), 
  (248447099,1481138390813,0), (250489379,1565399948963,1), (253063440,2333250938026,0), (259640640,263699733151,0), (260695379,907486105838,1), (268542540,445364832151,0), 
  (272835659,1384436980238,0), (274496159,1803493213988,1), (275686859,2103987196238,0), (278480160,215649729226,0), (279599159,3091324566488,1), (282871559,683595425363,0), 
  (284702159,1145579370863,1), (285700079,750706636838,1), (285768000,3103647828751,0), (286403040,2993031203401,0), (287974559,1971426777863,1), (288760799,1954276431188,0), 
  (289340100,1673035174126,1), (292768560,960352206976,0), (295361640,2125455927526,0), (296340660,2763316100476,0), (300124440,1295831237401,1), (303628500,2417737651876,0), 
  (310629060,274442030101,1), (312234599,1411147556438,0), (313222140,1439545750651,1), (317337599,2698978908938,0), (319379879,2783240467088,1), (321489000,1731827475001,1), 
  (325061100,301214820376,1), (328077659,2391416222738,1), (331082640,753635573776,1), (331520159,26614793363,1), (332061660,1391495746726,1), (335845440,3157587431776,0), 
  (336453059,1271518434113,1), (342365940,2137276601776,0), (343386659,3021333732113,0), (346350060,2136198224476,0), (348489659,1075588536488,0), (348943140,67725396901,0), 
  (352231859,2019998194988,1), (352549379,1453414613963,0), (353705940,2471677254901,1), (357210000,360007121251,1), (357334859,74252999363,1), (357652379,2741245966463,0), 
  (362755379,795500770838,0), (367782660,19675392976,0), (367858379,2083332123338,0), (370919099,53325369563,1), (371566440,1785767078026,0), (375070500,2907673492501,1), 
  (375705540,2797056867151,0), (376022099,1341156722063,0), (378064379,1425418280213,0), (378086940,765456248026,1), (378642600,1477060837876,0), (379828559,2517355285988,0), 
  (381125099,2628988074563,0), (384931559,571610090363,1), (389426940,1099856901151,1), (390204659,1902369154613,0), (391865159,2321425388363,0), (392931000,2221763315626,1), 
  (395137559,3147272795363,1), (396503100,791150661001,1), (399931560,78467693851,1), (405343559,2489358952238,0), (411233879,95592427088,1), (411426540,1425236513401,0), 
  (413807940,2627212442401,0), (414363600,105240484126,0), (416336879,1383423779588,1), (417792060,2626134065101,1), (419397599,2586993573938,1), (420385140,557661237526,0), 
  (420929579,2542471996838,1), (421364160,1195521410476,0), (425147940,2961613095526,0), (429093299,1800296595563,1), (431668440,1941302265526,0), (438513059,1159533099113,1), 
  (439809599,1271165887688,1), (440343659,1621517044613,0), (443616059,2447364451613,1), (443786159,2490292163363,0), (446512500,164032785001,1), (447147540,53416159651,0), 
  (448719059,501619255988,1), (448889159,544546967738,1), (449528940,1255392088651,0), (450084600,1966996678501,0), (450549659,963603201488,1), (453513060,1254313711351,1), 
  (453822059,1789450608488,0), (459394859,3195844212488,0), (464373000,2711699156251,1), (465008040,2601082530901,0), (471373560,568403534476,1), (472979099,3174916582688,1), 
  (474703859,592185173738,0), (478082099,1229171387063,1), (478729440,903882564901,0), (479614079,1184649809963,0), (482233500,2025788979376,0), (482674799,2388219604313,0), 
  (485227379,2601264297713,0), (485805600,595176324751,0), (487161659,502552467113,1), (489234060,3116069905726,1), (491827140,1047597078151,0), (492806160,1685457251101,0), 
  (493391099,1859088896438,0), (496589940,217972388026,0), (497367659,3078215172113,1), (502300559,1089542264738,1), (503666100,3142842696001,0), (504131159,1551526210238,0), 
  (507094560,2430159728851,0), (509234159,2839357562738,1), (509687640,361686901276,1), (510666660,999547074226,0), (514337159,893612367113,1), (514450440,2765638759276,0), 
  (518589540,543352000276,0), (520970940,1745327929276,0), (521526600,2456932519126,0), (527548140,2909353272526,0), (528092579,484741466213,0), (528285359,1180108182488,0), 
  (528527160,313636897351,0), (531153299,1688311260563,0), (531663599,1817094395813,0), (532310940,2079728582401,0), (533388359,2467939534988,1), (533705879,1901355953963,1), 
  (536450040,3091018371526,1), (538298579,3060404171213,1), (538808879,3189187306463,0), (538831440,1059417752401,0), (541869599,1159180552688,0), (543911879,1243442110838,0), 
  (545846159,2378306828363,1), (546462299,2318228769938,0), (546972599,2447011905188,1), (553675500,2515724820001,1), (555882059,1677465273488,0), (556052159,1720392985238,1), 
  (556691940,373507575526,0), (557712659,2139449218988,1), (560985059,2965296625988,0), (561155159,3008224337738,0), (562815659,193704023363,0), (564248160,2175393091726,0), 
  (566258159,1062479142113,0), (566557859,1138113681863,1), (567918659,1481535375863,0), (571536000,1829814643126,1), (575108100,399201988501,1), (576763859,480199838738,0), 
  (578536560,2920095569476,0), (581129640,851622741901,1), (585892440,21998051776,0), (586777079,2360495827463,0), (586969859,3055862543738,1), (587287379,2489278962713,0), 
  (589396500,1143904466251,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 1308301034749, [
  (1020600,3200853196249,0), (5114459,2158827867512,0), (6123600,2962884359374,1), (11226600,2724915522499,1), (13649699,1090342605437,1), (15309000,594394524124,0), 
  (21229560,2642369295274,1), (22895579,1399318439912,1), (22974959,2550776540012,1), (26036640,1085761288474,0), (30414960,273879460024,0), (31510199,1482291277937,0), 
  (33480540,569251150099,0), (33611879,1634487643412,1), (34371540,373721200099,1), (36242640,609823614724,0), (39474540,135752363224,1), (39774240,2539259834974,0), 
  (40620960,3031518334399,0), (40756079,1791267112412,0), (40835459,2942725212512,1), (41641560,1690493947774,0), (45598259,891527159762,1), (46744560,1452525110899,1), 
  (47015759,1127940644762,0), (49370699,1874239950437,1), (49499100,2556937519999,1), (51472379,2026436315912,0), (58684500,188447684749,1), (58695959,101097336887,1), 
  (59886540,2417453563849,0), (60086999,2109409153937,0), (63458759,1283475832262,0), (64876259,1519889317262,1), (68890500,2946086559124,1), (69332879,2418384988412,0), 
  (71753040,401273147599,0), (73790460,3101509168774,0), (76477079,2575164457412,0), (76856040,163304310724,1), (78893460,2863540331899,0), (79618140,203876775349,1), 
  (82736759,1911837989762,0), (87193379,2810333660912,1), (90120060,1046578271524,1), (91071659,3172606219637,1), (92165040,2682974348224,1), (94337579,2967113129912,0), 
  (94416959,884994681887,0), (95807999,2893306498937,0), (99179759,2067373177262,0), (100030140,2485577975974,0), (100597259,2303786662262,1), (102060000,3016077393499,1), 
  (103262040,2011506724474,0), (103561740,1181437648099,1), (104408460,1673696147524,0), (108932159,330978344012,1), (112277459,1276943354387,1), (113668499,51678623312,0), 
  (113767740,705499974349,0), (118457759,2695735334762,0), (122993640,3031506484099,0), (128392560,878600269024,0), (130058579,517433926787,0), (130137959,1668892026887,1), 
  (134900759,2851270522262,1), (135540540,2277027508849,1), (136318259,3087684007262,1), (145746540,1801089835099,1), (147783960,1267749308149,1), (147919079,909382599287,0), 
  (147998459,2060840699387,0), (149389499,835575968312,1), (150538500,2372161717249,0), (151740540,1367591048224,0), (152040240,537521971849,1), (153611640,1603693462849,1), 
  (154178759,246056131637,1), (155641500,2134192880374,0), (161765100,555199656874,0), (165779579,1301331271787,1), (166868100,317230819999,0), (167249999,1227524640812,0), 
  (170621759,401591319137,0), (176053500,1182317532874,0), (176495879,1536500475287,1), (180374159,1898773034012,1), (181156500,944348695999,1), (184019040,1633111832599,0), 
  (186056460,1099771305649,0), (186781140,1673684297224,0), (189122040,1395142995724,1), (192254699,1776252782312,1), (194356379,1928449147787,1), (195116040,961644208849,1), 
  (196262460,623833631899,0), (205140600,149252817499,0), (210115199,2168201454812,1), (210243600,3144860528749,1), (212216879,2320397820287,0), (219361079,2477177289287,1), 
  (220631040,3005376572599,1), (220831499,2403370658312,1), (224203259,1577437336637,0), (224532000,538401856624,1), (227975699,2560150127312,0), (229635000,300433019749,0), 
  (230655600,2192985181249,0), (233955659,3074619051512,1), (234534960,455855629399,1), (237221579,2869125961787,1), (238691999,2795319330812,0), (239637960,217886792524,0), 
  (240658560,2110438954024,0), (242063759,1969386009137,1), (245761560,1872470117149,0), (245836199,2952098799812,0), (247937879,3104295165287,1), (255082079,27498086162,1), 
  (255671640,77893273474,1), (256552499,3187268003312,1), (259203240,2007329493724,1), (259924259,2361334681637,1), (260049960,2499587993149,1), (264306240,1769360656849,0), 
  (265152960,2261619156274,0), (269409240,1531391819974,1), (269676659,624939848387,0), (273021959,1570904858762,0), (274031100,1787038341874,1), (274412999,345640127687,0), 
  (279134100,1549069504999,0), (279202259,2989696839137,0), (281557199,502419596687,1), (287537159,1016888520887,0), (288319500,2414156217874,0), (289137060,1466523277774,1), 
  (290882459,1962853531262,0), (294240060,1228554440899,0), (296285040,2864950517599,0), (297062759,148068963512,0), (299047140,2905522982224,1), (302578740,1601382654349,1), 
  (303425460,2093641153774,0), (307681740,1363413817474,1), (308663579,1203344103662,0), (311283000,2960084725999,0), (312485040,1955514056974,0), (312784740,1125444980599,1), 
  (317278199,1286316941687,1), (319379879,1438513307162,1), (326524079,1595292776162,1), (327994499,1521486145187,0), (331695000,2008209378499,1), (336798000,1770240541624,1), 
  (337240379,1830461979662,0), (339660540,2459003678224,0), (349226759,1087501496012,0), (349866540,1983066004474,1), (350644259,1323914981012,0), (352628640,2023638469099,1), 
  (355100879,2222410652162,1), (355860540,1549567217599,1), (357006960,1211756640649,1), (363130560,2866339965274,0), (363715499,2305383490187,0), (365885100,737175826249,1), 
  (367087259,1479450168512,0), (372315960,497850130024,1), (372961379,2614359324662,0), (375070500,1602262539124,0), (376272540,597691870099,0), (376572240,3001199341849,0), 
  (376839659,2976631883387,0), (380173500,1364293702249,0), (381375540,359723033224,0), (381575999,2697332162687,1), (385276500,1126324865374,0), (386365259,2107812326012,0), 
  (388139040,1815088001974,1), (388720199,2854111631687,1), (390821879,3006307997162,0), (394700159,135004007762,0), (398045459,1080969018137,0), (406506060,2460393125899,1), 
  (406580699,12483756062,0), (408551040,863212654474,0), (408682379,164680121537,0), (411609060,2222424289024,0), (412560659,526952680262,0), (415691460,91903290649,1), 
  (415826579,321459590537,1), (417296999,247652959562,1), (419648040,191745030724,1), (421519140,427847445349,1), (423549000,958346862874,0), (424751040,3187352741974,0), 
  (428652000,720378025999,1), (429854040,2949383905099,1), (430153740,2119314828724,1), (433766459,1864866363137,1), (434775600,2374961350624,1), (439878600,2136992513749,1), 
  (439946759,50081795387,1), (442301699,796381101062,1), (449064000,3002079226624,0), (451547579,1105356935537,0), (451926540,457265815099,1), (457029540,219296978224,0), 
  (457807259,442030467887,1), (459791640,259869442849,1), (462132540,3214904689474,1), (462263879,1340526139037,1), (464169960,2681564162524,0), (464894640,21900605974,0), 
  (466142159,1702798697762,1), (468126540,2781405902599,1), (469272960,2443595325649,1), (469997640,3017508317224,0), (470293560,1102570939024,0), (472027500,314431186624,1), 
  (473048100,2206983348124,0), (473229540,2543437065724,1), (473529240,1713367989349,0), (474250259,597565655387,0), (478022699,1580278446062,0), (478151100,1969014511249,0), 
  (480124379,1732474811537,0), (484002659,2094747370262,1), (488538540,1829530555099,0), (488738999,1815447649562,0), (488838240,999461478724,0), (492110759,989514327887,1), 
  (495302040,51318975724,0), (497984879,2124423484037,0), (500405040,3046926686974,0), (501863159,2486696042762,0), (502442460,2513586160024,0), (502645500,2120194713499,1), 
  (503167140,3087499151599,1), (505508040,2808957850099,1), (508270140,2849530314724,1), (513669060,696624099649,1), (513743699,2364175791062,0), (519723659,2878644715262,1), 
  (522989579,2673151625537,1), (523875060,220686425899,0), (526629600,1325098834999,1), (529249259,2009825157887,0), (531604199,2756124463562,1), (531914040,1423583715724,0), 
  (532213740,593514639349,1), (533060460,1085773138774,1), (537017040,1185614878849,1), (537584159,37016839637,1), (540850079,3065100298037,0), (542120040,947646041974,1), 
  (542320499,2991293667062,0), (545692259,2165360345387,1), (547041600,373223487499,1), (547109759,2401773830387,1), (548883540,2403011010724,1), (551566379,66692953412,1), 
  (552144600,135254650624,0), (555444659,428965512137,0), (556023960,1631701646899,1), (558710579,223472422412,0), (558789959,1374930522512,0), (560180999,149665791437,1), 
  (563552759,2557309017887,1), (564970259,2793722502887,0), (567250560,3048316134649,0), (569426879,458641625912,1), (575289540,1017636876349,0), (578041499,541614463937,1), 
  (580692240,3183175511224,1), (581413259,2949257690387,1), (582830759,3185671175387,1), (584293500,1546269871624,1), (585795240,2945206674349,1), (587287379,850590298412,1), 
  (589396500,1308301034749,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 559317335974, [
  (560340,12433188570199,1), (1103879,6499175196212,1), (1892160,1598372377999,0), (2091240,10358660239324,0), (2143379,3459499181837,1), (2165879,8003768286212,1), 
  (2993879,9889323833087,1), (3866879,6851252546837,1), (4222379,11392312194962,1), (5567879,5698736807462,0), (5753160,7709498023624,1), (5788379,10998511913087,1), 
  (6144660,9847958722999,1), (6206879,3041627978087,0), (6418379,12128561458712,0), (6638879,3416171522462,0), (6773879,2657456064962,0), (7624379,9087280716212,1), 
  (8214840,2060546915824,1), (8505000,3046324984099,1), (9473879,1495311956837,0), (12025379,6772620868712,0), (12349379,10556569787462,1), (12875879,13202445519962,1), 
  (14025960,13180144579999,1), (14649660,12334966371124,1), (15138900,8068867258849,0), (16923060,6585289688374,1), (17452379,7099022569337,0), (17474879,11643291673712,0), 
  (18510660,4433926974874,0), (19391400,2306288561974,1), (20325060,1975226730874,0), (20665379,251326714337,0), (21727379,1755919804337,1), (21947879,7055694909962,0), 
  (22082879,6296979452462,0), (22366379,13110976016837,0), (22577879,8185744455587,1), (22933379,12726804103712,1), (24005160,13669458279874,0), (24204240,8417581099324,1), 
  (24494400,9403359167599,1), (24499379,12333003821837,0), (24577560,10224813075874,1), (25129379,13463053367462,1), (25979879,5880712976837,0), (26335379,10421772624962,0), 
  (26783460,9904573531249,1), (27216000,5715308801599,1), (28257660,7906879582999,1), (30618000,1105245844099,0), (31586879,524772386837,0), (31910879,4308721305587,1), 
  (32761379,10738545956837,1), (32969160,12865489489249,0), (33360660,991785146749,0), (33611879,3156205566212,0), (34870500,9354832189099,1), (35312879,2003689826837,1), 
  (35430840,7216538381449,1), (36138960,11239065439999,0), (36163379,8433514478087,1), (36371160,8255426531749,1), (36762660,10393887231124,0), (37013879,851174087462,0), 
  (37251900,6127788118849,1), (39973500,2439737752849,1), (40226879,8015643274337,1), (40391460,5476486743124,1), (40438379,3090411713087,0), (40658879,8390186818712,0), 
  (41077379,433302883712,0), (41504400,365209421974,0), (42354900,13224858724474,0), (45494460,12573557348749,1), (46045379,11746636164962,0), (46118160,11728379139874,0), 
  (46607400,7462280027599,0), (46895879,4164295774337,1), (47746379,10594120425587,0), (48070379,365904302462,1), (49038840,2788451593324,0), (49329000,3774229661599,1), 
  (49979160,3827339743624,0), (50370660,5965800442999,0), (52731000,13176331745974,1), (54141840,9885522198949,0), (54685379,5225342010587,0), (54896879,300110449337,1), 
  (55082160,10924410349249,0), (55724879,2185665996212,1), (55747379,6729935100587,0), (56046060,9618225844624,1), (56575379,8615490647462,0), (56896560,8465710105249,0), 
  (58519379,3294854076212,0), (59149379,4424903621837,1), (59364900,4186708978849,0), (59369879,9724678727462,0), (60220379,2142338336837,1), (60355379,1383622879337,1), 
  (61149060,2703131408374,1), (61796340,13525045586449,1), (62504460,3535407603124,1), (64756379,13081128073712,1), (65930879,9282736601837,1), (66339000,8748244957849,1), 
  (66457379,11928612334337,0), (66781379,1700396211212,0), (66899340,6609951150199,1), (67607460,10632478208749,1), (67839660,7648839300499,0), (68430240,4535422819324,1), 
  (70183379,13407529774337,0), (71033879,5825189383712,0), (71056379,10369458488087,0), (71151840,847372453324,1), (71442000,1833150521599,1), (72002340,13707021755824,0), 
  (73334160,2872205563624,0), (73607879,1634602358087,1), (74435879,3520157904962,0), (75097379,5407318179962,0), (75664379,5023146266837,0), (76254840,7944443058949,0), 
  (77195160,8983331209249,0), (77586660,11121791908624,1), (77860379,5759395530587,0), (78080879,11059170636212,1), (78159060,7677146704624,0), (79009560,6524630965249,1), 
  (79066379,2718114788087,0), (79656840,3334380101449,0), (79916879,9147939439337,1), (81477900,2245629838849,0), (83262060,762052268374,0), (84199500,12569744514724,0), 
  (84641879,10617228510587,1), (86290740,8356922376199,1), (86342879,9464712771212,1), (88452000,6807165817849,1), (88894379,729856641212,1), (88916879,5274125745587,0), 
  (89012340,4668872010199,0), (89720460,8691399068749,0), (89744879,7159681292462,0), (89767379,11703950396837,1), (89952660,5707760160499,1), (90833400,3580121747599,0), 
  (91393740,1441827939949,1), (93169379,9398918918087,0), (93524879,13939978566212,0), (93808379,6741810088712,0), (94019879,1816578527462,0), (94375379,6357638175587,1), 
  (95055660,12804830766124,0), (95225879,12787462826837,1), (95646240,9691414284949,1), (95936400,10677192353224,0), (96791879,12393662544962,0), (98658000,6989141987224,0), 
  (98776379,4042978328087,1), (99699660,9180712768624,0), (100477379,2890462588712,1), (101122560,4583551825249,0), (104411160,127157632999,1), (104802660,2265618332374,1), 
  (105375060,12833138170249,0), (107580960,12512898625624,0), (107605379,2064348549962,1), (108266879,3951508824962,0), (108455879,8494173201212,1), (108478379,13038442305587,1), 
  (111668879,1646477346212,1), (111833460,6750319928749,1), (111880379,10733410826837,0), (112235879,1262305433087,1), (112683960,5597804189374,0), (112946400,1639042607599,1), 
  (112951379,8450845541837,1), (113086379,7692130084337,0), (113506740,13512913841824,1), (113936879,109789693712,1), (115668000,11963157283474,1), (116228340,9824863475824,0), 
  (117168660,10863751626124,1), (117487379,5377470236837,1), (117560160,13002212325499,0), (117759240,7750335144949,1), (118049400,8736113213224,0), (119512379,8008903416212,1), 
  (120480840,4062284778949,1), (120771000,5048062847224,0), (121812660,7239633628624,1), (122663160,6087117889249,1), (122862240,835240708699,0), (122914379,5703871937462,0), 
  (123764879,12133696588712,1), (126338879,7943109563087,1), (126524160,12198243534874,0), (126915660,324539192374,1), (127166879,9828665109962,1), (128039879,6790593823712,0), 
  (129693960,10571819485624,0), (129961379,10937853189962,1), (131441879,4485562344962,1), (131797379,9026621993087,0), (132292379,10915386996212,0), (132591060,3976964593999,0), 
  (133238340,786713730199,0), (135059400,13710128509474,1), (137048879,13141786796837,0), (137781000,10022078143474,0), (137899379,5559446406212,0), (138223379,9343395324962,0), 
  (138341340,7883784335824,1), (138631500,8869562404099,1), (138749879,11989271057462,1), (139049460,11906311394374,0), (139073879,1761054934337,1), (139281660,8922672486124,1), 
  (139872240,5809256004949,1), (140162400,6795034073224,0), (141625379,7038363846212,0), (142475879,13468188497462,0), (142498379,4000292559962,1), (142593840,2121205638949,0), 
  (143444340,968689899574,1), (143534160,3160093789249,1), (143925660,5298554488624,1), (144384660,2007578049874,1), (144838379,190667991212,0), (145688879,6620492642462,1), 
  (145877879,11163157018712,1), (146539379,13050317293712,1), (147106379,12666145380587,1), (147601379,542745341837,1), (147696840,9218276244574,1), (148637160,10257164394874,1), 
  (149517900,8129525981974,1), (149522879,4690004708087,0), (150373379,11119829359337,0), (150451560,7798464150874,1), (151003379,12249878904962,0), (151223879,3537488968712,1), 
  (151358879,2778773511212,1), (153208379,9198969793712,1), (155641500,13843577700349,1), (156083879,4248062582462,1), (156610379,6893938314962,1), (156909960,1715645909374,1), 
  (156934379,10677887233712,0), (157732740,9630755561824,1), (160336379,8372855754962,1), (160744500,6928483264099,1), (161186879,790515364337,1), (161394660,6981593346124,0), 
  (161985240,3868176864949,0), (162059879,11764609119962,1), (162275400,4853954933224,0), (164399879,7954984551212,0), (164611379,3029752989962,0), (165461879,9459577641212,1), 
  (165557340,13039775801449,1), (166527900,13103541278224,1), (166667879,6418296898712,0), (166889160,2204959609249,0), (167088240,10965247470574,0), (167461560,12772479447124,1), 
  (168863879,7154546162462,0), (170100000,8262975172849,1), (170750160,8316085254874,1), (171340740,5202668773699,0), (171630900,6188446841974,1), (171919379,10533461702462,0), 
  (172564560,5857385010874,1), (175853160,1400990818624,0), (176443740,12299739379324,1), (176817060,94806313999,0), (177346379,10859863403087,1), (177754500,11902498560349,1), 
  (179022960,13786731811249,1), (180559379,4012167548087,0), (180770879,13099101028712,1), (182567340,4001626055824,0), (182692379,3234195353087,0), (182857500,4987404124099,0), 
  (183322379,4364244898712,0), (184393379,2081679613712,1), (185023379,3211729159337,0), (186229379,170448416837,0), (187110000,13236990469099,0), (188378460,1109058678124,0), 
  (188610660,12137584811749,1), (189002160,263880469249,0), (189779879,5438128959962,0), (190630379,11867953611212,0), (191804879,8069562139337,0), (192213000,6321896032849,1), 
  (192630960,9358645023124,1), (194304240,2109073894324,1), (194356379,13346871051212,0), (195206879,5764530660587,1), (196465500,559317335974,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 306761998028, [
  (321419,1415984015689,0), (718319,878143337314,1), (850500,12013895561153,0), (1109819,5018341899814,1), (1166519,4941507517189,1), (1398600,10528430830403,0), 
  (1701000,9708864082403,1), (3734100,4198741214153,1), (4584600,1893709735403,1), (5424419,8513054621314,1), (5821319,7975213942939,0), (6395879,6262481196214,0), 
  (7654500,7585808773028,1), (8202600,6100344042278,1), (8505000,5280777294278,0), (9676919,2750475924439,0), (9903600,1490281084778,1), (13089600,6867725031653,0), 
  (13454039,6662148364114,1), (13940100,4562693552903,1), (14134439,5740135772614,0), (14790600,2257662074153,1), (15070979,8518985696464,1), (17010000,10254792590528,0), 
  (17860500,7949761111778,0), (18408600,6464296381028,0), (18557039,13759218969739,1), (18578819,4699642894189,0), (18711000,5644729633028,1), (19027019,8763007074064,1), 
  (19259100,4159264902278,1), (20173979,1603891260214,1), (22809539,7996640272864,0), (22944600,8182960202903,0), (23279519,3000428377189,0), (23295600,7231677370403,0), 
  (23795100,5877928724153,1), (24073319,1924747020439,0), (24130019,1847912637814,0), (24664500,3521674323653,0), (25106879,8931465013714,0), (25515000,1216642844903,0), 
  (26063100,13743343156028,0), (26365500,12923776408028,1), (26913600,11438311677278,0), (27934319,6034134802939,1), (28066500,8313713450528,1), (28325819,10174333365439,1), 
  (28508879,4321402056214,0), (29529479,2938383168964,1), (30950100,498559103528,0), (31144439,10714151068864,1), (31449600,13156975499153,1), (31800600,12205692666653,0), 
  (32761379,12570988401214,1), (33169500,8495689619903,0), (34870500,3885626662403,1), (36269100,95130452903,1), (37422000,10982697268028,0), (37864379,5655893964964,0), 
  (39954600,4118825753528,1), (40305600,3167542921028,0), (40670039,11818139829739,1), (40691819,2758563754189,0), (40805100,1813794274778,0), (41140019,6821927934064,0), 
  (42286979,13674977162089,1), (42525000,11164673437403,1), (43375500,8859641958653,1), (44226000,6554610479903,0), (44922539,6055561132864,0), (45076500,4249579001153,0), 
  (45602939,5133548541364,0), (45794819,9855634359814,1), (45927000,1944547522403,1), (46248419,9240959298814,0), (46539479,7912398465214,1), (47219879,6990385873714,0), 
  (49650419,4630896341314,1), (50025539,13152631738489,1), (50228100,4299839086028,1), (50438819,8233254225439,0), (50495519,8156419842814,0), (50621879,2380322916214,1), 
  (51030000,2126523691778,0), (51642479,997304028964,0), (51880500,13833657254903,0), (52731000,11528625776153,0), (53257439,8773071928864,1), (53279100,10043161045403,1), 
  (53902919,12880482686314,0), (55150319,11190126268564,1), (55282500,4613531339903,1), (55541819,1318159789189,1), (56964600,54691304153,1), (57315600,13115573513528,1), 
  (57815100,11761824867278,0), (58733100,9273854382278,0), (59516100,7151761909778,0), (60385500,4795507509278,1), (61007400,12451472826278,0), (61236000,2490476030528,1), 
  (62086500,185444551778,1), (63787500,9587546636153,1), (64229879,11964401169964,0), (67035539,4114481992864,1), (67811400,8023386038153,1), (67907819,7914555219814,0), 
  (68299319,12054753782314,0), (68356019,11977919399689,0), (68890500,9769522805528,0), (69332879,5049306733714,0), (69512400,3413323080653,1), (69741000,7464491326778,1), 
  (70591500,5159459848028,1), (72292500,549396890528,1), (72551819,6292175085439,0), (73402319,5139659346064,1), (75743100,5209719932903,1), (76593600,2904688454153,0), 
  (77166900,10692369855653,0), (77263319,9249047128564,1), (77654819,13389245691064,0), (78867900,6082306898153,1), (79718400,3777275419403,0), (80473439,13929063394489,1), 
  (80797500,5523412186778,1), (82090379,1773735684964,1), (84896039,7935981549739,1), (85031100,8061642756653,1), (85098600,7878703750403,1), (85371419,12273895455064,0), 
  (85881600,5756611277903,1), (86221919,11121379715689,1), (86342879,10023322029964,0), (86522400,13361353673153,1), (87372900,11056322194403,1), (89148539,2173402852864,0), 
  (89302500,10497427483028,1), (90020819,5973476079814,0), (90469019,10036840259689,0), (90474419,5358801018814,1), (91615979,2877724445839,0), (93536100,13035658052903,0), 
  (93603600,12852719046653,1), (94081439,9500976606364,1), (94176900,6628235406278,1), (94251539,9270473458489,0), (94273319,210897382939,0), (94664819,4351095945439,1), 
  (95027400,4323203927528,0), (95123819,13070546685439,0), (95868479,11127310790839,0), (96548879,10205298199339,0), (97578900,11420274533153,0), (97807500,1459277737403,1), 
  (98504039,3507894761614,0), (99184439,2585882170114,1), (99376319,7307967988564,1), (99824519,11371332168439,1), (100971479,4212216354589,0), (102041100,3997508307278,0), 
  (102108600,3814569301028,0), (102681900,11602250702528,1), (102891600,1692476828528,1), (103532400,9297219223778,1), (103607039,10604965367239,1), (104077019,5608753471564,0), 
  (104382900,6992187745028,1), (104611500,11043355991153,1), (106838939,6225405557614,1), (107484419,10332816315064,1), (108334919,9180300575689,1), (111186900,2564100956903,1), 
  (111396600,6666492124778,0), (111464100,6483553118528,0), (111941939,13322476163239,0), (112037400,259069478153,1), (112133819,4032396939814,0), (112587419,3417721878814,0), 
  (112887900,11966203041278,1), (113558879,1167148453714,1), (113728979,936645305839,0), (114588900,7356140083778,1), (115439400,5051108605028,0), (116194439,7559897466364,1), 
  (117044939,6407381726989,0), (117628319,1257501066064,1), (117981479,9186231650839,1), (118661879,8264219059339,1), (118831979,8033715911464,1), (120819600,9152536936028,1), 
  (121297439,644803030114,1), (121467539,414299882239,0), (121489319,5366888848564,1), (121937519,9430253028439,0), (122243400,623021816903,1), (123084479,2271137214589,1), 
  (123093900,12330155380028,0), (123944400,10025123901278,0), (124699439,10046905114489,1), (125720039,8663886227239,0), (126592319,12463959454189,1), (129324600,114387190403,1), 
  (129897900,7902068591903,0), (130175100,11821520753528,0), (130447919,7239221435689,0), (130458600,11053176927278,1), (130748400,5597037113153,0), (133299900,12694107718778,1), 
  (134054939,11381397023239,0), (134695019,6154681979689,1), (134700419,1476642738814,0), (134927100,12954779755403,1), (135671879,13238234355589,0), (135841979,13007731207714,0), 
  (136522379,12085718616214,0), (137829600,5088402486653,0), (138680100,2783371007903,1), (138963600,2015027181653,0), (139349819,9188388405439,0), (139530600,478339529153,1), 
  (139741319,13328586967939,1), (139814100,13722160744778,1), (140954400,5960989451903,0), (144050519,7489173888439,0), (144282600,1611598531028,0), (146907900,3837934142528,0), 
  (147468600,6989042477903,0), (147833039,6722807087239,0), (148303019,1726595191564,1), (148319100,4684010999153,0), (148608900,13240036226903,0), (149096819,650913834814,0), 
  (149459400,10935004748153,0), (150309900,8629973269403,1), (151937100,8890645306028,1), (152957819,4760301617314,1), (153349319,8900500179814,0), (153406019,8823665797189,1), 
  (153532379,3047568870589,0), (156540600,10426370121653,0), (156824100,9658026295403,0), (157954979,11066652067714,0), (158635379,10144639476214,0), (161270939,2525223446989,1), 
  (161854319,11387507827939,0), (161916419,6632634204439,1), (162143100,9254597644778,1), (162445500,8435030896778,1), (164768400,11480933256278,0), (165045600,1388220376028,0), 
  (165329100,619876549778,0), (165523439,10774809791989,0), (165618900,9175901777528,1), (165715319,1484730568564,0), (166469400,6870870298778,0), (167310479,12401143976464,0), 
  (167990879,11479131384964,0), (169797600,2521479377903,1), (170416019,13797681093439,1), (170950500,13409046193028,1), (171209819,12721999736689,1), (172413479,5486049540214,0), 
  (174123900,137752031903,0), (175462319,6959421039814,0), (175519019,6882586657189,1), (175645379,1106489730589,1), (175824900,9539854116278,0), (177754500,8980959404903,1), 
  (178280939,7499238743239,0), (178302600,7495494674153,0), (179153100,5190463195403,0), (179776919,10454133761314,0), (180003600,2885431716653,1), (180173819,9916293082939,1), 
  (180565319,44326603564,0), (180748379,8203560336214,0), (182055600,11336250968528,1), (182339100,10567907142278,1), (183383939,584144306989,1), (183575819,5306230125439,0), 
  (183967319,9446428687939,0), (184329900,501704370653,0), (184539600,4604095538528,1), (185000879,2440981639339,0), (186807600,12469509970403,1), (187636439,8833730651989,0), 
  (187658100,10164478491653,0), (188486939,7681214912614,0), (188508600,7859447012903,1), (188811000,7039880264903,0), (189423479,10460064836464,1), (190103879,9538052244964,0), 
  (191694600,13236890959778,0), (192059039,2840648807239,0), (192545100,10931859481028,0), (192739439,1918636215739,1), (193044600,9578110834778,1), (193322819,10780920596689,1), 
  (194356379,3775473548089,1), (194526479,3544970400214,1), (195615000,2611793476778,1), (196163100,1126328746028,1), (196465500,306761998028,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 1696693063297, [
  (952679,24393998774261,1), (1530900,17637805500547,0), (3061800,8357020862422,0), (15615180,23053416301147,0), (26025300,20476633742797,0), (42593159,19240433657561,1), 
  (45654959,9959649019436,1), (49941479,2010929941136,0), (59705100,18074548307047,0), (61236000,8793763668922,0), (68312279,21991913338511,1), (71680259,19349619359186,0), 
  (73789380,23490159107647,1), (82090379,18061228080011,0), (83927459,7448377882061,0), (86989259,23389490319311,0), (94337579,6159986602886,0), (96446700,22332790670422,0), 
  (97399379,22101099040136,1), (105938280,5146961234647,0), (107469180,21088073671897,0), (109000080,11807289033772,0), (109952759,16838348221811,0), (113014559,7557563583686,1), 
  (120362879,15549956942636,1), (123424679,6269172304511,0), (124002900,6610049636422,0), (125533800,22551162073672,1), (126486479,22210284741761,1), (138087180,12025660437022,0), 
  (139618080,2744875798897,0), (142679880,9405203598022,1), (149449979,15659142644261,1), (152511779,6378358006136,1), (160744500,10868291999797,0), (162275400,1587507361672,1), 
  (163806300,17528619798922,1), (164758979,19699013604386,1), (174828780,16283902800397,1), (176359680,7003118162272,1), (178537079,15768328345886,1), (180374159,5155478147936,1), 
  (195955200,24407319001297,1), (203337659,23826233125811,0), (206399459,14545448487686,0), (209461259,5264663849561,0), (213747779,22537841846636,0), (216809579,13257057208511,0), 
  (218918700,11305034806297,1), (220449600,2024250168172,1), (232424759,23935418827436,1), (233002980,16720645606897,0), (235486559,14654634189311,0), (242834879,22647027548261,0), 
  (245896679,13366242910136,0), (247733759,2753392712186,0), (251067600,18183734008672,0), (252598500,8902949370547,0), (255660300,15563277169672,0), (258143879,1465001433011,1), 
  (261205679,17406113870261,1), (265151880,23599344809272,1), (268213680,5037775533022,0), (276820859,2862578413811,0), (279882659,18803690851061,1), (283216500,25062433211047,0), 
  (284747400,15781648572922,1), (286278300,6500863934797,1), (287809200,22441976372047,1), (290292779,17515299571886,0), (290871000,3880407095797,1), (298831680,21197259373522,1), 
  (299784359,21533333391686,1), (300362580,11916474735397,1), (301893480,2635690097272,1), (302846159,12252548753561,1), (304955280,9296017896397,0), (310194479,20244942112511,0), 
  (316318079,1683372836261,1), (323019900,10759106298172,1), (335573280,233604661522,1), (337104180,16174717098772,1), (342343379,11073343176011,0), (344180459,460492978061,0), 
  (351528779,8452886337011,1), (353637900,1696693063297,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 9411997375012, [
  (534719,15386282376581,1), (1020719,14313489530456,0), (1530900,131212736887,0), (1657379,6098218691681,0), (2410560,24664373338837,1), (3061800,16072325174137,1), 
  (3941460,15383588700712,1), (4082519,5032704892331,1), (5472360,6102804062587,1), (7003260,22043916499837,1), (8471099,7704115058756,0), (17656380,1579743045112,1), 
  (22249080,24181183281487,1), (23498219,8835140279081,1), (27046019,23703459870206,0), (30107819,14422675232081,1), (30744479,6207404393306,0), (33169619,5141890593956,0), 
  (37621260,12981503264962,0), (39152160,3700718626837,1), (49805280,8458442247487,0), (49805399,21133956358631,1), (52828200,25042883771137,0), (52867080,15118770046612,1), 
  (55928880,21779097845737,1), (56133119,23812645571831,0), (56769779,15597374733056,1), (59194919,14531860933706,1), (59705100,567955543387,1), (65955179,12976917894056,0), 
  (67894319,12984196940831,1), (71442119,2630619456581,0), (81954299,11962357422131,1), (86508000,22640798335387,1), (86546880,12716684610862,1), (88038900,13360013697262,1), 
  (88077780,3435899972737,1), (91854000,7446654745762,1), (91980479,22366888233806,0), (93384900,23387767183012,0), (93919619,22374167280581,0), (94915800,14106982544887,0), 
  (96981419,13093382642456,1), (97467419,12020589796331,1), (100043219,3812598004331,0), (107979599,21352327761881,0), (117126000,13578385100512,0), (119944919,6542240544956,0), 
  (120187800,20238712899637,1), (121718700,10957928261512,1), (123006719,22483352982206,0), (123249600,1677143623387,1), (124129379,13195289297306,0), (126068519,13202568344081,1), 
  (127064700,20985681747262,0), (132537060,17676488434837,1), (134067960,8395703796712,0), (149313899,9560271986381,0), (150805800,11176299664762,0), (152093819,22592538683831,1), 
  (152336700,1895515026637,0), (152579819,21519745837706,0), (153867600,17836627463887,0), (160744500,18583596311512,1), (161624160,17894859838087,1), (162275400,9302811673387,1), 
  (162401879,10684018159931,1), (163155060,8614075199962,0), (163806300,22027035262,0), (164341019,10691297206706,0), (165463679,1403233521806,0), (166216860,15274402999087,1), 
  (167888819,337719722456,0), (168525479,17344345959056,0), (169215599,12289914527006,1), (169278660,21934730798212,0), (187304519,4140155109206,0), (187547400,15434542028137,0), 
  (187586399,7049000849006,0), (188427179,20073988499681,1), (191488979,10793203861556,0), (193428119,10800482908331,0), (193914119,9727690062206,1), (194550779,1512419223431,1), 
  (195955200,6900726237637,0), (198365760,22153102201462,0), (201364499,3118315590506,1), (212041800,18273370270387,0), (213611699,16438971188756,1), (215142480,15009584344987,0), 
  (216673380,5728799706862,1), (219453419,20190453248081,1), (220449600,9739554479887,1), (223001219,9836875763831,0), (239636999,607044453131,1), (244229580,15227955748237,0), 
  (245760480,5947171110112,0), (245760599,7267372252256,0), (247252500,6590500196512,0), (249026519,19226846103581,0), (250353180,3326714271112,1), (252598500,16618253682262,0), 
  (254129400,7337469044137,0), (255660300,23278581481387,0), (258070860,13309060369837,0), (258848579,8391118425806,0), (261273719,7325604626456,0), (264335519,23266717063706,0), 
  (276339600,6808871599762,0), (279401400,13469199398887,0), (280971180,19486198111612,1), (281812079,1839976328306,0), (283751219,1847255375081,0), (284747400,23496952884637,0), 
  (286813019,17788367812331,0), (287935679,8500304127431,1), (289340100,20876496045637,1), (290871000,11595711407512,0), (291750660,10906974934087,0), (293281560,1626190295962,1), 
  (293422619,23375902765331,1), (309776519,11237225714831,0), (310019400,4406786164012,0), (310058399,14146071454631,1), (311550300,20347898601262,0), (313120199,4865286816506,0), 
  (313324319,883648230581,1), (314612100,1786329325012,1), (315900119,17897553513956,0), (316181880,7803328037737,1), (316386119,16824760667831,0), (318427200,21094867448887,0), 
  (319447919,7543976029706,1), (321489000,2533298172637,1), (325430460,8504889498337,1), (326208179,5989032990056,0), (333021899,7594929357131,0), (336083699,23536041794381,1), 
  (339145380,19922940918112,0), (339145499,14255257156256,0), (340676280,10642156279987,0), (341925419,2065626778331,0), (345230100,17945813165512,0), (345473219,16933946369456,0), 
  (348291900,24606140964637,0), (351110819,24667067014706,1), (352233479,15379003329806,0), (353637900,9411997375012,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 19418768719582, [
  (3061800,857199443332,0), (4592700,16798311880582,0), (15383639,24996726955316,1), (15615180,15553594882057,0), (20282519,5103092119241,0), (24569039,22376270116316,0), 
  (36741600,23677011082957,0), (43246019,23773847097116,0), (56717939,13204671179816,0), (59705100,10574726887957,1), (69271319,7941920361491,1), (72333119,23883032798741,0), 
  (75320280,6709553050432,0), (79681439,6653529082316,0), (82743239,22594641519566,0), (84580319,11981791321616,0), (91854000,17453426090332,0), (94990439,10693400042441,1), 
  (98052239,1412615404316,1), (105938280,22869036890932,0), (110530980,20248580051932,1), (110605619,21371761661366,0), (121015739,20083370382191,0), (127139339,1521801105941,0), 
  (128595600,21711668453707,0), (130126500,12430883815582,1), (131657400,3150099177457,0), (136630919,5539834925741,0), (139618080,20466951455182,0), (141148980,11186166817057,1), 
  (142679880,1905382178932,1), (142754519,12200162724866,0), (150102839,20192556083816,0), (159213600,12649255218832,0), (160744500,3368470580707,1), (165337200,748013741707,1), 
  (168779819,21590133064616,1), (173297880,18064866019432,1), (174828780,8784081381307,1), (176128139,4360629348191,0), (177890580,15444409180432,0), (191437139,8400500308316,0), 
  (194498939,24341612745566,1), (195955200,16907497582207,1), (203990519,3137749489991,0), (207052319,19078861927241,0), (210039480,22323108382807,0), (214400639,1849358210816,0), 
  (220449600,19746325824457,0), (220524239,8509686009941,1), (233077619,3246935191616,1), (252598500,1403127951457,1), (254129400,17344240388707,1), (255660300,8063455750582,1), 
  (258796739,5998414872566,1), (268213680,22759851189307,0), (272574839,2067729614066,1), (274411919,16676776491491,1), (277473719,7395991853366,0), (287809200,14942154952957,1), 
  (289340100,5661370314832,1), (290945639,22048713011441,1), (300362580,4416653316307,0), (303499019,16785962193116,0), (304955280,1796196477307,0), (306560819,7505177554991,0), 
  (310847339,24778355552066,0), (313909139,15497570913941,0), (319958100,21820854155332,0), (326081700,9919612678207,1), (335573280,17955680317807,0), (338635080,24616008116932,1), 
  (342996239,15606756615566,1), (353637900,19418768719582,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 3323605789883, [
  (393660,16201279398683,0), (1777140,37067071370708,0), (3382679,34398726126454,1), (4014360,16319130632183,0), (5035079,2263467721204,0), (5545379,5939386342579,1), 
  (5764079,37540847984329,1), (11037179,5464515195829,1), (12689579,15365751916204,0), (13418579,8606637053704,1), (15702660,26573921053058,1), (15751260,17265406712933,0), 
  (17086140,5403217899458,0), (18691679,18566799390829,1), (20344079,28468036111204,1), (20854379,32143954732579,1), (21073079,21708921248704,0), (23357160,10741994317433,1), 
  (26346179,31669083585829,0), (36163379,16312027996954,1), (36382079,5876994513079,1), (38666160,21114635971808,0), (42286860,21232487205308,0), (43817879,29414312191954,1), 
  (44036579,18979278708079,0), (46369260,38010690021683,1), (49235040,6167517810833,0), (49309679,28939441045204,0), (53975160,31487277626183,1), (56964179,5230114579,1), 
  (59126879,13582385456329,0), (61678260,6346836550433,1), (64618679,13107514309579,1), (65250360,15773202124058,0), (66271079,23008751029954,1), (69284160,41859919280558,0), 
  (70421400,9001262274383,1), (74654579,29351920362454,0), (78075900,35205830664383,1), (82090379,10852742915704,0), (87507540,11080874383958,1), (88213860,10313917042808,1), 
  (89963579,13519993626829,1), (93384900,3541977193133,1), (99508500,7691033854883,0), (102816540,21453516038333,1), (102891179,36582440158954,1), (103522860,20686558697183,0), 
  (105272579,39724562016829,1), (107046360,39421438610933,0), (108693900,13914618847508,0), (110471040,5621589302708,1), (110545679,7648229228329,1), (112198079,17549465948704,1), 
  (112708379,21225384570079,1), (114817500,18063675509258,1), (116348400,40119187237508,1), (118125540,31826157692708,0), (118200179,20750513423329,0), (118831860,31059200351558,1), 
  (120581579,23892635281204,1), (124002900,24287260501883,1), (125854679,33852797618329,0), (127507079,1717539213079,1), (130126500,28436317163633,1), (131657400,8455333766258,1), 
  (133434540,162304221458,0), (135890579,8060708545579,0), (137664360,18130226794058,1), (138223260,16173549696683,0), (139558140,4311360883208,0), (142816079,27922107603079,0), 
  (145435500,38808958818008,0), (148818179,31123155077704,0), (150980879,2663815293829,0), (151199579,34265276935579,1), (153532260,26546191351058,1), (154867140,14684002537583,0), 
  (160744500,7145105346758,0), (162275400,29200617075008,1), (165779579,25192465062454,0), (166289879,28868383683829,1), (166508579,18433350199954,0), (168399000,33349673736758,1), 
  (168841260,36918833005433,0), (171707040,5075660794583,1), (171781679,28393512537079,0), (173944379,41970667878829,0), (174163079,31535634394954,0), (176053500,17517747001133,1), 
  (177584400,39573258729383,0), (185485140,35429285846333,1), (188743079,22462822521829,1), (189253379,26138741143204,1), (189472079,15703707659329,1), (191245860,33416225021558,1), 
  (193139640,19597359110708,1), (198900360,17584298285933,0), (199017000,12058461919883,0), (199459260,15627621188558,0), (200794140,3765432375083,1), (202399679,38766154191454,1), 
  (204781079,41908276049329,1), (206554860,1752371550308,0), (212435579,12974065118704,1), (214209360,27956939940308,0), (219361079,32835464176204,1), (219871379,36511382797579,1), 
  (221980500,6599176838633,0), (227015579,3901253245579,0), (227525879,7577171866954,0), (229518360,38329581594683,1), (229635000,32803745228633,0), (231412140,24510715683833,1), 
  (234670079,17003537440579,1), (235180379,20679456061954,1), (235399079,10244422578079,0), (237289500,16971818493008,1), (237683160,29849492101808,0), (240672179,20204584915204,0), 
  (242324579,30105821635579,0), (242834879,33781740256954,0), (243053579,23346706773079,1), (244944000,1139891757383,0), (249979079,1171610704954,1), (250708079,36448990968079,1), 
  (252992160,40222133756183,1), (255981179,4372658179579,0), (256612860,40339984989683,0), (258143879,17949813521329,0), (258362579,7514780037454,0), (263635679,17474942374579,0), 
  (265288079,27376179094954,1), (266017079,20617064232454,1), (267907500,37717101801758,0), (269684640,29424072256958,1), (271290179,30577226569579,0), (271921860,8676131518433,0), 
  (273452879,2117886785704,0), (273671579,33719348427454,0), (277339140,13592145521333,0), (281107379,15220170980704,1), (283216500,6053248330508,1), (286599179,14745299833954,1), 
  (287230860,19048773172808,1), (288761879,28322455175704,0), (288980579,17887421691829,1), (292648140,23964787175708,1), (295906079,37748820749329,1), (298525500,16425889984883,1), 
  (302539860,29421414827183,1), (304070879,12490528440079,0), (310194360,13589488091558,0), (315365400,6817548241883,0), (317142540,40561013822708,1), (317217179,25117941488329,1), 
  (319379879,38695096830079,1), (321882660,23844278512433,1), (321931260,14535764172308,0), (324871679,38220225683329,0), (326524079,6084967278079,0), (327253079,41362347541204,0), 
  (329537160,8012351776808,1), (330674400,17190189896258,1), (332526179,9286014752704,0), (340180679,22388298947704,0), (340812360,34334771400308,0), (341833079,32289535668079,0), 
  (342343379,35965454289454,1), (344335860,11033156188433,1), (344846160,18384993431183,1), (345983400,27562831550633,0), (347760540,19269802005833,1), (349997879,7031243358829,0), 
  (356121360,2670917929058,0), (357652379,20133527553829,1), (357871079,9698494069954,0), (359644860,21405797842808,0), (361292400,37935473205008,1), (363069540,29642443660208,0), 
  (365306879,33235811748829,0), (367858260,3617194009808,0), (368946900,22103546469383,0), (371430360,13043559583433,1), (372451079,625682196829,0), (374953860,31778439497183,0), 
  (375464160,39130276739933,1), (375512760,29821762399808,0), (378453179,3826729671454,1), (379084860,39248127973433,1), (383167260,13989835664183,1), (384255900,32476188123758,0), 
  (386739360,23416201237808,0), (388270379,30506169208204,0), (390262860,114586025933,1), (398476260,24362477318558,0), (399564900,812334652508,0), (401342040,34555800233333,1), 
  (403798079,4239208988704,1), (406130760,8530550582933,1), (407465640,38704856895083,1), (409071179,14199371325829,0), (409702860,17956916156558,1), (410723579,24100608046204,1), 
  (411233879,27776526667579,0), (416725679,27301655520829,0), (418888379,40878810862579,1), (420880860,20859869334683,0), (420997500,15334032968633,1), (424305540,29096515152083,1), 
  (424380179,40403939715829,0), (426542879,11944599931954,1), (428535360,5027942599058,1), (429094260,3071265501683,1), (430182900,21557617961258,0), (431960040,13264588416458,0), 
  (433687079,21370965505579,0), (434416079,14611850643079,0), (436306500,25706674623008,1), (436748760,29275833891683,1), (437837400,5725691225633,0), (438083640,17413645078208,0), 
  (441341579,34473249700579,1), (441851879,38149168321954,0), (443844360,15400584253433,0), (444403260,13443907156058,0), (445491900,31930259615633,0), (448996079,5539038769954,0), 
  (449725079,40816419033079,0), (451498860,41605152643433,0), (454923540,7805303335208,0), (454998179,8740086244579,0), (457160879,22317241586329,1), (457379579,11882208102454,0), 
  (459153360,25773225907808,1), (461047140,11954359996958,0), (464305079,31743607159954,0), (466807860,9941299172183,1), (470232540,18177944989583,1), (470307179,34944654634579,1), 
  (472469879,6485314850704,1), (474579000,30620031196133,0), (477961679,6010443703954,1), (479614079,15911680424329,1), (482116860,20313940826558,1), (484010640,6495074915708,0), 
  (485541540,28550586643958,0), (487778879,32689883240704,0), (490281660,11833851333683,0), (491665140,32699643305708,0), (493270679,32215012093954,1), (495433379,3755672310079,1), 
  (497425860,30686582480933,1), (499319640,16867716570083,0), (503087879,16857956505079,1), (505197000,9328819379258,1), (506974140,1035789834458,1), (508579679,16383085358329,0), 
  (510232079,26284322078704,0), (510742379,29960240700079,0), (517886579,39386606273704,1), (520899660,32579134642433,1), (524520360,32696985875933,0), (526270079,3693280480579,1), 
  (528043860,9395370664058,0), (528160500,3869534298008,0), (531543179,13653442817704,0), (533195579,23554679538079,0), (536208660,915281171183,1), (539197679,26755727012704,1), 
  (540850079,36656963733079,0), (541360379,40332882354454,0), (541579079,29897848870579,1), (543469500,14242175952383,0), (545246640,5949146407583,1), (548504579,7722752802454,0), 
  (551124000,40446744342383,0), (552901140,32153714797583,1), (555138360,11405774059058,0), (556669379,24500955618829,0), (556888079,14065922134954,0), (560555640,16321788061958,0), 
  (562161179,24026084472079,1), (563813579,33927321192454,1), (566433000,8782890871133,1), (566826660,21660564479933,1), (571468079,4993110261829,0), (571978379,8669028883204,0), 
  (572197079,40270490524954,0), (574481160,5828637744308,0), (578101860,5946488977808,0), (579122579,18095394456829,0), (579632879,21771313078204,1), (585756360,32151057367808,0), 
  (587287379,34873597273204,1), (587506079,24438563789329,0), (589396500,3323605789883,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 7750666358416, [
  (284040,4917754378441,1), (2880360,6194878984891,0), (3382679,48280283091608,1), (5103000,27502079819041,0), (9544079,8694607760483,1), (14647079,46055715149858,1), 
  (20230679,29405199315983,1), (23632679,17665403363483,0), (27714960,54677063350891,0), (29480760,47725351487641,0), (29956079,48197434681733,0), (37402679,40823926202858,0), 
  (37920960,39209088954016,1), (43817879,2980082030108,1), (44044679,2197428966608,0), (48807360,19045196176141,0), (57814679,25355951805983,0), (59126879,5121801561983,0), 
  (64229879,42482908951358,1), (64618679,1876359900983,0), (70705440,13627413808066,1), (80510760,25356280821391,1), (81466679,37972077443483,1), (89355960,19280143186516,0), 
  (90716760,9888306424516,1), (101878679,22504103046608,1), (102060000,17983326344041,0), (102344040,15150414364066,0), (103741679,31781110401608,0), (104940360,16427538970516,0), 
  (105280679,10764307094108,0), (111604079,41296338412358,1), (112266000,2515351947166,1), (112550040,54653241285316,1), (115146360,959564573641,1), (116707079,23686644483608,1), 
  (125465879,51049787078858,1), (126554400,13842668582416,1), (126838440,11009756602441,1), (130568879,33440093150108,0), (130957679,47804345417858,0), (136643760,22738623615766,0), 
  (139980960,49441748939641,1), (145488960,16662485980891,0), (145877879,35581812681983,0), (147805679,28929261642233,1), (151369679,32336371020983,0), (166176360,33561295225516,1), 
  (168217679,13461287245358,1), (168399000,54868496059666,0), (172765440,23860073793691,0), (183046079,14643828682358,1), (191010960,27072678273391,1), (192031679,41224318214108,1), 
  (192776760,20120966410141,1), (197296679,38761529616608,0), (198355079,16785548214233,1), (210904679,46773147124733,0), (212103360,46411612416766,0), (212216879,26538996880733,1), 
  (214326000,12748011932791,1), (224532000,52250838854041,0), (227525879,28680716412608,0), (228898440,21242416588066,0), (228973079,21068987277983,1), (229453679,22028165372858,0), 
  (237958679,47649476809733,1), (238703760,32971283601391,0), (238820400,8607354171166,0), (244282079,23210706809858,1), (248909760,17503309204516,0), (249865679,6560190975983,0), 
  (251728679,15837198330983,0), (254968679,43921298365358,1), (258143879,32964155476358,0), (264694079,7742732412983,1), (265356000,45349742584666,0), (272140679,369223934108,1), 
  (275562000,29881768187791,1), (278555879,17496181079483,0), (278944679,31860433347233,1), (279928440,53844147239941,1), (284747400,21457671362416,0), (293070960,37305338259016,0), 
  (294953400,5989696965541,1), (295792679,12985349571608,0), (299356679,16392458950358,1), (305042760,14885651998891,1), (308784960,44028902221516,1), (310621079,14167891008608,0), 
  (311567040,396346477816,1), (316204679,52488176492858,1), (321773040,39899173399066,1), (325930079,16309610540483,1), (331033079,53670717929858,0), (345283679,22817617545983,1), 
  (354711960,1908418094641,1), (356072760,47487382650766,1), (359409960,19219706656516,1), (360203879,10595084810108,0), (365306879,47956192199483,0), (367700040,52749490590316,0), 
  (376960079,5125075207358,0), (377622000,40114428173416,0), (377906040,37281516193441,1), (380502360,38558640799891,0), (385945679,31705564739108,0), (391910400,51441744808666,0), 
  (392194440,48608832828691,1), (392269079,7266794739233,1), (401999760,5366898523891,1), (402116400,35973770411791,0), (406130879,17020243405733,0), (406357679,16237590342233,1), 
  (415947960,19042174349641,0), (418730040,30380419924066,0), (421050960,38793587810266,0), (428936040,14912445527191,0), (431532360,16189570133641,0), (434039040,34663858987816,1), 
  (441851879,3693988540733,0), (448043400,48824087603041,0), (448882679,34402544890358,0), (452284679,22662748937858,1), (452446679,37809654269108,0), (456366960,9700953181516,0), 
  (458249400,33356113206166,0), (458608079,53194780256108,0), (461874960,31892491540891,1), (472080960,16424517144016,1), (474863040,27762762718441,0), (484123079,20117111930483,0), 
  (486466679,30353297380358,0), (489888000,34879113762166,0), (504176400,46206430397416,1), (504460440,43373518417441,0), (508190879,49621974057608,0), (512499960,7083295975891,1), 
  (513682679,46376532396608,0), (514265760,131584112641,1), (518007960,29274834335266,0), (518785679,28766838467858,0), (530712000,27978017492791,0), (533592360,26422230119266,1), 
  (540918000,12510043095916,0), (541202040,9677131115941,0), (545359079,28683990057983,0), (552805679,21310481579108,1), (554117879,1076331335108,1), (554344679,293678271608,1), 
  (559220879,38437438724483,1), (565295760,32733314764516,0), (565771079,13216015661108,0), (573217679,5842507182233,1), (574529879,40579158256358,1), (579632879,22969464327608,0), 
  (580021679,37333716595358,1), (586845000,25360360287166,1), (587129040,22527448307191,1), (589725360,23804572913641,1), (594941879,25111183859483,1), (600271679,6718836867233,1), 
  (601417440,33854764942441,1), (611623440,18386790545566,0), (611698079,19641174256733,0), (617281679,2990658422858,0), (620683679,46221663788483,1), (624765960,1847981564641,0), 
  (630273960,24039519924016,0), (640755360,1435502247391,0), (643262040,19909791101566,1), (650961360,40938329168641,0), (656177879,33678061986983,1), (661280879,16068368058233,1), 
  (666772679,12822926397233,0), (667472400,18602045319916,0), (672934079,28208052384233,1), (678037079,10598358455483,0), (680898960,54201125677141,0), (681303960,1670449257766,1), 
  (687022679,37178847987233,0), (694292040,52511521753441,0), (698449079,50101185376733,1), (699111000,20125045875916,0), (713683440,28619450531191,0), (713758079,52242904908608,1), 
  (721204679,44869396429733,1), (721722960,47300029407766,1), (722516879,24635246185733,0), (740219040,10391037626566,1), (742928879,9167271788858,0), (744856679,2514720749108,0), 
  (748258679,45745726114733,1), (750141000,52726776527791,0), (760347000,37258802130916,0), (764713440,6250379864941,0), (764788079,41058369575483,1), (768670679,30277751717858,0), 
  (770371679,24407853741608,1), (773546879,13450710852608,1), (773773679,12668057789108,0), (779738400,13366730908666,0), (780097079,43200089107358,1), (784724760,2511272481391,0), 
  (788061960,29214397805266,1), (788855879,15592430384483,1), (809267879,124455987608,0), (820562400,6465634639291,1), (820846440,3632722659316,1), (826024079,49625247702983,1), 
  (830768400,45968461560541,0), (833988960,42064714996516,0), (849978360,41652235679266,0), (860686679,3304172922233,1), (861745079,36298992837983,0), (862691040,44658550136566,0), 
  (874294679,11315790430358,0), (875606879,46052441504483,0), (876695400,3847977433666,0), (880709879,28442747575733,1), (886784760,12743932467016,0), (890121960,39447057790891,1), 
  (890526960,41887182689641,1), (896018879,30584467107608,1), (900732960,26419208292766,0), (901348679,12192120115358,1), (903515040,37757453867191,1), (908334000,5370977989666,0), 
  (915118679,35350642954733,1), (918540000,44873804910916,1), (921533879,52477600100108,0), (928084079,27256177036733,0), (932828400,1230320228041,1), (933112440,53368209566191,0), 
  (941151960,17077987124641,1), (942917760,10126275261391,0), (946659960,39269525484016,1), (956865960,23801551087141,1), (957254879,39151345235108,0), (959182679,32498794195358,1), 
  (959364000,37972708641541,0), (967849679,18296209645358,1), (972450360,20948946871141,0), (974673000,42256147705291,0), (979114079,16071641703608,0), (982996679,5291023845983,0), 
  (984142440,30999138899941,1), (988099679,42652131235358,1), (988961400,53583464340541,1), (993947760,42728005913266,0), (994423079,18213361235483,0), (997284960,14460329919016,0), 
  (1001869679,10839852756608,0), (1002792960,36651868278391,0), (1008284879,27966809901983,1), (1008673679,42331062169733,0), (1014835079,2745386838608,1), (1015497000,35355051435916,0), 
  (1015781040,32522139455941,0), (1018377360,33799264062391,1), (1022281679,50342679677858,0), (1023593879,30108529433858,0), (1025703000,19887077039041,0), (1029085679,26863087772858,0), 
  (1040275440,28381481694316,1), (1049335679,51219009362858,1), (1050080760,40110348707641,1), (1053417960,11842672713391,0), (1055659079,26780239362983,0), (1058925960,34034211072766,1), 
  (1061708040,45372456647191,1), (1063105679,19406730884108,1), (1069520879,36533688029483,0), (1069747679,35751034965983,0), (1081836000,17269419833416,0), (1084829879,38675407561358,0), 
  (1088620679,41299863876608,1), (1089932879,21065713632608,1), (1095424679,17820271971608,0), (1096124400,28596736468666,1), (1096408440,25763824488691,0), (1099344960,24692989904641,1), 
  (1109550960,9225015507766,0), (1109955960,11665140406516,1), (1110344879,5597739235733,0), (1115058960,31416553867141,0), (1115836679,2352297574733,0), (1122944040,7535411584066,1), 
  (1125540360,8812536190516,0), (1127101079,127729632983,0), (1132684679,38448015117233,1), (1136086679,26708219164733,0), (1142051400,41447053659916,1), (1142410079,2269449164858,1), 
  (1147513079,39630556554233,1), (1149856679,49866742004108,1), (1150374960,2323919238391,1), (1152257400,25979079263041,1), (1156271879,12022897831358,0), (1156660679,26387150099108,0), 
  (1160580960,41826746159641,0), (1166088960,9047483200891,0), (1171580879,14164617363233,0), (1176683879,51525724752608,0), (1178793000,7750666358416,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 14716813314829, [
  (417960,27491887026229,0), (758160,54509282306104,0), (952560,58604612670229,0), (1292879,31320018619202,1), (1535879,23954316525452,0), (1701000,70401521143579,1), 
  (1973160,60254529939229,1), (2993879,59162372533577,0), (3162240,70747218095179,1), (3236879,51796670439827,0), (3402000,46683960401704,0), (3674160,36536969197354,1), 
  (4160160,7074160822354,0), (5375160,12819408455479,0), (6055560,66854199015229,1), (6395879,35444811791702,1), (6638879,28079109697952,1), (6804000,78651107488579,1), 
  (7756560,43136638273354,0), (8096879,63287165706077,1), (8505000,54933546746704,1), (8922960,67708620458104,0), (9263160,15323747167354,1), (10040879,4361548956077,0), 
  (10623960,43991059716229,0), (10886400,5848507993954,1), (11498879,39569604964202,0), (12587400,61533215822704,1), (12665160,47290894254229,0), (13199879,67411958878577,0), 
  (13880160,53036141887354,0), (14366160,23573333512354,0), (14900879,15852044222327,1), (16067160,79258041341104,0), (16844879,36328696042952,1), (17010000,15748011607954,0), 
  (17427960,28523085319354,1), (17690400,69782802167704,1), (18711000,71432719436704,1), (19391400,46065241425829,1), (19491840,17743625828554,0), (20246879,12611135301077,0), 
  (21092400,22347680683954,1), (21947879,40453489215452,0), (22113000,23997597952954,0), (22871160,63790066944229,0), (23648879,68295843129827,1), (24494400,54314827770829,0), 
  (25106879,24101630567327,1), (25349879,16735928473577,0), (26295840,2275651431679,1), (26807879,51943984481702,0), (28508879,384069825452,0), (28677240,32592881249554,0), 
  (28751879,72420636302327,0), (28917000,8529623556079,1), (29597400,62564414115829,1), (30209879,28226423739827,0), (30452879,20860721646077,0), (30890160,54067340180479,0), 
  (31570560,28699862169604,0), (31910879,56068777654202,1), (32153879,48703075560452,1), (32591160,30349779438604,1), (33099840,66209945605429,1), (33271560,4982301427729,0), 
  (33611879,4508862997952,1), (33854879,76545429474827,0), (34292160,6632218696729,0), (34437960,29554283612479,0), (34800840,42492384863554,1), (35312879,32351216912327,0), 
  (35481240,17124906852679,1), (36138960,5836722870604,0), (37013879,60193570826702,0), (37182240,72809614681429,1), (37256879,52827868732952,1), (38374560,13231887772729,0), 
  (38714879,8633656170452,1), (38883240,49092053939554,1), (38957879,1267954076702,1), (40658879,29110307991077,1), (41096160,70566512870479,1), (41241960,14086309215604,1), 
  (41776560,45199034859604,1), (42116879,64318363999202,1), (42359879,56952661905452,0), (42942960,69771017044354,0), (43817879,12758449342952,1), (44060879,5392747249202,0), 
  (45518879,40600803257327,1), (46344960,22335895560604,0), (46685160,49353290840479,1), (46707840,35273996811679,1), (46879560,53448621204604,1), (47219879,68443157171702,1), 
  (47388240,9906518800804,0), (47628000,65245529677954,1), (48386160,25635730098604,0), (48920879,16883242515452,1), (49329000,41527968936079,0), (49601160,31380977731729,0), 
  (49746960,54303042647479,1), (50087160,1918169356729,0), (50621879,44725596429827,0), (51030000,17810408194204,1), (51302160,7663416989854,0), (52322879,72567950344202,1), 
  (52731000,73495116022954,0), (53003160,63348124818604,1), (54023879,21008035687952,1), (54266879,13642333594202,0), (54432000,49777555281079,0), (54849960,62552628992479,0), 
  (55190160,10167755701729,0), (55724879,48850389602327,0), (55967879,41484687508577,0), (56133000,26059994539204,0), (56550960,38835068250604,0), (57425879,76692743516702,1), 
  (57834000,2342433797329,1), (58514400,56377224357079,1), (58592160,42134902788604,1), (59369879,17767126766702,0), (60215400,32659663615204,1), (61070879,45609480681077,1), 
  (61236000,34309580884204,1), (62528879,1415268118577,1), (62771879,73451834595452,1), (63717840,36305195104804,1), (64472879,21891919939202,1), (65318400,40909249960204,0), 
  (65930879,57099975947327,1), (66173879,49734273853577,0), (66339000,42559167229204,0), (67019400,17191689218329,0), (67119840,68272342191679,0), (67631879,5540061291077,1), 
  (67874879,77576627767952,1), (68040000,18841606487329,0), (68720400,72876397047079,1), (68798160,58634075478604,1), (68820840,44554781449804,0), (69332879,33382415205452,0), 
  (69575879,26016713111702,0), (71033879,61224769119827,1), (72394560,15294284358979,1), (72734879,9664854463577,1), (72903240,51154450525804,1), (72977879,2299152369827,1), 
  (74604240,27436889783929,1), (74678879,30141506284202,0), (75524400,57408422650204,0), (75624840,29086807052929,0), (76379879,57983860198577,1), (77325840,5369246311054,0), 
  (77497560,23543870703979,0), (77837879,13789647636077,0), (78006240,59404036870804,1), (78080879,6423945542327,0), (78518160,25193787972979,1), (79026840,61053954139804,0), 
  (79538879,41632001550452,0), (80219160,1476227231104,0), (80899560,55511017790854,0), (81239879,69474355464827,1), (81482879,62108653371077,0), (81920160,57160935059854,1), 
  (82065960,680731404979,1), (82428840,13618832656054,0), (82940879,17914440808577,1), (83109240,67653623215804,1), (83183879,10548738714827,0), (84129840,69303540484804,1), 
  (84301560,8075896307104,1), (84884879,38391092629202,1), (85322160,9725813576104,1), (85830840,45585979742929,0), (86751000,75557512609204,1), (87509160,35947713029854,1), 
  (88043879,22039233981077,0), (88212240,75903209560804,1), (88286879,14673531887327,0), (89744879,49881587895452,1), (90425160,17975399921104,1), (91445879,77723941809827,0), 
  (92126160,73660107749854,0), (92271960,17179904094979,1), (92612160,44197299374854,1), (93146879,26164027153577,1), (93389879,18798325059827,1), (94313160,20479738632979,0), 
  (95016240,60435235163929,0), (95090879,46640678974202,1), (95936400,11004499459579,1), (96548879,2446466411702,0), (96791879,74483032888577,0), (96957000,12654416728579,1), 
  (97229160,2507425524229,0), (97715160,52446885719854,0), (98249879,30288820326077,1), (98492879,22923118232327,1), (99950879,58131174240452,0), (100193879,50765472146702,0), 
  (101039400,19254085804579,0), (101651879,6571259584202,1), (101894879,78607826061077,0), (102740400,74938793633329,1), (103352879,34413613498577,0), (103595879,27047911404827,0), 
  (104541840,22899617294179,1), (106142400,27503672149579,1), (106220160,13261350581104,0), (106754879,10696052756702,1), (107163000,29153589418579,1), (107921160,68946058409854,1), 
  (108455879,38538406671077,0), (109644840,31149203639179,1), (110156879,66380760585452,1), (110399879,59015058491702,1), (111245400,35753258494579,1), (111345840,7431642897304,1), 
  (111517560,25606267290229,1), (112100879,7455143835452,0), (112266000,37403175763579,0), (113558879,42663199843577,1), (113727240,37748872715179,0), (113801879,35297497749827,1), 
  (113967000,13685615021704,1), (114647400,67720405581454,0), (114725160,53478084012979,0), (115259879,70505553757952,0), (115502879,63139851664202,1), (116448840,15681229242304,1), 
  (116960879,18945639101702,1), (117203879,11579937007952,1), (117641160,35505770904229,1), (118321560,10138292893354,1), (118904879,39422290922327,0), (120022560,65823000722104,1), 
  (120362879,74630346930452,0), (120605879,67264644836702,1), (121551840,23930815587304,0), (122063879,23070432274202,0), (122232240,77965606147054,0), (122306879,15704730180452,1), 
  (122744160,43755357249229,0), (123252840,213254845429,1), (123764879,50912786188577,0), (124007879,43547084094827,0), (125465879,78755140102952,1), (125634240,30530484663304,1), 
  (126146160,75722504336104,0), (126291960,19242300681229,1), (127409879,19829523352952,1), (127992960,74927008509979,1), (128867879,55037579361077,1), (129036240,62497631750179,0), 
  (129110879,47671877267327,0), (129693960,51209447768104,0), (130056840,64147549019179,1), (130228560,2919904841479,0), (130811879,75514231181702,1), (130977000,14716813314829,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 31535248729102, [
  (3061800,10353222613852,0), (15877620,73022695755127,1), (18370800,30552577414477,0), (30652020,68896169476252,0), (41334300,123906352303852,1), (44177519,86257959730001,0), 
  (45633780,22232742491077,0), (58232520,74260133706877,0), (68597280,115586517380452,0), (68924520,56339813789377,1), (75966779,42153522077726,1), (84199500,79576957444102,1), 
  (90104519,53502249242501,1), (99508500,99776312244727,1), (111462480,71257122520702,1), (112708379,41170850763101,1), (121893779,9397811590226,1), (122472000,67020601757227,1), 
  (123526739,62600364468701,0), (135773820,14230528196002,0), (140842800,66037930442602,1), (153658620,2597918207002,0), (158635379,8415140275601,1), (163806300,33282219955102,0), 
  (168105780,57718095519202,0), (169453739,29844653981201,1), (179115300,53481574755727,1), (180704520,109745486735002,0), (191143919,82327274471501,1), (191396520,91825166817502,0), 
  (206705520,112024521618127,0), (217203239,95876006868701,1), (218977020,97189131048127,0), (227525879,85391059921226,0), (227885519,81344603156876,1), (229341780,12406029344827,0), 
  (232220639,1893114365201,1), (235282320,82471591711627,1), (238344239,106820573626826,1), (241940520,64433420560627,1), (244944000,102505954785352,1), (260034419,33193708740251,1), 
  (260253000,122705309585977,0), (272206980,94186119861952,0), (273554820,69915236024752,1), (273812519,48588892669376,1), (287515980,114385474662577,0), (296416379,36257494189976,1), 
  (309057239,30364585893701,0), (310479480,81629764175077,0), (314403120,25526915548252,0), (318485520,39320709186877,0), (319739519,15833182181876,0), (328565279,114216085150226,1), 
  (328850280,80647092860452,0), (341449020,6564998699377,1), (344452500,44637532924102,0), (352141020,114754164158752,1), (365666519,109186957071251,0), (387024480,56517052801327,1), 
  (396026820,105400589052877,0), (397455779,65082519418976,1), (405688500,125434952126602,1), (409987980,23761342313827,0), (418990320,72644878565377,0), (422052239,101907217053701,0), 
  (434197379,64099848104351,1), (434591039,100570992038576,0), (436875120,61012268576377,1), (438892139,106711387925201,0), (443382779,32326808931476,1), (445015739,85529361809951,1), 
  (451322280,116132445888577,0), (451649520,56885742297502,1), (461855639,90333532681451,1), (469801739,41829084564326,0), (475147620,48455912889502,1), (480518039,67815281551076,1), 
  (482233500,100322240752852,1), (489594780,103576090201702,1), (489669419,121634127056501,1), (489922020,44329386610627,0), (502193520,29493996040627,1), (503087879,14966282373101,0), 
  (503481539,51437426307326,0), (505197000,67566530265352,0), (507782639,57577822193951,0), (512632919,105256271812751,1), (520506000,87765885065977,1), (526051379,124697912506226,0), 
  (526411019,120651455741876,1), (526445039,35059571063576,0), (532459980,59246695341952,0), (538692239,118805004209951,0), (547768980,79446050142577,1), (549014879,108320057262476,0), 
  (549374519,104273600498126,0), (558559919,72500561325251,1), (559833239,3640085591201,1), (561655739,102427148966201,1), (561840300,54027503263852,0), (570732480,46690339655077,1), 
  (572338019,87895745254376,1), (572372039,2303860576076,1), (584803800,21271792776352,0), (595301519,71517890010626,1), (607582739,69671438478701,1), (612066780,12951957852952,0), 
  (639974520,85178703869377,1), (640970820,50261809732252,0), (641228519,38762179523126,1), (665941500,90495527606602,0), (668527139,69042320864576,0), (670240980,114931403170702,1), 
  (679243320,37705454045377,1), (684312300,89512856291977,0), (686795879,10052925799976,1), (695981279,104389372003976,0), (697128120,26072844056377,0), (708513480,102375047483827,0), 
  (711902520,21946317777502,1), (714454139,36286610377076,1), (718944779,88011516760226,0), (722584800,76956500605102,1), (724174020,7110927207502,0), (732722879,103406700689351,0), 
  (743541239,124836214394951,0), (750175020,9389962090627,0), (755686379,87028845445601,1), (756080039,123499989379826,1), (758364120,106870263258877,0), (764871779,55255806272726,1), 
  (765231419,51209349508376,0), (766504739,108458359151201,1), (773138520,102743736980002,0), (778751820,105946517561002,1), (788194919,34831494264626,0), (792712980,24307270821952,1), 
  (801715320,73190807073502,0), (803722500,20070750058477,0), (806308139,96884674778951,0), (811158419,18453639020876,1), (812431739,75702648663701,0), (824576879,37895279714351,0), 
  (824970539,74366423648576,1), (834909120,81757551885127,1), (835395239,59324793419951,1), (837217739,32002371418076,1), (845056800,112441853633227,0), (847934039,57988568404826,0), 
  (852235139,64128964291451,0), (857872620,49001841397627,0), (870503879,5139569226851,0), (870863519,1093112462501,1), (887922000,68112458773477,1), (901223820,15322385212252,1), 
  (902652779,83098160187101,0), (906108239,108978291063701,0), (923191020,17483568861877,1), (926194500,55556103086602,1), (929071739,92600435819951,1), (930493980,79991978650702,1), 
  (948579779,50342449699601,1), (953457480,47236268163202,0), (962459820,96119804414752,1), (971543279,33964594455851,1), (982837800,42017076085102,1), (994866419,13540282447751,0), 
  (995119020,80360668146877,1), (1008284879,32981923141226,1), (1010100780,33697241161702,1), (1010428020,100560022947502,0), (1017470279,1208883968351,0), (1018617120,71930838738877,1), 
  (1022699520,85724632377502,0), (1025703000,123797166602227,0), (1035943139,59215607718326,0), (1039004820,71007093041002,1), (1040793419,106894057337126,1), (1042066739,38033581603076,0), 
  (1043889239,10711159601201,1), (1045663020,52968921890002,0), (1058906639,42837752474576,1), (1063975500,111240810915352,1), (1075929480,82721621191327,1), (1077569039,20319501344201,1), 
  (1081870139,26459897230826,1), (1087993739,5277871115576,0), (1089816239,104064934490576,1), (1105309800,77502429113227,1), (1109683919,57760491605876,1), (1110957239,115009501248701,1), 
  (1114201980,70165265504452,1), (1132647419,41382636362126,0), (1132900020,9935890598752,1), (1133920739,98631646004951,1), (1145171520,121209985405627,1), (1146459539,97295420989826,1), 
  (1155536280,36426883702327,0), (1155863520,103289665488127,0), (1158706739,54931368759326,1), (1169389019,40399965047501,0), (1170845280,56626238502952,1), (1171172520,123489020288752,0), 
  (1181670239,38553513515576,1), (1186447500,20616678566602,1), (1213710480,12296843643202,1), (1227597239,5797803028076,1), (1227781800,112987782141352,1), (1236673980,105650618532577,1), 
  (1238279519,117375884693126,0), (1247105279,89649302284601,1), (1251982980,125849973333202,1), (1255044780,104667947217952,0), (1267643520,30585853056877,1), (1270068779,73271447040851,1), 
  (1278870120,36991414218877,0), (1284206519,84620174205626,0), (1288541639,5168685413951,0), (1293032279,56893591797101,1), (1293317280,92111591531077,1), (1293644520,32864887940002,0), 
  (1301833620,4235703731377,1), (1306810379,72288775726226,0), (1308919500,56102031594727,0), (1316355419,36469279789001,1), (1317628739,93718289431826,1), (1324228500,76301386395352,0), 
  (1330167539,92382064416701,1), (1338959279,24137881309601,0), (1351491480,67981551471952,1), (1352737379,39533065238726,1), (1360493820,116865087723502,0), (1375700879,23155209994976,0), 
  (1380395639,65766749815826,0), (1385245919,113445199434626,0), (1386519239,44584723700576,1), (1388526300,9807294105727,0), (1392825780,34243169669827,1), (1393153020,101105951455627,1), 
  (1398664379,6777354751226,1), (1405424520,86270560885627,1), (1416116520,68350240968127,0), (1421627879,116508984884351,1), (1421987519,112462528120001,1), (1422021539,26870643441701,0), 
  (1432446239,11829013213076,1), (1439614620,59920411560127,0), (1443697020,73714205198752,1), (1444591379,100131129640601,1), (1454389020,55793885281252,1), (1455409739,121560643346201,1), 
  (1460002320,58996665862252,0), (1466660520,40958494711252,0), (1467914519,79706817632501,1), (1467948539,120224418331076,0), (1480195739,77860366100576,1), (1482965820,26240955374752,1), 
  (1484973000,99230383736602,1), (1503159239,61482510856826,0), (1522667279,19224524736476,0), (1526307300,65492001934477,1), (1535199480,58154838325702,0), (1536805019,30573251901251,0), 
  (1539123120,2051989698877,1), (1545630779,2846669492726,1), (1549270800,32736291446977,0), (1559768519,14195396657501,0), (1562086620,95405764588252,1), (1564103639,60853393242701,1), 
  (1566169020,109199558226877,0), (1569172500,21162607074727,1), (1570227239,39671367127451,1), (1576533780,24416456523577,1), (1582474320,94482018890377,0), (1582766039,38335142112326,1), 
  (1589132520,76443847739377,0), (1610030639,28097682755201,1), (1614521279,79822589138351,0), (1614880919,75776132374001,0), (1625815800,7623580073227,0), (1628693039,5579431624826,0), 
  (1630408500,101960026277227,1), (1639117739,116647286773076,1), (1648779300,100977354962602,0), (1651262879,78839917823726,0), (1661595120,37537342727002,1), (1663903739,72947009527451,0), 
  (1674586019,58415605815626,1), (1676369520,33410816448127,0), (1678921139,105073602400826,1), (1697583539,82555351270451,1), (1699867620,24980987040127,0), (1706953500,76847314903477,1), 
  (1709830739,40191299039951,0), (1714314780,80101164352327,1), (1714642020,20854460761252,1), (1720153379,29706352092476,1), (1720547039,66177496026701,0), (1726913520,6019070191252,1), 
  (1732794239,23813443796201,1), (1743116879,13328496848726,0), (1752661919,103618486288376,0), (1753935239,34758010554326,0), (1755757739,7435588552451,0), (1766080379,123060126981851,1), 
  (1766440019,119013670217501,0), (1768189500,31535248729102,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 45503017596514, [
  (43740,88821664818364,0), (23007240,5294603075239,1), (44196959,111482579301332,1), (45398999,43470401367632,1), (45970740,47877026708989,0), (52978860,38453087484289,0), 
  (60707999,57664542578882,1), (66781379,29132643408107,0), (68890500,47140803120889,0), (85127760,98068480571539,0), (91897740,6932388599614,0), (114817500,6196165011514,1), 
  (114861240,49514812233364,0), (117301079,75973309405232,0), (120741959,56343799980707,0), (122880240,88405719288364,1), (128396459,63440870586332,1), (131054760,57123842462164,0), 
  (133596659,46243256027207,1), (136050959,70537941191957,0), (137781000,48778588645264,1), (139209959,9411279345707,1), (141251159,53340326632832,1), (147787859,39383620994957,0), 
  (167796360,125255720276164,1), (168807240,47461081178989,1), (174522600,116910466459264,1), (183708000,7833950535889,0), (206143499,66399398708882,1), (206715240,93735021391489,0), 
  (212595959,15399161871332,0), (213723360,84311082166789,1), (213797999,73496469314507,1), (214734240,6516443069614,0), (217796159,124311032689082,0), (220250459,22496232476957,0), 
  (220449600,75965828349889,0), (226616940,4530303163864,0), (227525879,52061640749357,1), (252598500,9471736060264,1), (252642240,52790383282114,1), (272543940,89695150431364,1), 
  (283624740,8154228593989,1), (286686659,62075182762832,0), (289140959,86369867927582,0), (292299959,25243206081332,0), (294341159,69172253368457,1), (296795459,93466938533207,1), 
  (298569240,11845745172739,0), (300877859,55215547730582,1), (304070879,123032346805607,0), (305577360,2421805948039,1), (312303600,120186037508014,1), (318470940,48750512321989,0), 
  (335267100,36658975764889,1), (344452500,53691945218389,0), (344496240,97010592440239,0), (352515240,9792014118364,1), (358230600,79241399398639,0), (364397940,7805874212614,0), 
  (374542499,96425466655757,1), (376499459,103310982743207,1), (377422859,76768409957,1), (380994959,45425229818207,1), (381194100,121823823032389,0), (382196999,103522537261382,1), 
  (384153959,110408053348832,1), (387361440,50388297846364,1), (427121100,80879184923014,0), (431135579,114734233482107,1), (431185799,22834303760507,1), (433288440,9443659736989,0), 
  (438790079,121831304087732,0), (442838340,51173395034239,0), (445389959,41075132816957,1), (451087499,41286687335132,0), (453044459,48172203422582,0), (458741999,48383757940757,0), 
  (459270000,14385092633389,1), (465801840,93755818667989,1), (467332740,96594646910239,0), (473048100,39934546813639,0), (479215440,94608507004489,1), (488765340,10228756924864,1), 
  (490296240,13067585167114,1), (496011600,82516970447389,1), (498470760,107895193717789,0), (502178940,11081445261364,1), (505197000,99549939900889,1), (507680579,59595454161482,0), 
  (507730799,93805009816757,0), (513259740,55650008800864,1), (515335079,66692524767107,0), (527632499,112257393391382,0), (529589459,119142909478832,0), (530512859,15908695145582,0), 
  (531630659,36962471389082,0), (534084959,61257156553832,0), (535286999,119354463997007,0), (538167359,23005765751207,0), (544397760,66950555608414,0), (544898459,7227565313207,1), 
  (545821859,30102836356832,0), (557655840,11866542449239,0), (580619340,54448966082989,0), (582150240,57287794325239,0), (584225579,4456674840857,1), (591880079,11553745446482,0), 
  (591930299,45763301101757,1), (594032940,55301654419489,1), (599534579,18650816052107,0), (604177499,57118614070757,0), (606134459,64004130158207,1), (608175659,107933177445332,1), 
  (610629959,6118377233207,1), (614712359,93976471807457,0), (621443459,78198271369457,0), (622366859,101073542413082,0), (626546340,13504327973614,0), (636251760,111170764766539,0), 
  (639959940,14357016310114,1), (649509840,56086751607364,1), (659215260,27643703023414,0), (660770579,75427380897107,0), (668425079,82524451502732,0), (672473340,98669175241114,0), 
  (674004240,101508003483364,0), (676079579,89621522108357,1), (682178760,70226126657164,1), (687174959,77089083289457,0), (688376999,9076905355757,0), (688948740,105199520062114,1), 
  (690333959,15962421443207,0), (694829459,84186153895082,1), (697988459,23059492048832,0), (698911859,45934763092457,0), (705642959,30156562654457,1), (731813940,58577225468239,1), 
  (734875740,64254881952739,0), (737365799,54498157231757,1), (741883860,54830942728039,1), (745020299,61595227837382,1), (752674799,68692298443007,1), (757839240,106837305586489,0), 
  (760279079,41579813393357,0), (763719959,21950303968832,1), (766878959,86933127499457,1), (771374459,29047374574457,0), (772576499,87144682017632,1), (774533459,94030198105082,0), 
  (780802740,23310243843364,1), (782187959,101127268710707,1), (783111359,124002539754332,0), (796996260,30919274072164,0), (803766240,65892667477114,1), (810254340,101944746289864,0), 
  (819959760,73501697705914,1), (821565299,6456448516757,1), (829169579,105453448843982,0), (836824079,112550519449607,1), (842923260,116084121339664,0), (847919459,100018080630707,0), 
  (856701360,15524090143039,1), (858732959,45988489390082,0), (865886760,32557059596539,1), (867310859,75960831039332,1), (872613000,24211805779639,1), (885812879,31862285948732,1), 
  (890455799,70330083967382,0), (902628360,100688937410539,1), (905714579,50314669523357,0), (918540000,109376653047139,1), (925591860,17161875667414,0), (927623459,109862124840707,0), 
  (934777260,34194845120914,0), (943855859,20822051718707,1), (948555360,59744299301164,0), (962357879,102832992004982,1), (964467000,68432014937764,0), (964510740,111750662159614,0), 
  (974655299,22288375252382,1), (982259579,121285375579607,0), (982309799,29385445858007,1), (989914079,2272960808357,0), (989964299,36482516463632,0), (994482360,18799661191789,1), 
  (1003667760,35832630645289,0), (1018456740,109696931105239,0), (1019477459,68917486731332,1), (1020400859,91792757774957,1), (1033357500,70069800462139,0), (1038902879,47694212684357,0), 
  (1051200299,93259081308632,0), (1056321000,112652224095889,1), (1056364740,29861385940864,1), (1058854799,100356151914257,0), (1066459079,73243666864607,0), (1074163799,114550293125507,0), 
  (1076266440,66766153090114,0), (1079284500,29125162352764,1), (1087347240,111334716629614,0), (1088367959,6681636805082,0), (1095521760,80052839803414,1), (1096945859,36653978454332,1), 
  (1102248000,71707585986514,0), (1104600359,43751049059957,1), (1109299860,105602293983664,0), (1110310740,27807654886489,0), (1115447879,118664918740607,1), (1130756879,6749574574982,0), 
  (1133274240,70390078520239,0), (1138989600,13729978423639,1), (1150708799,59411513804882,1), (1161953100,56312402057389,1), (1168120440,110986362248239,0), (1171138500,73345371510889,1), 
  (1172567459,84749413466957,0), (1177670340,26606612168614,1), (1179201240,29445440410864,1), (1184916600,98894825691139,0), (1191992879,63526139419982,1), (1207301879,77720280631232,0), 
  (1211944799,116188078649882,1), (1214047440,70041724138864,0), (1225128240,114610287678364,0), (1227203579,96172664205857,1), (1237010940,112624147772614,1), (1240029000,74983157035264,1), 
  (1257690359,59582975795582,0), (1262992500,117565580669014,0), (1266462659,87733822644707,1), (1268537879,8387360099357,1), (1269524340,70826821326739,0), (1276770600,17005549472389,1), 
  (1285956000,34038518925889,0), (1291501379,29678571916232,0), (1303798799,75243440540507,0), (1315451340,29882183217364,1), (1316982240,32721011459614,0), (1322697600,102170396739889,1), 
  (1331883000,119203366193389,1), (1334235359,4444196474957,0), (1339945740,75303435093364,1), (1343007659,32595043324082,1), (1350662159,39692113929707,1), (1352737379,86455136761232,0), 
  (1360391879,93552207366857,0), (1361378340,115047030484864,0), (1368046379,100649277972482,0), (1368624600,61225758630514,0), (1372689299,13007590614257,1), (1377810000,78258728084014,0), 
  (1380343799,20104661219882,0), (1385872740,34358796983989,0), (1391588100,103808182264264,0), (1423737000,37314089974639,0), (1427207159,110662819985957,0), (1429282379,31316357440607,0), 
  (1431799740,119523644251489,0), (1437515100,62863544154889,1), (1439974260,88241767425289,1), (1443682440,117537504345739,1), (1452245879,52607569257482,1), (1464543299,98172437881757,0), 
  (1469664000,122478937242139,0), (1477726740,78579006142114,0), (1483442100,21918906045514,1), (1485901260,47297129315914,0), (1489609440,76592866236364,0), (1496097659,48426970059707,0), 
  (1503752159,55524040665332,1), (1506206459,79818725830082,0), (1508864760,89879552949664,1), (1513481879,109384134102482,0), (1528790879,123578275313732,0), (1529369100,107083753313014,1), 
  (1541088299,43033658561132,1), (1561561740,83908308245239,1), (1568569860,74484369020539,1), (1583953499,82777253952632,1), (1591013340,36433325314864,1), (1597681379,61342425387482,0), 
  (1605335879,68439495993107,1), (1614496860,33539730911164,0), (1623682260,50572700364664,0), (1636940340,121598172582364,1), (1653415740,2019032026489,1), (1659296459,95650652565707,0), 
  (1660423860,118704578178664,1), (1660498499,27638474632007,1), (1668152999,34735545237632,1), (1699342740,87183879293989,1), (1715536260,94792909522789,0), (1728794340,39708896363614,0), 
  (1729314360,120342363703039,1), (1733387159,16217188080332,0), (1735841459,40511873245082,0), (1738499760,11265847779664,0), (1743495959,47608943850707,0), (1745269740,46239241184614,0), 
  (1748696159,30411329291582,1), (1750771379,77174352123107,1), (1752277860,36815301959914,1), (1756350659,37508399897207,0), (1758425879,84271422728732,0), (1761463260,53848271413414,1), 
  (1766080379,91368493334357,0), (1768189500,45503017596514,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 26931148510067, [
  (8950500,39441288026942,0), (13486500,46922530545692,1), (18210539,61287366861121,0), (28795500,103699095390692,0), (31988639,11171129815246,0), (34676219,59312318836171,1), 
  (39568500,26884932340067,0), (41174039,103869790494871,1), (44104500,34366174858817,1), (44226000,36818520379442,1), (45927000,71151357668192,0), (54877500,83661497185067,1), 
  (54952139,53753553448996,0), (56473319,90123483970921,1), (59535000,93595085224442,1), (61236000,1818437136317,0), (64137539,20342728751746,0), (66781379,4987752890521,0), 
  (72171000,96420048615692,1), (74844000,24262164692567,1), (80603219,18367680726796,1), (95256000,57927756026942,0), (102400319,49178845861546,1), (110565000,114704320871942,0), 
  (112708379,90152600158021,1), (120771000,68482373850692,0), (123842639,55391338973371,0), (125874000,45371400340067,0), (126530219,103532527994296,1), (135671879,6625538414896,1), 
  (141183000,102147965185067,1), (149493719,20005466251171,1), (155991539,64562937909871,1), (171801000,89591609498192,1), (172413479,125201210379646,0), (172457219,62587889884921,1), 
  (181598879,91790385682396,1), (194254319,93399055019671,1), (195420719,105170313518671,1), (201918539,23618299800496,1), (218340479,84256572270271,1), (229635000,121922708923817,0), 
  (238660139,16084486388371,1), (241347719,64225675409296,1), (244944000,52589788391942,0), (250489379,93428171206771,0), (253894500,65099927908817,1), (260253000,109366353236942,0), 
  (264311219,106808099043046,1), (275562000,40033432705067,1), (284587139,101249333655871,1), (290871000,96809997550067,1), (306180000,27477077018192,1), (310194479,2367296051521,1), 
  (315130500,39987216535067,0), (321489000,84253641863192,0), (330439500,96763781380067,0), (333157979,44949719685271,0), (334975500,104245023898817,1), (342343379,11538894988021,0), 
  (352107000,71697286176317,1), (356121479,87532143319021,0), (356165219,24918822824296,1), (356529719,91652083793671,1), (365593500,91688668211942,0), (367416000,2364365644442,1), 
  (376066919,36601692898171,0), (376441139,19360057437121,1), (378351000,96965977123817,0), (379084979,4005081575896,0), (381024000,24808093200692,0), (393660000,27633056591942,0), 
  (396333000,81584658045692,1), (402092219,110083670091796,1), (402456719,50707445684296,0), (406984500,2318149474442,1), (408969000,84409621436942,1), (416745000,115250249380067,1), 
  (421993919,121766540165671,1), (425011979,89169928843396,1), (426951000,69028302358817,0), (448019219,69139031982421,1), (448383719,9762807574921,1), (457160879,98341527779896,1), 
  (467920919,80821902056296,0), (470938979,48225290734021,1), (477981000,90137538006317,0), (493290000,20804617474442,1), (493902479,90807714367771,1), (493946219,28194393873046,0), 
  (503087879,57396889670521,0), (513847919,39877263946921,1), (517274219,11400593099296,1), (536811419,82459687580671,0), (569334539,74389651056121,1), (581742000,40579361213192,0), 
  (582738419,41515049471296,1), (586164719,13038378623671,1), (587695500,34634806346942,0), (590692500,53089500730067,1), (597051000,97355926058192,1), (603004500,91411371191942,1), 
  (606001500,109866065575067,0), (612360000,28023005526317,1), (615261539,33445012946746,1), (627669000,84799570371317,0), (628665419,570411361921,1), (636619500,97309709888192,1), 
  (641155500,104790952406942,1), (651628919,43152834995671,0), (671773500,92234596720067,0), (673596000,2910294152567,1), (676487819,104863553690296,0), (682546500,15420433669442,1), 
  (687082500,22901676188192,1), (697855500,72196998514442,0), (699451319,21336491947171,0), (700982219,99841011415546,1), (702391500,79678241033192,0), (704214000,116463423842567,1), 
  (707115539,77665222104871,0), (717700500,10345320501317,1), (722414819,63918915580921,1), (723945719,16313949672421,0), (728473500,59640642827567,1), (730079039,120247645738621,0), 
  (730458000,15622629413192,0), (743482919,87373044153796,0), (745767000,72399194258192,1), (746909219,58896373306171,1), (753042539,36720583995496,0), (768852000,33906901669442,0), 
  (782055000,6139649031317,0), (784161000,90683466514442,1), (789409919,46428406044421,0), (791305319,65556701105296,0), (799470000,21350545982567,1), (812747639,71769194217121,1), 
  (814268819,108139124739046,1), (814779000,78127110827567,0), (815799719,60534158830546,1), (832518000,57841100708192,1), (832639500,60293446228817,0), (838398719,36383321494921,1), 
  (847827000,114617665553192,1), (860195819,67194486629671,0), (863136000,45284745021317,1), (863257500,47737090541942,0), (867860039,123523216787371,1), (870503879,108168240926146,0), 
  (872613000,110458210253192,1), (878566500,104513655386942,1), (881263919,90648615202546,0), (883159319,109776910263421,0), (884325719,121548168762421,0), (890823539,39996155044246,1), 
  (893875500,35180734855067,1), (906122819,26249848520296,0), (907289219,38021107019296,0), (907653719,104754367988671,0), (913787039,82578578677996,0), (916430879,67223602816771,0), 
  (927565139,32462341632121,0), (930252719,80603530653046,1), (933849000,85345498879442,0), (936750539,125161002311746,0), (949158000,16012578347567,0), (953216219,123185954286796,0), 
  (958108500,28522717864442,0), (962357879,26278964707396,1), (973492139,117627188899621,0), (979776000,3456222660692,0), (988726500,15966362177567,0), (996455639,34100127156496,0), 
  (1004035500,72742927022567,1), (1005641039,689302459246,0), (1006020000,28724913608192,0), (1010394000,117009352350692,0), (1019419139,76682550790246,0), (1031248379,27916750231771,0), 
  (1034653500,60186571335692,1), (1036638000,16168557921317,0), (1043903819,29525419569046,1), (1049962500,116963136180692,1), (1051947000,72945122766317,0), (1054211879,70499173865521,0), 
  (1057617000,19241933226317,0), (1065346139,35737912680871,0), (1072926000,76018498071317,0), (1074531539,2327087983621,0), (1075032000,34452830177567,0), (1077175379,113081597499271,1), 
  (1082565000,60388767079442,1), (1088235000,6685577539442,1), (1094593500,50952002867567,0), (1100138879,29554535756146,1), (1105650000,21896474490692,0), (1113960719,42934463592421,1), 
  (1118853000,120238707229442,0), (1123389000,1610464371317,0), (1136268000,9340118803817,1), (1136880479,22020722344021,1), (1154007000,115163594061317,1), (1159843979,64603145977771,1), 
  (1166385539,46547297141746,1), (1169029379,31192321280521,1), (1169316000,45830673529442,0), (1180163639,122540545472746,0), (1182807479,107185569611521,0), (1184625000,102607238374442,0), 
  (1184746500,105059583895067,0), (1197382500,107884547286317,0), (1199934000,33274317842567,1), (1205814719,87154672750546,1), (1215364500,92503228208192,0), (1225716419,98837542824421,0), 
  (1228000500,95328191599442,0), (1237919879,32830106804896,0), (1243309500,25995271067567,1), (1245982500,79946872521317,1), (1251085500,56835899010692,0), (1252106219,112943295610546,0), 
  (1260883379,75412530438646,1), (1274661479,25296293392771,1), (1279597500,85845211217567,0), (1281703500,44279543323817,0), (1283846879,117994954072396,1), (1294906500,16512290685692,0), 
  (1317570419,16948266605671,0), (1320588479,110461140660271,0), (1320996719,114581081134921,1), (1329773879,77050315963021,1), (1331883000,48222360326942,1), (1340833500,60732499843817,0), 
  (1343960219,31054019391796,1), (1347192000,104998925171942,1), (1354846500,7277722217567,1), (1363497419,102113113873171,1), (1366515479,69516502550896,0), (1366923719,73636443025546,1), 
  (1370155500,64054287062567,0), (1371451500,48176144156942,0), (1375700879,36105677853646,1), (1386460919,18586052130046,0), (1389478979,112098926184646,0), (1400773500,51497931375692,0), 
  (1409724000,64008070892567,1), (1411319819,80296770824671,1), (1412850719,32691804916171,0), (1416082500,108274496220692,0), (1421627879,121270525121146,1), (1425033000,120784635737567,0), 
  (1435405979,71154288075271,1), (1440342000,51451715205692,1), (1444878000,58932957724442,0), (1455651000,108228280050692,1), (1458777719,117856652183671,0), (1460187000,115709522569442,1), 
  (1467554879,80325887011771,0), (1481332979,30209649965896,1), (1486269000,95671924363817,0), (1501578000,26339003831942,1), (1503173819,124516979982796,1), (1503562500,108430475794442,0), 
  (1510838039,54736224763621,1), (1518871500,39097555262567,1), (1527259979,115374497233396,1), (1534180500,95874120107567,0), (1541956500,605262673817,0), (1549100819,83572341873421,0), 
  (1549489500,26541199575692,1), (1550631719,35967375964921,1), (1556765039,13791586654246,1), (1557265500,57381827518817,1), (1572574500,114158392363817,1), (1573595219,78549799598671,1), 
  (1579728539,56374010287996,0), (1592136000,4548079676942,1), (1593132419,23499408703171,0), (1595027819,42627703764046,1), (1607445000,61324644521942,1), (1618501500,32269116145067,1), 
  (1619522219,37605161489296,1), (1622754000,118101209366942,0), (1638063000,48768288835067,1), (1639059419,108664255970671,1), (1639433639,91422620509621,1), (1653372000,105544853680067,1), 
  (1665449219,122770008756796,0), (1668681000,36211933148192,1), (1676335500,64600215570692,0), (1685360639,50477982400246,1), (1691644500,121376780415692,1), (1694546039,17067157702996,0), 
  (1700595000,7777434555692,0), (1711011719,15092109678046,0), (1711376219,81825370647421,0), (1722262500,108820424728817,1), (1731213000,121330564245692,1), (1731287639,9533344290871,1), 
  (1737571500,39487504196942,0), (1752880500,96264069041942,1), (1761831000,108774208558817,0), (1766080379,3349967366146,0), (1768189500,26931148510067,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 191804720608208, [
  (1867320,223858946662058,0), (3341520,211553313697433,0), (4367520,161106438468683,0), (5609639,28097097253579,0), (8444520,223927693214933,1), (8547239,100474122849454,0), 
  (10248239,102536519435704,1), (10372320,6276106812683,1), (12872520,181730404331183,0), (13880279,65651047537429,1), (14444039,75862856920204,0), (14900879,162171207773929,0), 
  (15953519,23346601328404,0), (16949520,6344853365558,0), (18711000,237177445505708,1), (18877320,26900072675183,1), (21377520,202354370193683,1), (22113000,7220226138833,1), 
  (22949039,86174839851454,0), (23473800,105802782961583,0), (26159519,35720980845904,0), (26475239,69276282425704,1), (26480520,214728749711183,1), (27105480,175307948591483,0), 
  (27258239,123160485298204,0), (30890279,86275013399929,0), (31910879,182795173636429,0), (31978800,126426748824083,0), (32208480,187682328108983,1), (32591279,88337409986179,1), 
  (33155039,98549219368954,1), (34980239,79588265356954,0), (34985520,235352715573683,1), (40088520,9520289379308,1), (40542120,42381141653558,0), (42116879,195169553153929,1), 
  (45586800,159425094204083,0), (46093320,92896763435183,1), (48593520,30144255241808,0), (49047120,63005107516058,1), (50165039,119173185231454,1), (50579280,89306010944858,0), 
  (51674519,66656929639654,0), (54091800,180049060066583,0), (54321480,3097833639608,0), (57098520,50768221104308,0), (59084280,109929976807358,1), (60827879,217855915602679,0), 
  (61880519,79031309157154,1), (62196239,112586610736954,1), (62655120,96003452896058,1), (62826480,23721799502108,0), (67175039,139797151093954,1), (67589280,130553942669858,0), 
  (71160120,116627418758558,0), (73185239,178845193126954,0), (78890519,99655275019654,0), (79206239,133210576599454,1), (80907239,135272973185704,1), (84768120,149625764138558,1), 
  (85886039,162483513542704,0), (86300280,175926667567358,0), (86374919,13447097714404,0), (86917320,191891799575183,0), (87257639,127092133393579,0), (88391520,179586166610558,1), 
  (93273120,170249730001058,0), (93494520,191960546128058,1), (94805280,196550633429858,0), (94847879,20897041615804,0), (95900519,120279240882154,1), (96548879,22959438202054,1), 
  (96896520,200210132473058,0), (97922520,149763257244308,0), (98658000,192835918901333,0), (98700239,209781141920704,1), (100525320,224890144955183,0), (102332279,172895670022429,1), 
  (103352879,31209024547054,0), (103384919,34071063576904,1), (104597039,185169875991454,0), (107163000,213459884763833,1), (108523800,73835635874708,1), (109030320,7307305105808,0), 
  (112266000,225834264281333,1), (113558879,43583404064554,0), (114473639,160090478773579,0), (114927239,176520904910704,1), (115668000,234083850626333,1), (116628239,178583301496954,1), 
  (117535320,27931270968308,0), (120771000,8251424431958,1), (122131800,106833981254708,1), (125592120,10413994566683,0), (125874000,20625803949458,1), (125916239,4572681588829,1), 
  (128540520,224009534349308,1), (129276000,28875390294458,1), (130568879,64207369927054,0), (130636800,127457947117208,0), (131143320,60929616348308,0), (131813039,218168221371454,1), 
  (132269879,66269766513304,1), (133322519,165651965779654,1), (133638239,199207267359454,0), (133643520,236383913866808,1), (134268480,196963112747108,0), (134379000,41249769811958,0), 
  (134421239,14884664520079,1), (138053279,216205998333679,0), (139141800,148081912979708,1), (139371480,209337492264608,1), (139648320,81553582210808,1), (142148520,18801074017433,0), 
  (142773480,217587078609608,0), (142884000,61873735674458,0), (144134280,77962829720483,1), (144244800,160456292497208,0), (147876480,229961458127108,0), (148631519,184213535055904,0), 
  (149311919,89755771405654,0), (150194639,203400807084829,1), (150648239,219831233221954,0), (151431239,35508630382579,1), (152749800,181080258359708,0), (156115919,98005357750654,0), 
  (156210120,84660271671683,1), (157328039,10897364453329,1), (157742280,110961175100483,1), (164886480,33002584140233,1), (166247280,131585140962983,0), (166289879,107517698238304,0), 
  (166321919,110379737268154,0), (167342519,206899897504654,1), (169818120,117658617051683,0), (173774279,21309520933054,1), (174826919,120691720199404,0), (175709639,234336755878579,1), 
  (178494480,66000929520233,1), (178647239,68506975762579,0), (180348239,70569372348829,0), (183708000,160868771814458,0), (183980279,33683900450554,1), (184352519,227523863367154,1), 
  (184544039,43895709833329,1), (185032919,133066099716904,0), (186369239,24934755821329,1), (195554520,201241330766183,1), (196580520,150794455537433,1), (197316000,193867117194458,1), 
  (197358239,91193338211329,0), (200657520,213615710283683,1), (200990279,54307866313054,0), (202585320,234170929593308,0), (204059520,221865296628683,1), (204626639,31190692132954,0), 
  (205085520,171418421399933,0), (205821000,214491083056958,0), (209162520,234239676146183,0), (212216879,163202406067054,1), (213269519,24377799621529,1), (215286239,59995497787579,0), 
  (215686800,95490800030333,0), (216069239,113879700660079,0), (219052919,174314031441904,1), (219318480,164995965660233,0), (219429000,9282622725083,0), (219701279,76994228761804,1), 
  (220073519,32627385966529,1), (221636639,51814657995454,0), (222090239,68245084132579,0), (222831000,17532209070083,1), (227198520,225040732642433,1), (229801320,61960814641433,0), 
  (230927879,185888768515804,1), (232296239,80619463650079,1), (232301520,237415112159933,1), (232696800,136738731755333,0), (236711279,97618194624304,1), (237731879,194138354860804,0), 
  (237763919,197000393890654,0), (237799800,149113111272833,1), (238306320,82584780503933,1), (238784519,55313748415279,0), (240806520,19832272310558,0), (241260120,52693124584808,0), 
  (245780039,118141986938329,1), (246304800,169737077135333,0), (246534480,230992656420233,0), (249765120,73317090447308,0), (249936480,1035437053358,1), (251007239,103305826098829,1), 
  (253721279,118242160486804,0), (254773919,217624359753154,0), (255422279,120304557073054,1), (255656639,93062589720454,1), (255794519,75937714277779,1), (255986039,130516366455829,0), 
  (256474919,219686756339404,1), (257357639,95124986306704,1), (259802280,120241959738608,0), (263373120,106315435827308,0), (263544480,34033782433358,0), (264947879,227136700240804,0), 
  (266648879,229199096827054,0), (268417800,223359388377833,0), (268476120,118689815344808,0), (268800239,177813994833829,1), (272049480,54657748295858,0), (272099520,148650217816808,0), 
  (272432279,140928522935554,1), (272996039,151140332318329,1), (273410280,153240305118608,0), (273452879,237448683172054,0), (273484919,2103916490029,0), (274367639,115748952169204,0), 
  (274505519,98624076726529,1), (276981120,139313781207308,1), (279130320,181579816643933,0), (281915280,173864270981108,0), (282638279,153302902453054,1), (285027239,144553757823829,0), 
  (286728239,146616154410079,1), (289109520,189898149541808,0), (290135520,139451274313058,1), (290871000,182523935970083,0), (291707039,173826694767079,0), (294212520,202272529059308,1), 
  (295523280,206862616361108,1), (298640520,160075240175558,1), (301721519,131622422106529,0), (302369879,34302619426429,0), (303738239,167240120272579,0), (304521239,221124323145079,0), 
  (307820520,235270874439308,0), (307881000,223771867695083,0), (308153279,184238851246804,1), (309205919,45414244801279,0), (310088639,159059280480454,1), (311222520,5313655072433,1), 
  (314851320,29993667554558,0), (316325520,17688034589933,0), (317678879,52864188702679,0), (320294639,171433659997954,1), (320432519,154308784555279,1), (320748239,187864086135079,1), 
  (320753520,213697551418058,0), (321531239,3541483295704,1), (322849800,117145964185958,1), (324830520,38312000452433,1), (325163279,204862817109304,0), (326215919,66038210663779,1), 
  (326310120,20725977497933,0), (326481480,186651129815858,1), (326592000,30937786880708,1), (327098639,179683246342954,0), (327428039,217137023078329,1), (329994000,39187373225708,1), 
  (331737239,15915862813204,0), (331861320,71241599279558,1), (334815120,41349943360433,0), (335097000,51561752743208,1), (336421919,78412590181279,1), (336457800,150144309565958,1), 
  (337304639,192057625860454,0), (337442519,174932750417779,1), (339459239,210550448583829,1), (339859800,158393895910958,1), (343491480,227899061540858,0), (343602000,72185718605708,0), 
  (344962800,170768275428458,0), (348594480,2066635346483,0), (348747239,36539828675704,1), (349955280,100649192169233,1), (353399879,96174517013929,0), (353697480,14441014863983,0), 
  (354080279,1716753363679,1), (354452519,195556716280279,0), (355100879,98236913600179,0), (356153519,197619112866529,1), (357252239,46851811606954,1), (358460280,121273158031733,0), 
  (361936919,109348538975029,1), (362031120,107346634120433,1), (362202480,35064980726483,0), (363149039,22240545677704,1), (365654520,137307036592433,0), (366675239,5341988251954,0), 
  (367458239,59226191124454,0), (371090279,22340719226179,1), (372068280,154271503411733,1), (372110879,118860879462679,1), (373025639,235367954171704,1), (374159520,157931002454933,0), 
  (375180239,15653971183204,1), (375921000,150556788883208,0), (379212480,76312912451483,0), (379262520,170305381972433,1), (380159039,42864511540204,0), (382316879,131235258980179,0), 
  (383369519,230617458246529,0), (384468239,79850156986954,1), (387767520,190929347834933,0), (389078280,195519435136733,0), (389801279,45027081674929,0), (390035639,17785114322329,0), 
  (390821879,141547241911429,0), (392931000,191804720608208,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 1417356164108231, [
  (20888399,2056905947225803,0), (22602359,1537286109413728,1), (52040999,1495845687340678,0), (64774199,346766697907303,0), (80860680,1997131199873156,1), (82124399,1964098100844553,1), 
  (91854000,1138932624964481,1), (111478680,1904323353491906,0), (113276999,1403037840959428,1), (122472000,1046124778583231,0), (126010199,253958851526053,0), (142096680,1811515507110656,0), 
  (145074359,1351670416651228,0), (157648680,777518247190031,1), (163445159,37511311892728,0), (166432320,1267689025937681,0), (181598879,803340054171328,1), (187246199,161151005144803,0), 
  (196907879,1852068718279453,1), (197050320,1174881179556431,1), (242834879,710532207790078,1), (258143879,1759260871898203,1), (280120680,406286861665031,1), (288904320,896457640412681,0), 
  (301151520,1288106752141556,0), (310738680,313479015283781,1), (337750679,352293920758453,0), (350140320,710841947650181,0), (362387520,1102491059379056,1), (370954199,2026588717407928,0), 
  (373529999,2080535119542553,1), (380615879,1573645179135703,1), (398986679,259486074377203,1), (434765999,1987727273161303,0), (456208200,463291503308981,0), (486826200,370483656927731,1), 
  (503087879,1388029486373203,1), (517444200,277675810546481,0), (521458679,73870381614703,1), (548062200,184867964165231,1), (574831080,642755361682781,0), (579775320,14783099790806,1), 
  (581742000,1797868334271356,1), (582694679,2124923786640328,0), (604344359,655611568791853,0), (605449080,549947515301531,0), (610393320,2065836504816431,0), (612360000,1705060487890106,0), 
  (636067080,457139668920281,0), (637865399,1751376624377053,0), (642978000,1612252641508856,0), (643930679,2032115940259078,0), (659239679,936983352960328,1), (665580359,562803722410603,0), 
  (699101399,1658568777995803,0), (704214000,1426636948746356,0), (723838680,48166425866906,0), (734832000,1333829102365106,0), (740411399,2038344377949553,0), (742125359,1518724540137478,1), 
  (785074680,2006411984511281,0), (801647399,1945536531568303,0), (861862680,786799031828156,0), (862883399,1852728685187053,1), (892480680,693991185446906,1), (923098680,601183339065656,1), 
  (924119399,1759920838805803,0), (925833359,1240301000993728,1), (944129520,1483003229542181,1), (953716680,508375492684406,0), (959354399,192204805172053,1), (987069359,1147493154612478,1), 
  (1005440159,1977195301260853,1), (1037950200,843803673472106,1), (1046591399,1574305146043303,0), (1062920880,1320753508008281,0), (1066601520,1111771844017181,0), (1066676159,1884387454879603,1), 
  (1081826399,6589112409553,0), (1090477199,2008027148131678,0), (1093538880,1227945661627031,0), (1109541359,961877461849978,0), (1123136399,386364712363303,1), (1124156880,1135137815245781,1), 
  (1127912159,1791579608498353,1), (1130899320,488103116335181,0), (1143062399,2057642517435178,1), (1161374879,1462275763478203,1), (1161517320,395295269953931,1), (1189148159,1698771762117103,1), 
  (1204298399,1964834671053928,0), (1212949199,1822411455369178,0), (1216010880,856714276102031,0), (1222610879,1369467917096953,0), (1222753320,209679577191431,0), (1224720000,1992764811671981,0), 
  (1245608399,200749019600803,0), (1253371320,116871730810181,0), (1255338000,1899956965290731,0), (1265534399,1872026824672678,1), (1265693159,510831328437103,1), (1276760999,1783550011122553,1), 
  (1279045080,652036146320906,1), (1283846879,1276660070715703,0), (1309663080,559228299939656,1), (1326929159,418023482055853,0), (1335421199,1636795762606678,0), (1336198680,335870749648781,1), 
  (1347192000,1621533426146981,1), (1368080399,15133326838303,0), (1397434680,150255056886281,0), (1406318879,1091044377953203,1), (1408428000,1435917733384481,1), (1411966199,448855328926678,1), 
  (1428052680,57447210505031,1), (1449401159,232407789293353,0), (1458670680,2108500615530656,0), (1467554879,998236531571953,1), (1473202199,356047482545428,1), (1474222680,1074503355610031,1), 
  (1475777999,409993884680053,1), (1481911200,1641951152350856,1), (1489288680,2015692769149406,1), (1535458680,888887662847531,0), (1547161679,1735130831839078,1), (1595674199,170431789782928,1), 
  (1596694680,703271970085031,1), (1598249999,224378191917553,1), (1617725520,1585091860561556,1), (1623706679,547190398159078,0), (1648343520,1492284014180306,0), (1659485999,131570345536303,0), 
  (1684942679,454382551777828,1), (1706592359,1128931585336228,0), (1709579520,1306668321417806,0), (1718923680,1319633921290031,0), (1724804399,1175967976813303,0), (1736516880,1422842139027656,1), 
  (1746178679,361574705396578,0), (1749541680,1226826074908781,0), (1767134880,1330034292646406,1), (1767828359,1036123738954978,0), (1780159680,1134018228527531,0), (1781957999,2089815904180678,0), 
  (1786040399,1083160130432053,0), (1789043879,1582925963773828,0), (1804495320,590191747354556,1), (1807414679,268766859015328,0), (1826329680,7213122225656,1), (1827350399,1462935730385803,0), 
  (1828370880,1144418599883906,1), (1830169080,1125356162865281,1), (1847276399,990352284050803,1), (1850279879,1490118117392578,0), (1867698000,43800037665731,0), (1887565680,1965458680870031,1), 
  (1890300359,850508046192478,1), (1891405080,939740470102781,0), (1898316000,2094853442691356,1), (1922023080,846932623721531,1), (1949822399,1277320037623303,1), (1951536359,757700199811228,0), 
  (1957585320,126152515448306,1), (1959552000,1909237749928856,0), (1983259080,661316930959031,0), (1985057399,1853465255396428,1), (2000450520,424993780795931,1), (2002417200,64217763869606,1), 
  (2020788000,1723622057166356,0), (2026367399,89379603943303,0), (2028081359,1713621017538103,0), (2031143159,1494594500078353,1), (2033035200,2115271168895231,1), (2046293399,1760657409015178,0), 
  (2094271200,1929655476132731,1), (2107529399,1667849562633928,0), (2124889200,1836847629751481,1), (2149859880,169936212880781,0), (2150553359,1528005324775603,1), (2168924159,213846220017103,0), 
  (2180477880,77128366499531,1), (2211789359,1435197478394353,0), (2212894080,2109119334506531,0), (2238652199,1339810654186678,0), (2241227999,1393757056321303,0), (2271311399,1862009469825178,1), 
  (2274130080,1923503641744031,1), (2291396159,28230527254603,0), (2299888199,1247002807805428,0), (2300665680,1700146091453156,1), (2304748080,1830695795362781,0), (2332547399,1769201623443928,0), 
  (2334261359,1249581785631853,1), (2361901680,1514530398690656,0), (2363699999,1208141363558803,0), (2392519680,1421722552309406,1), (2395497359,1156773939250603,1), (2408071680,387725292388781,1), 
  (2416855320,877896071136431,1), (2423137680,1328914705928156,1), (2424935999,1115333517177553,0), (2438689680,294917446007531,0), (2447330879,1657172240878828,0), (2453755680,1236106859546906,1), 
  (2469307680,202109599626281,0), (2501480999,2071254334904428,1), (2508566879,1564364394497578,0), (2508709320,599472531992681,1), (2539327320,506664685611431,1), (2551574520,898313797340306,0), 
  (2561161680,2067547311889406,1), (2562716999,1978446488523178,0), (2582192520,805505950959056,0), (2588173679,157397443357828,0), (2600563320,321048992848931,1), (2612810520,712698104577806,0), 
  (2623952999,1885638642141928,0), (2639747880,828871922187656,1), (2645395200,259114241270231,1), (2649409679,64589596976578,1), (2663766000,1918518534566981,1), (2674046520,527082411815306,0), 
  (2676013200,166306394888981,1), (2692274879,1285940855353828,0), (2694384000,1825710688185731,1), (2700983880,643256229425156,0), (2731601880,550448383043906,0), (2737249200,2124551953533356,1), 
  (2762219880,457640536662656,1), (2767867200,2031744107152106,1), (2771881679,2022835155620953,1), (2798485200,1938936260770856,0), (2814746879,1100325162591328,0), (2825254080,252962406881531,1), 
  (2830055879,5192575292578,1), (2833117679,1930027309239703,0), (2855872080,160154560500281,0), (2886490080,67346714119031,0), (2888288399,1556480146976428,0), (2891291879,2056245980318203,0), 
  (2917108080,2118400119144656,1), (2943643680,1895042568853781,0), (2952527879,1963438133936953,0), (2974261680,1802234722472531,1), (2990834399,1843447900548928,0), (3010760399,1370864454213928,0), 
  (3013763879,1870630287555703,1), (3032134679,556471182797203,1), (3051049680,582621769789406,1), (3052070399,1750640054167678,0), (3053784359,1231020216355603,1), (3059833320,1072792548537056,1), 
  (3071996399,1278056607832678,1), (3074999879,1777822441174453,0), (3081667680,489813923408156,1), (3093370679,463663336415953,1), (3112285680,397006077026906,1), (3113306399,1657832207786428,1), 
  (3121069320,887176855774556,0), (3133232399,1185248761451428,0), (3133391159,1967914516622728,1), (3136235879,1685014594793203,1), (3142903680,304198230645656,1), (3151687320,794369009393306,0), 
  (3154606679,370855490034703,1), (3184272000,340785146085731,0), (3194468399,1092440915070178,1), (3194627159,1875106670241478,1), (3204139680,118582537883156,0), (3212923320,608753316630806,0), 
  (3214890000,247977299704481,1), (3215842679,278047643653453,1), (3218428199,1998746363493553,0), (3243541320,515945470249556,0), (3245508000,155169453323231,1), (3255788520,907594581978431,0), 
  (3255863159,1782298823860228,0), (3271013399,2048361732797053,0), (3276126000,62361606941981,0), (3286406520,814786735597181,0), (3288373200,454010718670856,0), (3297014399,1379408668642678,1), 
  (3306744000,2113415011967606,0), (3314037359,1908517494938728,1), (3317024520,721978889215931,1), (3318991200,361202872289606,0), (3337362000,2020607165586356,1), (3340900199,1813130670731053,0), 
  (3343961880,838152706825781,0), (3347642520,629171042834681,0), (3349609200,268395025908356,1), (3359964359,766980984449353,0), (3375273359,1815709648557478,0), (3378335159,1596683131097728,0), 
  (3380227200,175587179527106,0), (3393485399,1862746040034553,1), (3402136199,1720322824349803,1), (3405197880,652537014063281,1), (3434795399,98660388581428,0), (3454880159,408742697417728,0), 
  (3463372199,1627514977968553,1), (3465947999,1681461380103178,1), (3466433880,466921321300781,1), (3496031399,5852542200178,0), (3498850080,355051037900906,0), (3527183999,1588653533721928,1), 
  (3534269879,1081763593315078,0), (3536379000,1417356164108231,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 1, [
  (1020719,1251776309821538,1), (5880719,114069964420913,0), (24569039,638647410788888,1), (28333919,1332327627918788,0), (30692639,191313591231263,1), (36498719,21262118039663,0), 
  (55187039,545839564407638,1), (62256719,1066160617059038,0), (65250479,1514443139046338,1), (67116719,2072315523065288,1), (88792319,556954899913913,1), (89569919,1146711935156288,1), 
  (89744879,1868969112222713,0), (119410319,464147053532663,1), (120187919,1053904088775038,1), (120362879,1776161265841463,0), (575693039,1111967427333263,1), (578680319,1215890609220788,0), 
  (579632879,384043570122713,0), (581816639,664633607775638,0), (582762719,1632288479984663,1), (585756479,2080571001971963,1), (587622719,494582134584038,0), (606311039,1019159580952013,0), 
  (610250879,291235723741463,0), (612434639,571825761394388,0), (613380719,1539480633603413,1), (616374479,1987763155590713,1), (639916319,1030274916458288,0), (640693919,1620031951700663,0), 
  (640868879,198427877360213,1), (643052639,479017915013138,1), (643998719,1446672787222163,0), (648858719,308966441821538,0), (667547039,833543888189513,0), (670534319,937467070077038,1), 
  (671311919,1527224105319413,0), (677610479,1802147462828213,0), (679476719,216158595440288,1), (698165039,740736041808263,1), (701152319,844659223695788,1), (701929919,1434416258938163,0), 
  (702104879,12812184597713,0), (704288639,293402222250638,1), (708228479,1709339616446963,1), (710094719,123350749059038,0), (732547919,1341608412556913,0), (732722879,2063865589623338,1), 
  (735852719,1168249248078413,1), (740712719,30542902677788,1), (1222610879,578940047523338,0), (1225740719,1827184957385288,1), (1228734479,131606227965713,1), (1230600719,689478611984663,0), 
  (1249289039,1214056058352638,1), (1253228879,486132201142088,0), (1256358719,1734377111004038,1), (1259352479,38798381584463,1), (1261218719,596670765603413,1), (1282894319,1225171393858913,0), 
  (1286030639,673914392413763,0), (1286976719,1641569264622788,0), (1314289919,1722120582720038,0), (1316648639,581106546032513,1), (1317594719,1548761418241538,1), (1320588479,1997043940228838,0), 
  (1344130319,1039555701096413,0), (1345082879,207708661998338,0), (1347266639,488298699651263,1), (1351206479,1904236093847588,1), (1377884639,395490853270013,1), (1378830719,1363145725479038,1), 
  (1381824479,1811428247466338,1), (1402379039,750016826446388,0), (1405366319,853940008333913,1), (1406318879,22092969235838,0), (1861649039,1501760382134513,1), (1865588879,773836524923963,0), 
  (1867772639,1054426562576888,0), (1868718719,2022081434785913,1), (1871712479,326502705366338,0), (1896206879,681028678542713,0), (1902330479,233694858985088,0), (1904196719,791567243004038,0), 
  (1926649919,2009824906501913,0), (1929008639,868810869814388,1), (1932948479,140887012603838,0), (1934814719,698759396622788,1), (1953503039,1223336842990763,1), (1957267919,1917017060120663,0), 
  (1957442879,495412985780213,1), (1963566479,48079166222588,1), (1965432719,605951550241538,0), (1984121039,1130528996609513,1), (1987885919,1824209213739413,0), (1991190719,1650850049260913,1), 
  (2018678879,309797293017713,1), (2021808719,1558042202879663,0), (2045357039,944913303847013,0), (2504627039,1696656859535138,0), (2510750639,1249323039977513,0), (2538232319,1707772195041413,1), 
  (2547174719,986463720404663,1), (2565863039,1511041166772638,0), (2568850319,1614964348660163,0), (2572932719,2031362219424038,0), (2575926479,335783490004463,1), (2596481039,1418233320391388,1), 
  (2599468319,1522156502278913,1), (2603550719,1938554373042788,1), (2606544479,242975643623213,0), (2608410719,800848027642163,1), (2630863919,2019105691140038,1), (2633222639,878091654452513,0), 
  (2634168719,1845746526661538,0), (2637162479,150167797241963,0), (2657717039,1232617627628888,0), (2661481919,1926297844758788,1), (2661656879,504693770418338,0), (2664786719,1752938680280288,1), 
  (2667780479,57359950860713,1), (2688335039,1139809781247638,0), (2691322319,1243732963135163,0), (2692274879,411885924037088,1), (3147605039,1891553336935763,0), (3157668479,716295660167588,1), 
  (3159534719,1274168044186538,1), (3178223039,1798745490554513,0), (3181987919,348564456277538,0), (3182162879,1070821633343963,1), (3184346639,1351411670996888,1), (3185292719,175205291799038,1), 
  (3211828319,1809860826060788,1), (3212780879,978013786962713,0), (3214964639,1258603824615638,1), (3220770719,1088552351424038,0), (3242446319,1717052979679538,0), (3243223919,162948763515038,0), 
  (3243398879,885205940581463,1), (3246528719,2133450850443413,0), (3251388719,995744505042788,0), (3270077039,1520321951410763,0), (3273841919,70140917133788,0), (3274016879,792398094200213,1), 
  (3276200639,1072988131853138,1), (3282006719,902936658661538,0), (3303682319,1531437286917038,1), (3304634879,699590247818963,0), (3307764719,1947835157680913,0), (3312624719,810128812280288,1), 
  (3331313039,1334706258648263,1), (3335077919,2028386475778163,1), (3335252879,606782401437713,0), (3534269879,3531399959588,0), (3536379000,1,1)
])

private def orbList_0 : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15]
private lemma orbList_0_ok : ∀ o ∈ orbList_0, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_1 : List Orbit := [orb16, orb17, orb18, orb19, orb20, orb21, orb22, orb23, orb24]
private lemma orbList_1_ok : ∀ o ∈ orbList_1, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbitTable : List Orbit := orbList_0 ++ (orbList_1)

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok (orbList_1_ok)

private lemma rowChunk_0 : checkRows orbitTable [1090824, 1091790, 1093290, 1099058, 1100220, 1100948, 1102740, 1108508, 1110690, 1111614, 1112190, 1118880, 1119120, 1119174, 1128330, 1128570, 1128624, 1269158, 1270080, 1270374, 1271048, 1271340, 1272264, 1272840, 1278608, 1279824, 1280498, 1280790, 1281714, 1288980, 1289220, 1289274] [
  [(0,0,0),(0,0,1),(1,0,5),(2,0,22),(7,0,108),(18,0,257),(8,0,294),(16,0,295),(19,0,306),(13,0,85),(3,0,222),(4,0,226),(9,0,282),(10,0,282),(20,0,307),(21,0,304),(11,0,303),(12,0,301),(17,0,304),(22,0,307),(23,0,307),(24,0,154),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,24,1),(7,67,7),(18,60,62),(8,222,225),(16,203,204),(19,251,252),(14,0,2),(3,163,166),(4,114,116),(9,265,266),(10,224,226),(20,188,189),(21,221,222),(11,11,17),(12,237,238),(17,53,54),(22,294,295),(23,149,150),(24,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,20,10),(7,1,53),(18,2,17),(8,58,67),(16,112,117),(19,159,161),(14,143,146),(3,214,229),(4,91,110),(9,64,65),(10,40,43),(20,132,134),(21,142,144),(11,13,22),(12,229,239),(17,284,287),(22,230,234),(23,136,137),(24,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,5,19),(7,103,111),(18,130,183),(8,213,254),(16,148,156),(19,263,268),(15,0,6),(5,0,18),(6,0,25),(9,235,249),(10,165,178),(20,261,264),(21,261,265),(11,83,122),(12,113,146),(17,288,295),(22,24,43),(23,42,45),(24,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,20,10),(7,21,53),(18,70,129),(8,18,59),(16,187,199),(19,248,256),(14,19,30),(3,85,186),(4,162,30),(9,244,263),(10,225,238),(20,199,206),(21,212,216),(11,301,44),(12,119,168),(17,250,261),(22,261,286),(23,183,185),(24,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,29,31),(7,73,14),(18,149,210),(8,43,91),(16,86,102),(19,36,42),(15,38,45),(5,6,36),(6,22,62),(9,68,76),(10,190,206),(20,141,149),(21,133,138),(11,274,10),(12,107,157),(17,247,257),(22,117,137),(23,167,172),(24,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,8,4),(7,112,100),(18,93,173),(8,83,143),(16,106,126),(19,254,260),(14,59,77),(3,125,13),(4,37,172),(9,20,36),(10,160,180),(20,139,148),(21,145,155),(11,51,106),(12,220,266),(17,115,125),(22,74,109),(23,140,145),(24,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,26,13),(7,83,28),(18,218,68),(8,239,27),(16,141,165),(19,50,59),(15,34,48),(5,38,26),(6,59,47),(9,190,216),(10,19,50),(20,268,277),(21,262,273),(11,118,200),(12,101,186),(17,118,132),(22,166,217),(23,47,54),(24,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,22),(7,20,108),(18,247,111),(8,275,68),(16,190,223),(19,135,147),(14,132,15),(3,207,198),(4,15,1),(9,172,200),(10,200,234),(20,208,217),(21,226,235),(11,85,178),(12,214,2),(17,301,15),(22,287,32),(23,156,161),(24,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,22),(7,59,108),(18,205,72),(8,167,269),(16,221,255),(19,267,279),(13,30,44),(3,79,78),(4,223,222),(9,23,52),(10,4,39),(20,214,226),(21,195,204),(11,266,60),(12,270,77),(17,211,224),(22,83,136),(23,122,125),(24,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,29,31),(7,93,14),(18,189,55),(8,109,207),(16,98,134),(19,40,49),(14,123,14),(3,24,30),(4,221,233),(9,250,9),(10,13,53),(20,151,162),(21,147,164),(11,86,188),(12,208,4),(17,225,242),(22,225,281),(23,143,153),(24,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,27,19),(7,18,130),(18,61,241),(8,118,247),(16,226,268),(19,65,87),(14,96,137),(3,99,183),(4,149,227),(9,253,21),(10,220,269),(20,74,97),(21,99,113),(11,94,233),(12,299,132),(17,48,74),(22,64,138),(23,178,184),(24,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,29,31),(7,110,14),(18,254,176),(8,63,195),(16,171,218),(19,131,150),(14,5,39),(3,136,217),(4,64,157),(9,156,198),(10,201,246),(20,215,229),(21,217,229),(11,70,206),(12,98,231),(17,204,217),(22,253,19),(23,187,195),(24,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,30,4),(7,69,119),(18,18,196),(8,64,201),(16,274,24),(19,283,298),(13,27,47),(3,192,42),(4,98,183),(9,144,185),(10,108,152),(20,21,39),(21,11,30),(11,108,250),(12,262,105),(17,79,101),(22,142,214),(23,7,17),(24,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,15,13),(7,128,49),(18,157,133),(8,141,21),(16,214,276),(19,165,187),(14,21,75),(3,227,197),(4,100,57),(9,204,272),(10,78,130),(20,84,114),(21,102,123),(11,131,2),(12,285,172),(17,172,199),(22,219,4),(23,181,189),(24,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,17,25),(7,90,66),(18,84,59),(8,87,271),(16,163,229),(19,223,246),(14,65,112),(3,35,225),(4,20,215),(9,118,174),(10,61,110),(20,224,242),(21,219,238),(11,105,287),(12,81,261),(17,25,58),(22,94,187),(23,191,201),(24,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,18,31),(7,47,36),(18,109,86),(8,92,276),(16,266,31),(19,63,90),(13,66,8),(3,103,58),(4,49,12),(9,110,158),(10,240,14),(20,28,51),(21,16,37),(11,142,23),(12,250,135),(17,195,220),(22,296,79),(23,10,21),(24,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,20,10),(7,97,53),(18,211,50),(8,40,19),(16,13,3),(19,120,218),(15,7,55),(5,56,39),(6,28,13),(9,42,35),(10,267,259),(20,87,198),(21,303,95),(11,88,71),(12,181,158),(17,116,251),(22,269,104),(23,86,134),(24,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,22),(7,59,108),(18,223,72),(8,188,172),(16,100,93),(19,45,151),(14,130,79),(3,2,204),(4,104,62),(9,130,123),(10,63,59),(20,218,304),(21,143,248),(11,28,14),(12,95,76),(17,213,72),(22,16,156),(23,218,273),(24,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,3,7),(7,107,96),(18,179,27),(8,144,132),(16,150,146),(19,259,48),(13,43,11),(3,111,67),(4,51,18),(9,38,33),(10,222,214),(20,167,263),(21,52,150),(11,50,29),(12,57,41),(17,241,100),(22,89,232),(23,43,88),(24,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,11,22),(7,68,91),(18,227,82),(8,164,154),(16,247,243),(19,203,303),(15,47,16),(5,68,57),(6,57,50),(9,136,132),(10,7,5),(20,279,66),(21,187,287),(11,279,271),(12,174,167),(17,82,215),(22,54,199),(23,210,261),(24,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,27,19),(7,39,130),(18,237,91),(8,73,61),(16,60,54),(19,204,304),(14,85,32),(3,21,230),(4,159,137),(9,22,19),(10,164,159),(20,16,137),(21,269,64),(11,56,48),(12,287,276),(17,297,150),(22,73,223),(23,198,245),(24,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,27,19),(7,78,130),(18,195,52),(8,266,259),(16,91,88),(19,27,132),(13,4,56),(3,138,124),(4,141,130),(9,133,128),(10,249,247),(20,27,145),(21,237,35),(11,241,235),(12,56,50),(17,208,63),(22,178,30),(23,168,214),(24,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,23,28),(7,109,42),(18,180,42),(8,200,196),(16,265,264),(19,109,208),(14,78,31),(3,83,73),(4,139,133),(9,91,90),(10,263,262),(20,278,64),(21,200,296),(11,57,53),(12,280,277),(17,223,87),(22,17,164),(23,190,239),(24,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,8,4),(7,77,100),(18,41,207),(8,62,89),(16,2,14),(19,213,13),(15,44,18),(5,24,42),(6,14,36),(9,277,5),(10,114,122),(20,101,213),(21,1,105),(11,126,152),(12,169,193),(17,227,95),(22,115,280),(23,89,142),(24,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,24,1),(7,88,7),(18,6,181),(8,165,193),(16,143,152),(19,43,153),(13,2,60),(3,8,89),(4,7,84),(9,274,4),(10,80,87),(20,172,275),(21,53,162),(11,84,115),(12,44,78),(17,77,218),(22,236,103),(23,48,94),(24,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,32,16),(7,46,3),(18,54,236),(8,186,216),(16,239,251),(19,296,98),(15,4,58),(5,34,63),(6,42,70),(9,100,107),(10,140,151),(20,284,78),(21,189,292),(11,4,46),(12,164,202),(17,196,57),(22,201,63),(23,213,268),(24,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,15,13),(7,13,49),(18,64,244),(8,98,135),(16,48,64),(19,297,99),(14,3,107),(3,170,14),(4,117,198),(9,256,269),(10,17,33),(20,26,152),(21,274,75),(11,91,133),(12,272,11),(17,126,274),(22,224,90),(23,202,250),(24,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,15,13),(7,54,49),(18,26,209),(8,289,32),(16,80,94),(19,124,230),(13,39,15),(3,37,141),(4,92,188),(9,96,105),(10,100,112),(20,37,160),(21,241,41),(11,275,5),(12,40,86),(17,38,191),(22,28,195),(23,173,220),(24,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,9,10),(7,11,72),(18,147,120),(8,235,16),(16,85,107),(19,233,37),(14,111,89),(3,53,228),(4,9,191),(9,54,75),(10,42,66),(20,233,23),(21,148,263),(11,103,175),(12,61,142),(17,170,26),(22,8,200),(23,226,288),(24,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,11,22),(7,105,91),(18,74,44),(8,184,262),(16,36,61),(19,293,104),(14,20,136),(3,95,39),(4,168,120),(9,237,267),(10,18,46),(20,38,166),(21,264,67),(11,76,161),(12,163,240),(17,22,187),(22,190,81),(23,234,302),(24,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,12,28),(7,63,60),(18,98,67),(8,187,268),(16,135,157),(19,140,250),(13,35,17),(3,157,108),(4,195,146),(9,221,252),(10,199,229),(20,179,283),(21,56,170),(11,119,198),(12,25,112),(17,194,60),(22,82,279),(23,51,104),(24,0,31),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [1289948, 1290240, 1291740, 1297508, 1298430, 1298670, 1300614, 1301190, 1306958, 1307880, 1308120, 1308174, 1308848, 1310064, 1310640, 1317570, 1317624, 1318590, 1320090, 1468824, 1469790, 1470714, 1471290, 1477058, 1478274, 1479240, 1480164, 1480740, 1487430, 1488398, 1488690, 1497120] [
  [(0,0,0),(0,0,1),(1,4,5),(2,20,10),(7,21,53),(18,151,129),(8,208,292),(16,231,258),(19,80,194),(15,39,22),(5,9,69),(6,26,12),(9,61,80),(10,273,12),(20,289,99),(21,194,300),(11,42,129),(12,147,230),(17,21,186),(22,47,238),(23,216,277),(24,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,3,7),(7,124,96),(18,161,138),(8,122,197),(16,42,72),(19,82,196),(14,64,44),(3,71,31),(4,63,29),(9,207,234),(10,149,169),(20,34,164),(21,275,83),(11,127,208),(12,260,46),(17,235,114),(22,66,267),(23,205,258),(24,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,32,16),(7,64,3),(18,99,87),(8,249,42),(16,253,281),(19,300,107),(14,61,41),(3,134,114),(4,42,21),(9,11,39),(10,242,272),(20,287,98),(21,203,6),(11,128,213),(12,253,48),(17,180,47),(22,9,208),(23,194,246),(24,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,17,25),(7,31,66),(18,222,250),(8,111,224),(16,282,28),(19,102,211),(15,35,23),(5,40,55),(6,60,1),(9,183,218),(10,97,132),(20,120,237),(21,7,121),(11,193,6),(12,137,254),(17,182,52),(22,107,13),(23,95,157),(24,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,30,4),(7,122,119),(18,238,8),(8,257,82),(16,77,115),(19,20,141),(14,35,22),(3,199,12),(4,197,19),(9,15,50),(10,162,202),(20,238,35),(21,152,270),(11,137,262),(12,53,180),(17,289,166),(22,154,65),(23,227,297),(24,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,32,16),(7,85,3),(18,169,202),(8,203,36),(16,29,68),(19,77,198),(14,86,67),(3,224,54),(4,125,177),(9,192,232),(10,150,184),(20,42,176),(21,266,79),(11,112,242),(12,145,267),(17,152,17),(22,40,257),(23,237,306),(24,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,24,1),(7,5,7),(18,208,251),(8,39,170),(16,66,108),(19,5,123),(13,31,23),(3,91,172),(4,232,81),(9,16,55),(10,83,120),(20,53,184),(21,246,54),(11,32,171),(12,13,153),(17,280,161),(22,20,237),(23,175,231),(24,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,20,10),(7,43,53),(18,192,239),(8,274,113),(16,245,289),(19,83,205),(14,125,113),(3,33,127),(4,230,89),(9,240,12),(10,93,134),(20,292,115),(21,207,21),(11,164,297),(12,243,82),(17,302,175),(22,157,76),(23,196,253),(24,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,5,19),(7,4,111),(18,51,145),(8,136,3),(16,275,33),(19,193,6),(15,69,67),(5,13,61),(6,44,20),(9,139,191),(10,219,276),(20,129,253),(21,12,131),(11,228,90),(12,124,288),(17,1,183),(22,254,184),(23,98,162),(24,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,18,31),(7,102,36),(18,66,163),(8,280,155),(16,70,125),(19,115,235),(14,97,95),(3,106,29),(4,155,85),(9,241,24),(10,16,73),(20,248,47),(21,157,280),(11,169,34),(12,34,213),(17,119,291),(22,1,239),(23,229,301),(24,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,20,10),(7,61,53),(18,256,90),(8,230,106),(16,22,76),(19,174,299),(14,7,147),(3,144,70),(4,73,5),(9,147,201),(10,281,58),(20,54,190),(21,268,85),(11,146,12),(12,131,5),(17,267,154),(22,186,128),(23,238,3),(24,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,21,16),(7,16,22),(18,21,116),(8,234,110),(16,118,174),(19,18,144),(13,28,25),(3,202,139),(4,102,33),(9,138,189),(10,179,236),(20,194,305),(21,61,186),(11,185,54),(12,3,182),(17,145,19),(22,75,12),(23,56,112),(24,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,29,31),(7,110,14),(18,73,176),(8,255,137),(16,210,270),(19,274,88),(15,29,28),(5,17,5),(6,72,54),(9,247,27),(10,248,26),(20,303,131),(21,199,13),(11,114,289),(12,121,296),(17,265,153),(22,42,283),(23,222,294),(24,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,12,28),(7,118,60),(18,38,146),(8,57,238),(16,57,116),(19,105,220),(13,72,73),(3,221,188),(4,186,143),(9,243,25),(10,204,268),(20,59,197),(21,250,62),(11,74,255),(12,303,189),(17,112,285),(22,163,110),(23,177,236),(24,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,8,4),(7,17,100),(18,23,131),(8,1,182),(16,238,296),(19,182,305),(14,47,48),(3,182,147),(4,184,152),(9,195,259),(10,213,279),(20,300,130),(21,210,29),(11,195,77),(12,232,117),(17,130,3),(22,3,248),(23,200,260),(24,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,8,4),(7,38,100),(18,88,242),(8,253,175),(16,18,83),(19,269,92),(14,68,80),(3,44,93),(4,27,66),(9,113,176),(10,128,191),(20,60,204),(21,271,92),(11,176,97),(12,120,35),(17,98,277),(22,35,299),(23,241,9),(24,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,9,10),(7,126,72),(18,113,4),(8,256,180),(16,109,181),(19,112,241),(13,67,78),(3,112,154),(4,52,99),(9,101,162),(10,35,101),(20,205,8),(21,66,196),(11,214,139),(12,292,215),(17,263,156),(22,226,180),(23,58,118),(24,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,22),(7,59,108),(18,177,72),(8,188,114),(16,23,93),(19,58,188),(14,114,127),(3,23,84),(4,160,213),(9,87,146),(10,258,51),(20,58,202),(21,282,98),(11,230,153),(12,227,149),(17,13,201),(22,210,171),(23,211,282),(24,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,29,31),(7,127,14),(18,115,24),(8,22,250),(16,230,10),(19,277,100),(14,109,122),(3,86,160),(4,140,209),(9,150,225),(10,70,142),(20,2,146),(21,213,36),(11,231,163),(12,224,150),(17,238,142),(22,149,124),(23,204,267),(24,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,15,13),(7,35,49),(18,11,96),(8,33,104),(16,285,16),(19,89,302),(13,3,38),(3,18,179),(4,10,169),(9,262,7),(10,148,163),(20,9,236),(21,104,18),(11,162,226),(12,88,154),(17,143,155),(22,172,205),(23,96,203),(24,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,6,25),(7,98,86),(18,69,166),(8,261,37),(16,193,217),(19,31,247),(14,6,73),(3,178,116),(4,122,48),(9,242,273),(10,96,116),(20,201,102),(21,22,231),(11,167,247),(12,14,92),(17,188,198),(22,155,192),(23,249,59),(24,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,6,25),(7,2,86),(18,28,128),(8,157,233),(16,227,252),(19,167,71),(13,40,84),(3,46,219),(4,96,38),(9,88,109),(10,168,193),(20,212,111),(21,291,202),(11,43,123),(12,85,161),(17,108,121),(22,268,305),(23,219,27),(24,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,2,1),(7,37,123),(18,13,117),(8,97,177),(16,104,131),(19,249,158),(14,145,70),(3,223,184),(4,95,44),(9,46,69),(10,181,205),(20,144,36),(21,255,159),(11,168,251),(12,8,94),(17,129,139),(22,97,141),(23,242,50),(24,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,20,10),(7,1,53),(18,137,17),(8,251,60),(16,136,166),(19,47,264),(15,1,42),(5,1,8),(6,4,9),(9,215,257),(10,41,74),(20,273,185),(21,57,277),(11,239,35),(12,197,298),(17,131,147),(22,191,245),(23,147,251),(24,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,3,7),(7,9,96),(18,101,249),(8,51,169),(16,277,20),(19,184,96),(13,36,1),(3,165,194),(4,199,228),(9,213,255),(10,280,36),(20,12,249),(21,106,25),(11,194,304),(12,70,190),(17,258,278),(22,18,72),(23,99,207),(24,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,27,19),(7,78,130),(18,164,52),(8,285,107),(16,184,228),(19,128,39),(14,66,8),(3,82,128),(4,68,118),(9,197,236),(10,218,260),(20,211,117),(21,24,240),(11,201,18),(12,304,122),(17,9,31),(22,2,59),(23,255,62),(24,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,27,19),(7,113,130),(18,122,20),(8,181,8),(16,215,260),(19,262,173),(13,81,42),(3,190,6),(4,47,103),(9,48,81),(10,27,65),(20,220,128),(21,293,209),(11,79,203),(12,68,198),(17,219,239),(22,111,168),(23,223,33),(24,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,23,28),(7,10,42),(18,104,5),(8,121,241),(16,96,140),(19,33,257),(14,63,1),(3,143,201),(4,45,113),(9,279,43),(10,37,79),(20,155,48),(21,258,168),(11,202,24),(12,295,123),(17,237,264),(22,247,7),(23,244,55),(24,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,21,16),(7,76,22),(18,240,190),(8,131,283),(16,220,271),(19,61,291),(14,37,124),(3,206,113),(4,203,108),(9,2,53),(10,243,9),(20,80,301),(21,211,117),(11,210,69),(12,97,248),(17,59,92),(22,91,170),(23,289,80),(24,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,32,16),(7,85,3),(18,245,202),(8,105,264),(16,67,120),(19,221,142),(15,71,46),(5,52,23),(6,11,63),(9,10,62),(10,186,245),(20,163,61),(21,247,163),(11,159,15),(12,178,33),(17,209,232),(22,131,215),(23,276,73),(24,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,15,13),(7,54,49),(18,253,209),(8,14,178),(16,175,237),(19,222,143),(14,134,83),(3,218,148),(4,23,175),(9,152,209),(10,76,124),(20,219,135),(21,28,249),(11,240,102),(12,289,159),(17,138,167),(22,148,233),(23,257,64),(24,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,11,22),(7,6,91),(18,260,10),(8,102,10),(16,158,234),(19,217,145),(14,9,106),(3,151,168),(4,77,94),(9,141,205),(10,77,136),(20,227,153),(21,19,244),(11,220,130),(12,176,83),(17,42,78),(22,127,227),(23,305,102),(24,0,63),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [1497848, 1498140, 1499064, 1506330, 1506624, 1507298, 1508514, 1516748, 1517040, 1517964, 1524308, 1525230, 1525524, 1666058, 1667274, 1667948, 1668240, 1669164, 1676724, 1678614, 1679190, 1686120, 1686848, 1688064, 1688640, 1694408, 1695570, 1695624, 1697514, 1698090, 1703858, 1705020] [
  [(0,0,0),(0,0,1),(1,4,5),(2,20,10),(7,61,53),(18,76,90),(8,128,38),(16,58,128),(19,9,236),(15,30,8),(5,20,29),(6,73,8),(9,238,31),(10,45,107),(20,170,76),(21,252,171),(11,190,98),(12,166,71),(17,39,76),(22,282,80),(23,280,78),(24,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,3,7),(7,32,96),(18,83,100),(8,35,242),(16,167,244),(19,10,237),(14,55,16),(3,133,161),(4,210,2),(9,117,179),(10,198,271),(20,225,150),(21,31,257),(11,273,182),(12,273,195),(17,252,292),(22,303,105),(23,263,67),(24,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,3,7),(7,70,96),(18,40,58),(8,220,148),(16,197,272),(19,149,62),(13,74,45),(3,232,40),(4,190,224),(9,233,28),(10,3,72),(20,234,159),(21,298,224),(11,150,63),(12,42,258),(17,176,207),(22,100,211),(23,228,39),(24,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,30,4),(7,30,119),(18,165,232),(8,174,129),(16,200,287),(19,258,183),(14,24,138),(3,11,146),(4,112,229),(9,186,276),(10,216,21),(20,104,19),(21,215,136),(11,280,234),(12,65,16),(17,2,49),(22,84,216),(23,298,92),(24,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,22),(7,80,108),(18,118,186),(8,130,80),(16,256,40),(19,160,84),(13,68,48),(3,121,4),(4,58,185),(9,93,163),(10,106,183),(20,40,282),(21,112,46),(11,293,253),(12,29,286),(17,33,80),(22,158,292),(23,109,224),(24,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,8,4),(7,38,100),(18,172,242),(8,151,108),(16,46,137),(19,108,29),(15,63,51),(5,73,35),(6,58,24),(9,194,1),(10,166,251),(20,177,94),(21,254,179),(11,223,177),(12,151,106),(17,164,203),(22,129,252),(23,285,85),(24,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,24,1),(7,48,7),(18,132,214),(8,248,210),(16,192,280),(19,238,166),(13,20,6),(3,150,55),(4,144,54),(9,188,280),(10,133,208),(20,240,171),(21,301,230),(11,180,143),(12,24,293),(17,298,45),(22,249,78),(23,230,44),(24,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,29,31),(7,12,14),(18,258,134),(8,171,179),(16,41,144),(19,199,133),(15,20,11),(5,37,41),(6,43,45),(9,149,248),(10,24,118),(20,186,112),(21,256,188),(11,259,263),(12,136,138),(17,281,36),(22,274,126),(23,290,90),(24,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,12,28),(7,118,60),(18,7,146),(8,79,86),(16,153,259),(19,200,134),(14,38,26),(3,181,191),(4,123,132),(9,40,122),(10,177,278),(20,239,174),(21,34,272),(11,31,37),(12,249,256),(17,205,248),(22,298,147),(23,269,75),(24,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,12,28),(7,24,60),(18,221,108),(8,273,282),(16,183,288),(19,24,266),(13,62,51),(3,48,72),(4,97,126),(9,145,245),(10,265,82),(20,250,182),(21,302,239),(11,212,225),(12,15,23),(17,127,174),(22,93,251),(23,232,52),(24,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,26,13),(7,23,28),(18,71,255),(8,69,112),(16,97,206),(19,210,154),(15,17,14),(5,2,28),(6,5,30),(9,17,115),(10,127,232),(20,298,251),(21,76,8),(11,104,144),(12,125,171),(17,146,197),(22,29,197),(23,163,292),(24,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,6,25),(7,117,86),(18,85,16),(8,214,265),(16,188,9),(19,139,70),(14,12,11),(3,62,175),(4,14,129),(9,111,212),(10,196,30),(20,122,44),(21,220,154),(11,45,89),(12,37,91),(17,243,7),(22,77,256),(23,303,107),(24,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,9,10),(7,33,72),(18,36,226),(8,173,215),(16,242,55),(19,41,286),(13,57,54),(3,167,36),(4,201,78),(9,14,114),(10,89,189),(20,56,302),(21,120,60),(11,59,107),(12,7,55),(17,275,40),(22,150,27),(23,113,233),(24,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,11,22),(7,89,91),(18,143,197),(8,124,263),(16,278,30),(19,95,111),(15,2,19),(5,4,32),(6,6,37),(9,210,261),(10,111,154),(20,123,143),(21,108,126),(11,1,155),(12,233,73),(17,190,70),(22,130,49),(23,199,60),(24,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,27,19),(7,95,130),(18,106,171),(8,217,74),(16,124,169),(19,228,244),(13,37,61),(3,173,47),(4,206,86),(9,203,258),(10,75,119),(20,191,210),(21,165,180),(11,272,116),(12,115,259),(17,27,206),(22,258,175),(23,155,19),(24,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,2,1),(7,55,123),(18,159,224),(8,243,100),(16,216,267),(19,171,191),(15,41,59),(5,12,49),(6,27,71),(9,44,86),(10,138,182),(20,295,7),(21,295,5),(11,197,47),(12,228,80),(17,163,32),(22,220,146),(23,25,180),(24,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,18,31),(7,26,36),(18,168,235),(8,156,11),(16,34,81),(19,172,192),(14,69,108),(3,94,215),(4,75,200),(9,187,239),(10,15,67),(20,43,67),(21,78,93),(11,278,135),(12,43,203),(17,84,246),(22,240,162),(23,14,170),(24,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,18,31),(7,65,36),(18,125,201),(8,45,202),(16,62,111),(19,3,17),(13,82,16),(3,200,102),(4,50,189),(9,41,83),(10,98,147),(20,55,73),(21,42,58),(11,160,7),(12,111,264),(17,293,173),(22,44,277),(23,281,130),(24,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,15,13),(7,74,49),(18,198,53),(8,244,146),(16,113,176),(19,14,34),(13,80,19),(3,74,63),(4,158,147),(9,160,223),(10,197,264),(20,200,222),(21,167,192),(11,300,199),(12,103,294),(17,158,37),(22,98,48),(23,159,22),(24,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,6,25),(7,44,86),(18,212,89),(8,71,277),(16,51,122),(19,101,118),(13,32,64),(3,110,120),(4,6,16),(9,275,63),(10,228,8),(20,65,93),(21,45,70),(11,191,92),(12,100,302),(17,122,303),(22,188,143),(23,286,133),(24,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,2,1),(7,75,123),(18,200,77),(8,13,212),(16,235,7),(19,175,201),(14,128,43),(3,51,68),(4,3,22),(9,219,18),(10,237,25),(20,1,20),(21,2,32),(11,3,215),(12,18,234),(17,141,20),(22,33,289),(23,5,166),(24,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,2,1),(7,94,123),(18,1,191),(8,267,205),(16,11,89),(19,265,292),(14,10,71),(3,158,16),(4,82,178),(9,135,211),(10,146,217),(20,68,103),(21,69,94),(11,294,243),(12,218,160),(17,111,296),(22,55,31),(23,41,206),(24,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,11,22),(7,6,91),(18,80,10),(8,291,237),(16,198,283),(19,55,81),(15,31,64),(5,22,60),(6,2,33),(9,228,34),(10,117,187),(20,6,33),(21,299,27),(11,269,207),(12,205,148),(17,109,294),(22,213,181),(23,29,188),(24,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,27,19),(7,18,130),(18,43,241),(8,96,44),(16,44,130),(19,190,216),(13,75,24),(3,7,137),(4,193,83),(9,224,32),(10,81,153),(20,69,108),(21,48,80),(11,224,173),(12,87,32),(17,233,137),(22,37,10),(23,291,139),(24,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,23,28),(7,51,42),(18,29,228),(8,34,287),(16,225,17),(19,271,301),(14,49,115),(3,196,90),(4,192,90),(9,177,264),(10,90,161),(20,5,31),(21,4,39),(11,41,298),(12,9,263),(17,254,157),(22,173,151),(23,8,174),(24,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,8,4),(7,17,100),(18,154,131),(8,192,176),(16,257,47),(19,64,106),(15,25,68),(5,64,47),(6,31,21),(9,89,166),(10,215,32),(20,154,183),(21,114,149),(11,111,93),(12,199,177),(17,259,165),(22,272,266),(23,208,68),(24,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,23,28),(7,71,42),(18,92,81),(8,290,278),(16,1,95),(19,51,85),(14,72,4),(3,60,32),(4,32,8),(9,99,181),(10,277,88),(20,72,118),(21,72,97),(11,25,16),(12,204,196),(17,221,133),(22,202,198),(23,46,212),(24,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,24,1),(7,27,7),(18,121,105),(8,293,281),(16,99,194),(19,206,234),(13,69,26),(3,126,100),(4,60,34),(9,84,165),(10,176,274),(20,216,247),(21,172,206),(11,68,55),(12,72,60),(17,104,299),(22,92,86),(23,164,32),(24,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,15,13),(7,128,49),(18,136,133),(8,120,119),(16,39,139),(19,285,11),(13,21,76),(3,155,152),(4,151,145),(9,182,3),(10,203,20),(20,82,125),(21,50,86),(11,261,257),(12,69,67),(17,69,262),(22,182,179),(23,295,148),(24,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,11,22),(7,29,91),(18,123,124),(8,52,54),(16,213,21),(19,56,94),(14,110,51),(3,105,109),(4,148,153),(9,137,231),(10,210,34),(20,11,45),(21,9,44),(11,78,80),(12,297,300),(17,89,279),(22,23,25),(23,12,176),(24,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,29,31),(7,127,14),(18,243,24),(8,211,240),(16,250,59),(19,164,202),(15,60,33),(5,31,54),(6,17,40),(9,49,140),(10,71,167),(20,161,196),(21,116,161),(11,145,174),(12,184,211),(17,93,290),(22,119,134),(23,209,72),(24,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,11,22),(7,50,91),(18,188,233),(8,17,46),(16,290,103),(19,152,186),(14,135,81),(3,205,49),(4,218,69),(9,60,151),(10,126,230),(20,83,136),(21,77,107),(11,62,100),(12,192,226),(17,55,253),(22,51,61),(23,49,217),(24,0,95),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [1706040, 1714524, 1715490, 1722758, 1864508, 1866398, 1874880, 1877640, 1883408, 1884330, 1885590, 1886514, 1892858, 1893780, 1895040, 1895964, 1896540, 1903470, 1904198, 1904490, 1905414, 1911758, 1912920, 1912974, 1913940, 1914864, 1921208, 1922130, 1922424, 2062958, 2066064, 2066640] [
  [(0,0,0),(0,0,1),(1,6,5),(2,3,7),(7,70,96),(18,12,58),(8,246,288),(16,4,110),(19,243,284),(14,40,131),(3,187,43),(4,128,214),(9,30,125),(10,255,85),(20,81,133),(21,87,118),(11,113,156),(12,291,28),(17,268,181),(22,228,246),(23,23,186),(24,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,22),(7,115,108),(18,39,148),(8,41,127),(16,84,207),(19,86,129),(13,58,33),(3,174,135),(4,207,163),(9,0,116),(10,156,282),(20,230,274),(21,178,223),(11,138,216),(12,47,128),(17,50,255),(22,85,132),(23,169,37),(24,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,24,1),(7,48,7),(18,102,214),(8,270,55),(16,291,121),(19,30,72),(14,102,62),(3,96,59),(4,76,43),(9,265,102),(10,103,226),(20,92,147),(21,88,130),(11,149,237),(12,275,64),(17,99,8),(22,68,123),(23,26,192),(24,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,5,19),(7,87,111),(18,170,63),(8,260,85),(16,236,74),(19,44,97),(15,52,40),(5,44,67),(6,65,7),(9,235,92),(10,57,178),(20,175,223),(21,125,176),(11,211,30),(12,155,271),(17,34,245),(22,112,169),(23,215,82),(24,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,23,28),(7,10,42),(18,234,5),(8,15,236),(16,114,189),(19,231,53),(15,36,43),(5,48,71),(6,66,10),(9,154,229),(10,38,104),(20,285,109),(21,169,294),(11,120,39),(12,257,187),(17,91,128),(22,209,21),(23,252,171),(24,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,14,7),(7,114,79),(18,252,35),(8,139,70),(16,52,132),(19,7,137),(15,72,5),(5,59,11),(6,15,41),(9,270,66),(10,64,135),(20,173,291),(21,47,174),(11,302,245),(12,251,194),(17,51,94),(22,304,121),(23,69,300),(24,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,24,1),(7,88,7),(18,78,181),(8,185,160),(16,196,292),(19,253,75),(14,101,126),(3,131,66),(4,164,109),(9,214,29),(10,241,49),(20,105,245),(21,10,139),(11,96,73),(12,162,134),(17,16,66),(22,113,244),(23,76,4),(24,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,14,7),(7,131,79),(18,32,150),(8,194,190),(16,69,162),(19,8,148),(14,50,82),(3,203,180),(4,196,173),(9,167,268),(10,158,250),(20,180,299),(21,59,198),(11,121,109),(12,51,38),(17,24,81),(22,114,259),(23,57,278),(24,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,32,16),(7,101,3),(18,156,47),(8,56,78),(16,101,202),(19,114,255),(15,26,50),(5,66,7),(6,34,49),(9,78,170),(10,11,113),(20,293,142),(21,173,3),(11,186,204),(12,235,246),(17,28,90),(22,203,57),(23,259,179),(24,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,12,28),(7,63,60),(18,175,67),(8,204,228),(16,191,5),(19,38,177),(14,25,58),(3,28,88),(4,121,171),(9,169,281),(10,92,185),(20,119,257),(21,15,146),(11,132,154),(12,144,173),(17,144,192),(22,260,122),(23,81,11),(24,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,6,25),(7,44,86),(18,185,89),(8,93,123),(16,151,261),(19,195,26),(14,117,18),(3,50,123),(4,174,4),(9,67,153),(10,195,23),(20,243,62),(21,132,276),(11,157,184),(12,45,74),(17,212,266),(22,14,176),(23,63,299),(24,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,6,25),(7,82,86),(18,141,49),(8,284,20),(16,179,293),(19,21,163),(13,22,46),(3,164,233),(4,156,225),(9,173,6),(10,1,102),(20,255,70),(21,96,245),(11,27,66),(12,114,143),(17,135,189),(22,125,290),(23,35,248),(24,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,20,10),(7,81,53),(18,248,204),(8,81,150),(16,92,211),(19,207,46),(15,61,9),(5,33,10),(6,18,69),(9,42,142),(10,145,259),(20,306,158),(21,175,17),(11,217,285),(12,225,281),(17,159,210),(22,52,231),(23,264,182),(24,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,22),(7,41,108),(18,262,219),(8,231,4),(16,182,15),(19,136,278),(14,90,140),(3,176,107),(4,67,231),(9,130,246),(10,212,59),(20,126,271),(21,20,158),(11,166,236),(12,130,207),(17,260,23),(22,101,293),(23,84,18),(24,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,27,19),(7,18,130),(18,14,241),(8,118,191),(16,145,268),(19,290,127),(14,42,94),(3,195,140),(4,131,65),(9,22,127),(10,55,159),(20,254,77),(21,134,283),(11,187,267),(12,26,108),(17,43,107),(22,159,50),(23,65,304),(24,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,27,19),(7,57,130),(18,230,206),(8,12,90),(16,172,6),(19,116,261),(13,63,7),(3,65,17),(4,107,56),(9,133,254),(10,131,247),(20,260,90),(21,101,253),(11,67,147),(12,102,183),(17,249,18),(22,271,153),(23,36,256),(24,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,23,28),(7,92,42),(18,213,194),(8,245,30),(16,50,177),(19,197,32),(14,34,92),(3,10,210),(4,105,61),(9,91,202),(10,141,262),(20,195,17),(21,65,214),(11,189,276),(12,20,109),(17,270,41),(22,106,302),(23,61,296),(24,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,23,28),(7,109,42),(18,22,42),(8,200,23),(16,127,264),(19,287,130),(14,56,116),(3,122,162),(4,179,217),(9,8,126),(10,56,175),(20,262,100),(21,127,279),(11,170,290),(12,219,30),(17,236,12),(22,135,41),(23,103,31),(24,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,32,16),(7,25,3),(18,97,126),(8,227,48),(16,27,160),(19,73,226),(15,56,12),(5,14,27),(6,29,46),(9,100,222),(10,22,151),(20,207,29),(21,55,208),(11,140,264),(12,209,19),(17,234,11),(22,291,194),(23,77,15),(24,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,15,13),(7,128,49),(18,107,133),(8,141,258),(16,138,276),(19,74,227),(14,103,28),(3,104,156),(4,80,134),(9,256,104),(10,173,33),(20,259,95),(21,137,289),(11,222,40),(12,17,140),(17,168,226),(22,5,222),(23,66,1),(24,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,15,13),(7,35,49),(18,57,96),(8,33,159),(16,164,16),(19,209,54),(13,13,53),(3,208,34),(4,55,127),(9,96,220),(10,261,112),(20,267,107),(21,104,260),(11,99,226),(12,88,216),(17,85,155),(22,118,26),(23,38,265),(24,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,29,31),(7,34,14),(18,174,246),(8,133,286),(16,78,232),(19,93,245),(15,53,15),(5,50,15),(6,67,32),(9,226,95),(10,125,270),(20,10,181),(21,181,33),(11,286,148),(12,200,52),(17,105,178),(22,45,278),(23,270,193),(24,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,11,22),(7,89,91),(18,114,197),(8,221,94),(16,119,273),(19,69,229),(14,119,53),(3,20,177),(4,135,46),(9,237,103),(10,174,46),(20,269,116),(21,129,286),(11,205,72),(12,206,66),(17,71,148),(22,284,212),(23,105,34),(24,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,12,28),(7,45,60),(18,135,217),(8,229,99),(16,219,75),(19,225,67),(13,9,55),(3,87,231),(4,161,79),(9,221,94),(10,86,229),(20,79,246),(21,233,84),(11,249,110),(12,75,241),(17,230,14),(22,167,99),(23,221,146),(24,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,3,7),(7,107,96),(18,199,27),(8,162,31),(16,129,284),(19,169,19),(14,29,100),(3,1,171),(4,31,194),(9,207,77),(10,31,169),(20,266,113),(21,140,297),(11,258,125),(12,6,179),(17,283,67),(22,152,88),(23,70,6),(24,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,3,7),(7,9,96),(18,153,249),(8,51,226),(16,154,20),(19,1,157),(13,52,12),(3,119,52),(4,11,182),(9,57,193),(10,109,257),(20,276,124),(21,106,267),(11,136,304),(12,70,244),(17,202,278),(22,264,193),(23,40,272),(24,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,17,25),(7,8,66),(18,261,139),(8,153,53),(16,71,240),(19,185,35),(15,10,57),(5,16,21),(6,51,53),(9,183,71),(10,254,132),(20,18,193),(21,184,40),(11,19,227),(12,185,89),(17,216,6),(22,189,144),(23,274,197),(24,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,30,4),(7,106,119),(18,15,158),(8,5,209),(16,159,35),(19,110,270),(14,139,87),(3,132,153),(4,166,187),(9,15,157),(10,52,202),(20,156,296),(21,26,183),(11,270,172),(12,99,1),(17,35,123),(22,241,196),(23,93,30),(24,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,22),(7,20,108),(18,225,111),(8,252,166),(16,209,82),(19,12,170),(13,49,14),(3,220,15),(4,119,142),(9,180,70),(10,207,95),(20,89,258),(21,236,91),(11,282,192),(12,59,268),(17,62,151),(22,15,275),(23,225,154),(24,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,2,1),(7,75,123),(18,65,77),(8,198,206),(16,254,53),(19,60,307),(15,70,62),(5,19,25),(6,52,56),(9,112,199),(10,239,60),(20,157,71),(21,225,156),(11,229,238),(12,284,290),(17,271,177),(22,297,301),(23,16,284),(24,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,9,10),(7,52,72),(18,48,79),(8,134,152),(16,37,142),(19,281,212),(13,77,65),(3,22,76),(4,205,17),(9,208,37),(10,223,48),(20,86,14),(21,151,89),(11,75,95),(12,170,191),(17,83,276),(22,206,221),(23,74,53),(24,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,5,19),(7,87,111),(18,34,63),(8,65,95),(16,208,25),(19,52,295),(14,52,45),(3,211,26),(4,202,24),(9,159,271),(10,235,62),(20,13,272),(21,109,49),(11,196,219),(12,96,118),(17,97,300),(22,46,56),(23,108,71),(24,0,127),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_4 : checkRows orbitTable [2072408, 2073570, 2073624, 2074298, 2074590, 2082780, 2083074, 2083748, 2085540, 2092230, 2092470, 2092524, 2093490, 2094990, 2100758, 2101920, 2101974, 2102648, 2104440, 2111130, 2111424, 2112390, 2113890, 2119658, 2120820, 2120874] [
  [(0,0,0),(0,0,1),(1,10,5),(2,23,28),(7,51,42),(18,162,228),(8,219,279),(16,246,63),(19,162,103),(15,27,24),(5,70,30),(6,38,3),(9,74,175),(10,91,194),(20,165,91),(21,228,166),(11,265,8),(12,269,21),(17,102,5),(22,139,161),(23,20,293),(24,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,5,19),(7,103,111),(18,103,183),(8,26,84),(16,286,105),(19,146,78),(14,76,74),(3,77,216),(4,40,180),(9,79,184),(10,144,256),(20,88,24),(21,177,110),(11,179,246),(12,279,39),(17,68,272),(22,67,102),(23,152,121),(24,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,6,25),(7,62,86),(18,127,203),(8,28,88),(16,90,205),(19,294,232),(13,71,70),(3,145,41),(4,70,208),(9,72,171),(10,54,157),(20,228,168),(21,278,218),(11,218,281),(12,156,217),(17,228,149),(22,270,300),(23,266,235),(24,0,130),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,14,7),(7,19,79),(18,182,259),(8,47,115),(16,180,8),(19,239,179),(15,65,66),(5,3,46),(6,64,35),(9,164,13),(10,115,227),(20,25,280),(21,100,43),(11,151,209),(12,265,27),(17,64,269),(22,229,263),(23,129,101),(24,0,131),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,30,4),(7,122,119),(18,187,8),(8,257,24),(16,294,115),(19,240,180),(14,118,121),(3,57,212),(4,176,93),(9,56,155),(10,275,105),(20,85,22),(21,191,124),(11,232,292),(12,90,152),(17,282,193),(22,250,288),(23,120,83),(24,0,132),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,24,1),(7,120,7),(18,3,144),(8,103,199),(16,32,161),(19,178,122),(14,91,98),(3,185,193),(4,74,88),(9,120,251),(10,10,139),(20,281,231),(21,71,14),(11,244,38),(12,175,274),(17,30,240),(22,38,87),(23,138,114),(24,0,133),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,27,19),(7,39,130),(18,215,91),(8,49,158),(16,79,212),(19,79,23),(13,18,29),(3,45,56),(4,25,35),(9,26,143),(10,172,28),(20,235,178),(21,281,227),(11,256,58),(12,139,245),(17,61,273),(22,116,160),(23,271,240),(24,0,134),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,2,1),(7,129,123),(18,9,152),(8,76,183),(16,173,19),(19,25,280),(15,21,32),(5,43,53),(6,48,55),(9,124,260),(10,244,94),(20,32,290),(21,103,51),(11,183,291),(12,255,63),(17,185,110),(22,69,133),(23,131,106),(24,0,135),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,14,7),(7,40,79),(18,216,112),(8,117,232),(16,195,38),(19,242,189),(14,36,54),(3,19,64),(4,111,154),(9,82,206),(10,209,69),(20,30,288),(21,111,63),(11,268,81),(12,62,188),(17,44,256),(22,39,96),(23,111,79),(24,0,136),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,12,28),(7,99,60),(18,95,33),(8,126,272),(16,26,168),(19,275,219),(14,13,33),(3,92,209),(4,28,150),(9,85,217),(10,143,2),(20,286,244),(21,73,23),(11,277,124),(12,165,10),(17,160,86),(22,183,265),(23,141,119),(24,0,137),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,14,7),(7,58,79),(18,25,220),(8,72,218),(16,269,123),(19,22,282),(14,57,84),(3,130,9),(4,181,71),(9,278,131),(10,123,266),(20,110,50),(21,182,128),(11,252,101),(12,252,110),(17,10,229),(22,60,145),(23,158,128),(24,0,138),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,15,13),(7,13,49),(18,45,244),(8,77,223),(16,73,224),(19,176,126),(13,59,79),(3,189,75),(4,211,101),(9,262,119),(10,29,163),(20,241,192),(21,284,232),(11,288,141),(12,127,278),(17,184,113),(22,262,36),(23,275,243),(24,0,139),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,6,25),(7,82,86),(18,110,49),(8,9,163),(16,279,133),(19,121,66),(14,104,133),(3,115,5),(4,87,216),(9,242,108),(10,252,116),(20,106,46),(21,197,141),(11,295,158),(12,58,221),(17,222,162),(22,242,22),(23,124,97),(24,0,140),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,2,1),(7,15,123),(18,46,263),(8,140,6),(16,186,43),(19,28,288),(14,99,129),(3,169,81),(4,59,212),(9,46,178),(10,68,205),(20,41,297),(21,115,74),(11,296,165),(12,54,223),(17,169,96),(22,185,273),(23,115,87),(24,0,141),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,20,10),(7,116,53),(18,178,167),(8,296,189),(16,222,87),(19,138,91),(15,54,73),(5,51,45),(6,68,61),(9,215,98),(10,192,74),(20,187,140),(21,234,190),(11,61,260),(12,236,126),(17,171,103),(22,285,71),(23,24,2),(24,0,142),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,2,1),(7,37,123),(18,119,117),(8,97,295),(16,262,131),(19,119,68),(14,120,17),(3,27,25),(4,138,136),(9,227,106),(10,253,129),(20,121,63),(21,185,135),(11,283,181),(12,242,141),(17,140,73),(22,218,11),(23,160,132),(24,0,143),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,3,7),(7,124,96),(18,140,138),(8,101,2),(16,65,233),(19,272,224),(13,10,34),(3,98,97),(4,167,165),(9,213,97),(10,155,36),(20,252,209),(21,285,243),(11,20,221),(12,116,12),(17,4,231),(22,108,204),(23,279,247),(24,0,144),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,11,22),(7,89,91),(18,193,197),(8,124,25),(16,155,30),(19,214,168),(15,13,37),(5,62,65),(6,16,19),(9,51,196),(10,221,99),(20,52,4),(21,108,68),(11,254,155),(12,233,129),(17,136,70),(22,62,165),(23,135,116),(24,0,145),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,23,28),(7,125,42),(18,142,155),(8,161,75),(16,178,49),(19,125,76),(14,23,60),(3,69,101),(4,13,39),(9,279,148),(10,188,79),(20,49,3),(21,119,82),(11,26,248),(12,36,247),(17,286,214),(22,34,140),(23,117,91),(24,0,146),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,21,16),(7,56,22),(18,19,75),(8,168,116),(16,12,185),(19,156,113),(14,141,46),(3,142,3),(4,170,36),(9,2,161),(10,121,9),(20,294,270),(21,81,38),(11,33,284),(12,133,79),(17,106,46),(22,174,306),(23,151,126),(24,0,147),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,24,1),(7,104,7),(18,229,30),(8,125,66),(16,56,241),(19,57,16),(13,50,83),(3,226,117),(4,124,220),(9,168,73),(10,6,171),(20,256,221),(21,288,251),(11,52,299),(12,104,49),(17,134,75),(22,255,70),(23,283,254),(24,0,148),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,15,13),(7,35,49),(18,31,96),(8,50,7),(16,263,149),(19,4,273),(14,93,144),(3,159,38),(4,219,115),(9,152,59),(10,231,124),(20,127,75),(21,201,160),(11,64,9),(12,31,282),(17,179,124),(22,235,58),(23,127,110),(24,0,149),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,11,22),(7,105,91),(18,231,44),(8,184,147),(16,170,61),(19,215,181),(14,88,142),(3,213,118),(4,204,106),(9,230,121),(10,47,211),(20,57,15),(21,122,90),(11,65,21),(12,22,283),(17,117,56),(22,177,6),(23,123,100),(24,0,150),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,29,31),(7,73,14),(18,94,210),(8,43,29),(16,201,102),(19,15,289),(15,49,3),(5,72,58),(6,39,23),(9,134,47),(10,170,84),(20,203,169),(21,242,205),(11,134,117),(12,210,201),(17,120,65),(22,276,120),(23,28,13),(24,0,151),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,11,22),(7,121,91),(18,37,160),(8,145,138),(16,249,147),(19,2,276),(14,105,27),(3,80,61),(4,41,26),(9,141,58),(10,233,136),(20,138,96),(21,193,153),(11,49,36),(12,222,212),(17,88,29),(22,207,53),(23,165,144),(24,0,152),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,12,28),(7,84,60),(18,56,184),(8,149,142),(16,45,248),(19,155,117),(13,5,41),(3,149,129),(4,72,53),(9,129,45),(10,137,44),(20,265,232),(21,290,259),(11,87,82),(12,93,84),(17,244,200),(22,95,243),(23,287,262),(24,0,153),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (checkRows_sound orbitTable_ok rowChunk_4))))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 :=
  A249609OrbitProof.all_rows
