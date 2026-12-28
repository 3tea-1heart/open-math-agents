import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib.Tactic

/- Binary long-division shared-orbit parity certificate for column 22 (169 rows, 25 orbits). -/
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
private def orb1 : Orbit := (3556553, 1483751, [
  (360,837105,1), (720,190459,0), (1080,3100366,0), (1440,2453720,1), (1800,1807074,0), (2160,1160428,1), 
  (2520,513782,1), (2880,3423689,0), (2999,2945577,0), (3240,2777043,0), (3600,2130397,0), (3960,1483751,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 5998351241, [
  (119,193795543,0), (1080,2200922606,1), (7560,9664834061,0), (7679,2027036953,1), (8640,5867405426,1), (15120,3248489126,1), 
  (15239,3860278363,1), (16200,9533888246,1), (22680,6914971946,0), (22799,5693519773,0), (23760,3117543311,0), (30240,498627011,1), 
  (30359,7526761183,1), (31320,6784026131,0), (37800,4165109831,1), (37919,9360002593,1), (38880,367681196,0), (45360,7831592651,1), 
  (45479,1110416248,0), (46440,4034164016,1), (52920,1415247716,0), (53039,2943657658,1), (54000,7700646836,0), (60480,5081730536,0), 
  (60599,4776899068,1), (61560,1284301901,0), (68040,8748213356,0), (68159,6610140478,0), (69120,4950784721,1), (75600,2331868421,1), 
  (75719,8443381888,1), (76680,8617267541,1), (83160,5998351241,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 340468054081, [
  (999180,121135789006,1), (1171919,130508243828,1), (1551719,196287284078,1), (1568700,195924019831,0), (1586700,235079386081,0), (2041319,34180117703,1), 
  (2065259,219502021778,0), (2080919,340727628203,0), (2134800,98001040831,1), (2268000,244036237831,0), (2835000,40285142206,1), (2969219,31419985328,0), 
  (3029159,136135161278,1), (3267180,24703972756,1), (3458819,228599102078,1), (3498419,175860329453,1), (4386719,225838969703,0), (4402800,1569224581,0), 
  (4421700,294182757331,0), (4446659,330554145653,0), (5183759,287937504278,1), (5254200,129043889206,0), (5875380,165307782256,1), (6442380,320842969756,0), 
  (6577319,297034584578,1), (6689700,197750941081,0), (7237800,60672595831,0), (7505219,294274452203,1), (8034419,79428513203,1), (8089200,188147260456,1), 
  (8107200,227302626706,0), (8259419,24744316328,0), (8370180,346661810881,1), (8639219,90523356578,0), (8710380,224411153506,0), (8922719,129407153453,0), 
  (9220680,220678309006,0), (9412319,326586270203,0), (9505800,323527062706,1), (9719759,191505688028,1), (10116659,30371233778,0), (10357200,91715444206,0), 
  (10375200,130870810456,1), (10978380,127979337256,0), (11152919,147863995703,1), (11377919,93179798828,0), (11661419,132063595703,0), (11907000,13844160331,1), 
  (12530819,35735469578,0), (12554759,221057373653,1), (12570419,342282980078,1), (12624300,101111744581,0), (12643200,34438994206,0), (12795419,287598783203,0), 
  (13191300,256646932081,1), (13324500,43395845956,0), (13756680,27814676506,0), (13987919,177415681328,0), (14212919,122731484453,0), (14255759,95073871778,0), 
  (14323680,183349864006,1), (14592719,188510524703,1), (14663880,61099206631,0), (14893200,258138094831,1), (14911200,297293461081,1), (15459300,160215115831,1), 
  (15592500,306250312831,0), (15649319,104170952078,1), (15673259,289492856153,0), (15688919,51432179453,0), (16070159,128358401903,0), (16591680,86918047756,1), 
  (17161200,161706278581,1), (17179200,200861644831,1), (17331419,191166966953,0), (17711219,256946007203,0), (17727300,63783299581,1), (17746200,356396832331,0), 
  (17860500,209818496581,1), (18484319,133722637703,0), (18523919,80983865078,0), (18859680,349772514631,0), (19128719,92078708453,0), (19188659,196793884403,1), 
  (19447200,104429828581,1), (20014200,259965016081,1), (20128500,113386680331,1), (20209259,193061039903,1), (20224919,314286646328,0), (20449919,259602449453,0), 
  (20546219,286497692828,0), (20606159,31926585653,1), (20846700,94826147956,0), (20864700,133981514206,0), (21127680,253340698381,0), (21602819,202158120203,0), 
  (21626759,28193741153,0), (22247219,160514190953,0), (22545180,282892384006,0), (22776419,304954535078,0), (23020319,37290821453,1), (23059919,343838331953,0), 
  (23132700,37549697956,0), (23664719,354933175328,0), (23680800,259757635831,1), (23724659,100362068153,1), (24745259,96629223653,1), (25382700,261248798581,1), 
  (26162759,291048208028,1), (26559659,129913753778,1), (26570880,93761596006,0), (26783219,64082374703,0), (27421380,327064377256,0), (27595919,247406515703,0), 
  (27820919,192722318828,1), (28200719,258501359078,1), (28216800,66894003331,0), (28235700,221252956,1), (28260659,3930251903,1), (28729919,43655420078,0), 
  (29349180,352883218381,0), (29678159,198349236278,1), (29689380,230632561006,0), (30415259,155732594903,1), (30484800,329748470206,0), (30485700,223920353581,1), 
  (30698759,194616391778,0), (31051800,125997374581,1), (31095659,33481937528,0), (31617180,256451402131,0), (31832759,350151579278,0), (31903200,253472039206,1), 
  (32092319,203713472078,1), (32131919,150974699453,0), (32184180,52700306506,1), (32356919,96290502578,0), (32524380,289735932256,1), (32736719,162069542828,0), 
  (32796659,266784718778,1), (33265919,306509886953,0), (33453000,175600755331,1), (33604200,1505035456,0), (33885180,160019585881,1), (34189200,196195589206,1), 
  (34214159,101917420028,1), (34452180,315554773381,0), (34683419,141642588203,0), (35302680,189571271506,0), (35348159,257452607528,0), (35587800,292420025206,0), 
  (36384419,15659086328,0), (36439200,60608406706,1), (36457200,99763772956,1), (37060380,96872299756,0), (37272719,65637726578,0), (37786259,88852464278,0), 
  (37801919,210078070703,1), (37989000,342023405956,1), (38690219,260056710953,1), (38725200,3331956706,0), (38750159,5485603778,0), (39219419,45210771953,0), 
  (39273300,225539894581,1), (39328380,440483506,1), (39487259,322155245528,0), (40167659,199904588153,1), (40405680,152242826506,0), (40745880,29992169131,1), 
  (40904759,157287946778,1), (40920419,278513553203,1), (40993200,266186423581,1), (41428919,262713153203,1), (41541300,129108078331,1), (41560200,62435327956,0), 
  (42562919,58962057578,1), (43013880,292846636006,1), (43226219,163624894703,0), (43715819,1517728328,0), (43755419,308065238828,0), (43809300,32676262081,1), 
  (43828200,325289794831,1), (44023259,225723429278,0), (44420159,64588975028,0), (44509500,334246646581,1), (44660700,160150926706,1), (44941680,318665477131,0), 
  (45456419,182081736953,1), (46077300,295530728956,1), (46096200,228857978581,0), (46777500,237814830331,1), (46834319,69953210828,1), (46858259,255275114903,1), 
  (46873919,17214438203,0), (47209680,222233660881,1), (47255159,94140660653,0), (47513700,258409664206,1), (47549880,99983003506,1), (48116880,255518191006,0), 
  (48291419,211633422578,0), (48345300,199098912706,0), (48516419,156949225703,1), (48896219,222728265953,0), (48956159,327443441903,1), (49045500,141383014081,1), 
  (49196700,326573577331,1), (49214700,6442660456,1), (49669319,99504896453,1), (49781700,161977847956,0), (49976759,323710597403,0), (49992419,85649920703,1), 
  (50373659,162576143153,1), (50384880,159086374756,0), (50895180,155353530256,1), (51313500,44951197831,0), (51464700,230141761081,1), (51634919,225384708203,1), 
  (52652880,62654558506,0), (52731000,74502883456,1), (52827419,115201606328,1), (53163180,58921714006,0), (54070380,92206244131,1), (54512759,227278781153,1), 
  (54849719,320715434078,1), (54865800,191322153331,0), (54909659,66144326903,0), (54999000,337357350331,0), (55945919,183637088828,0), (55998180,118025085256,1), 
  (56585700,231968682331,0), (57133800,94890337081,0), (57363419,18769790078,0), (57588419,323371876328,1), (58028159,134579809403,1), (58266180,21593269006,0), 
  (58606380,258628894756,0), (58741319,265927547078,1), (59005919,158504577578,1), (59385719,224283617828,0), (59420700,291072053581,1), (60253200,125933185456,0), 
  (60271200,165088551706,1), (60863159,164131495028,1), (60874380,162197078506,1), (61669800,261312987706,1), (61859819,334363029578,1), (62124419,226940060078,1), 
  (62521200,29501369206,0), (62539200,68656735456,1), (62564159,38147993153,0), (62993819,130611933953,1), (63033419,77873161328,0), (63087300,290864673331,1), 
  (63277319,169495730828,1), (63541919,62072761328,1), (63652680,62032417756,0), (63921719,127851801578,1), (63981659,232566977528,0), (64219680,217567605256,1), 
  (64638000,107165272831,1), (64789200,292355836081,1), (64807200,331511202331,1), (65488500,340468054081,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 38481797818, [
  (199199,298627140659,1), (437220,159121801918,0), (1049699,172643638784,1), (1134000,181574170318,0), (1275300,337415490568,1), (1333199,10887043784,0), 
  (1417500,217347263443,0), (1486019,191275272959,1), (1571220,302214174418,1), (1769519,29518677959,1), (1798020,115260879043,0), (2041319,164147961209,1), 
  (2409300,121221579943,0), (2620019,262821459209,0), (2683800,41799881818,1), (2705220,86020263793,0), (2903519,101064864209,0), (2932020,258353251543,1), 
  (3546119,45798027584,0), (3988019,155230610459,0), (4271519,352760298584,1), (4412700,326113266943,0), (4951800,327984626818,1), (4963619,314873901959,0), 
  (5953500,71144187193,1), (6085800,111790716193,0), (6152699,135315193784,1), (6436199,332844881909,1), (6492899,84921793034,0), (6680700,253011728818,1), 
  (6860819,288576111209,1), (7439519,27963326084,1), (7570199,45104785034,0), (7814700,36817818193,1), (8006519,63736419209,1), (8278319,198365702459,1), 
  (8807519,279658760459,1), (9091019,117902165459,1), (9140519,135282605459,0), (9232200,215683283818,0), (9496800,296976341818,0), (9499619,241772363834,1), 
  (9783119,80015768834,1), (9792720,261775025668,0), (10066619,277545456959,1), (10366200,358775656318,0), (10508519,27691756709,1), (10630800,80782431193,0), 
  (12344220,224446580668,1), (12571020,37493285293,1), (12673199,7776340034,1), (12956699,205306028159,0), (13182300,43453986193,0), (13296899,154912627409,1), 
  (13664819,358566945584,0), (13960019,259710755459,0), (14612220,151345042543,1), (15328019,152119906709,1), (15724800,250217033068,0), (15736619,275990105084,1), 
  (15746220,294437415043,0), (15895019,187892999834,0), (16020119,114233510084,0), (16726500,352662876568,1), (17142300,69796215568,0), (17453700,175244135068,0), 
  (17776199,329734178159,1), (18116399,279340777409,1), (18276300,212888588068,1), (18399899,117584182409,1), (18524520,70155674668,0), (18626699,203750676284,1), 
  (18910199,41994081284,1), (18994500,279561338443,1), (19193699,239523769409,1), (19334819,357011593709,0), (19346519,60625715459,0), (19721700,102142596943,0), 
  (20197019,293928496709,1), (20480519,132171901709,1), (20544300,139787049943,0), (20764019,329701589834,0), (20855700,245234969443,0), (21139200,281008062568,0), 
  (21565019,186337647959,1), (21678300,282879422443,1), (22132019,222110741084,0), (22540619,345980939459,1), (22821300,181880303068,1), (22824119,184224344459,1), 
  (23407200,207906524443,0), (23671800,289199582443,1), (23729699,166422231284,1), (23955300,324972675568,0), (23967720,253998266293,1), (24013199,4665636284,0), 
  (24069899,116028830534,0), (24251220,289771359418,0), (24353399,313558518659,1), (24636899,151801923659,0), (25385220,73577448793,1), (25583519,94843456709,1), 
  (25612020,245910436543,0), (26138819,67716144959,0), (26365500,131802910318,0), (26519220,216669821293,1), (26717519,166389642959,0), (26746020,29716525918,1), 
  (27001019,4633047959,1), (27357300,35677226818,1), (27360119,111122806334,1), (27499500,274895282818,1), (27643619,308652494459,0), (28369019,256328482334,0), 
  (28774800,214542692443,0), (29014020,315901270918,0), (29049300,135120994318,1), (29070720,179341376293,0), (29297520,351674364043,0), (29899800,242440273693,1), 
  (29966699,200639972534,1), (30431520,135480453418,1), (30533699,236413065659,0), (30590399,347776259909,0), (30674819,353900889959,0), (30958319,192144294959,1), 
  (31317300,62019456193,0), (31537019,290817792959,0), (31565520,278572825918,1), (31820519,129061197959,1), (32104019,326590886084,1), (32319000,164465299693,1), 
  (33046200,346332841318,1), (33597119,145340547584,0), (34180200,130138930693,0), (35693399,310447814909,0), (35862300,31011171193,1), (35976899,148691219909,0), 
  (36158220,355096138168,0), (36448200,57037392568,0), (36827399,22707718034,1), (36911819,28832348084,1), (36996300,174103543693,0), (37110899,220237406159,1), 
  (37774019,325035534209,0), (38057519,163278939209,1), (38130300,317195916193,1), (38341019,1522344209,1), (39264300,101002005568,1), (39406500,340220061568,0), 
  (39425519,55688090459,1), (39560220,65800689418,1), (40117619,17801693834,0), (40398300,244094378068,0), (40540500,124026150943,1), (40681800,279867471193,0), 
  (40694220,208893061918,1), (40921020,21939766543,0), (40977720,244666155043,0), (41204520,57712859668,0), (41532300,27900467443,0), (41590199,35772673784,1), 
  (41646899,147135868034,1), (41674500,267118523443,0), (41815800,63673560568,1), (41828220,351985434418,1), (41930399,344665556159,0), (42111720,28472244418,1), 
  (42213899,182908961159,1), (42338520,200805232168,0), (42808500,50924612818,0), (43160519,125950494209,0), (43224300,127344234943,1), (43291199,143091953159,0), 
  (43432319,260579777459,1), (43472520,343897604668,0), (43999319,296352870584,1), (44294519,197496680459,1), (44358300,270436607443,0), (44578019,35740085459,0), 
  (44669700,16598243818,0), (44861519,233269773584,0), (44953200,52371336943,1), (45492300,54242696818,1), (45946019,287435519834,1), (46087200,195463709443,1), 
  (46354619,52019435084,0), (46626300,197335069318,0), (47221200,338556081943,1), (47827199,69990415034,1), (48450899,217126702409,1), (48734399,55370107409,0), 
  (48818819,61494737459,1), (48903300,239428322443,0), (49669319,294797518709,1), (49681019,357697923584,0), (50037300,23234411818,0), (50333220,347319378793,0), 
  (50482019,214333981709,0), (51049019,250107074834,1), (51171300,166326784318,0), (51174119,176447585084,1), (51467220,131125468168,1), (51694020,303458455918,1), 
  (52305300,309419156818,0), (52588800,345192249943,1), (52591619,86237176334,1), (52828020,87264545293,0), (52884720,309990933793,1), (53722800,128998339318,1), 
  (53780699,265964751284,0), (54018720,93797023168,1), (54064199,104208156284,1), (54245520,266130010918,1), (54347699,301737844409,1), (54856800,272090711818,0), 
  (54999000,152022484693,1), (55055819,95712478709,1), (55351019,356142571709,0), (56133000,295114857193,1), (56265300,335761386193,1), (56513520,193028472793,1), 
  (57002519,86795127959,1), (57267000,78920946568,0), (57286019,284324816084,0), (57411119,210665326334,1), (57647520,336120845293,1), (57694619,48908731334,1), 
  (57978119,246438419459,0), (57994200,260788488193,0), (58401000,222013319068,1), (58533300,262659848068,0), (59128200,44594577568,0), (59507399,16486310534,0), 
  (59790899,214015998659,1), (60262200,187686950068,0), (60301199,138425897534,1), (60584699,335955585659,0), (60924899,285562184909,1), (61009319,291686814959,0), 
  (61084800,225331403068,1), (61292819,129930219959,0), (61396200,330779322568,1), (61576319,327459908084,0), (61871519,228603717959,1), (61944300,88559190568,1), 
  (62155019,66847122959,1), (62240220,53357874418,1), (62530200,114585411943,1), (63078300,231651563068,0), (63239519,121012869209,1), (63523019,318542557334,1), 
  (63648119,244883067584,0), (63931619,83126472584,0), (64212300,15457652443,0), (64215119,280656160709,0), (64508220,339542619418,0), (64791720,16029429418,1), 
  (65018520,188362417168,0), (65346300,158550024943,1), (65404199,101097452534,0), (65488500,38481797818,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 267006727681, [
  (244739,261794096603,1), (1757700,174307755931,0), (2835000,326110098931,0), (3079739,291345782228,1), (4536000,74143095181,0), (4780739,165362280353,1), 
  (5103000,229678282681,1), (5177639,4227826103,1), (5443200,107427625306,1), (6198239,494981603,1), (6595139,198646810478,0), (7371000,133246466431,0), 
  (8012639,33779511728,0), (11131139,102214994228,1), (11907000,299669117056,1), (12151739,98482149728,0), (12247200,177418459681,0), (12814200,332953647181,0), 
  (13324500,329220802681,0), (15082200,236521830931,1), (15270239,166917632228,0), (16687739,2050333478,1), (17084639,200202162353,0), (17350200,140090014681,0), 
  (17860500,136357170181,0), (20128500,39925353931,0), (20203139,268637644853,0), (21035700,73209884056,0), (22357739,61153704728,0), (22396500,302779820806,0), 
  (22963500,99028725181,1), (23321639,337073127353,1), (24739139,172205828603,0), (26156639,7338529853,1), (26893739,324008171603,1), (27839700,143200718431,0), 
  (28350000,139467873931,1), (31429739,227576355353,1), (31525200,76320587806,0), (31826639,66441901103,1), (33793200,339175054681,0), (35228639,173761180478,0), 
  (36362639,329296367978,1), (37780139,164429069228,0), (38556000,64810983931,1), (39406500,298113765181,0), (40501739,34712722853,0), (41674500,201681948931,0), 
  (43336739,64264408478,0), (44509500,260785320181,1), (44849700,138534662806,1), (46455239,132699890978,1), (46777500,164353503931,0), (46852139,330851719853,0), 
  (47117700,42102846556,0), (47872739,327118875353,0), (51653700,208525497181,1), (52408739,230687059103,1), (52805639,69552604853,0), (53921700,112093680931,1), 
  (54506639,302855386103,0), (54999000,263896023931,1), (56756700,171197052181,0), (57341639,332407071728,0), (58078739,289790430353,0), (59042639,206423569853,1), 
  (59535000,71032391431,1), (60460139,41556271103,1), (61803000,333886858306,0), (61877639,235975255478,0), (62370000,130135762681,1), (62614739,193358614103,0), 
  (62710200,7885105306,0), (64978200,270739572181,0), (64996139,304410737978,1), (65488500,267006727681,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 67699041643, [
  (1417500,246564507268,1), (2268000,353883786643,1), (2551500,30370596643,1), (2778300,202703584393,1), (3685500,173462969143,1), (3912300,345795956893,0), 
  (4043639,299041571984,1), (4667339,86891576234,0), (4894139,173058070109,0), (5177639,11301475109,0), (5461139,208831163234,1), (5953500,100361431018,0), 
  (6180300,272694418768,0), (7314300,56500508143,0), (8731800,235365973768,1), (9997139,135729625109,1), (10280639,333259313234,0), (10337339,85336224359,0), 
  (10904339,121109317484,0), (14175000,59922282268,0), (15819300,51834452518,1), (16517639,8190771359,1), (17141339,155327058734,0), (19221300,121825286893,0), 
  (19278000,344551675393,0), (19504800,157598380018,0), (20638800,300690752518,0), (21772800,84496841893,0), (21960839,279755208734,0), (22244339,117998613734,0), 
  (22471139,204165107609,1), (27499500,304112526643,1), (27857639,5080067609,0), (28197839,313972949984,0), (28860300,260251603768,0), (28991639,76626253859,0), 
  (29275139,274155941984,1), (29767500,231010988518,0), (29994300,44057693143,1), (30901500,14817077893,0), (31185000,50590171018,0), (33811139,201054403859,0), 
  (34094639,39297808859,0), (34434839,348190691234,0), (35512139,308373683234,1), (39406500,10151022268,1), (40671839,23122149359,1), (41238839,58895242484,1), 
  (41674500,296335767268,1), (42808500,80141856643,0), (43942500,223234229143,1), (44226000,259007322268,0), (44452800,72054026893,1), (45586800,215146399393,1), 
  (46058339,183323392484,1), (46720800,358238771893,1), (46852139,305262979484,0), (52011839,20011445609,1), (52295339,217541133734,0), (52447500,218568173518,1), 
  (52805639,141951032609,0), (53372639,177724125734,0), (53581500,2374262893,0), (54999000,181239728518,0), (56133000,324332101018,1), (56359800,137378805643,0), 
  (57908639,104622587609,1), (58248839,54229186859,1), (58815839,90002279984,0), (59326139,14412178859,1), (59761800,207369640018,0), (64145639,138840328859,1), 
  (64712639,174613421984,0), (64769339,285976616234,1), (65052839,124220021234,1), (65488500,67699041643,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 837793111499, [
  (22680,122828961599,0), (45360,466561725974,0), (45479,623794211212,0), (61560,560842712774,1), (68040,810294490349,0), (84240,904575477149,1), 
  (90720,95330340449,0), (106920,189611327249,1), (129600,533344091624,1), (136080,782795869199,0), (136199,252562825687,0), (152280,877076855999,0), 
  (181440,411564483674,0), (197640,505845470474,1), (204120,755297248049,0), (204239,238813515112,1), (220320,849578234849,0), (226800,40333098149,0), 
  (243000,134614084949,0), (288360,822079613699,0), (294840,12834476999,1), (294959,926279043862,0), (311040,107115463799,0), (333720,450848228174,0), 
  (340200,700300005749,0), (356400,794580992549,0), (362880,1044032770124,0), (362999,912529733287,1), (379080,79616842649,0), (385560,329068620224,0), 
  (401760,423349607024,0), (408240,672801384599,0), (424440,767082371399,0), (430920,1016534148974,0), (447120,52118221499,1), (453719,541298347762,0), 
  (476280,645302763449,1), (492480,739583750249,1), (498960,989035527824,0), (515160,24619600349,0), (521640,274071377924,1), (521759,527549037187,0), 
  (537840,368352364724,1), (560520,712085129099,1), (567000,961536906674,0), (583200,1055817893474,0), (605880,340853743574,0), (612479,156317651662,1), 
  (628560,684586507949,0), (635040,934038285524,1), (651240,1028319272324,1), (657720,219074135624,1), (680519,142568341087,1), (696600,657087886799,0), 
  (703080,906539664374,1), (719280,1000820651174,1), (725760,191575514474,1), (741960,285856501274,1), (771120,879041043224,1), (771239,830033869837,0), 
  (787320,973322030024,1), (810000,258357880124,0), (832680,602090644499,0), (839160,851542422074,1), (839279,816284559262,0), (855360,945823408874,1), 
  (861840,136578272174,0), (878040,230859258974,0), (900720,574592023349,1), (929880,109079651024,0), (929999,445053173737,0), (946080,203360637824,1), 
  (952560,452812415399,1), (975240,796545179774,0), (998039,431303863162,0), (1020600,425313794249,0), (1036800,519594781049,0), (1043280,769046558624,1), 
  (1059480,863327545424,1), (1065960,54082408724,0), (1082160,148363395524,0), (1088640,397815173099,1), (1088759,60072477637,0), (1104840,492096159899,0), 
  (1111320,741547937474,0), (1134000,26583787574,0), (1150200,120864774374,0), (1156680,370316551949,1), (1156799,46323167062,0), (1179360,714049316324,0), 
  (1195560,808330303124,1), (1202040,1057782080699,1), (1218240,93366153224,0), (1224720,342817930799,0), (1240920,437098917599,1), (1247519,733788695812,1), 
  (1263600,780831681974,1), (1270080,1030283459549,0), (1286280,65867532074,1), (1292760,315319309649,0), (1308960,409600296449,0), (1315559,720039385237,0), 
  (1338120,1002784838399,1), (1360800,287820688499,1), (1377000,382101675299,0), (1406279,348807999712,1), (1428840,260322067349,0), (1445040,354603054149,0), 
  (1451520,604054831724,0), (1467720,698335818524,1), (1474200,947787596099,1), (1474319,335058689137,1), (1490400,1042068582899,1), (1496880,232823446199,1), 
  (1513080,327104432999,0), (1535760,670837197374,0), (1558440,1014569961749,1), (1564920,205324825049,0), (1565039,1022524217887,0), (1581120,299605811849,0), 
  (1587600,549057589424,0), (1603800,643338576224,0), (1610280,892790353799,0), (1632960,177826203899,1), (1633079,1008774907312,0), (1649160,272107190699,0), 
  (1671840,615839955074,1), (1678320,865291732649,1), (1694520,959572719449,1), (1717200,244608569549,1), (1723680,494060347124,1), (1723799,637543521787,1), 
  (1739880,588341333924,1), (1746360,837793111499,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 617801541274, [
  (145919,770520665912,1), (1466100,271535775274,1), (2653679,148042182362,0), (3071639,403582051562,1), (3207719,837711866912,1), (4092239,425979118562,1), 
  (4592819,406168379537,0), (4762800,826840833274,0), (5759219,893704534412,0), (6225779,226431916862,1), (6569100,495506445274,1), (7314300,938826168274,1), 
  (7654500,953757546274,0), (7800419,938498668412,0), (8174639,515567386562,0), (8675219,495756647537,0), (9120600,607491780274,0), (9195239,537964453562,1), 
  (10084500,290511068149,0), (10308179,316020184862,0), (11672100,719477115274,0), (12247319,574146382037,0), (12417300,84937988899,1), (12636000,402496403149,0), 
  (12903419,1050484003412,0), (13277639,627552721562,1), (13413719,1061682536912,1), (13778219,607741982537,0), (14223600,831462450274,0), (14968800,196923323899,0), 
  (15187500,514481738149,1), (15309000,211854701899,0), (16431779,450402586862,0), (16849739,705942456062,1), (17739000,626467073149,0), (17860500,323840036899,1), 
  (18516719,95809022537,1), (18881219,719727317537,1), (19326600,1055433120274,0), (20290500,738452408149,0), (20412000,435825371899,0), (20514179,539990854862,1), 
  (20932139,795530724062,1), (22623300,532879328899,0), (22842000,850437743149,0), (22963500,547810706899,0), (23619719,207794357537,1), (24429600,201544940899,1), 
  (25174800,644864663899,1), (25393500,962423078149,1), (26035139,907516059062,1), (26535719,887705320037,1), (26981100,313530275899,1), (28066500,771781376899,1), 
  (30277800,868835333899,1), (30618000,883766711899,1), (31274219,375772360037,1), (32659319,1022087722037,0), (32829300,980820668899,1), (33048000,220520233774,1), 
  (34292279,842351259362,1), (35380800,14947154524,0), (35599500,332505568774,0), (35721000,29878532524,1), (35866919,476559161537,0), (37187100,761471615899,1), 
  (37261739,76024946687,1), (38374679,931939527362,0), (39813239,132017614187,0), (40702500,556476238774,0), (41480219,599743030037,1), (41946779,1010329261862,0), 
  (43521419,644537164037,0), (44916239,244002949187,0), (45416819,224192210162,0), (45927000,477819872524,1), (46029179,22058680487,0), (48138300,574873829524,0), 
  (48357000,892432243774,1), (48624419,756522499037,0), (49134719,767721032537,0), (50019239,355988284187,0), (50689800,686859164524,1), (50908500,1004417578774,1), 
  (51030000,701790542524,0), (51132179,134044015487,1), (51686219,823713700037,0), (53241300,798844499524,0), (53460000,38544064399,1), (53581500,813775877524,0), 
  (53727419,868507834037,0), (54101639,445576552187,1), (54237719,879706367537,1), (54602219,425765813162,0), (55047600,467510111524,0), (55122239,467973619187,0), 
  (55792800,910829834524,0), (56011500,150529399399,0), (56235179,246029350487,0), (57255779,268426417487,1), (57599100,579495446524,1), (57673739,523966286687,1), 
  (58174319,504155547662,1), (60150600,691480781524,0), (61114500,374500069399,0), (61338179,358014685487,1), (61756139,613554554687,0), (62358779,380411752487,1), 
  (62776739,635951621687,1), (63666000,486485404399,0), (63787500,183858368149,0), (63933419,14619654662,0), (65253600,915451451524,1), (65328239,691944289187,0), 
  (65998800,280912325149,1), (66217500,598470739399,1), (67879739,747936956687,1), (68380319,728126217662,1), (68550300,392897660149,1), (68992679,525992687987,1), 
  (69546719,137803523162,1), (70013279,548389754987,1), (71320500,822441409399,1), (71442000,519814373149,1), (71587919,182597657162,0), (72908100,173548607149,0), 
  (72982739,859922291687,1), (73872000,934426744399,0), (75459600,285533942149,0), (76034819,896104220162,0), (76423500,1046412079399,1), (76690919,294582992162,1), 
  (77201219,305781525662,0), (77565719,929699820662,0), (78011100,397519277149,0), (78085739,971907626687,1), (78756300,840839000149,0), (78975000,80538565024,0), 
  (79096500,855770378149,0), (80562600,509504612149,1), (81137819,1008089555162,1), (81526500,192523900024,1), (81648000,967755713149,1), (81793919,406568327162,1), 
  (82168139,1061495894687,0), (82304219,417766860662,1), (82668719,1041685155662,1), (83114100,621489947149,0), (83188739,6034112312,1), (83859300,1064809670149,1), 
  (84301679,861948692987,1), (84345419,462560994662,1), (86410800,98936155774,0), (86751000,113867533774,0), (86853179,917941360487,0), (87873779,940338427487,1), 
  (88962300,210921490774,0), (89448419,574546329662,1), (89958719,585744863162,1), (90425279,996331094987,0), (91343819,154201375787,1), (91513800,322906825774,0), 
  (91732500,640465240024,1), (91956179,1029926695487,1), (94065300,434892160774,0), (94551419,686531664662,0), (95061719,697730198162,0), (95426219,243789643787,1), 
  (96616800,546877495774,0), (97613219,753722865662,0), (98079779,86450248112,0), (98423100,215543107774,1), (99654419,798516999662,0), (100164719,809715533162,0), 
  (101719800,770848165774,0), (101938500,10547730649,1), (102060000,785779543774,0), (102162179,176038516112,1), (104271300,882833500774,1), (104490000,122533065649,0), 
  (104757419,910502334662,0), (106822800,994818835774,0), (107041500,234518400649,1), (108183719,523752981287,0), (108285779,310420918112,0), (108629100,663484447774,0), 
  (109374300,28945321399,0), (109714500,43876699399,1), (110735219,579745648787,1), (111180600,775469782774,0), (112411919,621487787,1), (113732100,887455117774,1), 
  (113806739,677946122312,0), (114817500,267847369399,1), (115473719,67812688787,0), (116858819,714128050787,1), (117247500,682459740649,0), (117514919,112606822787,0), 
  (117889139,767534390312,1), (118025219,123805356287,1), (118389719,747723651287,0), (118909739,789931457312,0), (119799000,794445075649,1), (119920500,491818039399,0), 
  (121043279,590384255612,0), (121961819,826113385787,1), (122131800,588871996399,1), (123128219,235790691287,0), (125125679,679972523612,1), (125543639,935512392812,1), 
  (126146279,702369590612,0), (128095139,991505060312,1), (128231219,347776026287,0), (128697779,758362258112,0), (129041100,481508278399,0), (130005000,164527566274,0), 
  (131667239,1069894794812,1), (132167819,1050084055787,0), (132337800,1036813336399,1), (133334219,459761361287,0), (134889300,70939822024,1), (135108000,388498236274,0), 
  (135229500,85871200024,0), (135885719,515754028787,0), (136250219,61813474412,1), (136352279,926340260612,0), (136695600,817464283399,1), (136770239,104021280437,1), 
  (137270819,84210541412,1), (137659500,500483571274,0), (137781000,197856535024,0), (137883179,959935861112,1), (139247100,929449618399,0), (140332500,309841870024,1), 
  (140478419,616540830287,0), (140988719,627739363787,1), (141798600,1041434953399,0), (142543800,406895827024,0), (142986179,1071921196112,0), (144006779,16459413737,0), 
  (144350100,75561439024,1), (144925319,252188543912,0), (145095300,518881162024,1), (145314000,836439576274,1), (145955639,305594883437,1), (146091719,739724698787,1), 
  (146901600,187546774024,0), (147646800,630866497024,0), (147865500,948424911274,1), (149109779,128444748737,1), (149527739,383984617937,0), (150028319,364173878912,1), 
  (150198300,742851832024,0), (150417000,1060410246274,0), (150640679,162040349237,1), (150684419,840511500287,1), (152004600,411517444024,0), (152968500,94536731899,0), 
  (153192179,218033016737,1), (153610139,473572885937,1), (154110719,453762146912,0), (154212779,240430083737,0), (155641500,981753880024,0), (156297719,963695368787,1), 
  (156764279,296422751237,1), (158071500,318507401899,0), (158193000,15880365649,1), (158338919,1008489502787,1), (158713139,585558220937,1), (159213719,565747481912,1), 
  (160623000,430492736899,0), (161867279,408408086237,0), (162210600,859458784024,1), (162955800,224919657649,1), (163174500,542478071899,1), (163296000,239851035649,1), 
  (163952219,53814521912,1), (164316719,677732816912,1), (164762100,971444119024,0), (165507300,336904992649,1), (165726000,654463406899,0), (167388239,775933290437,1), 
  (169865100,117555939649,1), (171052679,609981689237,0), (171470639,865521558437,1), (172073279,632378756237,0), (172991819,868107886412,1), (173161800,672860997649,1), 
  (173380500,990419411899,0), (175932000,24545897524,0), (176573639,977506893437,0), (178483500,136531232524,1), (178707179,777959691737,1), (179727779,800356758737,0), 
  (180071100,565497279649,0), (180646319,1036085888912,0), (181035000,248516567524,0), (181156500,1023748380649,1), (181676639,11633379062,0), (181812719,445763194412,0), 
  (182177219,1069681489412,1), (183586500,360501902524,0), (184830779,912342093737,1), (186259500,169860201274,1), (186405419,546549995912,1), (186915719,557748529412,1), 
  (187280219,103807975037,1), (188470800,266914158274,0), (188689500,584472572524,0), (188811000,281845536274,0), (189933779,1024327428737,0), (190277100,1013438619649,0), 
  (191022300,378899493274,1), (191241000,696457907524,0), (192828600,47565105274,0), (193573800,490884828274,0), (193792500,808443242524,0), (193914000,505816206274,0), 
  (194934719,271785977537,0), (195036779,58453914362,1), (195380100,159550440274,1), (196125300,602870163274,1), (196465500,617801541274,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 445364832151, [
  (850619,515661861488,1), (2381400,1647340761151,0), (2937060,2358945351001,1), (4592819,1460071519988,1), (6365520,1646262383851,1), (8958600,2811366104401,1), 
  (9695819,2747902872488,0), (9937620,215649729226,0), (14606039,106790960588,0), (17225460,3103647828751,0), (17860500,2993031203401,0), (20241900,961430584276,1), 
  (20797560,1673035174126,1), (22769759,2598192107438,1), (26819100,2125455927526,0), (27798120,2763316100476,0), (29915039,736708469963,0), (32975759,1940278264313,1), 
  (35018039,2024539822463,1), (37462619,54611127113,1), (38078759,3228109616813,1), (38102400,275520407401,0), (40121039,78794626838,1), (42086520,274442030101,1), 
  (42565619,1342442479613,0), (47668619,2630273832113,0), (52771619,684528636488,0), (53581500,1621210849651,1), (55962900,2823186778651,0), (56518560,301214820376,1), 
  (59947020,2822108401351,0), (63277319,102249333113,0), (63519120,1391495746726,1), (67302900,3157587431776,0), (68380319,1390080685613,1), (73483319,2677912038113,0), 
  (74379060,2848881191626,1), (76351259,3186115116188,0), (78393539,36800126213,0), (78586319,732166842488,0), (80400600,67725396901,0), (81379620,705585569851,0), 
  (83496539,1324631478713,1), (86557259,2528201273063,0), (91660259,582456077438,1), (95668020,1450288047601,1), (96147119,1930365488363,1), (96763259,1870287429938,1), 
  (98261100,2615391768151,0), (99240120,19675392976,0), (101250119,3218196840863,1), (106527960,2907673492501,1), (109544400,765456248026,1), (110100060,1477060837876,0), 
  (112073339,2069333956463,0), (113528520,764377870726,1), (115134059,39327202688,0), (117100620,2567341764226,0), (120884400,1099856901151,1), (125023500,2111146690276,0), 
  (131975039,624723134963,0), (133982100,1243571414401,0), (134249519,1845443275988,0), (134961120,1881431587351,0), (135035759,1828292929313,1), (138744900,413946724276,0), 
  (139352519,3133274628488,1), (140138759,3116124281813,0), (141183119,361682025863,1), (142181039,3200385839963,1), (142248960,1535853138751,0), (142884000,1425236513401,0), 
  (145265400,2627212442401,0), (149249520,2626134065101,1), (156605400,2961613095526,0), (159934619,1860374653988,0), (160109460,849942961876,1), (160551839,1369425612713,1), 
  (163612559,2572995407063,1), (165654839,2657256965213,0), (167110020,1940223888226,0), (168715559,627250211438,1), (169703100,3105327608776,1), (170757839,711511769588,1), 
  (173818559,1915081563938,0), (174465900,2275702918651,0), (177969960,164032785001,1), (178605000,53416159651,0), (180646319,620181507488,0), (181542060,1966996678501,0), 
  (182898119,1188462643988,1), (185749319,1908012859988,0), (187563600,2419417431901,1), (187831019,2433366284738,1), (190659539,2500477496213,1), (192326400,1589792741776,0), 
  (193720259,470470742438,0), (195830460,2711699156251,1), (198037019,1775452441613,1), (198846900,569481911776,1), (199402560,1281086501626,1), (202831020,568403534476,1), 
  (203926259,3046133447438,1), (205424100,1733507255026,0), (210186900,903882564901,0), (214133339,1957348621463,1), (216707400,3117148283026,0), (217263060,595176324751,0), 
  (219236339,11603425838,0), (223284600,1047597078151,0), (224339339,1299434778338,1), (228047400,217972388026,0), (235123560,3142842696001,0), (236479619,1776385652738,1), 
  (238140119,2195441886488,0), (241412519,3021289293488,1), (241582619,3064217005238,0), (243243119,249696690863,0), (246515519,1075544097863,0), (249411960,653968625626,0), 
  (252428400,1745327929276,0), (252984060,2456932519126,0), (253449119,2825359395863,0), (254447039,2430486661838,0), (256412520,1744249551976,1), (256721519,417630254738,0), 
  (257507759,400479908063,1), (258552119,879614200238,0), (259984620,313636897351,0), (263768400,2079728582401,0), (267272460,3201634996876,0), (270844560,1771022342251,0), 
  (272817839,599526434588,0), (274273020,1058339375101,1), (275878559,1803096228938,1), (276866100,2223443095651,0), (277410539,1758574651838,1), (277845120,2861303268601,1), 
  (280471259,2962144446188,1), (280981559,3090927581438,0), (281628900,1393818405526,1), (283023839,3175189139588,0), (285132960,2515724820001,1), (286084559,1145182385813,0), 
  (288126839,1229443943963,0), (288705060,1085112165376,1), (290061119,2364308661488,0), (291721619,2783364895238,0), (292133520,372429198226,0), (294994019,375635754113,1), 
  (295164119,418563465863,0), (295705620,2175393091726,0), (299489400,707908228651,1), (300097019,1663467106613,0), (300267119,1706394818363,0), (301927619,2125451052113,0), 
  (303628500,1719198017776,0), (305200019,2951298459113,0), (312587100,851622741901,1), (313566120,1489482914851,1), (317349900,21998051776,0), (321296339,3133194638963,1), 
  (321489000,1033287840901,0), (324426060,2946868359751,0), (326081819,1754033024363,0), (329460059,2391019237688,0), (330992039,2346497660588,0), (331502339,2475280795838,0), 
  (334052759,316490906813,1), (336095039,400752464963,0), (336605339,529535600213,0), (341730900,1549353593026,0), (344769059,3020936747063,0), (349287120,117662561101,1), 
  (353070900,1883754246151,1), (353678519,2251390115363,1), (353848619,2294317827113,1), (355509119,2713374060863,0), (356574960,3005660660626,1), (357210000,2895044035276,1), 
  (358781519,305644919738,1), (358951619,348572631488,0), (360612119,767628865238,0), (363884519,1593476272238,1), (365715119,2055460217738,1), (366168600,2027468759401,0), 
  (367147620,2665328932351,1), (368987519,2881307624738,1), (370818119,109715022113,0), (370931400,1197844069276,0), (374090519,935562429113,1), (374435460,2319750483751,1), 
  (375070500,2209133858401,0), (378007560,889137829126,1), (379980839,1775372452088,0), (383041559,2978942246438,1), (384029100,1341558582526,1), (384573539,2934420669338,0), 
  (385008120,1979418755476,1), (388144559,1033197050813,1), (388791900,511933892401,0), (389676539,988675473713,1), (392295960,1633840306876,0), (392737259,2192245268063,0), 
  (392931000,1523223681526,1), (395312400,2725199610526,0), (395868060,203227652251,1), (398350559,375283207688,1), (401889600,655648405651,1), (402868620,1293508578601,0), 
  (403453559,1663114560188,1), (406652400,3059600263651,0), (407260019,2839313124113,0), (407430119,2882240835863,1), (410791500,837313504651,1), (413172900,2039289433651,1), 
  (414193619,1355551873988,1), (417466019,2181399280988,1), (419750100,3203314776901,1), (420729120,607598401726,1), (422569019,235654085363,1), (424399619,697638030863,1), 
  (428016960,262019953126,1), (428141819,1642047689363,0), (433244819,2929879041863,0), (438155039,288767129963,0), (438347819,984133846238,0), (438665339,417550265213,0), 
  (441215759,1492336924313,0), (441726059,1621120059563,0), (443258039,1576598482463,1), (443450819,2271965198738,1), (443768339,1705381617713,0), (445877460,2809686324376,0), 
  (446318759,2780168276813,1), (448361039,2864429834963,1), (448893900,667469079901,1), (450805619,894501139613,1), (452878020,666390702601,0), (453464039,918684639338,0), 
  (453974339,1047467774588,0), (455908619,2182332492113,1), (457035059,2251037568938,1), (460233900,1001869733026,0), (465944519,1481490937238,1), (466754400,3215135451151,1), 
  (467310060,693163492876,1), (467775119,1943474882738,1), (470738520,3214057073851,1), (471217619,2812250001488,1), (476150519,823577094113,0), (477981119,1285561039613,0), 
  (478094400,315959556151,1), (481253519,2111408446613,0), (481598460,1437865970626,0), (481723319,2229970698113,0), (483084119,2573392392113,1), (485170560,7253316001,1), 
  (488599020,2528146896976,1), (491192100,459674069401,1), (492171120,1097534242351,0), (494797259,2080259933063,1), (495954900,2863625927401,1), (496839539,2164521491213,0), 
  (499900259,134514737438,1), (500410559,263297872688,0), (502135319,914143011863,1), (503031060,2554919687251,1), (505003259,1422346089938,0), (505513559,1551129225188,0), 
  (507045539,1506607648088,0), (507555839,1635390783338,0), (509052600,3007340440651,0), (509490119,2770255500863,0), (510031620,411624065476,0), (512148539,2794439000588,1), 
  (514593119,824510305238,1), (515209259,764432246813,0), (519696119,2112341657738,1), (524799119,166596462113,0), (526459619,585652695863,1), (526913100,2321430263776,1), 
  (529902119,1454427814613,1), (535005119,2742259167113,1), (538196400,471494743651,0), (542180520,470416366351,0), (544773600,1635520086901,0), (550421039,2752444499963,1), 
  (550613819,214234668113,1), (553040460,1927801811251,0), (553675500,1817185185901,1), (555524039,806699304338,0), (556034339,935482439588,1), (556612560,497189156626,0), 
  (560627039,2094530656838,0), (560819819,2789897373113,1), (561137339,2223313792088,1), (562634100,949609910026,0), (563613120,1587470082976,0), (567396900,119985219901,1), 
  (568174619,1412433313988,1), (570900960,1241891634376,1), (571536000,1131275009026,0), (573277619,2700264666488,0), (573917400,2333250938026,0), (574473060,3044855527876,1), 
  (578380619,754519470863,1), (580494600,263699733151,0), (583483619,2042350823363,0), (585257400,2667651591151,0), (588416519,53677915988,0), (589396500,445364832151,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 2009640302224, [
  (1961939,125485254287,1), (2041319,1276943354387,0), (5398920,3090310635274,1), (10576559,208458092312,0), (12546900,1255161326974,0), (12678239,360654457787,1), 
  (15309000,1295733791599,0), (18540900,821662540099,0), (18840600,3225170011849,0), (19687320,483851963149,1), (23943600,2987201174974,1), (24664619,2851270522262,0), 
  (26082119,3087684007262,0), (28746900,345724866349,0), (29046600,2749232338099,0), (33668460,3004878859999,0), (37682939,909382599287,1), (38771460,2766910023124,0), 
  (39153359,835575968312,0), (43874460,2528941186249,1), (43942619,246056131637,0), (46297559,992355437312,1), (48399239,1144551802787,1), (55543439,1301331271787,0), 
  (58684500,889786952224,0), (61803119,638004804137,0), (62216100,2819223172474,0), (63062820,77905123774,0), (66128400,373276813849,0), (67019400,177746863849,0), 
  (67319100,2581254335599,1), (70138019,1898773034012,0), (73268820,2835543998149,0), (73403939,1693279944287,1), (74289420,1494519611524,0), (77043960,2598932020624,0), 
  (78246119,793539991637,1), (79392420,1256550774649,0), (82018559,1776252782312,0), (82146960,2360963183749,1), (87249960,2122994346874,0), (91264439,2085228616787,0), 
  (91332360,3226049896624,0), (91343819,3110168762,0), (92734859,2011421985812,1), (96106619,1185488664137,0), (96435360,2988081059749,1), (97524119,1421902149137,0), 
  (99297900,443267648224,1), (99879059,2168201454812,0), (102060000,483840112849,1), (102558960,1409087836249,0), (104400900,205298811349,0), (105859019,2682670379012,1), 
  (106438320,2905534832524,0), (109124939,2477177289287,0), (109204319,395058841262,0), (109503900,3200906522599,0), (112266000,7902439099,1), (115384619,1813850821637,0), 
  (115497900,2767407735724,1), (115797600,1937338659349,0), (116644320,2429597158774,1), (119841239,2712346492787,0), (123719519,3074619051512,0), (124812900,2487000011974,1), 
  (128455859,2795319330812,1), (131827619,1969386009137,0), (134707860,2820103057249,0), (135600059,2952098799812,1), (137701739,3104295165287,0), (139810860,2582134220374,0), 
  (141012900,1577563551349,0), (141312600,747494474974,1), (141580019,232991175887,0), (144925319,1178956186262,1), (146115900,1339594714474,1), (151037460,765172159999,1), 
  (155641500,2835532147849,0), (159440519,624939848387,1), (161040420,682625932774,0), (162785819,1570904858762,1), (166143420,444657095899,1), (168188400,2081053172599,1), 
  (171246420,206688259024,0), (171321059,502419596687,0), (175328820,1309743808774,1), (180566939,811395431162,1), (180646319,1962853531262,1), (181156500,1645687963474,1), 
  (182037359,737588800187,1), (183186360,2176187380999,0), (184388400,1171616711974,0), (184688100,341547635599,1), (186555420,2726358296524,0), (186826619,148068963512,1), 
  (189181559,894368269187,1), (189309960,597194157499,0), (189791100,103578798724,0), (194412960,359225320624,1), (198427439,1203344103662,1), (198506819,2354802203762,0), 
  (204687119,540017636012,0), (209518920,38710256524,1), (213022019,1800785865887,1), (216287939,1595292776162,0), (221130119,695552823512,1), (221769900,1199168659474,0), 
  (222547619,931966308512,1), (224902559,1678265614187,1), (227763900,765669872599,1), (228063600,3169177344349,0), (228910320,427859295649,1), (229635000,1001772287224,1), 
  (230882519,2192734538387,1), (232685460,191247318124,0), (232866900,527701035724,1), (234227819,3138699548762,0), (235033920,2082442620274,1), (235618859,1913434817687,0), 
  (240136920,1844473783399,1), (240408119,1323914981012,1), (244864739,2222410652162,0), (248743019,2584683210887,0), (252076860,580396357249,0), (254939400,1269159493849,1), 
  (257179860,342427520374,0), (260042400,1031190656974,1), (262282860,104458683499,0), (262725239,2614359324662,1), (263303460,1997010844999,1), (265145400,793221820099,1), 
  (267182820,259881293149,0), (267907500,833794284724,0), (269869439,2771138793662,1), (272285820,21912456274,0), (273306420,1914464617774,1), (274711619,1871398841012,0), 
  (276129119,2107812326012,1), (278484059,2854111631687,0), (283512420,1438526944024,1), (285557400,3074923020724,1), (286266960,2542939353124,0), (289200359,3089280835187,0), 
  (291851100,1811355157474,1), (292572119,2263347513512,0), (293989619,2499760998512,1), (296954100,1573386320599,1), (302057100,1335417483724,0), (302324519,526952680262,1), 
  (305590439,321459590537,0), (305658360,2932088392249,1), (306678960,1591064005624,0), (307060859,247652959562,0), (308520900,387274980724,1), (311781960,1353095168749,1), 
  (311850119,2891709671012,1), (316306739,556628794037,1), (320185019,918901352762,0), (321784920,1270548941524,1), (323450939,713408263037,1), (324921359,639601632062,0), 
  (326887920,1032580104649,1), (328293119,3047244858512,1), (328932900,2668976181349,0), (329710619,50081795387,0), (334167239,948577466537,0), (336798000,2471579809099,1), 
  (338045519,1310850025262,0), (339138900,2193038507599,0), (340029900,1997508557599,1), (340329600,1167439481224,1), (341176320,1659697980649,1), (341901000,2233610972224,0), 
  (342781859,1031550304562,0), (343930860,2764110389749,0), (345132900,1759539720724,1), (346153619,205616982887,0), (347299920,80704757149,1), (347571119,442030467887,0), 
  (349033860,2526141552874,1), (349926059,1188329773562,1), (352027739,1340526139037,0), (355906019,1702798697762,0), (359171939,1497305608037,1), (359251319,2648763708137,0), 
  (364342860,1812235042249,0), (367786559,1580278446062,1), (369445860,1574266205374,0), (370263420,626633265274,0), (372308400,2263029341974,1), (375070500,2303601806599,0), 
  (377032439,1889254280537,0), (377111819,3040712380637,0), (377411400,2025060505099,0), (379448820,1491719978149,0), (380173500,2065632969724,0), (381874619,989514327887,0), 
  (382514400,1787091668224,1), (383292119,1225927812887,0), (383405400,1591561718224,1), (383705100,761492641849,1), (385276500,1827664132849,0), (385647059,1972227118562,0), 
  (389654820,1015782304399,1), (394892939,2281202953037,0), (395778420,2670365629024,0), (396363359,2207396322062,0), (398532960,541201489999,1), (401152619,1617876485387,0), 
  (403635960,303232653124,1), (405609239,2516372156537,1), (409220100,2805225005599,0), (409487519,2878644715262,0), (412753439,2673151625537,0), (417595619,1773411672887,1), 
  (418944960,2822902690624,0), (420786900,1619113665724,0), (423469739,2908320829037,0), (423549000,1659686130349,1), (424047960,2584933853749,1), (425889900,1381144828849,0), 
  (427348019,37016839637,0), (439228559,3148073136062,1), (441198900,667238318224,0), (444256920,2026449952774,1), (445208519,428965512137,1), (446301900,429269481349,0), 
  (448339320,3129505502524,1), (448474439,223472422412,1), (452295900,3229347242599,1), (453316619,2557309017887,0), (453442320,2891536665649,1), (457089059,306445260437,1), 
  (457398900,2991378405724,0), (457698600,2161309329349,1), (461299860,524403689749,1), (462320460,2416955851249,1), (463069019,820914184637,1), (466334939,615421094912,0), 
  (467805359,541614463937,0), (471177119,2949257690387,0), (472526460,1941018177499,1), (472594619,3185671175387,0), (477426420,2096440787149,1), (480929519,1212862857137,0), 
  (484195439,1007369767412,1), (484574400,261291478849,0), (485665859,933563136437,0), (487632420,1620503113399,0), (489037619,107629814762,0), (489677400,23322641974,1), 
  (490455119,344043299762,1), (492439500,63895106599,1), (492810059,1090342605437,1), (494780400,3018930353224,1), (494911739,1242538970912,1), (495671400,2823400403224,1), 
  (495971100,1993331326849,1), (496817820,2485589826274,1), (498790019,1604811529637,1), (501074100,1755362489974,0), (501920820,2247620989399,1), (502135319,2550776540012,1), 
  (503526359,1325511808937,1), (504675360,118456850374,1), (505877400,2347462729474,1), (506177100,1517393653099,1), (506898119,499578487262,0), (508315619,735991972262,0), 
  (510798960,1773040174999,0), (512772239,1634487643412,1), (515901960,1535071338124,0), (516650519,1996760202137,0), (519995819,2942725212512,1), (521386859,1717460481437,0), 
  (524758619,891527159762,1), (525087360,2400158050999,1), (526176119,1127940644762,0), (528531059,1874239950437,1), (530190360,2162189214124,0), (530632739,2026436315912,0), 
  (533052900,2850952350724,0), (534511019,2388708874637,1), (537856319,101097336887,1), (538155900,2612983513849,0), (540193320,2079642986899,1), (546021000,2415587141599,1), 
  (546391559,2266188622937,0), (548493239,2418384988412,0), (551419920,262680926524,0), (552371519,2780657547137,1), (555716819,493046009387,1), (564252059,2658137295437,0), 
  (564561900,1227609379474,0), (564861600,397540303099,1), (566353739,2810333660912,1), (568462860,1994211211624,1), (569964600,159571466224,0), (573497939,2967113129912,0), 
  (573565860,1756242374749,0), (574767900,751671705724,1), (574968359,2893306498937,0), (576428400,2445005511349,1), (578668860,1518273537874,1), (579689460,177249151249,0), 
  (579757619,2303786662262,1), (581531400,2207036674474,0), (582112559,3050085967937,1), (584214239,3202282333412,1), (584792460,3172856862499,0), (589396500,2009640302224,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 3794988424624, [
  (340319,1161207561212,1), (551819,10248141041837,1), (937440,1590515629099,1), (2205900,3474748879999,1), (2468340,13528152340099,1), (2829600,2629570671124,0), 
  (3103319,1513284911837,1), (3318840,12375636600724,1), (3953819,7943109563087,0), (4174319,13242884668712,1), (4309319,12484169211212,0), (4804319,360769172462,1), 
  (5159819,4901828820587,1), (6040440,8687586234724,0), (6158819,4892200451837,1), (6690600,8740696316749,0), (7009319,11322025103087,1), (7281180,5627279835574,0), 
  (8131680,4474764096199,1), (9560819,2587168973087,1), (9884819,6371117891837,1), (10292940,2925007537849,0), (10411319,9016993624337,0), (10735319,12800942543087,1), 
  (11585819,5218602152462,0), (11793600,1825601880499,1), (12185100,3964062579874,1), (14137319,10495911064337,0), (14963400,199177831249,1), (15010319,7457839778087,1), 
  (15786180,8114287483699,1), (15838319,9343395324962,1), (15860819,13887664429337,1), (16046100,10075188225499,0), (16437600,12213648924874,1), (18200819,10078039860587,1), 
  (18412319,5152808299337,1), (18767819,9693867947462,0), (18797940,5412015185974,0), (19051319,2495699469962,1), (19215900,8448764176249,1), (19262819,11582632950587,0), 
  (19618319,2111527556837,1), (19901819,8925524121212,0), (20328840,3337486855099,1), (22885319,565211535587,0), (23050440,13661601530974,0), (23870819,6236320729337,0), 
  (24019319,13809032751212,0), (24318900,1533669739999,1), (24551100,12562195873624,0), (24942600,688491531124,0), (25141680,9448779392449,1), (25720319,12656517011837,1), 
  (28571400,9783256084999,0), (28803600,6799617176749,1), (29122319,10351485533087,0), (29684340,4671978763849,1), (30244680,2533684956199,0), (30296819,6553094061212,0), 
  (30618000,4340916932749,1), (31147319,12982918712462,0), (32966280,12857799632074,1), (33674400,2868161648749,1), (33721319,8792331686837,0), (33906600,13896687782374,0), 
  (34298100,2022983439874,0), (34497180,10783271301199,0), (34870500,12590503277749,1), (37343819,11787075313712,0), (37762319,3830191378712,0), (37973819,12917124859337,0), 
  (38159100,8134109085499,0), (38329319,3446019465587,1), (38550600,10272569784874,1), (39973500,5675408841499,0), (40030319,2293503726212,1), (40910940,3470936045974,1), 
  (41596319,1899703444337,1), (42441840,1396407715099,0), (43262100,1219014649249,1), (43580819,7561184269337,1), (43653600,3357475348624,1), (44226000,13924995186499,0), 
  (45163440,11720522390974,0), (45723780,9582228583324,1), (46431900,13604755641874,1), (47055600,12759577432999,1), (47254680,7507700252449,0), (47544840,8493478320724,0), 
  (49007819,7887585969962,1), (49329000,7009900750249,0), (49976280,3819649886449,1), (50266440,4805427954724,0), (50684400,7842176944999,1), (52220819,1039890114962,0), 
  (52432319,10126823595587,1), (52647840,1578383884474,0), (54110819,4430038751837,1), (54518940,13055014299724,0), (55079280,10916720492074,1), (55834319,7821792116837,1), 
  (56054819,13121567222462,0), (56473319,5164683287462,1), (56900340,9827970229474,0), (56905319,5539226831837,0), (57040319,4780511374337,1), (57755819,11969051483087,0), 
  (58741319,3627995634962,0), (59331780,5154141795199,1), (59621940,6139919863474,1), (59740319,3618367266212,1), (60663600,8331490644874,1), (61713180,1927097724949,1), 
  (62291819,8895676178087,0), (63142319,1313335787462,1), (63466319,5097284706212,0), (63992819,7743160438712,1), (64316819,11527109357462,0), (65766600,1416396208624,0), 
  (66339000,11983916046499,1), (67718819,9222077878712,0), (67836780,7641149443324,0), (68544900,11663676501874,0), (69168600,10818498292999,0), (69657840,6552399180724,0), 
  (71143319,11461315504337,0), (71993819,3878975113712,1), (72632819,1221866284337,1), (72844319,10308799764962,0), (73647900,4748582065624,1), (73910340,789820483849,0), 
  (74765819,443894089337,0), (75395819,1573943634962,1), (75616319,6873718740587,0), (76246319,8003768286212,0), (76466819,13303543391837,1), (76631940,11113935159724,0), 
  (77452319,4962487543712,1), (78451319,4952859174962,1), (78524100,12152990201749,0), (78723180,6901113021199,1), (79013340,7886891089474,0), (81444780,3213062655199,1), 
  (81853319,2647827696212,0), (82703819,9077652347462,1), (82776600,6390411504874,1), (83235600,3099435066124,1), (83627100,5237895765499,0), (84199500,1793250561499,1), 
  (85579319,4126745136212,1), (86429819,10556569787462,0), (87280319,2974229396837,1), (87302819,7518498501212,1), (87879600,13487482110499,1), (89642819,3708873932462,1), 
  (89854319,12795807413087,1), (90657900,9722597361874,0), (90704819,5213467022462,1), (90925319,10513242128087,0), (91770840,4611320040724,1), (93555000,3127742470249,0), 
  (94492440,923269674724,0), (94957319,9338260194962,0), (95177819,625870258712,1), (96311819,13869691474337,0), (96873840,11708390646349,1), (97162319,6287351083712,0), 
  (98012819,12717175734962,1), (98744940,9172856019724,0), (99305280,7034562212074,0), (100888319,7766268523712,1), (103557780,1271983515199,0), (103847940,2257761583474,1), 
  (104408280,119467775824,1), (104498100,2310871665499,0), (104889600,4449332364874,0), (105140819,11891061696212,0), (105163319,2423165758712,1), (105740100,3296816625499,0), 
  (105939180,12057104486824,1), (105991319,4308721305587,0), (106013819,8852990409962,1), (108660780,8369054120824,0), (108785819,5417909385587,1), (109601100,9407942271124,1), 
  (109636319,11847734036837,1), (109992600,11546402970499,0), (110054819,3890850101837,1), (110486819,4265393646212,1), (110621819,3506678188712,0), (113883840,2670240900724,0), 
  (115022819,1192018341212,1), (115668000,1186663330249,0), (115873319,7621842992462,0), (116605440,12994355576599,0), (116723819,39502601837,1), (118696680,8781533438074,0), 
  (118986840,9767311506349,0), (120449819,1518420041837,0), (121300319,7948244693087,1), (121708440,6079261140349,0), (122126400,9116010130624,0), (122750100,8270831921749,1), 
  (122949180,3018954741199,0), (122976900,7963494391249,1), (123239340,4004732809474,0), (123662819,8682889228712,0), (123799680,1866439001824,1), (123851819,13225553604962,1), 
  (123874319,3757657667462,1), (124513319,1100548838087,1), (124702319,5643213214337,1), (125575319,2605141928087,1), (126521280,12190553677699,0), (127229400,2200915694374,1), 
  (127461600,13229441827999,0), (127496819,6752401294337,0), (128347319,13182225945587,0), (128977319,300110449337,0), (130183319,11270994748712,0), (131063940,7413753049099,0), 
  (131182319,11261366379962,0), (131714100,7466863131124,0), (132105600,9605323830499,1), (132594840,5339224718224,1), (132956100,8452808091124,0), (133528500,5008162887124,1), 
  (134584319,8956334901212,0), (135434819,1373994510587,0), (135758819,5157943429337,0), (136285319,7803819161837,0), (136609319,11587768080587,0), (136817100,551768694874,1), 
  (137208600,2690229394249,1), (138631500,12105233492749,1), (139160819,2852911950587,0), (140011319,9282736601837,0), (140809680,6840454298074,0), (142373819,10017381137462,1), 
  (142884000,6342654795874,0), (143413319,6977705123087,1), (143435819,11521974227462,1), (143531280,3152403932074,1), (143791319,2050868833712,0), (143821440,4138182000349,0), 
  (144239400,7174930990624,1), (144286319,3939633836837,0), (145352340,2063653669474,0), (145492319,898353094337,1), (146837819,9216942748712,1), (147908819,6934377463712,0), 
  (148538819,8064427009337,0), (148634280,10249474537699,0), (148759319,13364202114962,0), (149342400,259836554374,1), (149966100,13426823387374,1), (150455340,9160724275099,1), 
  (150743819,5013517898087,0), (152886780,4486895840824,1), (153619319,62610686837,1), (154218600,7664244690499,1), (154469819,6492435338087,0), (154707840,3398145578224,0), 
  (155268180,1259851770574,0), (155320319,12922259989337,0), (158722319,10617228510587,0), (159321600,749150254249,0), (159520680,9509438115574,1), (159572819,3034888119962,1), 
  (159595319,7579157224337,0), (159810840,10495216183849,0), (159894000,11316670092124,0), (160744500,10164154352749,1), (161935319,3769532655587,1), (162099900,10996430547499,1), 
  (162146819,12856466136212,0), (162367319,4144076199962,1), (163212840,5885153226349,0), (163217819,10573900851212,0), (163352819,9815185393712,0), (163636319,2617016916212,0), 
  (164203319,2232845003087,1), (165934440,2197102860349,0), (166399319,2969094266837,1), (167202900,4081336111249,1), (167465340,122574529474,0), (167753819,7500525546212,1), 
  (171037440,9294173465974,1), (171455400,12330922456249,0), (172079100,11485744247374,1), (172278180,6233867066824,0), (172568340,7219645135099,1), (173180819,7826927246837,1), 
  (174031319,244586856212,0), (174999780,2545816700824,0), (175940100,3584704851124,1), (176558400,5415828019999,1), (176582819,5521895768087,0), (176605319,10066164872462,1), 
  (176790600,2432189111749,0), (177381180,13330937672449,0), (177433319,11951720419337,1), (178094819,13838880694337,0), (178283819,4369380028712,1), (178306319,8913649133087,0), 
  (180646319,5104024564337,0), (180857819,178793003087,0), (181043100,10681775456749,0), (181078319,5478568108712,0), (181434600,12820236156124,0), (181633680,7568358975574,1), 
  (182063819,11149677302462,1), (182558819,13038442305587,0), (182857500,8223075212749,0), (182914319,3567336911837,0), (185325840,3944074086349,0), (186146100,3766681020499,1), 
  (186537600,5905141719874,0), (186736680,653264539324,0), (187315319,1252677064337,1), (188165819,7682501715587,1), (188489819,11466450634337,1), (189315900,2140256971249,1), 
  (189340319,3884110243712,1), (191891819,9161419155587,1), (192213000,9557567121499,1), (192742319,1579078764962,1), (192860280,6367316257699,0), (193568400,10389843316249,1), 
  (194192100,9544665107374,0), (194391180,4292787926824,0), (196465500,3794988424624,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 8668229987903, [
  (351000,7716947155403,0), (715439,7086759425989,0), (850500,6363198509153,1), (1201500,5411915676653,1), (1701000,4058167030403,1), (2332379,8943596758339,1), 
  (3012779,8021584166839,1), (3969000,11923581462278,1), (4271400,11104014714278,0), (4967939,1324180729114,0), (5670000,7313518504778,1), (5818439,171664989739,0), 
  (5972400,6493951756778,0), (7265279,2259005469964,1), (7435379,2028502322089,0), (8856000,12690962451653,1), (9355500,11337213805403,0), (9706500,10385930972903,0), 
  (10092719,13373840301064,1), (10484219,3501873821689,0), (10540919,3425039439064,0), (11075400,6675927926153,0), (11334719,2349358082314,0), (11925900,4370896447403,0), 
  (12368279,9356076075589,0), (13324500,580400237903,1), (13626900,13772998531778,1), (14798819,6996586543189,1), (15195719,6458745864814,0), (15587219,10598944427314,1), 
  (15643919,10522110044689,1), (19051319,1234007846314,0), (20192879,12765096315214,1), (20430900,9344911743653,1), (21281400,7039880264903,1), (22131900,4734848786153,0), 
  (22680000,3249384055403,1), (22828439,5145680285989,1), (22982400,2429817307403,1), (23832900,124785828653,0), (24154319,8331078451939,0), (26365500,7273079356028,1), 
  (28066500,2663016398528,1), (28344719,7323373378564,1), (28401419,7246538995939,0), (28406819,2568499755064,1), (29378279,317926329964,1), (29786400,12013895561153,0), 
  (30408300,5657695836278,0), (30636900,9708864082403,1), (31487400,7403832603653,0), (32337900,5098801124903,0), (32864339,5558159603239,1), (33056219,10280245421689,1), 
  (33504419,331444559689,0), (33509819,9665570360689,0), (33800879,8337009527089,0), (34651379,7184493787714,1), (35221500,11295811819778,1), (35721000,9942063173528,0), 
  (36639000,7454092688528,0), (37212300,1229609048153,0), (37286939,13577242800364,1), (37308719,4517666724814,1), (37700219,8657865287314,1), (37756919,8581030904689,1), 
  (38062800,12936742611278,1), (38550719,7505349547939,1), (38913300,10631711132528,1), (39141900,670714336778,1), (39992400,12377847899903,0), (40842900,10072816421153,1), 
  (41539439,7814664103489,0), (41693400,7767784942403,0), (42411719,11614737330439,0), (42803219,1742770851064,0), (42859919,1665936468439,0), (45076500,12611046991028,0), 
  (45144000,12428107984778,0), (45621839,2282588554489,1), (45717300,6203624344403,1), (45994500,10123076506028,1), (47238779,4139425886839,0), (47418300,1593561386903,1), 
  (48268800,13300694950028,1), (49874339,10532174899489,1), (50198400,12741800238653,0), (50519819,627420615064,1), (51491279,12389012231839,0), (51661379,12158509083964,0), 
  (54222300,11177639640653,1), (54296939,4539093054739,1), (54432000,1267865766653,0), (54499500,1084926760403,1), (54977339,3617080463239,1), (55072800,8872608161903,1), 
  (55560719,12479364844189,1), (55617419,12402530461564,0), (55923300,6567576683153,1), (56151900,10618744929278,0), (56594279,5473917795589,1), (56773800,4262545204403,1), 
  (57002400,8313713450528,1), (59229839,11866666808239,0), (59399939,11636163660364,1), (59813219,6716786147314,0), (59869919,6639951764689,1), (61016879,13493000992714,0), 
  (62086500,8546912541653,1), (63652439,5873584963489,0), (63787500,3936849584153,0), (63855000,3753910577903,0), (64428300,11541591979403,1), (64916219,13813856752939,1), 
  (64972919,13737022370314,0), (65507400,13287728746778,0), (66129300,6931529021903,0), (67208400,8677665789278,1), (67734839,341509414489,1), (68380319,4448920171939,0), 
  (68755439,12970655569114,1), (69351779,2198346746839,0), (72082800,4808473712528,0), (72360000,8727925874153,0), (73774379,10217429943964,1), (73783800,198410755028,1), 
  (74454779,9295417352464,0), (75484800,9600512839403,0), (76409939,2598013914739,1), (77673719,10538285704189,0), (77730419,10461451321564,1), (77735819,5783412080689,0), 
  (78877379,3302335507714,0), (80797500,13884880176653,1), (80865000,13701941170403,0), (81342839,9925587668239,0), (81534719,635508444814,0), (81715500,11396909691653,0), 
  (81982919,4698872624689,1), (82288800,5172426051278,0), (82385219,13495157747314,1), (82517400,9223594297403,1), (83810279,10629909261214,0), (83980379,10399406113339,0), 
  (85765439,3932505823489,1), (86615939,2779990084114,1), (86637719,7732579050439,1), (87029219,11872777612939,0), (87085919,11795943230314,1), (88232879,4636827416464,1), 
  (88519500,6968822903528,1), (89092800,744339263153,0), (89302500,4846730431028,0), (89370000,4663791424778,1), (89943300,12451472826278,0), (90220500,2358759946028,0), 
  (90793800,10146441347528,1), (91338419,6033364533439,1), (91354500,13297549682903,1), (91644300,7841409868778,1), (91740719,817484614189,1), (92132219,4957683176689,1), 
  (92494800,5536378390028,1), (94270439,6419513471614,0), (95823000,1186987469153,0), (96441419,13130435139064,0), (96567779,7354338212464,1), (97807500,9820745727278,0), 
  (97875000,9637806721028,0), (98725500,7332775242278,0), (99203339,13747087225114,1), (99576000,5027743763528,1), (99786719,8597206564189,0), (99848819,3842332940689,1), 
  (99859500,4259399937278,1), (100149300,12815425165028,1), (100990379,1361256367714,0), (101850300,8205362207528,1), (103455839,7984508528239,0), (103625939,7754005380364,0), 
  (104306339,6831992788864,1), (104889719,1682112127939,0), (105242879,9610842712714,1), (106953300,8387338376903,0), (107230500,12306790538528,0), (107803800,6082306898153,1), 
  (108364500,9233415233528,1), (108558839,1069414091989,1), (108728939,838910944114,1), (108750719,5791499910439,1), (109198919,9854864090314,1), (109504800,1472243940653,0), 
  (110345879,2695748276464,0), (112981439,9088497289114,1), (113451419,4092285393439,1), (113683500,8829986582903,0), (113853719,12888570516064,0), (114245219,3016604036689,1), 
  (115735500,3268640792903,0), (116308800,11056322194403,1), (116869500,195265487903,0), (117709319,7663832497564,0), (117720000,11902399051028,0), (118009800,6446259236903,0), 
  (118106219,7125991819189,0), (118497719,11266190381689,0), (118680779,5413259072464,1), (118860300,4141227758153,1), (119710800,1836196279403,0), (121338000,2096868316028,0), 
  (122812319,748738061314,1), (123103379,13432342269589,1), (123783779,12510329678089,0), (124240500,8242656089153,1), (125374500,5169280784153,0), (125738939,5812926240364,1), 
  (125941500,3632593131653,1), (126225000,2864249305403,1), (126419339,4890913648864,1), (126611219,9612999467314,0), (127002719,13753198029814,1), (127064819,8998324406314,1), 
  (127365300,9115243054403,0), (128206379,6517247833339,0), (128215800,6810211575653,1), (129843000,7070883612278,0), (130693500,4765852133528,1), (130863719,3850420770439,0), 
  (131311919,7913784950314,1), (133596000,10911639906653,0), (134169300,4687156266278,0), (134446500,8606608427903,0), (134730000,7838264601653,1), (135870300,77093308778,0), 
  (135966719,10947491376064,1), (136358219,1075524896689,1), (136414919,998690514064,0), (139198500,9739867429778,0), (140049000,7434835951028,1), (140197439,232323712864,0), 
  (140219219,5184912679189,1), (140351400,6615269203028,0), (140610719,9325111241689,1), (142674300,9661171562528,1), (142951500,13580623724153,0), (143235000,12812279897903,0), 
  (143429339,9864928945114,0), (143524800,7356140083778,1), (144074819,13972339702564,1), (144925319,12819823963189,0), (144936000,8202216940403,1), (145216379,11491263129589,0), 
  (145322219,12281983284814,1), (145713719,2410016805439,0), (147155400,2187182414903,0), (148532339,2949834508864,1), (148554000,12408851247278,1), (148856400,11589284499278,1), 
  (149115719,11812118889814,0), (150149279,4806671841214,1), (150319379,4576168693339,0), (151740000,3774130152278,0), (152590500,1469098673528,1), (152784839,11199420853864,0), 
  (153424919,5972705810314,1), (154571879,12825755038339,0), (155252279,11903742446839,0), (157059000,3370701501653,0), (157207439,5206339009114,0), (157361400,2551134753653,0), 
  (159504779,6141163749964,1), (159961500,9516489274778,1), (160245000,8748145448528,1), (161095500,6443113969778,0), (161946000,4138082491028,0), (162723719,7384032101689,0), 
  (162796500,1833051012278,0), (163927379,148081905214,0), (164165400,12135213007403,0), (164713500,10649748276653,0), (165015900,9830181528653,0), (167038319,10878744823189,0), 
  (167826719,468937665439,0), (168009779,8628171398089,0), (169600500,11417129266028,1), (170950500,7758349141028,0), (171228719,9871039749814,1), (171301500,6807066308528,0), 
  (172262279,2865592701214,1), (172670400,3097063261778,0), (174069000,13318732094153,0), (174371400,12499165346153,0), (174897839,9258341713864,0), (176072400,7889102388653,1), 
  (176393819,12213236731939,1), (176684879,10884675898339,1), (178956000,73948041653,0), (179455500,12732364437278,1), (179806500,11781081604778,1), (180306000,10427332958528,0), 
  (180584219,11205531658564,1), (180646319,6450658035064,1), (180657000,9476050126028,0), (181787879,3969581462089,1), (182025900,5766047079278,0), (182876400,3461015600528,1), 
  (183424500,1975550869778,1), (183726900,1155984121778,1), (184423439,10362330474739,0), (184577400,12863117684903,1), (184836719,5442952961689,0), (184893419,5366118579064,1), 
  (185295719,150238659814,0), (185687219,4290437222314,0), (185743919,4213602839689,0), (186040379,12219167807089,1), (187461000,5047963337903,1), (189162000,437900380403,0), 
  (189939719,12540023567314,1), (189996419,12463189184689,0), (190122779,6687092258089,0), (191143379,5304073370839,0), (191381400,8435030896778,1), (191929500,6949566166028,0), 
  (192231900,6129999418028,0), (192758339,13079841270739,1), (192780000,4644534687278,1), (193082400,3824967939278,1), (193932900,1519936460528,0), (194375279,924513561214,1), 
  (194545379,694010413339,1), (195966000,10021978634153,1), (196465500,8668229987903,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 20141312321362, [
  (204239,10382804271956,1), (1492020,20784641407762,0), (1530900,10860527683237,0), (3022920,11503856769637,1), (5307120,14871282456262,0), (6838020,5590497818137,0), 
  (8368920,21531610255387,0), (9248580,20842873781962,1), (9899820,12250825617262,1), (10779480,11562089143837,1), (13841280,18222416942962,1), (19619939,14185239658706,0), 
  (19901819,17094085398506,0), (22681739,4904455020581,1), (23804399,20838288411056,0), (25743539,20845567457831,1), (30579120,21003012811012,1), (32110020,11722228172887,1), 
  (33640920,2441443534762,0), (35171820,18382555972012,1), (38986920,12469197020512,0), (39113399,24878159371181,0), (42048720,19129524819637,1), (42865319,10542943301006,1), 
  (42928380,18440788346212,0), (43579620,9848740181512,0), (44459280,9160003708087,0), (45990180,25101116145337,1), (47521080,15820331507212,0), (48707039,14294425360331,1), 
  (49051980,6539546869087,1), (51768839,5013640722206,0), (60954239,2393183883206,1), (64016039,18334296320456,0), (64502039,17261503474331,0), (65138699,9046232635556,0), 
  (67320720,39358099012,0), (67563839,7980718836206,0), (71952419,10652129002631,0), (75728520,16727439383887,0), (76608180,16038702910462,1), (79669980,22699030709587,1), 
  (81200880,13418246071462,1), (86979539,11783154222956,1), (87261419,14691999962756,1), (88102199,2495090538056,0), (90041339,2502369584831,1), (90284220,12158970979387,0), 
  (90323100,2234857254862,0), (91163999,18436202975306,1), (91815120,2878186341262,0), (93103139,18443482022081,0), (93589139,17370689175956,0), (94225799,9155418337181,0), 
  (96446700,15555512853112,1), (113004839,21173124562706,0), (113286719,24081970302506,1), (113349780,20296945273837,0), (116552639,10819547078456,0), (119128439,2611555286456,0), 
  (119410319,5520401026256,0), (119614439,1538762440331,0), (124002900,25054668894487,1), (125494920,476100905512,0), (125533800,15773884256362,0), (127025820,16417213342762,1), 
  (131375639,15932210884706,1), (132498299,6644147199806,0), (134923439,5578633400456,0), (145153739,12001525626206,1), (145435619,14910371366006,1), (154582020,694472308762,0), 
  (155461799,93005102306,1), (156112920,16635584746012,1), (157400939,100284149081,1), (158523599,16034117539556,0), (160462739,16041396586331,0), (160705620,14015127907012,1), 
  (162989820,17382553593637,1), (163524539,6760611948206,0), (164010539,5687819102081,1), (166051620,24042881392762,1), (169993080,4792575643087,1), (171460919,24300341705756,0), 
  (173054880,11452903442212,0), (180646319,21679884866756,0), (183426239,9490254488831,0), (184548899,202190803931,1), (186974039,24358574079956,0), (189792720,14233499310262,1), 
  (191323620,4952714672137,0), (192854520,20893827109387,0), (193097639,5797004803706,0), (194385420,11613042471262,0), (199731420,21640795957012,0), (199857899,4242061764056,0), 
  (202141980,11671274845462,1), (202793220,3079226680762,1), (203672880,2390490207337,0), (205203780,18331602644587,1), (206671619,5847958131131,1), (212999339,8526647344331,0), 
  (215575139,318655552331,0), (219122939,15186975143456,0), (220449600,20468869426237,0), (225003420,2550629236387,1), (226534320,18491741673637,0), (228944999,4351247465681,0), 
  (232006799,20292359902931,0), (233411220,19238710521262,1), (235821780,9269189409712,1), (238820519,21898256270006,0), (238883580,15929517208837,1), (240414480,6648732570712,1), 
  (241600439,9708625892081,0), (250785839,7088169053081,0), (251028720,21330569915887,1), (251067600,11406456191362,1), (251908499,23022002443556,0), (252598500,2125671553237,0), 
  (253847639,23029281490331,0), (254129400,18066783990487,0), (254333639,21956488644206,0), (254970299,13741217805431,1), (255660300,8785999352362,0), (256909439,13748496852206,1), 
  (258032099,4460433167306,0), (260457239,3394919367956,1), (276811139,16478139392831,1), (280154819,10106200494506,0), (280995599,23131188145181,1), (283177620,2987372042887,0), 
  (283420739,22065674345831,1), (284057399,13850403507056,0), (284708520,18928484480137,0), (286239420,9647699842012,0), (286482539,12784889707706,1), (287809200,15664698554737,0), 
  (290871000,22325026353862,1), (294647220,1113884051512,0), (303118319,3555058397006,0), (306180119,19496170834256,0), (308960039,7306540456331,0), (309241919,10215386196131,0), 
  (318388320,16526399044387,1), (318427200,6602285319862,0), (319268099,20619917007806,1), (319958100,22543397757112,0), (321207239,20627196054581,1), (321489000,13262613118987,1), 
  (322329899,11339132369681,0), (323019900,3981828480862,1), (323734320,1332255454762,1), (324269039,11346411416456,0), (325265220,17273367892012,1), (325391699,2058347731556,1), 
  (327816839,992833932206,1), (328327020,23933695691137,0), (329143619,12945028736756,0), (329857920,14652911053012,1), (330737580,13964174579587,1), (332205419,3664244098631,0), 
  (332268480,4683389941462,0), (347232539,4795269318956,1), (348355199,20729102709431,0), (349006320,7463985809512,1), (350294339,20736381756206,1), (350537220,23405098246762,0), 
  (350780339,19663588910081,0), (352068120,14124313608637,1), (353599020,4843528970512,1), (353637900,20141312321362,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 11523406209547, [
  (1530900,2242621571422,0), (7382459,17384276729936,1), (10444259,8103492091811,1), (15615180,7658232372022,1), (38578680,19777845252397,0), (40109580,10497060614272,0), 
  (43817879,263958715136,0), (46879679,16205071152386,0), (49941479,6924286514261,1), (58174200,11960149016047,1), (59705100,2679364377922,0), (61236000,18620476815172,1), 
  (62494859,1661535695936,0), (65556659,17602648133186,0), (70727580,1434647379397,1), (72258480,17375759816647,0), (72904979,373144416761,1), (73789380,8094975178522,0), 
  (75320280,24036087615772,1), (75966779,16314256854011,1), (77803859,5701406656061,1), (88213979,4413015376886,1), (91581959,1770721397561,0), (91854000,9558063580297,0), 
  (94915800,16218391379422,1), (96446700,6937606741297,0), (104407380,24254459019022,1), (105938280,14973674380897,1), (107469180,5692889742772,0), (109952759,21751704794936,1), 
  (114239279,13802985716636,1), (124002900,16436762782672,1), (132916259,15200562697436,0), (135978059,5919778059311,1), (139618080,12571588945147,1), (141148980,3290804307022,0), 
  (158941559,24590533037186,0), (162275400,11414220507922,0), (169351679,23302141758011,0), (172413479,14021357119886,1), (173297880,10169503509397,1), (181598879,11400900280886,1), 
  (184660679,2120115642761,0), (188028659,24699718738811,1), (197214059,22079261899811,0), (199323180,3727547113522,0), (200275859,12798477261686,0), (203337659,3517692623561,1), 
  (207624179,20790870620636,0), (220449600,11850963314422,0), (223239359,6247335164186,1), (226301159,22188447601436,0), (229362959,12907662963311,1), (231472080,10606246315897,1), 
  (233002980,1325461677772,0), (233649479,4958943885011,0), (236711279,20900056322261,1), (239773079,11619271684136,1), (251067600,2788550079547,1), (252326459,6356520865811,1), 
  (252598500,18729662516797,1), (254129400,9448877878672,1), (255388259,22297633303061,1), (265151880,8204160880147,0), (268213680,14864488679272,1), (269744580,5583704041147,0), 
  (281107379,25049112984011,0), (283216500,9667249281922,0), (286278300,16327577081047,1), (287809200,7046792442922,1), (293660759,19786362165686,0), (296722559,10505577527561,1), 
  (297300780,15082860082522,0), (301893480,12462403243522,0), (303424380,3181618605397,1), (304955280,19122731042647,1), (307132679,9217186248386,0), (310194479,25158298685636,1), 
  (318427200,23206276283422,1), (319686059,3954435430061,1), (319958100,13925491645297,1), (323019900,20585819444422,0), (325809659,10614763229186,1), (332511480,3399990008647,0), 
  (333157979,18607156588136,1), (335573280,10060317807772,1), (336219779,9326371950011,0), (348773159,4063621131686,0), (351834959,20004733568936,0), (353637900,11523406209547,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 9439195591057, [
  (3061800,16099523390182,0), (10790939,8706220272866,1), (19976339,6085763433866,0), (23038139,22026875871116,0), (26025300,2997239195182,1), (26099939,12746091232991,0), 
  (30386459,4797372154691,1), (36510059,11457699953816,0), (47151720,11120655396082,1), (59473559,4906557856316,0), (59705100,595153759432,1), (75088739,15584919475241,0), 
  (78150539,6304134837116,1), (90323100,16754637599932,1), (91854000,7473852961807,0), (93384900,23414965399057,1), (96446700,4853396122807,0), (100807859,18336399156191,1), 
  (103869659,9055614518066,0), (111449520,24878053800832,0), (116042220,22257596961832,0), (119484839,19733976136991,0), (125533800,5071767526057,1), (126833159,2504472420566,1), 
  (128595600,11732095325182,1), (130126500,2451310687057,1), (145129320,22475968365082,0), (145510139,3902049401366,1), (149722020,19855511526082,0), (158982059,18554770559441,0), 
  (159213600,2669682090307,1), (160744500,18610794527557,1), (183782639,1390778263991,1), (189906239,8051106063116,0), (194192759,102386984816,0), (195955200,6927924453682,0), 
  (200316359,6762714783941,1), (209807939,10780748603741,0), (218918700,19047537334057,1), (220218059,9492357324566,1), (226341659,16152685123691,1), (238514220,11229841097707,1), 
  (238895039,10889934305366,1), (240045120,1949056459582,1), (241576020,17890168896832,1), (251067600,704339461057,1), (252366959,320758388066,0), (252598500,16645451898307,0), 
  (254204039,14929805265491,0), (267982139,10999120006991,1), (272194020,8827755661957,0), (273724920,24768868099207,0), (275255820,15488083461082,0), (280229339,24319775605241,1), 
  (283291139,15038990967116,0), (293701259,13750599687941,0), (304342920,15706454864332,0), (305873820,6425670226207,0), (306254639,8487848869616,0), (308935620,13085998025332,0), 
  (310466520,3805213387207,1), (312378239,15148176668741,1), (316664759,7199457590441,0), (318427200,21122065664932,0), (319726559,23140570027691,0), (321489000,2560496388682,0), 
  (323019900,18501608825932,1), (324550800,9220824187807,0), (332279939,17877819209366,0), (335341739,8597034571241,0), (339553620,4023584790457,1), (341084520,19964697227707,0), 
  (345751859,7308643292066,0), (348813659,23249755729316,0), (350650739,12636905531366,0), (353637900,9439195591057,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 24362477318558, [
  (1334880,12500288505083,1), (4592819,10998323851204,1), (5103119,14674242472579,1), (7095600,10487227680308,0), (10594919,14199371325829,0), (12247319,24100608046204,1), 
  (12757619,27776526667579,0), (14866740,31165959704258,1), (15260400,2007138187433,1), (19901819,37202892241204,0), (20412119,40878810862579,1), (20630819,30443777378704,0), 
  (22404600,20859869334683,0), (25903919,40403939715829,0), (28066619,11944599931954,1), (30569400,12379779841808,0), (31952880,33245571813833,1), (33558419,11469728785204,0), 
  (35210819,21370965505579,0), (35939819,14611850643079,0), (37713600,31232510989058,1), (37830240,25706674623008,1), (39607380,17413645078208,0), (41212919,24572012980204,0), 
  (45878400,22752421496183,0), (47261880,1581718342583,1), (48867419,37674297175204,1), (49499100,22870272729683,0), (51030119,9214957391329,1), (53139240,36079316277383,1), 
  (53532900,6920494760558,1), (54916380,27786286732583,1), (60793740,20247389541758,1), (65828819,31743607159954,0), (66339119,35419525781329,1), (66557819,24984492297454,0), 
  (68448240,4415462806133,0), (68841900,17293136414933,0), (76496400,1461209679308,0), (77633640,10639047798758,0), (80117100,1579060912808,0), (81648119,19587599045704,0), 
  (81866819,9152565561829,0), (84150900,27665778069308,1), (85534380,6495074915708,0), (87139919,19112727898954,0), (92942640,21011689453133,1), (94794419,32215012093954,1), 
  (97175819,35357133951829,0), (99066240,25160746114883,0), (99459900,38038419723683,1), (102448919,3280801163329,0), (104101319,13182037883704,1), (107114400,22206492988058,0), 
  (112266119,29960240700079,0), (112484819,19525207216204,0), (114768900,6374566252433,1), (114817500,39102547037933,1), (117683280,7259374827083,0), (117757919,29485369553329,1), 
  (119410319,39386606273704,1), (119920619,1026029769454,1), (122423400,32579134642433,1), (123560640,41756972761883,1), (126044100,32696985875933,0), (127575119,14128313964454,1), 
  (127793819,3693280480579,1), (130077900,16747207906808,0), (131215140,25925046026258,1), (132992280,17632016481458,0), (133698600,16865059140308,0), (135448319,16795564675579,1), 
  (138869640,10093119290633,1), (142373819,36656963733079,0), (145435500,17811335221058,0), (146524140,36297687680633,1), (148375919,39858011207704,0), (149007600,27237700794683,0), 
  (150538619,11398671423829,0), (150757319,963637939954,0), (156662100,11405774059058,0), (160185600,30140653972808,0), (160744500,28183976875433,0), (164316600,37610342449058,0), 
  (165337319,33927321192454,1), (165847619,37603239813829,0), (166066319,27168206329954,0), (168399000,12352050139808,0), (169487640,30838402599383,1), (171264780,22545373054583,1), 
  (171339419,37128368667079,0), (171971100,21778415713433,1), (172991819,4993110261829,0), (175494600,40513295627183,1), (176053500,38556618529808,0), (177142140,15006475863758,1), 
  (180646319,18095394456829,0), (181156619,21771313078204,1), (181375319,11336279594329,1), (183659400,32033206134308,0), (186573780,32918014708958,0), (188300819,31197678651829,0), 
  (189029819,24438563789329,0), (190803600,8849442155933,0), (192451140,25379117518133,0), (194228280,17086087973333,1), (195955319,2263467721204,0), (196684319,37540847984329,1), 
  (199017000,33097333448558,1), (200105640,9547190782508,1), (201957419,5464515195829,1), (203609819,15365751916204,0), (204120119,19041670537579,0), (206671500,17265406712933,0), 
  (209537280,27458729627708,1), (211264319,28468036111204,1), (211774619,32143954732579,1), (213883740,39900815834258,1), (217898100,10859845550933,1), (219429119,3209743801954,0), 
  (219647819,34811205443704,0), (221421600,29594725464683,1), (226573319,12636109375579,0), (229192740,8236962363008,0), (229635000,11806121631683,0), (230723640,30292474091258,1), 
  (232500780,21999444546458,0), (232575419,15837156850204,0), (234227819,25738393570579,1), (234956819,18979278708079,0), (236730600,39967367119058,1), (237289500,38010690021683,1), 
  (240229919,28939441045204,0), (250047119,13582385456329,0), (250265819,3147351972454,1), (252156240,2777677281758,1), (252598500,6346836550433,1), (253933380,36521142862583,1), 
  (255464280,16540159465208,0), (255538919,13107514309579,1), (257701619,26684669651329,0), (259694100,34508082037808,1), (259810740,28982245671758,1), (263118780,708232729583,0), 
  (263193419,26209798504579,1), (265356119,39786953846329,1), (265574819,29351920362454,0), (267348600,18676155302183,0), (267465240,13150318936133,1), (270773280,26912801119583,1), 
  (273229319,417709431829,1), (275003100,2844228566558,1), (276650640,19373903928758,0), (280665119,23955027110704,0), (280883819,13519993626829,1), (282657600,29048796956558,0), 
  (283216500,27092119859183,1), (284551380,15229931045708,0), (286082280,37285442773958,1), (286156919,23480155963954,0), (288319619,37057311305704,0), (288538319,26622277821829,1), 
  (290312100,13216870220933,0), (295463819,4447181753704,0), (296192819,39724562016829,1), (297966600,39421438610933,0), (298083240,33895602244883,1), (299860380,25602572700083,0), 
  (301465919,7648229228329,1), (303628619,21225384570079,1), (303847319,10790351086204,1), (307514880,9770645964458,0), (309120419,20750513423329,0), (311283119,34327668765079,1), 
  (313275600,7757585139683,1), (315169380,35975214354458,1), (316774919,33852797618329,0), (318427319,1717539213079,1), (318937619,5393457834454,1), (321440400,41313990772433,0), 
  (326592119,18495742029454,1), (326810819,8060708545579,0), (328584600,18130226794058,1), (328701240,12604390428008,1), (334246619,31598026224454,0), (334465319,21162992740579,0), 
  (341901119,2663815293829,0), (347392919,2188944147079,0), (351664740,7145105346758,0), (355047419,15291228342079,1), (361096380,25056644191958,0), (362701919,28393512537079,0), 
  (364864619,41970667878829,0), (365083319,31535634394954,0), (370356419,41495796732079,0), (372737819,2601423464329,0), (375021900,14563493874308,0), (376405380,35429285846333,1), 
  (380173619,26138741143204,1), (382282740,27890388655508,0), (382676400,40768062264308,1), (385590780,41652870838958,0), (386297100,40885913497808,0), (388046819,28805991854329,0), 
  (390330900,24936135528683,1), (391714380,3765432375083,1), (394972319,6630895786204,1), (395482619,10306814407579,1), (399122640,18282046912508,1), (400974419,9831943260829,0), 
  (403137119,23409098602579,0), (403355819,12974065118704,1), (405639900,35308777183058,1), (409260600,35426628416558,0), (414431640,28654688566883,1), (416915100,19594701680933,0), 
  (418446119,7577171866954,0), (418664819,39178633508704,1), (420948900,3644923711808,0), (424569600,3762774945308,0), (428093100,22497654859058,1), (429740640,39027330221258,0), 
  (431592419,20204584915204,0), (433755119,33781740256954,0), (436257900,14017565366183,1), (439878600,14135416599683,0), (440899319,1171610704954,1), (441628319,36448990968079,1), 
  (443402100,32870296513433,0), (443912400,40222133756183,1), (445049640,7363476750008,1), (446826780,41106942330833,1), (447533100,40339984989683,0), (448553819,14273894899954,1), 
  (449282819,7514780037454,0), (451615500,15081692680433,1), (452704140,33568045140008,1), (454481280,25275015595208,0), (454555919,17474942374579,0), (456208319,27376179094954,1), 
  (456718619,31052097716329,0), (456937319,20617064232454,1), (458711100,1206443042183,0), (459221400,8558280284933,1), (463862819,40478463289954,0), (464591819,33719348427454,0), 
  (468013140,1904191668758,0), (469790280,35647657249583,0), (469864919,1643015638954,1), (470496600,34880699908433,1), (472246319,4785137496829,0), (474020100,11579084696558,1), 
  (474579000,9622407599183,0), (475667640,28108760058758,1), (479171819,24646536554329,1), (481674600,37783653086558,1), (483322140,12276833323133,0), (485173919,27847584028954,1), 
  (486826319,37748820749329,1), (487555319,30989705886829,0), (492753780,30188372168333,0), (492828419,40949868223954,0), (493460100,29421414827183,1), (495209819,2055494956204,1), 
  (500408280,14356445432708,1), (500482919,12015657293329,0), (502645619,25592812635079,1), (502864319,15157779151204,1), (508769100,39794056481558,0), (512292600,16492441269683,0), 
  (513940140,33022116631883,1), (515717280,24729087087083,0), (517444319,6084967278079,0), (518173319,41362347541204,0), (519947100,660514534058,0), (521594640,17190189896258,1), 
  (521840880,28878143748833,1), (523371780,8897160351458,0), (523446419,9286014752704,0), (525827819,12428136610579,1), (529249140,1358263160633,0), (532753319,32289535668079,0), 
  (533263619,35965454289454,1), (533482319,25530420805579,0), (535372740,5507319822383,0), (535815000,9076479091058,0), (537149880,39250785403208,1), (540407819,3355324737454,1), 
  (540918119,7031243358829,0), (541136819,38632705000579,0), (542910600,37237724578433,0), (543469500,35281047481058,1), (546409919,6556372212079,0), (548791319,9698494069954,0), 
  (550565100,21405797842808,0), (550681740,15879961476758,1), (552212640,37935473205008,1), (553989780,29642443660208,0), (556227119,33235811748829,0), (556445819,22800778264954,1), 
  (558219600,5573871107183,0), (558778500,3617194009808,0), (560113380,33791500321958,0), (561718919,32760940602079,1), (563371319,625682196829,0), (563881619,4301600818204,1), 
  (564100319,35903062459954,1), (565874100,31778439497183,0), (565990740,26252603131133,0), (567521640,6271619733758,1), (569373419,3826729671454,1), (571025819,13727966391829,0), 
  (571754819,6968851529329,0), (573528600,15946512761558,1), (573645240,10420676395508,0), (579409319,20071135724329,0), (581183100,114586025933,1), (584607780,8351231843333,1), 
  (584682419,30031298061454,0), (586845119,1571958277579,0), (587063819,33173419919329,1), (588954240,20793318049883,0), (589396500,24362477318558,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 721595736766, [
  (6663719,33443366795483,0), (12247319,16792850961608,0), (12428640,6560822174041,0), (16795080,30523201226191,0), (26600400,42252068239516,1), (26717040,17888138809291,1), 
  (27001080,15055226829316,1), (29419319,28211577848483,0), (32659319,1324876564733,1), (35834519,45338534993858,0), (36061319,44555881930358,1), (36806400,26784093842641,1), 
  (40548600,956542747141,1), (42384719,20117111930483,0), (45651600,20707956207766,0), (49831319,12743603451608,1), (51143519,47480254525733,1), (53536680,51797615242816,1), 
  (56133000,53074739849266,1), (58355640,19411139365291,0), (58639680,16578227385316,0), (71555519,32012280128858,1), (73483319,25359729089108,1), (80967600,46586122897141,0), 
  (82150319,11157144539108,0), (82733400,39634411033891,0), (82850040,15270481603666,0), (88311719,26542270526108,0), (92939400,24166436637016,0), (93414719,8932576597358,1), 
  (96681600,53309686859641,0), (97297319,53122760057858,1), (98998319,47252862081608,1), (102400319,35513066129108,0), (108723719,11074296129233,1), (109385640,52012870017166,1), 
  (109669680,49179958037191,0), (113826719,48435403518608,0), (114488640,16793482159666,0), (116170319,3700787650358,0), (122585519,20827744795733,0), (128777040,28120798794916,1), 
  (129135719,50577123050483,1), (137100600,43968465691516,0), (137894519,22969464327608,0), (138866400,37016753828266,0), (138983040,12652824398041,1), (142608600,11189202732766,1), 
  (142997519,5359770398858,1), (143386319,19724022666608,0), (155596680,7059473910316,1), (158306519,7501489930733,1), (160234319,848938890983,0), (165518640,49395212811541,0), 
  (165802680,46562300831566,0), (168399000,47839425438016,1), (175062719,2031480327983,1), (177406319,12267665777858,1), (180091080,2918816148691,0), (180646319,40351765812233,1), 
  (182509319,49628773167233,1), (183821519,29394622923233,1), (184910040,25503141589291,1), (189151319,11002275930983,0), (190371719,4173199859858,1), (193233600,41350808485891,0), 
  (195116040,10035167192416,1), (198741600,8571545527141,1), (199130519,31536342455108,0), (202921319,34160798770358,1), (204233519,13926648526358,1), (211729680,4441816704691,1), 
  (214326000,5718941311141,1), (221651640,46777555605916,0), (221935680,43944643625941,1), (229975319,35037128455358,0), (230137319,50184033786608,0), (241401719,47959465844858,1), 
  (246029400,12030025956391,1), (246146040,42636897844291,0), (246985319,31308950010983,1), (249366600,38733151280266,1), (250387319,19569154058483,1), (256710719,50101185376733,1), 
  (261813719,32491491447983,1), (264157319,42727676897858,1), (265080600,45456715242766,0), (265356000,38320671963016,1), (270572519,4883832725108,0), (270961319,19248084992858,0), 
  (275562000,22852697566141,0), (276064319,1638391064108,0), (277784640,44159898400291,0), (282151080,13151476134316,1), (290984519,44386659646358,1), (292073040,516413717416,0), 
  (292357080,52654303055566,0), (296476319,41141217985358,0), (300396600,16364080614016,0), (302162400,9412368750766,1), (305499600,36115494074641,0), (305904600,38555618973391,1), 
  (308221319,39875828138483,0), (313324319,22266134209733,0), (316110600,23087644576516,1), (318892680,34425890150941,0), (321489000,35703014757391,1), (323711640,2039414273416,1), 
  (328152719,23448675646733,0), (331695000,20235040360516,1), (336911519,50811818241983,0), (348089400,22262685942016,0), (348206040,52869557829916,0), (348490080,50036645849941,1), 
  (352220519,52953537773858,1), (356529600,13746423408391,1), (357712319,49708096112858,1), (362037600,35937961767766,1), (374741640,34641144925291,1), (377622000,33085357551766,1), 
  (377962319,19093216384733,0), (384947640,19173170528416,1), (389314080,43135549580566,0), (389388719,32015553774233,0), (394133040,10749073703041,1), (398374319,3625241987858,1), 
  (399520080,27667575183691,0), (402456600,26596740599641,1), (403477319,40986349377233,1), (404339040,50251900624291,1), (404623080,47418988644316,0), (409325400,39396442197016,0), 
  (409800719,16547579377358,1), (412662600,11128766202766,1), (417247319,9174070898483,1), (418559519,43910721972608,0), (423662519,26301028043858,0), (431158680,29190575739691,1), 
  (433755000,30467700346141,1), (438971519,28442747575733,1), (440899319,21790196535983,0), (444463319,25197305914733,0), (455369040,27882829958041,0), (458589600,23979083394016,1), 
  (460472040,47634243418666,1), (464097600,46170621753391,0), (465458400,36778784991391,1), (474303600,30702647356516,1), (478483319,17740949025983,1), (484898519,34867906171358,0), 
  (485125319,34085253107858,1), (487007640,29405830514041,1), (487291680,26572918534066,0), (489888000,27850043140516,1), (490390319,31622464510358,1), (498895319,2272974629108,0), 
  (500207519,37009625703233,1), (501580080,37900235169316,1), (505310519,19399931774483,0), (511385400,49629102182641,1), (511786080,22432260772441,1), (514722600,21361426188391,0), 
  (520619519,21541651306358,1), (521591400,34161127785766,1), (525333600,8333576690266,0), (525722519,3931957377608,0), (530436600,28084990150891,0), (538321680,4203847867816,0), 
  (540918000,5480972474266,1), (542478719,53432749092983,1), (543140640,26788173308416,0), (544822319,8698133224733,0), (548062319,36782233259108,0), (551237519,25825090370108,0), 
  (551464319,25042437306608,0), (565234319,48200960145983,1), (566546519,27966809901983,1), (567635040,22647515546791,1), (571649519,10357115973233,0), (572038319,24721368240983,1), 
  (577141319,7111674312233,1), (581466600,5715919484641,1), (586845000,18331289665516,1), (586958519,12498835505108,1), (588886319,5846284465358,1), (592450319,9253393844108,1), 
  (594454680,1586190662191,0), (597553319,46614501233483,0), (599273640,24170516102791,0), (603714719,7028825902358,0), (608743080,12913507297441,0), (609298319,45349111386608,1), 
  (612700319,33609315434108,0), (619023719,9170545434233,0), (623651400,44393787771391,0), (623768040,20029858341166,0), (624126719,46531652823608,1), (627393600,18566236675891,0), 
  (631573319,39158144344733,0), (632091600,35877525237766,0), (637988519,1314300171983,1), (638377319,15678552439733,1), (640381680,14436507853441,0), (644538719,31063678426733,0), 
  (651985319,23690169947858,0), (658400519,40817127093233,1), (658789319,210578042858,1), (669695040,32880175532416,0), (670053719,52956811419233,0), (673709519,42958846625108,1), 
  (679039319,24566499632858,1), (683526600,15948579470266,1), (685362719,127729632983,0), (693732600,480605073391,1), (696230640,14651762627791,0), (696514680,11818850647816,1), 
  (699111000,13095975254266,1), (706436640,54154589549041,1), (710877719,22020862625483,1), (718324319,14647354146608,0), (719636519,49384005220733,1), (725128319,46138563559733,0), 
  (730814400,19407059899516,1), (736873319,44873173712858,0), (739659600,13330922264641,1), (740048519,33916030823858,0), (745540319,30670589162858,0), (752647680,9201193442191,0), 
  (762569640,51536932343416,1), (765790319,55709434733,1), (766936080,20528510077441,0), (777142080,5060535680566,1), (777216719,12978046824233,0), (779560319,23214232274108,0), 
  (785181600,23741114557141,0), (786947400,16789402693891,0), (790689600,45932652916516,1), (791467319,37095747758483,0), (792525719,15119766356108,1), (800895600,30464678519641,0), 
  (801284519,42482908951358,0), (811879319,21627773361608,0), (823069080,17910852871816,0), (827026319,8622587562233,0), (833275080,2442878474941,1), (838452719,21544924951733,0), 
  (841314600,21123457351516,1), (843080400,14171745488266,1), (846822600,43314995710891,1), (847438319,48125414483483,1), (858864719,6076950554858,1), (867623519,33440093150108,1), 
  (869732640,26550204471541,1), (873115319,30194651489108,1), (883904400,7270649218891,0), (887241600,33973774542766,0), (888035519,17972118753233,1), (889124040,2658133249291,0), 
  (889963319,11319567713483,1), (894110400,46773476140141,1), (897447600,18505800145891,1), (902955600,40697338505266,0), (905737680,52035584079691,0), (908334000,53312708686141,1), 
  (910375319,50822394634733,1), (920100719,14643828682358,0), (925203719,52004936071733,0), (927547319,7270320203483,0), (929948040,50727838298041,0), (930232080,47894926318066,1), 
  (932650319,44631427592858,0), (933962519,24397277348858,1), (939454319,21151835687858,1), (940037400,4652992013266,1), (940438080,32426951921191,1), (945257040,40476043666,0), 
  (950243400,44155818934516,0), (954374519,8929302951983,1), (959088600,38079681299641,1), (959866319,5683861290983,0), (969570000,15475663623016,0), (971130719,3459293349233,1), 
  (986081040,48110181092416,1), (991542719,42962120270483,0), (996170400,2035334807641,0), (996287040,32642206695541,1), (999912600,31178585030266,0), (1000301519,15354461547608,1), 
  (1000528319,14571808484108,0), (1005793319,12109019886608,1), (1006851719,45103839802358,1), (1010118600,15710610633391,0), (1015221600,35462024094016,1), (1020713519,54857288468858,0), 
  (1021102319,14250739418483,0), (1023106680,11580881810941,0), (1027925640,34165207251541,0), (1042214040,45492523886791,1), (1052420040,30024549489916,1), (1052778719,51528998397983,1), 
  (1056045600,28560927824641,1), (1058362319,34878482564108,1), (1060225319,44155489919108,0), (1060743600,45872216386516,1), (1066251600,13092953427766,1), (1078955640,11796136585291,1), 
  (1080637319,28687515522233,0), (1081836000,10240349211766,1), (1087052519,45814472667608,0), (1087441319,5207923617233,0), (1093528080,20290541240566,1), (1098347040,42874866681166,1), 
  (1106670600,3751732259641,0), (1107853319,44710750538483,0), (1108436400,51770821714516,0), (1112178600,25943270619016,1), (1112956319,27101056609733,1), (1119117719,42486182596733,0), 
  (1124882640,24646453776541,0), (1128103319,14095870810358,1), (1134426719,44627902128608,0), (1139455080,33140858431816,0), (1139529719,27018208199858,0), (1146976319,19644699720983,1), 
  (1149377040,20505796014916,1), (1149661080,17672884034941,1), (1153780319,51135909134108,0), (1154838719,29159927731733,0), (1167388319,4176725324108,1), (1168700519,38913376398233,0), 
  (1173803519,21303682469483,1), (1174192319,35667934737233,1), (1178793000,721595736766,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 13231887772729, [
  (583319,1267954076702,1), (1428840,79063586805829,1), (1529280,50741971208554,0), (1701000,68916595601479,1), (2041319,36476010084827,1), (2209680,25374493197679,0), 
  (2284319,29110307991077,1), (3129840,55346026063954,1), (3742319,64318363999202,1), (3985319,56952661905452,0), (4830840,31628465322079,0), (4908600,17386143753604,1), 
  (4931280,3306849724804,0), (5443319,12758449342952,1), (5611680,57341640284554,1), (6123600,23131391386729,1), (6531840,7910904580204,0), (6632280,58991557553554,1), 
  (6804000,77166181946479,1), (7144319,40600803257327,1), (7387319,33235101163577,0), (8505000,53448621204604,1), (8845319,68443157171702,1), (10546319,16883242515452,1), 
  (10714680,65591226629554,0), (10789319,9517540421702,1), (12490319,37359894336077,0), (13335840,71845198753954,0), (13948319,72567950344202,1), (14116680,18156105145804,1), 
  (14191319,65202248250452,0), (14628600,63348124818604,1), (15817680,73840812974554,1), (15892319,13642333594202,0), (16329600,39630564076729,0), (17010000,14263086065854,1), 
  (17350319,48850389602327,0), (17593319,41484687508577,0), (18030600,15913003334854,1), (18176400,38835068250604,0), (18711000,69947793894604,1), (19219680,26405691490804,0), 
  (19294319,69327041422952,0), (19731600,71597711163604,1), (19877400,15117507508729,0), (20412000,46230233152729,1), (20752319,25132828860452,1), (20920680,2688130748929,1), 
  (21578400,70802215337479,0), (21918600,18417342046729,1), (22113000,22512672410854,1), (22453319,52975182774827,1), (23279400,47084654595604,0), (23619600,74102049875479,1), 
  (24562440,10592020142329,1), (24980400,23367093853729,1), (25320600,50384489133604,0), (25855319,29257622032952,1), (26098319,21891919939202,1), (27021600,26666928391729,0), 
  (27799319,49734273853577,0), (27964440,42559167229204,0), (28382400,55334240940604,1), (28722600,2949367649854,1), (29500319,77576627767952,1), (30345840,72876397047079,1), 
  (30423600,58634075478604,1), (30958319,33382415205452,0), (31126680,19187303438929,0), (31201319,26016713111702,0), (31366440,74526314316079,1), (31784400,7899119456854,1), 
  (32902319,53859067026077,1), (33067440,50808753574204,1), (33747840,25441275563329,1), (34360319,9664854463577,1), (34603319,2299152369827,1), (35526600,66883661823604,1), 
  (36061319,37507208377952,0), (36304319,30141506284202,0), (38005319,57983860198577,1), (38850840,33690861908329,0), (38951280,5369246311054,0), (39706319,6423945542327,0), 
  (39871440,35340779177329,0), (40551840,9973301166454,1), (40629600,75133248168604,0), (40652280,61053954139804,0), (41164319,41632001550452,0), (41572440,11623218435454,1), 
  (42252840,65658008995204,0), (42330600,51415687426729,1), (42865319,69474355464827,1), (43108319,62108653371077,0), (43273440,67307926264204,1), (44031600,27698126684854,1), 
  (44566319,17914440808577,1), (44809319,10548738714827,0), (46267319,45756794722952,0), (46510319,38391092629202,1), (47456280,45585979742929,0), (47968319,73599148637327,1), 
  (48136680,20218501732054,0), (48211319,66233446543577,1), (49056840,50190034598329,1), (49669319,22039233981077,0), (49837680,75903209560804,1), (49912319,14673531887327,0), 
  (50757840,26472473856454,1), (51613319,42515885801702,1), (52050600,17975399921104,1), (52559280,53835566087929,0), (53314319,70358239716077,0), (54772319,26164027153577,1), 
  (55015319,18798325059827,1), (55452600,49942547007979,0), (55598400,72864611923729,0), (56473319,54006381067952,1), (56716319,46640678974202,1), (57153600,26224986266104,0), 
  (57662280,62085152432929,0), (57834000,857508255229,1), (58854600,2507425524229,0), (59000400,25429490439979,0), (59363280,38367591691054,0), (59875319,30288820326077,1), 
  (60118319,22923118232327,1), (60701400,1711929698104,1), (61064280,14650030949179,1), (61236000,32824655342104,0), (61576319,58131174240452,0), (61819319,50765472146702,0), 
  (62256600,34474572611104,1), (62742600,5011764236104,1), (64103400,33679076784979,0), (64978319,34413613498577,0), (65221319,27047911404827,0), (65804400,9961516043104,0), 
  (66679319,62255967412952,0), (66922319,54890265319202,1), (67087440,52871150160454,1), (67505400,65646223871854,0), (67845600,13261350581104,0), (68548680,53216847112054,0), 
  (68623319,3330350662952,0), (68788440,29153589418579,1), (69546600,68946058409854,1), (70081319,38538406671077,0), (70324319,31172704577327,1), (71169840,59470819236454,1), 
  (71247600,45228497667979,0), (71782319,66380760585452,1), (72190440,61120736505454,0), (72948600,21510936926104,0), (73483319,14820845929202,1), (74163600,27256184559229,1), 
  (75184319,42663199843577,1), (75427319,35297497749827,1), (76010400,26460688733104,1), (76885319,70505553757952,0), (77128319,63139851664202,1), (77293440,69370322850454,0), 
  (77711400,2743127991229,0), (77973840,44002844839579,0), (78586319,18945639101702,1), (78829319,11579937007952,1), (79674840,20285284097704,0), (79752600,6042962529229,0), 
  (80287319,46787993016077,0), (80695440,21935201366704,1), (82396440,77619909195454,0), (83689319,23070432274202,0), (83932319,15704730180452,1), (84878280,213254845429,1), 
  (85633319,43547084094827,0), (86478840,4817309700829,1), (88257600,46259695961104,0), (88792319,27195225446702,1), (88960680,6812923921429,0), (89035319,19829523352952,1), 
  (89200440,62151934798579,1), (89880840,36784456787704,0), (89958600,22542135219229,0), (89981280,8462841190429,0), (90493319,55037579361077,1), (90736319,47671877267327,0), 
  (91581840,13066896045829,1), (91854000,2919904841479,0), (92437319,75514231181702,1), (92874600,4569822110479,0), (93555000,58604612670229,1), (93895319,31320018619202,0), 
  (94063680,15062510266429,1), (94138319,23954316525452,1), (95084280,16712427535429,1), (95256000,34887051928354,1), (95596319,59162372533577,1), (96422400,59459034113104,1), 
  (96684840,21316482390829,0), (96785280,72397135364179,0), (96957000,11169491186479,1), (97297319,7602457877327,1), (97465680,47029657353304,0), (97540319,236755783577,0), 
  (98385840,77001190219579,0), (98486280,48679574622304,1), (98998319,35444811791702,0), (99166680,23312096611429,1), (99678600,68504116284229,1), (100359000,43136638273354,1), 
  (100699319,63287165706077,0), (100867680,78996804440179,0), (100942319,55921463612327,0), (101525400,67708620458104,1), (102400319,11727251049827,1), (102568680,55279243698304,0), 
  (102643319,4361548956077,1), (103080600,21068994800479,1), (104101319,39569604964202,1), (104269680,31561682956429,1), (104344319,32203902870452,1), (104927400,20273498974354,1), 
  (105970680,7844122214554,1), (106045319,60046256784827,0), (106210440,63183133091704,1), (106482600,53036141887354,1), (106628400,75958206803104,0), (106968600,23573333512354,1), 
  (106991280,9494039483554,1), (107163000,27668663876479,1), (107503319,15852044222327,0), (107746319,8486342128577,1), (107911440,39465572349829,0), (108183600,29318581145479,0), 
  (108669600,79258041341104,1), (109372680,39811269301429,1), (109447319,36328696042952,0), (111148319,64171049957327,1), (111585600,61285728232354,0), (111731400,4805524577479,1), 
  (112606319,19976837394827,0), (112849319,12611135301077,1), (113014440,47715158694829,1), (113286600,37568167490479,1), (113432400,60490232406229,1), (113772600,8105359115479,1), 
  (113967000,12200689479604,0), (114307319,47819191309202,0), (114475680,48060855646429,0), (115395840,78032388512704,0), (115473600,63790066944229,1), (116008319,75661545223577,0), 
  (116251319,68295843129827,0), (116834400,13055110922479,1), (117174600,40072506202354,1), (117709319,24101630567327,0), (118875600,16354945460479,0), (119410319,51943984481702,1), 
  (119653319,44578282387952,1), (120576600,72039653289229,0), (121111319,384069825452,1), (121354319,72420636302327,1), (122199840,62564414115829,0), (122277600,48322092547354,1), 
  (123220440,64214331384829,1), (124513319,56068777654202,0), (124756319,48703075560452,0), (124921440,40496770642954,1), (126214319,4508862997952,0), (126457319,76545429474827,1), 
  (126622440,16779209901079,0), (127302840,70814000460829,0), (127380600,56571678892354,0), (128158319,24985514818577,1), (129003840,47096439718954,1), (129081600,32854118150479,1), 
  (129616319,60193570826702,1), (129859319,52827868732952,0), (130704840,23378878977079,1), (130805280,74459531950429,0), (130977000,13231887772729,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 16960170736627, [
  (1428959,20862310260851,0), (1788599,16815853496501,1), (17022960,40248383259202,1), (17884800,5327560747627,1), (32331960,60447738059827,0), (32659200,1201034468752,1), 
  (40848300,98681335637002,1), (42865319,62491178767076,0), (44930700,112475129275627,0), (47355959,114216085150226,0), (55622700,94554809358127,0), (61134059,3501783702476,1), 
  (61527719,39972927636701,0), (65828819,46113323523326,0), (70679099,93791773142126,1), (83203200,99918773588752,0), (84491219,23595072392951,1), (93282959,81460374662726,1), 
  (96738419,107340505539326,0), (99508500,85201234252252,0), (107454719,7217217149201,0), (113469660,3561987513202,1), (116606099,61036062654626,1), (117879419,118285072297451,0), 
  (119701919,90962650295576,1), (122472000,52445523764752,1), (127540980,104252926011352,1), (130024559,80477703348101,1), (130418219,116948847282326,1), (134719319,123089243168951,1), 
  (136433160,96915762402577,1), (139569599,44658207410876,1), (140356800,40812913775752,0), (140842919,101907217053701,1), (150504480,71497215523852,1), (152988059,64099848104351,0), 
  (153347699,60053391340001,1), (153381719,100570992038576,1), (167402700,21850996926877,1), (175951559,47721992860601,1), (176311199,43675536096251,1), (178629300,28256558088877,0), 
  (180646319,90333532681451,0), (188592419,41829084564326,1), (193403700,24130031810002,0), (201592800,121610332978252,0), (205675200,9294641240002,0), (208100459,125680583820851,1), 
  (208678680,47367175464727,1), (211555919,25451229320576,0), (216039960,50621024913577,1), (228638700,102648416129377,1), (234519419,9073374076826,1), (235941660,39047340541327,1), 
  (244944000,87930876792877,0), (245201699,120651455741876,0), (250012980,13628793662602,0), (254027459,92924873333351,0), (260253000,108130231593502,1), (278137800,96497621604502,0), 
  (291128699,87895745254376,0), (295463819,8444256462701,0), (297177660,119844759743827,0), (301101300,63741911117002,1), (323277599,39744850837751,1), (328147200,44779994268127,1), 
  (338511960,86106377941702,1), (338839200,26859674350627,0), (341390819,101798031352076,0), (344452500,30062454931627,1), (345881459,27413452358351,0), (366419700,32223638581252,0), 
  (369423180,70296172805977,0), (370477919,64238149993076,1), (382623059,26430781043726,0), (387317819,69042320864576,1), (387793980,69313501491352,0), (391808459,120767227247726,0), 
  (392168099,116720770483376,1), (393441419,47860294749326,0), (396686160,61976337882577,1), (405980219,46524069734201,0), (410281319,52664465620826,0), (410757480,36557791003852,1), 
  (415131599,100342915239626,0), (418227419,4160017503701,1), (423573300,99227264145127,1), (433244819,36286610377076,0), (438020460,28237956080452,0), (438095099,83965059995876,0), 
  (438882300,119426618945752,1), (449029980,24001435316977,1), (450619200,80265347296252,1), (451907219,13768359246701,0), (453656700,115300092666877,0), (461058599,67587204752126,1), 
  (464154419,97513792393076,1), (465928200,100464702096877,0), (474870719,123499989379826,0), (476620200,82544382179377,0), (482233500,85747162760377,0), (487117919,81135937149326,0), 
  (488891700,67708991609377,1), (491895180,105781525834102,1), (497440559,70650990201851,1), (505197000,52991452272877,1), (507204180,125980880634727,1), (510081419,64758081905576,1), 
  (520763699,50226678193751,0), (529589459,22500095785226,0), (530167680,93225170147227,0), (534467160,117661045711327,0), (548538480,92242498832602,1), (556008419,32002371418076,0), 
  (557430660,84905335223827,1), (566690699,17470967706251,1), (571501980,59486788345102,0), (584317800,122156261486377,1), (598479959,99476015430851,1), (598764960,51166953421702,1), 
  (599092200,118029735207502,1), (599626800,16246130910127,0), (614073960,71366308222327,1), (614401200,12119604631252,1), (623076419,10191227688701,0), (626672700,123393699438127,0), 
  (629676180,35356748285977,0), (635615219,8855002673576,1), (644406959,66720304943351,0), (656939160,27036913362577,1), (667370459,50342449699601,0), (670825919,76222580576201,1), 
  (671010480,1618366483852,0), (681148559,65737633628726,0), (683826300,64287839625127,0), (698600700,60161313346252,0), (704112059,49359778384976,0), (704505719,85830922319201,1), 
  (710872200,45325922776252,1), (722098800,51731483938252,0), (727435199,28935466376876,1), (727469219,69453067075451,1), (736545960,106851661250452,0), (737893919,54411436846826,1), 
  (739716419,27089014844951,1), (749144700,32769567089377,1), (750432719,53075211831701,1), (752148180,70842101314102,1), (759584099,106894057337126,0), (765450000,18052027752877,0), 
  (772108200,13856601877,1), (773002559,226212653726,1), (779411160,62522266390702,0), (782187959,94562658857726,0), (785643419,120442789734326,1), (790420680,58285745627227,0), 
  (793482480,37103719511977,1), (796325699,105911386022501,1), (808606919,104064934490576,0), (808791480,57303074312602,1), (828114959,61806948370226,0), (831754980,24547363825102,1), 
  (842252699,73155675535001,1), (844570800,87216836966377,1), (851078459,45429093126476,0), (854533919,71309224003076,0), (859017960,16227528901702,0), (874041959,29051237882726,0), 
  (897005459,12673382638976,0), (897290460,3671173214827,1), (897617700,70533955000627,1), (909889200,55698564430627,1), (912892680,93771098655352,1), (915478319,70680106388951,1), 
  (931263480,92788427340727,1), (933747059,11690711324351,1), (938441819,54302251145201,0), (954226980,60032716853227,1), (956710559,121422341457476,0), (966255599,85602845520251,1), 
  (969535980,80232071653852,0), (978428160,72894908045077,1), (981489960,51712881929827,0), (982351800,16792059418252,1), (989219099,69224990276501,0), (990492419,364514542451,0), 
  (992314919,99151577917451,1), (996798960,71912236730452,0), (997126200,12665533139377,0), (1002637559,88666630969976,1), (1003031219,125137774904201,1), (1005315300,110145834307627,0), 
  (1007332319,5168685413951,1), (1009397700,123939627946252,0), (1012401180,35902676794102,0), (1013455919,110096144675576,0), (1019762460,39156526242952,0), (1020089700,106019308028752,1), 
  (1025703000,109222088609752,0), (1025994719,108759919660451,1), (1032361200,91183917458752,0), (1038241919,66395867429951,0), (1048924199,51864463718126,0), (1053259319,98522460303326,1), 
  (1058109599,20091424545251,1), (1069044480,22363649792602,0), (1073637180,116700095996602,1), (1077936660,15026486183827,0), (1081073099,3713569301501,1), (1082346419,60962578944326,0), 
  (1084168919,33640156942451,0), (1086939000,63910022435377,1), (1092007980,115717424681977,0), (1094851199,19108753230626,0), (1100900160,108380261073202,1), (1103676959,117491656198976,0), 
  (1107132419,17262301698701,0), (1119598200,48150886167502,0), (1130095919,884446454951,0), (1131869700,33315495597502,1), (1142234460,74641879271077,0), (1149603959,84735945711476,0), 
  (1170142200,20759139910627,1), (1172567459,68358090467726,1), (1186447500,6041600574127,0), (1186705199,79706817632501,0), (1209411000,99395375463502,0), (1211418180,46275318448477,1), 
  (1214479980,25093292333227,1), (1218494459,35602379980226,0), (1238681160,37955483525077,0), (1241817599,15178067972126,1), (1243090919,72427077614951,1), (1244913419,45104655613076,1), 
  (1252752480,12536936646352,1), (1254341700,68800848625627,1), (1255236059,34619708665601,1), (1255629719,71090852599826,1), (1257051960,36972812210452,1), (1264781099,124909698105251,1), 
  (1265568300,75206409787627,0), (1269650700,89000203426252,0), (1278199559,18241853421851,0), (1278593219,54712997356076,0), (1280342700,71079883508752,0), (1287744599,108531842861501,1), 
  (1289017919,39671367127451,0), (1290840419,12348945125576,0), (1303306200,38324173021252,1), (1305857819,44475537998951,0), (1310708099,92153987617751,0), (1310926680,114516381964102,1), 
  (1311981419,23293511883701,0), (1324520219,21957286868576,0), (1328821319,28097682755201,0), (1334944919,6915656639951,1), (1336767419,105702720014951,1), (1338189660,106196547040702,1), 
  (1347090059,95217773067476,1), (1347192000,28970597915377,1), (1359730919,89324864771201,0), (1365076800,17337987926377,1), (1375224480,48022289674477,0), (1379523960,72458165238577,1), 
  (1379598599,43020421886501,1), (1379851200,13211461647502,1), (1380871919,100269431529326,0), (1382694419,72947009527451,1), (1388040300,110691762815752,0), (1390533480,68221644475102,0), 
  (1392122700,124485556454377,0), (1393017059,62462062579976,1), (1393410719,98933206514201,1), (1402487460,39702454751077,0), (1415086200,91729845966877,1), (1416340199,42037750571876,0), 
  (1417796460,59901809551702,0), (1425165959,14311168163351,1), (1426312800,98135407128877,0), (1428621419,40191299039951,1), (1430395200,111929200767502,1), (1433398680,23892249615352,0), 
  (1439303699,25659895328126,1), (1440759960,27146099064202,1), (1441087200,94008880850002,1), (1453358700,79173490280002,0), (1456362180,117246024504727,0), (1471092959,107664943052726,1), 
  (1471671180,11335893928477,0), (1483625160,108926189581327,0), (1494056459,91287087808976,1), (1507834559,106682271738101,1), (1513005480,103706997503227,0), (1517379599,70862775800876,0), 
  (1521897660,96369833894452,0), (1525821300,40266985267627,0), (1529903700,54060778906252,1), (1531191719,666075051701,1), (1535492819,6806470938326,1), (1535968980,70951287015727,1), 
  (1540268460,95387162579827,0), (1540595700,36140458988752,0), (1548784800,7511274780127,0), (1553761559,73926561250601,0), (1555870680,59377602643477,1), (1558456319,116538101071451,1), 
  (1566402419,68033652954326,0), (1587543419,78978219712451,1), (1600082219,77641994697326,0), (1607445000,120140658772252,1), (1610506919,62600364468701,0), (1617106680,14065536469102,0), 
  (1622652059,24792995519351,1), (1630408500,87384948284752,0), (1633470419,46222509224951,1), (1645615559,8415140275601,1), (1646009219,44886284209826,0), (1655160599,98705129715251,0), 
  (1656433919,29844653981201,1), (1668938699,114100313644376,0), (1668972719,28508428966076,1), (1673749980,526509467602,1), (1675339200,56790421446877,1), (1681219919,112253862112451,0), 
  (1690648200,76989776247502,0), (1691902199,97722458400626,0), (1693651680,115062310472227,1), (1701012960,118316159921077,0), (1704183419,95876006868701,1), (1706953500,62272236911002,1), 
  (1713611700,44234065760002,0), (1716615180,82306599984727,0), (1723691459,53618020748351,1), (1743878160,73986765061327,0), (1746654959,37240165504601,1), (1757949480,48568218182602,1), 
  (1760792699,48588892669376,1), (1768189500,16960170736627,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 54448966082989, [
  (1530900,57287794325239,0), (7246260,627694228639,1), (14701619,118033721398832,1), (15903659,50021543465132,1), (24494400,99870217958989,0), (26438519,86879401201832,1), 
  (29631539,28586714899982,1), (36377100,97884078053239,0), (39395160,60243087315889,0), (39438900,103561734537739,0), (59340600,14357016310114,1), (62358660,102825510949639,1), 
  (70421400,58925579849614,1), (75937619,48700800866957,1), (77139659,106798108310132,0), (82304100,56939439943864,1), (83592119,55797871472582,0), (85365900,62617096428364,1), 
  (91246619,62894942078207,0), (91854000,98669175241114,0), (92374020,53193157203664,0), (92448659,120992249521382,0), (93384900,101508003483364,0), (94405619,1768280231957,1), 
  (96446819,45697327519082,1), (99100260,44847903386764,1), (100103159,1979834750132,1), (105267600,99521863577614,1), (106176539,99557420956232,1), (108285660,61880872840264,0), 
  (122063760,87430327020514,1), (128231100,15994801834489,1), (137781000,57724537131739,0), (149041739,13191530970857,1), (154212660,20936234730889,0), (160137119,659092151957,0), 
  (160744500,100306960765489,0), (161339159,58756399595132,1), (165337319,109570962969707,0), (167990760,46485688911139,1), (172991819,116668033575332,0), (174158100,101159649101989,1), 
  (175446119,14853233363207,1), (178605119,79836056893832,1), (179528519,102711327937457,1), (180646319,123765104180957,1), (182721539,44418641635607,1), (190954260,89068112544889,0), 
  (197121600,17632587358864,0), (220085100,60215010992614,0), (225586739,84162237027107,1), (231165900,104783574532114,1), (233241239,91259307632732,1), (236682119,71629798208207,1), 
  (237884159,3617620274507,1), (244336619,78726868813832,1), (245538659,10714690880132,1), (247495619,17600206967582,0), (251991119,85823939419457,1), (253193159,17811761485757,1), 
  (256073519,47572548616832,0), (259645619,92921010025082,0), (259844760,90705898069264,1), (260847659,24908832091382,0), (262804619,31794348178832,1), (263728019,54669619222457,0), 
  (266012100,19270372883239,0), (282808260,7178836326139,1), (285267420,32557059596539,1), (288975600,61852796516989,0), (305771760,49761259959889,0), (322083659,81685396936382,0), 
  (323019900,22894298313364,0), (326081819,6390474934082,1), (328536119,30685160098832,0), (328735260,92343683593639,1), (331695119,95667983629457,0), (332618519,118543254673082,1), 
  (333736319,13487545539707,0), (334902600,20908158407614,0), (336190619,37782230704457,0), (339349619,102765054235082,0), (344452500,62637893704864,1), (347927519,6627910507457,0), 
  (377121420,76777268754664,1), (378676739,99994163762732,1), (380829600,106073005675114,0), (383891400,111750662159614,0), (386331239,107091234368357,1), (390899520,102326722934914,1), 
  (397426619,94558795549457,0), (400084920,119359692388414,0), (410281319,84458251595957,1), (412735619,108752936760707,0), (413343000,64275679229239,0), (413937659,40740758827007,0), 
  (415894619,47626274914457,1), (420589260,10454407374889,1), (423048420,35832630645289,0), (424472519,77598616563707,0), (429818400,70806024050239,1), (436826520,61382084825539,0), 
  (446011920,78415054279039,0), (455221739,44855384442107,1), (459790020,103964508459289,1), (462876239,51952455047732,1), (466516260,95619254642389,0), (470530739,59049525653357,0), 
  (475745400,29861385940864,1), (482753520,20437446716164,0), (482828159,104614394277632,1), (489280619,53614157440082,1), (498708900,72443809574614,1), (500094119,125694051576332,0), 
  (501017519,22459837243082,0), (521672400,115026233208364,1), (537865920,122635263437164,0), (539421239,122923161103982,1), (544635900,31499171465239,0), (547075739,3910746332732,1), 
  (547125959,38120301988007,1), (551644020,22075232240539,0), (554730239,11007816938357,0), (559373159,49475614957007,0), (565825619,124584863496332,0), (567027659,56572685562632,1), 
  (567599400,74081595098989,0), (569908019,86333472693707,0), (573480119,5572448725082,0), (574682159,63669756168257,0), (577562519,93430543299332,0), (584293619,77652342861332,1), 
  (585217019,100527613904957,0), (590562900,116664018732739,1), (613482660,115927795144639,1), (615966239,67784381783357,1), (616016459,101993937438632,0), (620534520,23713017764914,0), 
  (623670959,109091008044257,1), (629719920,40745987218414,0), (631275239,81978522994607,1), (638929739,89075593600232,0), (642370619,69446084175707,0), (650025119,76543154781332,1), 
  (651227159,8530976847632,0), (653184119,15416492935082,0), (654107519,38291763978707,0), (659453400,118301804257114,1), (661762019,45388834584332,1), (666461520,108877865032414,1), 
  (669416519,52485905189957,0), (689425020,25350803289289,0), (692561459,46855158118007,0), (698610420,42383772742789,1), (700165739,19742673068357,1), (700215959,53952228723632,0), 
  (705336660,34038518925889,0), (705380400,77357166147739,1), (707870459,61049299329257,1), (713399400,116248073202739,0), (720117659,72404612298257,1), (726570119,21404375460707,0), 
  (727772159,79501682903882,0), (729729119,86387198991332,1), (730652519,109262470034957,0), (735352020,110515650556789,1), (738307019,116359540640582,1), (744537420,1439134633414,1), 
  (759326400,75303435093364,1), (765041760,18643334996764,1), (774227160,35676304450264,1), (776710739,90713379124607,1), (784365239,97810449730232,1), (784415459,5910520008632,1), 
  (797234400,121577375305864,1), (803115119,92375081516957,0), (806274119,31248419670707,0), (810968760,103808182264264,0), (813928619,38345490276332,1), (814852019,61220761319957,1), 
  (817136100,32372657078239,0), (828216900,76941220617739,0), (841008539,24219286834982,0), (843161400,80632737196489,1), (850169520,71208797971789,1), (853305959,69784155459257,0), 
  (860910239,42671670409607,0), (863063100,117537504345739,1), (866081160,79896513608389,1), (868564739,49768741015232,0), (879660119,37236302196332,1), (879859260,105445967788639,1), 
  (886026600,34010442602614,1), (889088400,39688099087114,1), (890473619,109316196332582,0), (891397019,6081981999332,1), (896096520,30264159862414,1), (897107400,78579006142114,0), 
  (898128119,116413266938207,1), (902822760,21918906045514,1), (918540000,118322601533614,1), (920070900,121161429775864,1), (925786260,64501329679264,0), (931953600,119175289870114,0), 
  (937455239,113642376465857,1), (937505459,21742446744257,0), (952764239,1727032300232,1), (957935160,124116722766514,0), (965997900,80216791666489,0), (974673119,61274487617582,0), 
  (975596519,84149758661207,1), (977880600,78230651760739,0), (980898660,40589661023389,1), (988961400,122799215300239,1), (994098539,40051213570607,0), (1003862160,83172084657139,1), 
  (1010394000,36433325314864,1), (1011924900,39272153557114,0), (1017640260,108721538837389,0), (1021654739,65600667750857,0), (1023807600,37286013651364,1), (1029309239,72697738356482,0), 
  (1040603760,25194477094264,1), (1043563619,125148123068207,1), (1046771100,79868437285114,1), (1052141519,29010979340582,0), (1056321000,121598172582364,1), (1059796019,36108049946207,0), 
  (1063567260,67776900728014,0), (1068568319,64258896795332,1), (1069734600,122450860918864,1), (1070643539,111021919626857,1), (1072752660,84809870181514,0), (1078298039,118118990232482,1), 
  (1079284500,38071110839239,0), (1080815400,40909939081489,1), (1085952539,125216060838107,0), (1090595459,37574373479882,0), (1105904459,51768514691132,0), (1109494260,26832262618639,1), 
  (1118679660,43865232072139,1), (1132457760,69414686252389,0), (1134916920,94792909522789,0), (1136341019,107078756002457,1), (1145113319,9120117474707,1), (1148175000,39708896363614,0), 
  (1154843039,62980210911857,1), (1171138500,82291319997364,1), (1174794959,115642150141757,0), (1178384760,28470048143014,1), (1180843920,53848271413414,1), (1182399239,88529665092107,0), 
  (1204308119,21967635032582,1), (1221658319,80090823530957,1), (1224311760,113634895410514,1), (1226770920,12903633304039,1), (1230479100,42199370224489,0), (1231388039,7841431591232,1), 
  (1239042539,14938502196857,0), (1240029000,83929105521739,1), (1246697039,22035572802482,0), (1256504400,90459450342739,0), (1258994459,67600441426757,1), (1262992500,402043778614,0), 
  (1263512520,81035511118039,0), (1270238760,72690257301139,1), (1285956000,42984467412364,1), (1302431400,49514812233364,0), (1331883000,2039829302989,0), (1335539459,12461662106132,0), 
  (1343193959,19558732711757,1), (1348358400,8570174123989,1), (1355366520,125255720276164,1), (1364551920,16179204352789,0), (1374748319,95922750266582,1), (1384857119,1205020660082,1), 
  (1387515420,58761627986539,1), (1390057319,110116891477832,0), (1392132539,30770428932482,0), (1394285400,93735021391489,0), (1407441539,44964570143732,1), (1410478920,101344051620289,1), 
  (1417248900,10207959648364,0), (1419738959,90529438768007,1), (1423737000,46260038461114,1), (1440212400,52790383282114,1), (1447220520,43366444057414,1), (1456405920,60399413510914,0), 
  (1458947819,47881041551582,1), (1463132160,52054159694014,0), (1463175900,95372806915864,0), (1468677539,101741134988732,1), (1470184020,85948867691164,0), (1476332039,108838205594357,1), 
  (1486139400,11845745172739,0), (1496283959,35390659447382,0), (1509102900,54428168806489,0), (1516111020,45004229581789,0), (1539074520,87586653215539,1), (1539149159,75134254838882,1), 
  (1543147319,125948818213457,1), (1546803659,82231325444507,1), (1548259920,104619622669039,1), (1552877039,53699426273732,0), (1554986160,96274368852139,1), (1560531539,60796496879357,1), 
  (1577949660,12747307109014,0), (1577993400,56065954330864,0), (1586012400,94956861385864,0), (1600913160,55329730742764,0), (1600956900,98648377964614,1), (1607965020,89224438739914,1), 
  (1614492119,88007653451957,1), (1622146619,95104724057582,1), (1623348659,27092546123882,1), (1627346819,77907109498457,1), (1629422039,124670132329982,1), (1637654760,123461608556764,0), 
  (1643822100,52026083370739,0), (1644731039,12754788164357,1), (1646840160,14385092633389,1), (1653892020,48279800630539,1), (1676855520,90862224264289,0), (1691037119,32868874131332,1), 
  (1692810900,16759101745864,0), (1696237319,15671259572207,1), (1698691619,39965944736957,0), (1706346119,47063015342582,0), (1711546319,29865400783457,1), (1715730660,16022878157764,1), 
  (1715774400,59341525379614,0), (1723793400,98232432434614,1), (1746756900,14705370691489,0), (1761657660,101187725425264,1), (1761701400,18396887270239,1), (1764141239,123469089612107,0), 
  (1767582119,103839580187582,0), (1768189500,54448966082989,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 78855015505067, [
  (7246379,60672460719271,1), (21068219,74052388555546,1), (24664500,72243214684442,0), (30618000,66298659818192,1), (43987979,53138647307146,0), (44031719,116634812189296,0), 
  (45927000,123075224663192,0), (53173379,19727822609896,0), (55282500,59686858997567,0), (64233000,72196998514442,1), (66951479,95721070940896,1), (70591500,116463423842567,0), 
  (85900500,47130503310692,0), (89958719,75690174079921,0), (99100379,104892669877396,1), (99387000,67121885346317,0), (101209500,103907068155692,0), (110160000,116417207672567,0), 
  (110234639,70131408692746,0), (112878479,54776432831521,0), (125469000,47084287140692,0), (131827500,91350712468817,1), (132823919,3845982410671,1), (135841979,97358856465271,1), 
  (135885719,34745535970546,0), (136250219,101478796939921,0), (145314000,111342094504442,0), (147136500,22017791936942,1), (155787419,46428406044421,1), (156087000,34527931453817,1), 
  (158071500,116619403416317,1), (159213719,17951735196796,1), (160623000,42009173972567,1), (162445500,78794356781942,1), (175932000,98785738817567,0), (178750919,89010829678171,0), 
  (180646319,108139124739046,0), (181812719,119910383238046,1), (182177219,60534158830546,0), (186705000,21971575766942,0), (191241000,29452818285692,0), (201714419,5483767935046,1), 
  (204732479,98996641989646,0), (205140719,103116582464296,1), (211774500,65570755140692,0), (219307500,91506692042567,1), (224677919,48066191568796,1), (224977500,37803502502567,1), 
  (227695979,15469580246521,1), (240286500,94580067347567,1), (242392500,53014399453817,0), (250659479,58052003880271,0), (251067719,62171944354921,1), (255595500,25247146815692,1), 
  (270604919,7121553459421,1), (272500319,26249848520296,1), (273622979,100634427514021,0), (274031219,104754367988671,1), (290749500,20172033647567,0), (293568419,49703977093171,0), 
  (303128039,125161002311746,1), (306058500,76948598492567,1), (306180000,79400944013192,1), (316531919,92286400726921,1), (318427319,111414695787796,1), (321367500,7615677960692,0), 
  (330844500,72789143192567,0), (336676500,64392242805692,0), (336798000,66844588326317,1), (341390819,27887634044671,0), (351985500,121168807650692,0), (352107000,123621153171317,1), 
  (361462500,60232787505692,1), (362458919,51341762617546,0), (365476979,18745151295271,1), (376771500,117009352350692,1), (382725000,111064797484442,1), (385422419,93924186251296,1), 
  (394982039,43271726092996,1), (407389500,104452996663817,1), (408760139,119264974423996,1), (411403979,103909998562771,0), (411812219,108029939037421,0), (417945539,85854149726746,1), 
  (422698500,35120076131942,0), (431349419,52979548141921,1), (431649000,47630215648817,0), (438007500,91896640976942,1), (440909039,2327087983621,1), (446958000,104406780493817,0), 
  (454687139,78320336314621,1), (462267000,35073859961942,0), (463872539,44909511617371,0), (464251500,117165331924442,1), (468625500,79340285290067,0), (477276419,12034910032546,0), 
  (477650639,120902759948371,1), (480338219,42934463592421,0), (483934500,10007364758192,0), (492885000,22517504275067,1), (494869500,104608976237567,1), (500614139,37375698205246,1), 
  (503666219,26140662818671,0), (510178500,35276055705692,1), (515848500,107682351542567,0), (522207000,25839291493817,0), (525098819,116328052360921,0), (525487500,92052620550692,0), 
  (526265219,1989825483046,0), (537516000,82615856338817,1), (546466500,95125995855692,0), (548572500,53560327961942,0), (555726539,89129720775496,0), (558370379,73774744914271,1), 
  (568134000,70059500651942,0), (569504639,39013483729621,1), (572192219,87154672750546,0), (577084500,82569640168817,0), (579190500,41003972275067,1), (581620500,90050882687567,0), 
  (593989319,117965837885296,1), (595155719,3627611007421,1), (596929500,20717962155692,1), (607702500,70013284481942,0), (612238500,77494527000692,0), (618119219,46210034641171,1), 
  (627547500,8161606468817,0), (638395139,40651269253996,1), (641082719,88792458274921,0), (642856500,64938171313817,1), (642978000,67390516834442,1), (647580539,7240444556746,1), 
  (650224379,117994954072396,0), (658165500,121714736158817,1), (664046219,5265396531796,0), (670923000,882559693817,0), (684322139,125816116521496,1), (686232000,57659124538817,0), 
  (687009719,47847820165546,0), (704214000,42277805460692,1), (707285639,42289054778371,1), (709317000,19166831950067,1), (709929479,26934078917146,0), (716471039,8878230081121,1), 
  (719114879,119632739596771,1), (724626000,75943396795067,0), (753212639,1344416668996,0), (755856479,112098926184646,1), (755900219,49485605689921,0), (759496500,23109648953192,0), 
  (762398039,94043077348621,1), (770553000,120163605953192,1), (774805500,79886213798192,0), (790114500,10553293266317,1), (799065000,23063432783192,0), (801827219,8540967580546,1), 
  (810968879,37743463378021,0), (813078000,95718140533817,0), (814374000,79839997628192,1), (824746979,113736711709021,1), (837337500,38895359518817,1), (847710479,30209649965896,0), 
  (859005000,13828864315067,1), (867955500,26339003831942,0), (868030139,88147049460871,0), (870673979,72792073599646,1), (889623000,1272508628192,1), (893681219,52761176738671,0), 
  (894045719,119494437708046,1), (902822879,81963672536146,0), (913582919,64444046812546,0), (913882500,70559212990067,1), (913957139,47202411351496,1), (918418500,78040455508817,1), 
  (925786379,124546096169896,0), (929191500,1226292458192,1), (933727500,8707534976942,0), (939608219,11816538629296,0), (939972719,78549799598671,0), (944500500,58002857303192,1), 
  (946485000,13984843888817,0), (948749879,41019034426771,1), (949036500,65484099821942,1), (949158000,67936445342567,0), (959509919,23499408703171,1), (959809500,114779422148192,0), 
  (962527979,117012282757771,0), (975118500,45446501616317,0), (979776000,55380089655692,0), (982473419,66081832336921,0), (985491479,33485221014646,1), (985535219,96981385896796,1), 
  (1000188000,89045680990067,1), (1007721000,114981617891942,1), (1008454979,76067644648396,0), (1008863219,80187585123046,0), (1010394000,42823733968817,0), (1017640379,42656819951146,0), 
  (1023030000,45648697360067,0), (1028400419,25137194227546,1), (1046115000,7156404771317,0), (1054381979,35123006539021,0), (1061424000,63932969616317,1), (1063567379,1712181841771,1), 
  (1065676500,23655577461317,1), (1074327419,110302041495046,1), (1077345479,77705430172771,1), (1077753719,81825370647421,1), (1092042000,51376613929442,1), (1096294500,11099221774442,1), 
  (1099186319,45903274812796,1), (1100717219,124407794281171,1), (1111603500,67875786619442,0), (1120254419,69357403385671,0), (1123272479,36760792063396,0), (1143217919,111939827019421,0), 
  (1146644219,83463156171796,0), (1149876000,83707713355067,0), (1152777539,61287366861121,1), (1165185000,14374792823192,0), (1166181419,28412765276296,0), (1169199479,121925639330896,0), 
  (1169607719,126045579805546,1), (1174135500,26884932340067,1), (1189444500,83661497185067,0), (1191040319,90123483970921,0), (1192571219,42518518062421,0), (1195803000,1818437136317,1), 
  (1198704539,20342728751746,1), (1211112000,58595001981317,1), (1215126479,80981001221521,0), (1220062500,71105141498192,0), (1224598500,78586384016942,0), (1226421000,115371566826317,0), 
  (1235371500,1772220966317,1), (1236967319,49178845861546,0), (1239907500,9253463485067,0), (1244631539,105507576019246,0), (1250680500,58548785811317,0), (1255216500,66030028330067,1), 
  (1257039000,102815211139442,1), (1259930819,91761269495296,0), (1261461719,44156303586796,0), (1272348000,33482290607567,0), (1281298500,45992430124442,0), (1281373139,97973762607121,0), 
  (1283283000,1974416710067,0), (1285834500,53473672643192,0), (1287657000,90258855452567,1), (1296607500,102768994969442,1), (1298592000,58750981555067,1), (1313901000,115527546400067,0), 
  (1316452500,40917316956317,1), (1316574000,43369662476942,1), (1326925919,74270759958796,1), (1328821319,93399055019671,0), (1329210000,46194625868192,1), (1336986000,77035253811317,0), 
  (1344519000,102971190713192,0), (1351784819,9871993276546,0), (1352951219,21643251775546,1), (1367604000,64478898124442,1), (1373227139,16084486388371,0), (1382412539,108783147067996,0), 
  (1382913000,121255462969442,0), (1398222000,51922542437567,1), (1398878219,106808099043046,0), (1405376039,25256085324871,0), (1408019879,9901109463646,1), (1420675319,11509778800921,1), 
  (1428339539,67838508958621,0), (1443638819,54092202434671,0), (1444805219,65863460933671,0), (1465081139,60304695546496,0), (1466602319,96674626068421,1), (1474266539,26893870849246,1), 
  (1480315500,27430860848192,0), (1486674000,71697286176317,0), (1488044639,102887119180246,1), (1490732219,24918822824296,0), (1495624500,84207425693192,0), (1499873879,54121318621771,1), 
  (1501983000,2364365644442,0), (1512529319,55729987959046,1), (1513695719,67501246458046,0), (1522837379,96703742255521,0), (1532601000,115917495334442,0), (1533971639,61942481070871,1), 
  (1536659219,110083670091796,0), (1545800879,13176680512396,1), (1547910000,46584574802567,1), (1556860500,59094714319442,1), (1556935139,104524904704621,1), (1559622719,26556608348671,1), 
  (1561396500,66575956838192,1), (1563219000,103361139647567,1), (1566120539,71114080007371,1), (1572169500,115871279164442,0), (1576705500,123352521683192,0), (1582542479,5642867100271,1), 
  (1582586219,69139031982421,0), (1589463000,2520345218192,1), (1591727879,98341527779896,0), (1592136000,56471946671942,1), (1604383319,99950197117171,0), (1604772000,59296910063192,1), 
  (1605549719,111721455616171,0), (1607323500,110796165996317,0), (1607445000,113248511516942,1), (1618096500,33982002945692,1), (1620081000,116073474908192,1), (1622632500,41463245464442,0), 
  (1622754000,43915590985067,1), (1625825639,106162690228996,1), (1635390000,46740554376317,1), (1637941500,98239810309442,0), (1643166000,77581182319442,1), (1650699000,103517119221317,0), 
  (1653372000,31359235298192,1), (1658475000,8248261787567,0), (1660618379,99979313304271,0), (1666008000,34184198689442,0), (1671752639,65218052119621,1), (1673784000,65024826632567,0), 
  (1674440219,113359241140546,0), (1694716139,107800475753371,0), (1697403719,29832179397421,1), (1706545379,59034675194896,0), (1720323479,8918438149021,0), (1740268919,84097473105046,1), 
  (1752472379,18090037085521,1), (1766658719,98203225891171,1), (1768189500,78855015505067,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 160955850781433, [
  (1126559,235386286585804,1), (2041319,113686555582954,1), (2179199,96561680140279,0), (2500200,98203342588058,1), (3235680,141276004245083,0), (4596480,1651755355958,1), 
  (6577200,161024597334308,0), (6909959,147115712694304,0), (7962599,8291106248779,1), (8338680,153650383762583,0), (8610959,149178109280554,0), (9174719,159389918663329,1), 
  (11740680,161899970107583,0), (13101480,22275721218458,0), (15082200,181648563196808,0), (16108200,131201687968058,0), (18136559,17803446736429,1), (18204480,34650100735958,1), 
  (19380719,171764298180829,1), (19837559,19865843322679,1), (21205919,152803344168829,1), (21211200,143576067485558,0), (21988919,206687547041329,0), (24613200,151825653830558,0), 
  (26184719,180013884525829,0), (26709480,55274066598458,0), (27216000,226952541541433,1), (29716200,164200033348058,0), (30169800,197060885622308,1), (30341160,124779232228358,0), 
  (30451680,207272695005083,0), (32194919,219061926558829,0), (35214480,75898032460958,1), (35826959,182176454660554,0), (36879599,43351848215029,1), (38221200,184823999210558,0), 
  (38846160,145403198090858,0), (38998919,227311512903829,0), (40206960,5778949201733,1), (40317480,88272411978458,0), (42630959,190426041005554,0), (43683599,51601434560029,1), 
  (43777800,230059231002308,0), (48711960,26402915064233,0), (48822480,108896377840958,1), (49204919,1479086709454,0), (52282800,12476391152933,0), (52836959,202800420523054,0), 
  (53814960,38777294581733,0), (53857559,61113775047679,0), (53889599,63975814077529,0), (54910199,160495974314029,1), (56926919,196113672480079,0), (57327480,129520343703458,1), 
  (60787800,33100357015433,0), (60959160,199025509333358,0), (61009200,54811173142433,1), (61905719,223324212837079,1), (62394599,74287797008779,1), (63277319,187932832687954,0), 
  (66062160,211399888850858,1), (66214919,22103052571954,1), (67422960,71775639961733,1), (72111719,235698592354579,1), (72568559,83800137496429,0), (73621199,183182336762779,0), 
  (73936919,216737638342579,0), (74719919,32415035503204,1), (78019200,96059104867433,1), (79780680,88684891295708,1), (80616719,7803769573954,0), (83122200,108433484384933,1), 
  (84142919,229112017860079,0), (84925919,44789415020704,1), (88285680,109308857158208,0), (88557959,7903943122429,1), (89578559,104424103358929,0), (90153000,141363083212058,0), 
  (90493319,220931178067954,0), (90822719,20178149091454,1), (91627200,129057450247433,0), (92647919,1217195079454,0), (92937960,133647537549233,0), (96790680,129932823020708,0), 
  (97626719,28427735436454,1), (98658000,161987049074558,1), (99784559,116798482876429,1), (100132200,149681416109933,1), (101158200,99234540881183,1), (101893680,142307202538208,0), 
  (101935919,65413380883204,0), (102853919,13591574596954,1), (103636919,67475777469454,0), (105567959,28527908984929,0), (107268959,30590305571179,1), (107641199,224430268487779,1), 
  (108321599,129972504837529,1), (109204319,5410734804829,0), (109663200,119858506743683,0), (111759480,23306919511583,0), (112266000,194985394454558,1), (115391160,92812085141483,1), 
  (118168200,140482472606183,0), (118903680,183555134263208,1), (118945919,86037346745704,1), (120264480,43930885374083,1), (120646919,88099743331954,1), (120771000,215609360317058,1), 
  (123896160,113436051003983,0), (124006680,195929513780708,0), (124278959,51214271433679,0), (124842719,61426080816454,1), (125331599,150596470700029,0), (125367480,56305264891583,0), 
  (126352199,8909825224654,0), (128374200,165231231641183,0), (129276000,236233326179558,0), (131776200,173480817986183,0), (136558199,21284204742154,0), (136873919,54839506321954,1), 
  (136879200,185855197503683,1), (137332800,218716049777933,1), (137656919,108723709194454,1), (138864960,6810147494858,1), (141288959,71838237296179,0), (142377480,97553196616583,0), 
  (142884000,31024865847683,1), (143553719,84112443265204,0), (144042599,173282833148779,0), (147369960,27434113357358,0), (147480480,109927576134083,0), (150940800,13507589446058,1), 
  (151112160,179432741763983,1), (152515559,180732777050179,0), (153889200,227103129228683,1), (154342800,21757175791058,1), (154666919,129347675056954,0), (155584919,77525868770704,0), 
  (155874960,48058079219858,0), (155985480,130551541996583,1), (156367919,131410071643204,1), (159351599,191844402425029,1), (159445800,34131555308558,1), (159617160,200056707626483,1), 
  (160977960,60432458737358,0), (161020559,191044759981429,0), (161052599,193906799011279,1), (162073199,52220153535904,1), (162264719,106798805713954,1), (164379960,68682045082358,1), 
  (167950800,54755521171058,1), (168122160,220680673488983,1), (168172200,76466337298058,1), (170205959,106898979262429,0), (172141319,81719408496079,1), (172279199,64594533053404,0), 
  (173053800,67129900688558,1), (174295919,100212231219454,1), (174585960,93430804117358,0), (176677200,97090303160558,0), (177009959,115148565607429,1), (177987960,101680390462358,0), 
  (178062599,214530764873779,1), (179274719,127422771576454,1), (180646319,92031391427329,1), (181558800,87753866551058,0), (183708000,130019901987683,1), (186208200,67267393794308,0), 
  (188236559,224043105361429,1), (189289199,85218498915904,1), (190063800,108377832413558,1), (190387919,172658003368204,1), (191595960,134678735842358,0), (192088919,174720399954454,0), 
  (193687200,138338234885558,0), (194713200,87891359656808,0), (195072599,235154730736279,0), (195720959,137834928056179,0), (196284719,148046737438954,1), (196773599,237217127322529,1), 
  (197316000,163018247367683,1), (197656319,112655357289829,1), (206299199,105842464778404,0), (207295200,171336580265558,1), (209056680,163962366693833,0), (209098919,195344365816954,1), 
  (212398200,183710959783058,1), (212730959,158458893918679,1), (213819480,32587704149708,0), (214326000,204266179092683,0), (214666319,133279323152329,1), (216826200,141513670899308,0), 
  (217561680,184586332556333,1), (218922480,44962083667208,1), (219304919,207718745334454,0), (220903200,204334925645558,0), (221929200,153888050416808,0), (222554160,114467249297108,1), 
  (222936959,170833273436179,1), (224872319,145653702669829,1), (226066680,205210298418833,1), (230887800,207372868553558,0), (231169680,217584677936333,0), (231441959,181145256367429,1), 
  (232005719,191357065750204,1), (232494599,42320649921904,1), (232530480,77960429047208,0), (233377319,155965685601079,0), (235932480,86210015392208,0), (236162160,147465594677108,0), 
  (236314919,228342711196954,0), (238939200,195135982141808,0), (239674680,1838086958,0), (240924960,16090932132983,1), (241035480,98584394909708,1), (242020199,149152793089654,1), 
  (243583319,168340065118579,0), (244036919,184770491255704,0), (244495800,2164408221683,0), (244667160,168089560539608,0), (244819919,447888416329,1), (246027960,28465311650483,0), 
  (248451959,201769222229929,0), (249504599,62944615784404,1), (250387319,176589651463579,1), (253000800,22788374084183,1), (253172160,188713526402108,1), (255025919,12822267933829,0), 
  (258103800,35162753601683,0), (258275160,201087905919608,0), (259678559,72456956272054,0), (259710599,75318995301904,1), (262747919,207456853704454,0), (263037960,69713243375483,0), 
  (266514599,83568581646904,0), (267726719,234667394061454,0), (268140960,82087622892983,1), (270232200,85747121936183,1), (271542960,90337209237983,0), (275113800,76410685326683,1), 
  (276688559,93080922134554,1), (277603319,209587996843579,1), (277932719,8834967867079,1), (278389559,95143318720804,1), (279757919,228080819566954,0), (280498680,98996874226958,0), 
  (283840200,118745467316183,0), (284172959,6872744829304,1), (285150960,123335554617983,0), (285225599,106254944095654,1), (289045919,54070199658829,0), (289963919,2248393372579,0), 
  (290746919,56132596245079,1), (293371200,88922557949933,1), (294106680,131995219606958,0), (294378959,19247124346804,1), (294942719,29458933729579,0), (295431599,118629323613154,1), 
  (296314319,232274359292329,1), (297550919,64382182590079,0), (299376000,172299032005808,1), (301876200,109546523812433,0), (302235599,126878909958154,1), (302611680,152619185469458,1), 
  (303447719,39770916660829,0), (305953200,172367778558683,0), (306979200,121920903329933,0), (307881000,192922997868308,0), (310381200,130170489674933,1), (311388959,39871090209304,1), 
  (312409559,136391250445804,1), (313089959,41933486795554,0), (313462199,235773449712154,1), (313653719,52145296178329,1), (314458200,192991744421183,1), (315025319,16753916029204,0), 
  (315484200,142544869192433,0), (316109160,103124068072733,1), (316219680,185617530849458,0), (323989200,163168835054933,0), (324724680,206241496711958,0), (324766919,97380527970079,0), 
  (325684919,45558721683829,1), (326085480,66617247822833,0), (326467919,99442924556329,1), (326592000,88917053933,1), (328398959,60495056071804,0), (329092200,175543214572433,1), 
  (329487480,74866834167833,1), (329545800,208404066846683,0), (329717160,136122413452733,1), (330099959,62557452658054,1), (331120559,159077612894554,1), (332173199,20253006449029,0), 
  (332488919,53808308028829,1), (332494200,183792800917433,1), (334590480,87241213685333,0), (335097000,20712882916433,0), (337597200,196167180434933,0), (339693480,99615593202833,0), 
  (341326559,171451992412054,1), (342694919,66182687546329,1), (343477919,120066890418829,0), (343602000,41336848778933,0), (349045319,58001847754204,0), (349183199,40876972311529,1), 
  (349374719,95455624489579,1), (351658800,23819572377308,0), (353683919,132441269936329,1), (356703480,140863524927833,0), (358336559,192075958274554,0), (359389199,53251351829029,1), 
  (360163800,44443538239808,0), (360335160,210368690557733,1), (361405919,88869049995079,0), (361695960,70744441668608,0), (364119959,103805384383054,0), (365172599,203187583649404,1), 
  (365208480,161487490790333,1), (366384719,116079590352079,0), (367756319,80688210202954,0), (368209919,97118636340079,0), (368668800,65067504102308,1), (370200960,91368407531108,1), 
  (373771800,77441883619808,0), (375346559,212699924137054,0), (376399199,73875317691529,1), (377047559,214762320723304,0), (377395200,107402286091808,1), (378421200,56955410863058,0), 
  (379198919,163377218730079,1), (382830959,126491746831804,1), (383394719,136703556214579,0), (383851559,223011907068304,0), (384426000,140331884918933,1), (384904199,84187300622779,0), 
  (386926200,77579376725558,0), (392931000,160955850781433,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 2035373925143906, [
  (14288519,813280805717053,1), (34214519,340697359382053,1), (36265320,1372808397845231,1), (49523519,1389426023490178,0), (55588799,1670165339372203,0), (61236000,1849758232381406,1), 
  (77238479,200853121523728,1), (91854000,1756950386000156,0), (95450519,247889513000803,0), (95609279,1030555268172103,1), (97501320,1187192705082731,0), (110759519,1296618177108928,0), 
  (116824799,1577357492990953,0), (138474479,108045275142478,0), (152069519,1676393777062678,0), (156845279,937747421790853,0), (171995519,1203810330727678,1), (180646319,1061387115042928,0), 
  (185506200,1459464409837781,0), (197996519,534857266573303,1), (213305519,1583585930681428,0), (215019479,1063966092869353,0), (216124200,1366656563456531,0), (218081279,844939575409603,0), 
  (242659800,1143299013165656,1), (273277800,1050491166784406,1), (274541519,1490778084300178,0), (276255479,971158246488103,0), (294467519,1018194637965178,0), (303118319,875771422280428,1), 
  (303895800,957683320403156,0), (334513800,864875474021906,0), (337491479,878350400106853,1), (350065800,1974739465508156,0), (355862279,1708052546755228,1), (364354319,782963575899178,1), 
  (365131800,772067627640656,0), (389467440,228241146467681,1), (395749800,679259781259406,1), (416939519,832578945202678,0), (417098279,1615244700373978,1), (420085440,135433300086431,1), 
  (428166119,744102131652553,0), (440899319,1738884393626053,1), (441919800,1696315926364406,1), (459963479,692734707344353,1), (472537800,1603508079983156,1), (481321440,2093678858730806,1), 
  (489402119,651294285271303,0), (493568640,341466719052806,0), (533773800,1417892387220656,0), (539570279,1429629007611478,1), (542557440,1908063165968306,1), (544524120,1547287149041981,0), 
  (554804640,155851026290306,0), (563371319,1553268700863553,0), (565947119,1607215102998178,1), (575142120,1454479302660731,0), (600806279,1336821161230228,1), (605760120,1361671456279481,1), 
  (612360000,179216997518906,1), (616040640,2114096584934681,0), (618007320,1753320568008356,0), (627183119,1514407256616928,1), (634268999,1007517316210078,1), (648625320,1660512721627106,0), 
  (673596000,2137462556163281,0), (677276640,1928480892172181,0), (685843319,1367653008101053,1), (688419119,1421599410235678,1), (704214000,2044654709782031,1), (709861320,1474897028864606,1), 
  (713875799,1744411616477203,1), (736630200,1932784426382156,1), (740479320,1382089182483356,1), (749655119,1328791563854428,1), (765450000,1859039017019531,0), (771097320,1289281336102106,1), 
  (810891119,1235983717473178,1), (817976999,729093777066328,1), (859102200,1561553040857156,1), (872127119,1143175871091928,1), (879212999,636285930685078,0), (889720200,1468745194475906,1), 
  (897583799,1465988077333453,0), (916255800,1245387644185031,0), (940448999,543478084303828,0), (946873800,1152579797803781,0), (977491800,1059771951422531,1), (1013990519,999633068688928,0), 
  (1016993999,1499398902030703,1), (1020055799,1280372384570953,1), (1023661800,2076828096527531,0), (1032445440,423137623868306,0), (1063063440,330329777487056,0), (1075226519,906825222307678,1), 
  (1084897800,1891212403765031,0), (1093681440,237521931105806,0), (1096600799,92431950890953,1), (1115515800,1798404557383781,1), (1116536519,1286600822261428,1), (1136462519,814017375926428,0), 
  (1136546640,536363196453431,0), (1139465999,1313783209268203,1), (1146133800,1705596711002531,0), (1154917440,51906238343306,0), (1156884120,1834991472823856,1), (1197698519,721209529545178,0), 
  (1197782640,350747503690931,0), (1200701999,1220975362886953,0), (1218120120,1649375780061356,1), (1219072799,2050677509535328,1), (1248738120,1556567933680106,1), (1258934519,628401683163928,0), 
  (1259093279,1411067438335228,1), (1280308799,1957869663154078,1), (1285956000,281305628538281,1), (1289636640,72323964547181,0), (1291603320,1855409199027731,1), (1300244519,1008177283117678,0), 
  (1320170519,535593836782678,1), (1320254640,2123377369572806,1), (1322221320,1762601352646481,1), (1341544799,1865061816772828,0), (1361480519,915369436736428,1), (1381565279,1225451745572728,1), 
  (1383457320,1576985659883981,1), (1396715519,1491514654509553,0), (1402780799,1772253970391578,0), (1405366319,1349091438824803,1), (1408428000,2053935494420156,1), (1410226200,2034873057401531,1), 
  (1414075320,1484177813502731,0), (1424430479,302941752543103,1), (1440844200,1942065211020281,1), (1457951519,1398706808128303,0), (1471462200,1849257364639031,0), (1478373120,860509085820731,1), 
  (1483952519,729753743973928,0), (1499261519,1778482408082053,1), (1502080200,1756449518257781,0), (1504037279,1039836052810228,0), (1527838319,1163475746062303,1), (1528615800,1533091967966906,1), 
  (1530414119,1217422148196928,0), (1532698200,1663641671876531,0), (1539609120,674893393058231,1), (1559233800,1440284121585656,0), (1570227120,582085546676981,1), (1580423519,1213091115365803,0), 
  (1580582279,1995756870537103,0), (1589074319,1070667899681053,1), (1589851800,1347476275204406,1), (1600845120,489277700295731,0), (1621733519,1592866715319553,0), (1626509279,854220360047728,1), 
  (1636021800,220671168902531,1), (1641659519,1120283268984553,1), (1641818279,1902949024155853,0), (1651087800,1161860582441906,1), (1659971999,524916515027578,1), (1666639800,127863322521281,0), 
  (1684683479,980439031126228,0), (1697257800,35055476140031,0), (1702895519,1027475422603303,1), (1711546319,885052206918553,1), (1712323800,976244889679406,0), (1745919479,887631184744978,1), 
  (1767277440,339610562125181,1), (1775358119,846190762671928,1), (1782443999,339300822265078,1), (1797895440,246802715743931,1), (1810142640,638451827472806,0), (1836594119,753382916290678,0), 
  (1840760640,545643981091556,0), (1843679999,246492975883828,1), (1886762279,1531717638630853,0), (1898316000,569009952320156,1), (1901996640,360028288329056,0), (1903963320,2143113522809606,0), 
  (1904915999,153685129502578,1), (1910563319,1655357331882928,1), (1913139119,1709303734017553,0), (1920224999,1202413793610703,0), (1932614640,267220441947806,1), (1947998279,1438909792249603,1), 
  (1959552000,383394259557656,0), (1965199320,1957497830047106,1), (1995817320,1864689983665856,0), (2020788000,197778566795156,1), (2022586200,178716129776531,1), (2026435320,1771882137284606,0), 
  (2042696999,1016798100848203,0), (2053204200,85908283395281,0), (2057053320,1679074290903356,1), (2058148440,1601797272910181,0), (2061067799,1846500247496578,1), (2083822200,2136961688420906,0), 
  (2088766440,1508989426528931,0), (2090733120,1148213409602606,1), (2114440200,2044153842039656,0), (2119384440,1416181580147681,1), (2122303799,1753692401115328,0), (2145058200,1951345995658406,0), 
  (2151969120,962597716840106,1), (2158083119,1338072348492553,1), (2165168999,831182408085703,1), (2175676200,1858538149277156,0), (2202211800,1635180598986281,1), (2226404999,738374561704453,0), 
  (2232829800,1542372752605031,1), (2244775799,1568076708352828,0), (2266425479,98764490504353,1), (2294065800,1356757059842531,1), (2306011799,1475268861971578,0), (2309617800,322759799921906,0), 
  (2321320799,380136274672828,1), (2324683800,1263949213461281,1), (2327661479,5956644123103,1), (2355301800,1171141367080031,1), (2361182519,1101721699708303,1), (2367247799,1382461015590328,0), 
  (2370853800,137144107159406,0), (2388897479,2057010049148728,0), (2422418519,1008913853327053,1), (2422502640,926156151254681,0), (2443792799,194520581910328,1), (2453120640,833348304873431,1), 
  (2463728519,1388689453280803,0), (2465442479,869069615468728,1), (2483654519,916106006945803,0), (2505028799,101712735529078,0), (2516323320,286956595184606,0), (2526678479,776261769087478,1), 
  (2545049279,1605963915735853,1), (2575592640,462116919348431,1), (2577559320,101340902422106,0), (2586200519,1203073760518303,0), (2606210640,369309072967181,1), (2608177320,8533056040856,1), 
  (2621435519,1779218978291428,0), (2627500799,2059958294173453,1), (2633148000,485482890577031,1), (2647436519,1110265914137053,1), (2649150479,590646076324978,1), (2667521279,1420348222973353,0), 
  (2669413320,1966778614685231,0), (2670508440,1889501596692056,0), (2688736799,1967150447792203,0), (2696182200,280804760795906,0), (2700031320,1873970768303981,0), (2708672519,1017458067755803,0), 
  (2731744440,1703885903929556,0), (2733711120,1343109887003231,1), (2752558319,1451180069844178,1), (2762362440,1611078057548306,1), (2771622479,405030383562478,0), (2805143519,1500795439147678,1), 
  (2814571800,1922884922768156,0), (2818654200,2053434626677781,1), (2825565120,1064686347859481,0), (2846453519,1880571039101428,1), (2851229279,1141924683829603,1), (2856183120,971878501478231,0), 
  (2866379519,1407987592766428,1), (2877606119,1319510779216303,1), (2884691999,812620838809453,0), (2886801120,879070655096981,0), (2899048320,1270719766825856,1), (2906425800,1644461383624406,1), 
  (2912465279,1049116837448353,0), (2927615519,1315179746385178,1), (2929666320,1177911920444606,1), (2937043800,1551653537243156,0), (2938842119,1226702932835053,1), (2967661800,1458845690861906,0), 
  (2968925519,1694955346338928,1), (2983213800,424848430941281,0), (2988851519,1222371900003928,1), (2989010279,2005037655175228,0), (2990902320,992296227682106,1), (2997502319,1079948684319178,1), 
  (2998279800,1366037844480656,1), (3000078119,1133895086453803,1), (3007163999,627005146046953,1), (3012811319,2128677348427303,0), (3044449800,239232738178781,1), (3061314119,1041087240072553,1), 
  (3074047319,2035869502046053,0), (3086770799,1363899446314078,0), (3122550119,948279393691303,0), (3126716640,935436935892806,0), (3135283319,1943061655664803,0), (3137859119,1997008057799428,1), 
  (3148006799,1271091599932828,1), (3184272000,958802907121406,0), (3197296800,762786843002531,0), (3214890000,865995060740156,0), (3227914800,669978996621281,0), (3233954279,1633806269650228,0), 
  (3245508000,773187214358906,0), (3249188640,564205550367806,1), (3257755319,1757445962902303,1), (3258532800,577171150240031,1), (3260331119,1811392365036928,0), (3270478799,1085475907170328,0), 
  (3289150800,484363303858781,1), (3304702800,1594227295345031,0), (3306744000,587571521596406,1), (3308542200,568509084577781,0), (3319768800,391555457477531,1), (3321567119,1718584518655678,1), 
  (3328652999,1211694578248828,0), (3335320800,1501419448963781,1), (3369778200,382893391815281,0), (3376689120,1538006364403856,1), (3382803119,1625776672274428,0), (3386885519,619120898525803,1), 
  (3389888999,1118886731867578,1), (3400396200,290085545434031,1), (3405340440,1805974534948931,0), (3408259799,1948588878515953,0), (3427174800,1222995909820031,1), (3431014200,197277699052781,1), 
  (3437925120,1352390671641356,1), (3448121519,526313052144553,0), (3448205640,2104815800296556,0), (3451124999,1026078885486328,1), (3469495799,1855781032134703,0), (3478823640,2012007953915306,0), 
  (3480790320,1651231936988981,1), (3489431519,906088652098303,1), (3491145479,386468814286228,1), (3499161120,1166774978878856,1), (3509357519,433505205763303,0), (3509441640,1919200107534056,0), 
  (3529779120,1073967132497606,0), (3536379000,2035373925143906,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 1, [
  (180646319,278531360770163,0), (181598879,1590545573078963,1), (183782639,1871135610731888,1), (184728719,694929231534038,0), (187722479,1143211753521338,0), (189588719,1701084137540288,0), 
  (208277039,81800332501388,0), (214400639,1778327764350638,1), (215346719,602121385152788,1), (218340479,1050403907140088,0), (220206719,1608276291159038,0), (238895039,2132853737527013,1), 
  (241882319,92915668007663,1), (242659919,682672703250038,0), (242834879,1404929880316463,0), (245018639,1685519917969388,1), (250824719,1515468444777788,1), (269513039,2040045891145763,0), 
  (272500319,107821626413,1), (273277919,589864856868788,1), (273452879,1312122033935213,1), (279576479,864788214377588,0), (281442719,1422660598396538,0), (304070879,1219314187553963,1), 
  (307200719,323697846009038,1), (312060719,1329852752015288,0), (765524639,107786529488138,0), (766470719,1075441401697163,1), (769464479,1523723923684463,0), (771330719,2081596307703413,0), 
  (793006319,566235684552038,0), (793783919,1155992719794413,1), (793958879,1878249896860838,1), (801948719,1988788461322163,1), (820637039,369504656283263,1), (826760639,2066032088132513,0), 
  (832566719,1895980614940913,0), (854242319,380619991789538,1), (855194879,1692634204098338,0), (858324719,797017862553413,0), (861318479,1245300384540713,0), (863184719,1803172768559663,0), 
  (881873039,183888963520763,1), (884860319,287812145408288,0), (887996639,1880416395370013,0), (888942719,704210016172163,0), (893802719,1710364922178413,1), (912491039,91081117139513,0), 
  (916255919,784761334269413,0), (922554479,1059684691778213,1), (924420719,1617557075797163,0), (946096319,102196452645788,0), (946873919,691953487888163,1), (949232639,1694800702607513,1), 
  (950178719,518594323409663,0), (1408502639,302683006888763,0), (1436936879,2073146374261463,0), (1440066719,1177530032716538,0), (1443060479,1625812554703838,1), (1444926719,39823687315913,0), 
  (1466602319,668324315571413,1), (1467379919,1258081350813788,1), (1469738639,117067314126263,0), (1473678479,1533004708322588,0), (1475544719,2090877092341538,1), (1497997919,1165273504432538,1), 
  (1501302719,991914339954038,1), (1506162719,1998069245960288,1), (1528615919,1072465658051288,1), (1528790879,1794722835117713,1), (1531920719,899106493572788,1), (1534914479,1347389015560088,0), 
  (1555469039,285977594540138,0), (1559233919,979657811670038,1), (1559408879,1701914988736463,0), (1561592639,1982505026389388,1), (1562538719,806298647191538,1), (1565532479,1254581169178838,0), 
  (1589074319,297092930046413,1), (1589851919,886849965288788,0), (1590026879,1609107142355213,1), (1592210639,1889697180008138,0), (1596150479,1161773322797588,1), (2052426719,1465234356498413,0), 
  (2057286719,327528011097788,0), (2075975039,852105457465763,1), (2078962319,956028639353288,0), (2079739919,1545785674595663,1), (2079914879,124181600255213,1), (2082098639,404771637908138,0), 
  (2083044719,1372426510117163,0), (2087904719,234720164716538,1), (2106593039,759297611084513,0), (2110357919,1452977828214413,0), (2112716639,311963791526888,1), (2113662719,1279618663735913,0), 
  (2116656479,1727901185723213,1), (2118522719,141912318335288,0), (2140198319,770412946590788,1), (2140975919,1360169981833163,0), (2141150879,2082427158899588,0), (2147274479,1635093339341963,1), 
  (2167829039,573681918322013,1), (2171593919,1267362135451913,1), (2173952639,126348098764388,0), (2179758719,2100157876979663,1), (2201434319,584797253828288,1), (2202211919,1174554289070663,0), 
  (2202386879,1896811466137088,0), (2204570639,33540252383138,0), (2208510479,1449477646579463,1), (2229065039,388066225559513,1), (2232829919,1081746442689413,1), (2233004879,1804003619755838,0), 
  (2239128479,1356669800198213,1), (2240994719,1914542184217163,0), (2694458639,692475961690013,0), (2718953039,1047001934866388,0), (2725076639,599668115308763,1), (2726022719,1567322987517788,0), 
  (2729016479,2015605509505088,1), (2730882719,429616642117163,1), (2749571039,954194088485138,0), (2753335919,1647874305615038,1), (2761500719,336808795735913,1), (2780189039,861386242103888,0), 
  (2784128879,133462384893338,0), (2787258719,1381707294755288,0), (2790252479,1829989816742588,1), (2813794319,872501577610163,0), (2814746879,40654538512088,0), (2820870479,1737181970361338,0), 
  (2822736719,151193102973413,1), (2841425039,675770549341388,0), (2845364879,2091707943537713,0), (2847548639,228436729783763,0), (2851488479,1644374123980088,1), (2853354719,58385256592163,0), 
  (2875807919,1276642920090038,1), (2878166639,135628883402513,0), (2882106479,1551566277598838,0), (2883972719,2109438661617788,1), (3341376479,159448581880088,0), (3343242719,717320965899038,0), 
  (3364918319,1345821594154538,1), (3365695919,1935578629396913,0), (3395536319,1253013747773288,0), (3396488879,421166708675213,1), (3398672639,701756746328138,0), (3399618719,1669411618537163,1), 
  (3402612479,2117694140524463,1), (3426154319,1160205901392038,1), (3426931919,1749962936634413,1), (3433230479,2024886294143213,0), (3435096719,438897426755288,1), (3453785039,963474873123263,1), 
  (3457549919,1657155090253163,1), (3457724879,235551015912713,1), (3460854719,1483795925774663,0), (3465714719,346089580374038,1), (3484403039,870667026742013,0), (3487390319,974590208629538,1), 
  (3488167919,1564347243871913,1), (3488342879,142743169531463,1), (3494466479,1839270601380713,0), (3496332719,253281733992788,0), (3521144639,330525360803138,1), (3525084479,1746462754999463,0), 
  (3526950719,160473887611538,0), (3536379000,1,1)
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

private lemma rowChunk_0 : checkRows orbitTable [1147230, 1147524, 1148198, 1148490, 1149414, 1149990, 1155758, 1157648, 1157940, 1158864, 1159440, 1165208, 1166130, 1166370, 1166424, 1167098, 1168890, 1174658, 1175580, 1175820, 1175874, 1177764, 1178340, 1185324, 1186290, 1187790, 1327748, 1328040, 1328964, 1329540, 1336230, 1336470] [
  [(0,0,0),(0,0,1),(1,0,9),(2,0,10),(7,0,60),(18,0,106),(8,0,296),(16,0,97),(19,0,43),(13,0,86),(3,0,207),(4,0,195),(9,0,89),(10,0,89),(20,0,46),(21,0,37),(11,0,307),(12,0,302),(17,0,60),(22,0,165),(23,0,18),(24,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,9),(2,3,28),(7,50,48),(18,225,58),(8,280,255),(16,50,154),(19,228,272),(14,0,42),(3,113,50),(4,204,141),(9,192,293),(10,181,282),(20,290,320),(21,234,269),(11,22,326),(12,292,271),(17,36,95),(22,84,244),(23,138,161),(24,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,9),(2,11,10),(7,8,42),(18,6,115),(8,295,282),(16,159,249),(19,170,209),(15,0,33),(5,0,59),(6,0,61),(9,8,97),(10,250,39),(20,90,130),(21,48,81),(11,269,251),(12,91,73),(17,191,239),(22,44,206),(23,327,10),(24,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,27,7),(7,111,83),(18,16,126),(8,204,184),(16,269,53),(19,171,210),(13,110,35),(3,22,237),(4,59,20),(9,172,281),(10,117,216),(20,160,199),(21,142,169),(11,34,11),(12,226,205),(17,99,151),(22,69,233),(23,308,332),(24,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,27,7),(7,18,83),(18,250,89),(8,83,72),(16,310,86),(19,322,18),(14,41,2),(3,148,110),(4,44,3),(9,3,95),(10,211,1),(20,170,207),(21,106,143),(11,226,210),(12,290,278),(17,325,52),(22,189,11),(23,269,290),(24,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,9),(2,23,16),(7,51,125),(18,228,77),(8,19,5),(16,183,274),(19,72,114),(13,106,33),(3,94,58),(4,41,14),(9,263,47),(10,222,13),(20,88,129),(21,59,98),(11,35,20),(12,215,206),(17,13,77),(22,4,174),(23,297,318),(24,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,8,25),(7,17,53),(18,83,253),(8,192,210),(16,206,5),(19,182,226),(15,71,35),(5,39,49),(6,35,47),(9,149,266),(10,63,162),(20,243,271),(21,180,219),(11,110,127),(12,84,104),(17,18,85),(22,109,294),(23,196,213),(24,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,32,4),(7,117,89),(18,103,1),(8,321,34),(16,150,258),(19,284,318),(15,31,3),(5,46,64),(6,60,9),(9,275,65),(10,85,204),(20,102,145),(21,50,91),(11,312,7),(12,81,110),(17,311,43),(22,214,59),(23,330,16),(24,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,15,1),(7,90,132),(18,111,14),(8,223,261),(16,263,61),(19,285,319),(13,21,123),(3,185,254),(4,15,85),(9,121,248),(10,267,68),(20,169,210),(21,146,179),(11,73,107),(12,210,241),(17,235,289),(22,238,82),(23,314,1),(24,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,15,1),(7,128,132),(18,66,256),(8,115,156),(16,297,98),(19,92,131),(14,84,45),(3,37,129),(4,248,72),(9,268,61),(10,41,151),(20,178,222),(21,110,148),(11,264,299),(12,279,316),(17,143,210),(22,14,204),(23,273,295),(24,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,9),(2,11,10),(7,26,42),(18,50,238),(8,50,81),(16,175,284),(19,172,219),(13,17,116),(3,241,81),(4,246,79),(9,212,20),(10,58,166),(20,101,144),(21,62,109),(11,75,115),(12,201,243),(17,165,227),(22,176,23),(23,299,326),(24,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,9),(2,29,19),(7,127,102),(18,174,132),(8,215,285),(16,198,14),(19,295,337),(15,27,7),(5,9,56),(6,21,68),(9,102,230),(10,205,19),(20,251,284),(21,186,229),(11,144,211),(12,69,136),(17,168,233),(22,278,148),(23,199,219),(24,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,9),(2,9,31),(7,88,22),(18,188,152),(8,56,130),(16,302,116),(19,212,255),(13,146,101),(3,56,236),(4,150,76),(9,215,32),(10,288,102),(20,20,79),(21,4,56),(11,84,156),(12,298,46),(17,281,9),(22,335,208),(23,6,30),(24,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,9),(2,11,10),(7,47,42),(18,117,80),(8,317,73),(16,244,56),(19,279,321),(13,41,147),(3,105,17),(4,66,253),(9,110,245),(10,268,80),(20,181,228),(21,136,171),(11,55,133),(12,79,158),(17,132,205),(22,202,71),(23,19,43),(24,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,9),(2,12,16),(7,2,11),(18,141,102),(8,322,77),(16,37,174),(19,111,152),(14,79,49),(3,168,97),(4,103,29),(9,98,228),(10,152,290),(20,305,7),(21,241,282),(11,100,172),(12,270,14),(17,306,49),(22,75,293),(23,147,171),(24,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,9),(2,20,31),(7,97,3),(18,193,161),(8,29,109),(16,139,266),(19,51,96),(15,64,38),(5,19,70),(6,46,31),(9,220,38),(10,226,50),(20,110,163),(21,54,102),(11,18,102),(12,62,145),(17,127,204),(22,39,250),(23,336,24),(24,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,32,4),(7,4,89),(18,143,119),(8,70,167),(16,166,294),(19,286,329),(13,90,44),(3,144,102),(4,194,145),(9,161,301),(10,199,21),(20,109,162),(21,66,117),(11,113,193),(12,187,276),(17,292,25),(22,337,221),(23,304,335),(24,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,17,13),(7,105,16),(18,280,21),(8,241,43),(16,191,24),(19,63,116),(15,57,40),(5,51,58),(6,4,18),(9,56,196),(10,33,175),(20,256,296),(21,188,238),(11,173,300),(12,49,179),(17,296,38),(22,102,336),(23,202,224),(24,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,30,25),(7,67,71),(18,19,37),(8,76,206),(16,292,123),(19,314,30),(13,63,24),(3,218,253),(4,105,142),(9,163,4),(10,114,264),(20,33,93),(21,7,65),(11,121,240),(12,286,88),(17,91,173),(22,167,60),(23,8,36),(24,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,32,4),(7,23,89),(18,214,242),(8,24,158),(16,230,67),(19,46,99),(13,111,73),(3,252,36),(4,22,60),(9,62,213),(10,99,239),(20,188,244),(21,138,185),(11,95,218),(12,61,195),(17,260,329),(22,29,265),(23,23,49),(24,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,9),(2,0,10),(7,114,60),(18,243,266),(8,30,164),(16,30,181),(19,207,259),(14,32,7),(3,63,109),(4,50,97),(9,52,195),(10,305,130),(20,310,29),(21,244,290),(11,138,261),(12,258,47),(17,122,206),(22,246,146),(23,149,176),(24,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,24,22),(7,82,96),(18,263,23),(8,169,294),(16,276,117),(19,300,10),(14,73,51),(3,99,166),(4,139,211),(9,164,9),(10,20,161),(20,200,252),(21,115,162),(11,5,151),(12,255,57),(17,80,166),(22,6,248),(23,281,306),(24,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,9),(2,20,31),(7,115,3),(18,246,7),(8,98,236),(16,156,307),(19,52,108),(13,166,129),(3,31,114),(4,137,219),(9,112,274),(10,29,180),(20,116,176),(21,68,126),(11,147,288),(12,175,311),(17,105,188),(22,168,68),(23,307,2),(24,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,21,4),(7,92,106),(18,62,148),(8,55,232),(16,22,187),(19,312,36),(14,68,56),(3,221,127),(4,259,163),(9,10,162),(10,129,297),(20,321,47),(21,249,303),(11,170,21),(12,242,89),(17,253,331),(22,70,334),(23,154,181),(24,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,9),(2,12,16),(7,21,11),(18,123,219),(8,298,168),(16,233,85),(19,249,311),(13,79,59),(3,132,47),(4,117,37),(9,305,148),(10,77,232),(20,198,253),(21,152,208),(11,176,38),(12,165,19),(17,304,64),(22,57,322),(23,323,20),(24,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,8,25),(7,93,53),(18,64,166),(8,123,306),(16,148,316),(19,151,211),(13,72,56),(3,196,134),(4,89,32),(9,66,238),(10,170,26),(20,127,191),(21,71,135),(11,177,49),(12,159,20),(17,240,317),(22,330,260),(23,311,9),(24,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,9),(2,14,28),(7,113,28),(18,179,145),(8,135,102),(16,318,91),(19,123,265),(15,36,49),(5,37,13),(6,20,70),(9,42,127),(10,190,289),(20,265,64),(21,105,246),(11,320,285),(12,152,121),(17,123,328),(22,150,129),(23,50,115),(24,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,30,25),(7,85,71),(18,190,155),(8,36,319),(16,119,207),(19,124,267),(13,40,69),(3,142,59),(4,120,47),(9,216,1),(10,61,146),(20,309,132),(21,193,332),(11,81,48),(12,280,253),(17,24,250),(22,175,158),(23,34,101),(24,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,30,25),(7,123,71),(18,150,114),(8,243,214),(16,153,241),(19,270,78),(14,4,21),(3,255,195),(4,95,33),(9,37,124),(10,143,240),(20,318,142),(21,158,300),(11,272,242),(12,22,322),(17,269,163),(22,289,272),(23,331,73),(24,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,26,1),(7,20,112),(18,134,104),(8,180,159),(16,21,121),(19,16,166),(13,37,67),(3,206,147),(4,92,39),(9,300,76),(10,155,253),(20,262,62),(21,120,261),(11,83,57),(12,273,254),(17,287,186),(22,103,93),(23,25,90),(24,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,24,22),(7,82,96),(18,4,23),(8,188,196),(16,157,259),(19,59,204),(13,3,45),(3,10,38),(4,4,36),(9,303,92),(10,79,186),(20,201,329),(21,63,211),(11,92,104),(12,42,56),(17,88,302),(22,268,276),(23,61,130),(24,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,26,1),(7,43,112),(18,198,221),(8,131,152),(16,100,204),(19,122,273),(13,58,96),(3,52,91),(4,181,207),(9,197,311),(10,62,159),(20,319,151),(21,181,330),(11,64,79),(12,151,166),(17,255,156),(22,136,149),(23,74,145),(24,0,32),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [1336524, 1338990, 1344758, 1346648, 1348440, 1355130, 1355424, 1356390, 1357314, 1357890, 1363658, 1364580, 1365548, 1365840, 1367340, 1373108, 1374270, 1376214, 1376790, 1383480, 1383720, 1384448, 1384740, 1526198, 1534974, 1535940, 1536864, 1537440, 1544130, 1544370, 1545098, 1546314] [
  [(0,0,0),(0,0,1),(1,1,9),(2,27,7),(7,131,83),(18,233,252),(8,137,155),(16,200,320),(19,289,105),(14,1,22),(3,123,156),(4,208,239),(9,179,297),(10,266,64),(20,135,281),(21,287,114),(11,111,122),(12,9,25),(17,119,330),(22,13,20),(23,200,267),(24,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,9),(2,14,28),(7,133,28),(18,235,267),(8,203,224),(16,13,130),(19,126,280),(13,107,149),(3,103,162),(4,48,107),(9,253,51),(10,308,103),(20,268,81),(21,123,267),(11,120,145),(12,262,283),(17,102,314),(22,269,285),(23,26,96),(24,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,32,4),(7,101,89),(18,88,158),(8,53,107),(16,45,177),(19,231,61),(15,72,18),(5,41,4),(6,39,74),(9,134,270),(10,136,265),(20,69,239),(21,239,61),(11,184,243),(12,126,188),(17,106,323),(22,37,66),(23,248,333),(24,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,9),(2,23,16),(7,69,125),(18,107,186),(8,186,251),(16,298,111),(19,328,149),(15,32,54),(5,48,23),(6,63,36),(9,261,68),(10,163,294),(20,273,96),(21,111,263),(11,68,134),(12,123,194),(17,59,291),(22,139,180),(23,55,126),(24,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,2,22),(7,108,75),(18,54,149),(8,222,300),(16,4,135),(19,223,53),(13,18,75),(3,248,179),(4,250,178),(9,201,25),(10,132,270),(20,272,94),(21,125,273),(11,155,229),(12,246,319),(17,237,142),(22,99,141),(23,31,102),(24,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,9),(2,0,10),(7,39,60),(18,191,68),(8,234,22),(16,137,273),(19,260,88),(13,148,57),(3,67,80),(4,155,175),(9,205,35),(10,59,194),(20,217,25),(21,69,226),(11,162,275),(12,17,132),(17,19,265),(22,261,321),(23,67,143),(24,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,9),(2,3,28),(7,86,48),(18,146,20),(8,187,293),(16,189,15),(19,156,316),(14,81,31),(3,176,192),(4,108,124),(9,87,233),(10,237,71),(20,157,306),(21,296,133),(11,174,294),(12,308,101),(17,54,294),(22,5,65),(23,205,285),(24,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,27,7),(7,18,83),(18,209,89),(8,111,225),(16,92,227),(19,100,256),(13,95,169),(3,93,115),(4,221,251),(9,73,217),(10,177,12),(20,332,179),(21,201,26),(11,186,313),(12,238,29),(17,116,11),(22,329,53),(23,45,120),(24,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,27,7),(7,57,83),(18,164,52),(8,313,122),(16,126,267),(19,235,71),(14,35,71),(3,213,242),(4,198,237),(9,207,39),(10,273,101),(20,2,190),(21,163,329),(11,58,178),(12,305,108),(17,6,257),(22,106,178),(23,3,85),(24,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,9),(2,23,16),(7,87,125),(18,147,34),(8,254,57),(16,317,147),(19,331,159),(13,91,164),(3,153,199),(4,197,245),(9,153,304),(10,286,109),(20,280,112),(21,127,280),(11,188,321),(12,233,30),(17,31,280),(22,262,331),(23,32,108),(24,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,8,25),(7,56,53),(18,3,204),(8,101,260),(16,32,188),(19,115,283),(15,58,24),(5,55,16),(6,6,44),(9,46,200),(10,113,276),(20,85,263),(21,245,79),(11,260,97),(12,102,264),(17,37,284),(22,30,115),(23,253,7),(24,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,21,4),(7,15,106),(18,22,231),(8,263,103),(16,132,282),(19,26,193),(13,65,141),(3,226,101),(4,112,240),(9,157,7),(10,203,44),(20,227,41),(21,72,236),(11,194,36),(12,3,174),(17,169,81),(22,86,182),(23,71,152),(24,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,32,4),(7,23,89),(18,25,242),(8,233,74),(16,278,128),(19,197,32),(15,23,59),(5,62,34),(6,32,72),(9,160,14),(10,141,309),(20,287,126),(21,118,274),(11,142,308),(12,96,269),(17,326,251),(22,130,224),(23,62,142),(24,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,15,1),(7,128,132),(18,32,256),(8,139,301),(16,81,240),(19,198,34),(13,5,89),(3,240,136),(4,173,58),(9,29,178),(10,14,164),(20,1,195),(21,203,39),(11,224,74),(12,227,64),(17,247,175),(22,160,245),(23,47,125),(24,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,9),(2,11,10),(7,66,42),(18,251,189),(8,281,133),(16,308,155),(19,103,268),(13,168,87),(3,43,219),(4,143,56),(9,105,277),(10,108,279),(20,286,125),(21,130,289),(11,225,82),(12,218,65),(17,182,98),(22,89,186),(23,37,114),(24,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,9),(2,29,19),(7,33,102),(18,101,94),(8,126,4),(16,23,192),(19,215,56),(15,20,63),(5,28,22),(6,66,58),(9,5,166),(10,263,120),(20,99,270),(21,250,89),(11,296,179),(12,85,293),(17,187,109),(22,198,306),(23,256,14),(24,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,9),(2,11,10),(7,84,42),(18,40,38),(8,230,125),(16,63,235),(19,192,38),(13,25,119),(3,163,159),(4,230,226),(9,15,176),(10,15,184),(20,11,211),(21,194,29),(11,203,103),(12,94,312),(17,147,70),(22,122,236),(23,81,170),(24,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,9),(2,3,28),(7,10,48),(18,82,97),(8,49,272),(16,110,283),(19,117,291),(14,27,80),(3,258,20),(4,98,121),(9,108,288),(10,243,106),(20,26,220),(21,167,5),(11,132,28),(12,281,183),(17,286,226),(22,100,223),(23,11,92),(24,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,32,4),(7,44,89),(18,67,81),(8,297,208),(16,295,165),(19,201,44),(13,74,12),(3,208,231),(4,94,128),(9,59,242),(10,256,122),(20,295,143),(21,134,301),(11,262,166),(12,203,106),(17,305,242),(22,254,38),(23,39,121),(24,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,30,25),(7,104,71),(18,210,277),(8,304,252),(16,114,305),(19,227,76),(13,49,159),(3,11,133),(4,7,125),(9,60,256),(10,174,57),(20,246,74),(21,77,256),(11,273,208),(12,300,249),(17,110,33),(22,78,225),(23,77,166),(24,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,32,4),(7,62,89),(18,135,194),(8,258,198),(16,54,246),(19,303,142),(13,97,46),(3,55,177),(4,183,42),(9,282,150),(10,149,32),(20,28,226),(21,199,42),(11,247,185),(12,82,21),(17,277,220),(22,290,85),(23,84,174),(24,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,8,25),(7,110,53),(18,216,10),(8,283,228),(16,261,145),(19,67,246),(15,14,69),(5,3,42),(6,1,42),(9,64,262),(10,121,4),(20,299,161),(21,124,293),(11,205,157),(12,67,10),(17,275,219),(22,124,263),(23,68,156),(24,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,24,22),(7,82,96),(18,226,23),(8,188,134),(16,65,259),(19,68,247),(13,153,102),(3,30,172),(4,65,199),(9,246,115),(10,302,178),(20,23,224),(21,209,58),(11,297,245),(12,196,137),(17,200,129),(22,153,295),(23,51,139),(24,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,26,1),(7,43,112),(18,15,221),(8,11,69),(16,144,262),(19,277,205),(15,1,75),(5,5,44),(6,2,45),(9,299,103),(10,104,224),(20,105,27),(21,161,97),(11,114,164),(12,184,240),(17,322,65),(22,239,97),(23,103,235),(24,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,6,13),(7,59,36),(18,55,47),(8,12,120),(16,33,179),(19,107,40),(14,38,43),(3,23,7),(4,158,144),(9,120,272),(10,176,6),(20,307,261),(21,13,286),(11,222,328),(12,36,143),(17,319,71),(22,104,328),(23,254,65),(24,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,30,25),(7,123,71),(18,116,114),(8,267,52),(16,250,74),(19,45,315),(13,23,38),(3,205,201),(4,23,21),(9,107,252),(10,111,251),(20,182,114),(21,258,196),(11,234,13),(12,291,75),(17,44,126),(22,88,315),(23,93,229),(24,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,30,25),(7,27,71),(18,75,79),(8,157,265),(16,281,113),(19,181,129),(14,86,3),(3,57,71),(4,257,6),(9,247,70),(10,209,34),(20,192,123),(21,218,160),(11,105,213),(12,34,150),(17,283,22),(22,209,95),(23,63,197),(24,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,26,1),(7,61,112),(18,57,65),(8,79,200),(16,163,300),(19,281,217),(13,19,34),(3,261,16),(4,255,17),(9,190,26),(10,218,48),(20,113,43),(21,174,122),(11,235,23),(12,285,76),(17,301,50),(22,24,253),(23,86,221),(24,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,24,22),(7,121,96),(18,196,261),(8,90,242),(16,286,129),(19,310,250),(13,150,13),(3,79,178),(4,164,12),(9,193,36),(10,134,293),(20,37,316),(21,131,70),(11,241,71),(12,60,222),(17,107,192),(22,190,98),(23,117,255),(24,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,26,1),(7,77,112),(18,124,175),(8,40,191),(16,225,72),(19,42,317),(13,42,68),(3,117,223),(4,78,187),(9,93,251),(10,112,274),(20,193,133),(21,247,190),(11,216,46),(12,169,320),(17,274,16),(22,55,307),(23,132,266),(24,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,2,22),(7,129,75),(18,203,270),(8,66,217),(16,127,279),(19,143,90),(15,66,4),(5,25,54),(6,49,10),(9,199,44),(10,83,234),(20,122,60),(21,164,116),(11,181,9),(12,155,309),(17,270,14),(22,234,147),(23,109,246),(24,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,9),(2,18,19),(7,5,119),(18,167,241),(8,179,10),(16,271,120),(19,293,230),(14,36,47),(3,220,92),(4,203,73),(9,194,43),(10,40,193),(20,203,141),(21,220,166),(11,143,303),(12,24,193),(17,96,184),(22,33,292),(23,66,203),(24,0,64),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [1546890, 1553820, 1554840, 1556340, 1563270, 1563324, 1564290, 1565214, 1571558, 1572720, 1572774, 1573448, 1573740, 1574664, 1581930, 1582170, 1582224, 1582898, 1584114, 1724940, 1726440, 1732208, 1733130, 1733370, 1733424, 1734098, 1734390, 1735890, 1741658, 1742820, 1743548, 1743840] [
  [(0,0,0),(0,0,1),(1,5,9),(2,14,28),(7,38,28),(18,151,224),(8,110,277),(16,152,313),(19,47,324),(13,92,121),(3,160,29),(4,201,80),(9,141,307),(10,53,210),(20,119,59),(21,177,129),(11,268,116),(12,274,114),(17,118,207),(22,192,107),(23,88,225),(24,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,9),(2,14,28),(7,58,28),(18,222,70),(8,63,268),(16,219,80),(19,140,94),(13,113,151),(3,9,238),(4,30,254),(9,49,218),(10,262,115),(20,204,149),(21,251,200),(11,256,135),(12,154,31),(17,79,176),(22,226,164),(23,135,275),(24,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,6,13),(7,76,36),(18,35,160),(8,310,201),(16,226,93),(19,245,196),(13,6,53),(3,247,232),(4,179,151),(9,22,183),(10,93,269),(20,202,146),(21,262,212),(11,309,191),(12,268,147),(17,313,83),(22,81,21),(23,97,238),(24,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,2,22),(7,14,75),(18,255,110),(8,138,27),(16,142,321),(19,146,102),(13,170,47),(3,53,51),(4,147,146),(9,96,279),(10,195,60),(20,134,75),(21,183,139),(11,311,195),(12,263,148),(17,249,332),(22,16,303),(23,89,231),(24,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,2,22),(7,35,75),(18,45,232),(8,84,14),(16,213,87),(19,241,200),(13,27,76),(3,173,256),(4,233,63),(9,6,181),(10,94,284),(20,212,167),(21,252,206),(11,290,219),(12,135,66),(17,223,307),(22,47,12),(23,137,284),(24,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,9),(2,3,28),(7,124,48),(18,71,258),(8,88,20),(16,8,193),(19,73,28),(14,69,8),(3,235,69),(4,11,99),(9,302,168),(10,301,167),(20,330,294),(21,22,321),(11,3,263),(12,328,260),(17,74,179),(22,264,231),(23,261,80),(24,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,27,7),(7,57,83),(18,133,52),(8,13,278),(16,220,102),(19,11,308),(13,82,133),(3,152,246),(4,127,223),(9,285,156),(10,235,107),(20,209,164),(21,265,217),(11,16,281),(12,257,190),(17,134,230),(22,247,218),(23,100,244),(24,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,27,7),(7,94,83),(18,86,9),(8,221,171),(16,257,134),(19,162,119),(14,28,52),(3,1,122),(4,101,213),(9,101,292),(10,18,206),(20,219,173),(21,228,187),(11,207,152),(12,323,266),(17,27,140),(22,26,332),(23,72,212),(24,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,8,25),(7,93,53),(18,195,166),(8,2,299),(16,172,48),(19,31,326),(15,51,10),(5,73,52),(6,53,34),(9,259,135),(10,173,67),(20,277,249),(21,310,268),(11,93,65),(12,117,86),(17,55,170),(22,291,273),(23,321,134),(24,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,9),(2,23,16),(7,12,125),(18,138,113),(8,116,91),(16,205,99),(19,7,309),(13,99,165),(3,66,12),(4,186,134),(9,273,154),(10,236,124),(20,221,180),(21,257,214),(11,330,310),(12,124,107),(17,12,135),(22,219,205),(23,141,288),(24,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,24,22),(7,103,96),(18,162,136),(8,119,99),(16,322,199),(19,173,137),(14,24,57),(3,137,88),(4,214,167),(9,255,133),(10,127,23),(20,334,304),(21,28,328),(11,47,24),(12,310,289),(17,218,309),(22,90,77),(23,264,83),(24,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,32,4),(7,62,89),(18,220,194),(8,148,127),(16,101,311),(19,120,79),(15,15,43),(5,7,68),(6,3,67),(9,58,265),(10,207,97),(20,152,111),(21,172,141),(11,292,277),(12,113,92),(17,7,133),(22,49,42),(23,118,263),(24,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,15,1),(7,34,132),(18,234,207),(8,46,28),(16,214,112),(19,121,80),(13,155,62),(3,42,2),(4,69,38),(9,237,118),(10,73,277),(20,218,177),(21,266,227),(11,56,43),(12,239,228),(17,261,34),(22,72,67),(23,105,252),(24,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,15,1),(7,70,132),(18,176,169),(8,253,240),(16,247,146),(19,263,224),(14,64,13),(3,167,145),(4,49,27),(9,54,264),(10,156,56),(20,229,187),(21,230,195),(11,249,237),(12,306,296),(17,178,278),(22,194,188),(23,75,215),(24,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,9),(2,9,31),(7,32,22),(18,36,76),(8,194,218),(16,253,164),(19,55,14),(13,118,39),(3,184,245),(4,217,31),(9,11,224),(10,90,2),(20,83,39),(21,140,107),(11,69,96),(12,5,32),(17,308,104),(22,181,191),(23,131,282),(24,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,9),(2,11,10),(7,122,42),(18,240,278),(8,142,173),(16,197,108),(19,118,82),(13,8,88),(3,224,28),(4,133,202),(9,219,116),(10,74,292),(20,231,196),(21,259,221),(11,41,70),(12,112,139),(17,164,271),(22,43,58),(23,146,291),(24,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,9),(2,12,16),(7,78,11),(18,265,24),(8,150,178),(16,315,208),(19,287,243),(14,59,17),(3,24,107),(4,160,234),(9,203,106),(10,281,183),(20,9,317),(21,34,331),(11,85,117),(12,294,330),(17,3,137),(22,255,271),(23,268,87),(24,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,9),(2,20,31),(7,40,3),(18,42,84),(8,172,202),(16,90,319),(19,221,180),(15,46,12),(5,50,75),(6,64,16),(9,16,229),(10,38,255),(20,166,124),(21,176,147),(11,332,37),(12,99,129),(17,161,267),(22,222,235),(23,122,271),(24,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,9),(2,3,28),(7,50,48),(18,2,58),(8,280,311),(16,237,154),(19,35,335),(14,15,60),(3,61,161),(4,258,93),(9,13,226),(10,311,215),(20,240,205),(21,234,202),(11,287,326),(12,292,6),(17,299,95),(22,18,41),(23,78,222),(24,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,21,4),(7,73,106),(18,120,29),(8,124,270),(16,84,234),(19,95,144),(13,26,157),(3,215,32),(4,26,114),(9,100,257),(10,201,37),(20,333,65),(21,317,32),(11,318,139),(12,8,161),(17,128,32),(22,15,92),(23,157,15),(24,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,17,13),(7,9,16),(18,60,259),(8,266,93),(16,314,151),(19,325,50),(13,20,154),(3,5,120),(4,260,109),(9,175,27),(10,304,139),(20,283,328),(21,233,285),(11,319,146),(12,332,162),(17,48,295),(22,296,32),(23,144,4),(24,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,2,22),(7,108,75),(18,184,149),(8,113,291),(16,26,190),(19,112,163),(15,29,19),(5,17,65),(6,24,75),(9,74,243),(10,133,303),(20,92,159),(21,18,84),(11,63,248),(12,204,53),(17,51,300),(22,56,156),(23,38,230),(24,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,15,1),(7,70,132),(18,201,169),(8,276,141),(16,125,288),(19,20,83),(13,152,130),(3,87,15),(4,171,104),(9,180,40),(10,220,76),(20,235,278),(21,184,242),(11,327,189),(12,109,295),(17,183,103),(22,117,217),(23,178,44),(24,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,17,13),(7,29,16),(18,128,98),(8,216,80),(16,68,228),(19,91,147),(13,43,22),(3,125,62),(4,83,24),(9,83,254),(10,202,54),(20,8,84),(21,302,23),(11,298,165),(12,214,77),(17,5,268),(22,323,80),(23,191,57),(24,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,9),(2,18,19),(7,118,119),(18,153,118),(8,219,86),(16,184,29),(19,252,313),(14,82,67),(3,197,131),(4,116,54),(9,71,241),(10,92,257),(20,171,237),(21,80,145),(11,14,201),(12,71,267),(17,215,136),(22,201,301),(23,316,184),(24,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,26,1),(7,77,112),(18,208,175),(8,247,117),(16,272,133),(19,188,251),(15,67,55),(5,26,11),(6,50,37),(9,187,45),(10,160,22),(20,293,4),(21,224,279),(11,265,136),(12,200,63),(17,4,266),(22,162,258),(23,173,35),(24,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,9),(2,9,31),(7,52,22),(18,218,185),(8,154,16),(16,78,245),(19,189,253),(13,98,81),(3,108,54),(4,232,185),(9,53,222),(10,30,198),(20,5,82),(21,320,44),(11,26,221),(12,324,197),(17,256,193),(22,184,283),(23,162,21),(24,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,5,7),(7,120,65),(18,154,137),(8,289,174),(16,301,162),(19,98,155),(13,94,77),(3,171,140),(4,205,180),(9,130,309),(10,128,307),(20,291,3),(21,237,294),(11,27,230),(12,317,198),(17,198,117),(22,118,228),(23,148,12),(24,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,9),(2,23,16),(7,87,125),(18,13,34),(8,140,51),(16,17,195),(19,208,276),(15,60,56),(5,57,72),(6,13,23),(9,31,208),(10,287,144),(20,103,174),(21,21,93),(11,101,2),(12,192,95),(17,203,124),(22,227,3),(23,42,234),(24,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,5,7),(7,6,65),(18,227,262),(8,244,166),(16,57,242),(19,184,254),(13,114,108),(3,18,83),(4,34,88),(9,41,221),(10,31,214),(20,16,100),(21,306,36),(11,4,252),(12,199,115),(17,160,86),(22,151,274),(23,194,64),(24,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,9),(2,14,28),(7,58,28),(18,30,70),(8,273,193),(16,265,140),(19,301,23),(15,25,22),(5,67,14),(6,38,57),(9,138,18),(10,3,182),(20,298,22),(21,225,288),(11,302,220),(12,186,105),(17,158,84),(22,324,113),(23,175,41),(24,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,30,25),(7,27,71),(18,39,79),(8,177,94),(16,71,255),(19,302,24),(13,7,1),(3,260,75),(4,184,252),(9,12,185),(10,171,46),(20,13,97),(21,324,53),(11,66,316),(12,307,235),(17,66,320),(22,7,138),(23,164,27),(24,0,96),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [1744764, 1745340, 1752030, 1752270, 1752324, 1754214, 1760558, 1761720, 1762448, 1764240, 1770930, 1771170, 1771224, 1771898, 1773114, 1779458, 1780620, 1780674, 1782564, 1783140, 1923098, 1930658, 1932548, 1932840, 1933764, 1934340, 1940108, 1941270, 1943790, 1949558, 1950774, 1951740] [
  [(0,0,0),(0,0,1),(1,6,9),(2,30,25),(7,67,71),(18,272,37),(8,59,303),(16,105,289),(19,113,169),(14,74,72),(3,121,211),(4,152,238),(9,132,17),(10,271,135),(20,31,108),(21,278,11),(11,258,182),(12,48,304),(17,298,241),(22,126,256),(23,119,322),(24,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,26,1),(7,99,112),(18,257,26),(8,309,246),(16,291,171),(19,194,261),(13,171,167),(3,65,157),(4,149,247),(9,86,280),(10,283,147),(20,297,19),(21,240,307),(11,67,322),(12,297,236),(17,316,254),(22,280,74),(23,153,17),(24,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,24,22),(7,25,96),(18,122,215),(8,318,287),(16,109,312),(19,225,306),(13,138,142),(3,141,49),(4,64,242),(9,88,289),(10,197,82),(20,248,301),(21,189,260),(11,76,40),(12,78,41),(17,120,53),(22,108,259),(23,187,56),(24,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,26,1),(7,116,112),(18,49,140),(8,271,235),(16,51,251),(19,296,29),(13,28,36),(3,180,104),(4,236,153),(9,308,184),(10,172,65),(20,32,115),(21,311,47),(11,50,10),(12,185,149),(17,285,234),(22,313,128),(23,198,70),(24,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,27,7),(7,74,83),(18,74,165),(8,274,239),(16,167,42),(19,127,190),(14,70,77),(3,243,169),(4,18,191),(9,290,171),(10,72,272),(20,189,259),(21,88,157),(11,94,60),(12,39,7),(17,152,89),(22,193,1),(23,325,193),(24,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,9),(2,18,19),(7,45,119),(18,91,192),(8,78,61),(16,96,299),(19,213,288),(14,29,33),(3,14,225),(4,106,51),(9,90,295),(10,100,300),(20,40,120),(21,283,20),(11,293,267),(12,35,15),(17,113,45),(22,297,111),(23,123,329),(24,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,32,4),(7,44,89),(18,200,81),(8,190,199),(16,1,210),(19,81,158),(15,52,65),(5,74,10),(6,54,59),(9,249,140),(10,260,154),(20,117,206),(21,30,113),(11,171,183),(12,163,171),(17,138,78),(22,220,52),(23,48,245),(24,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,9),(2,14,28),(7,95,28),(18,142,27),(8,290,305),(16,44,260),(19,64,138),(13,100,124),(3,77,116),(4,189,228),(9,260,158),(10,11,223),(20,42,131),(21,315,55),(11,87,106),(12,170,191),(17,100,40),(22,143,320),(23,201,76),(24,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,9),(2,23,16),(7,12,125),(18,223,113),(8,315,18),(16,248,160),(19,167,240),(15,16,28),(5,12,27),(6,5,22),(9,50,269),(10,291,188),(20,312,57),(21,232,314),(11,53,72),(12,157,180),(17,97,35),(22,316,163),(23,179,52),(24,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,2,22),(7,54,75),(18,168,73),(8,45,71),(16,270,186),(19,66,145),(13,145,14),(3,118,193),(4,53,130),(9,310,214),(10,252,157),(20,311,56),(21,248,327),(11,141,168),(12,275,301),(17,262,222),(22,277,123),(23,160,29),(24,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,9),(2,0,10),(7,114,60),(18,41,266),(8,54,118),(16,88,6),(19,106,177),(13,120,162),(3,190,96),(4,220,126),(9,0,225),(10,168,89),(20,264,326),(21,197,272),(11,150,212),(12,43,120),(17,56,2),(22,101,305),(23,190,69),(24,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,2,22),(7,72,75),(18,245,180),(8,314,65),(16,38,268),(19,164,244),(13,10,50),(3,230,138),(4,135,43),(9,209,119),(10,148,75),(20,50,147),(21,318,64),(11,124,187),(12,156,229),(17,236,199),(22,308,179),(23,204,79),(24,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,9),(2,3,28),(7,30,48),(18,268,211),(8,316,68),(16,149,55),(19,332,75),(14,61,85),(3,35,209),(4,170,68),(9,192,109),(10,47,282),(20,208,279),(21,95,170),(11,163,231),(12,13,83),(17,93,41),(22,185,50),(23,334,207),(24,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,9),(2,11,10),(7,122,42),(18,48,278),(8,21,96),(16,238,169),(19,274,15),(15,48,70),(5,53,33),(6,65,43),(9,8,235),(10,119,39),(20,322,72),(21,235,323),(11,89,159),(12,140,216),(17,232,197),(22,145,9),(23,185,59),(24,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,27,7),(7,131,83),(18,8,252),(8,137,211),(16,76,320),(19,84,165),(14,16,37),(3,72,257),(4,2,190),(9,3,231),(10,78,1),(20,63,155),(21,287,43),(11,45,122),(12,9,90),(17,47,330),(22,284,161),(23,127,5),(24,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,8,25),(7,130,53),(18,121,127),(8,237,26),(16,303,223),(19,290,41),(15,42,73),(5,18,21),(6,26,29),(9,149,79),(10,233,162),(20,140,238),(21,40,132),(11,244,30),(12,128,247),(17,75,30),(22,210,96),(23,53,257),(24,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,9),(2,23,16),(7,51,125),(18,63,77),(8,19,144),(16,31,274),(19,269,17),(13,83,131),(3,128,155),(4,84,111),(9,159,94),(10,299,227),(20,67,165),(21,322,74),(11,158,278),(12,138,265),(17,29,324),(22,132,25),(23,208,82),(24,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,24,22),(7,7,96),(18,85,99),(8,23,151),(16,136,66),(19,104,179),(14,10,39),(3,198,222),(4,119,136),(9,143,78),(10,189,123),(20,216,292),(21,99,182),(11,196,323),(12,329,122),(17,229,201),(22,10,241),(23,337,210),(24,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,15,1),(7,107,132),(18,105,131),(8,165,286),(16,69,7),(19,178,278),(14,54,88),(3,228,13),(4,209,261),(9,268,198),(10,221,151),(20,71,172),(21,291,52),(11,80,200),(12,325,125),(17,196,159),(22,114,8),(23,133,13),(24,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,9),(2,11,10),(7,8,42),(18,87,115),(8,89,220),(16,256,194),(19,275,25),(13,132,30),(3,174,227),(4,206,8),(9,212,147),(10,228,166),(20,325,91),(21,253,2),(11,204,15),(12,251,44),(17,214,181),(22,267,172),(23,167,40),(24,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,17,13),(7,29,16),(18,212,98),(8,104,6),(16,115,293),(19,239,85),(15,68,34),(5,30,40),(6,51,62),(9,174,48),(10,245,110),(20,138,302),(21,277,128),(11,19,253),(12,244,146),(17,94,194),(22,83,35),(23,226,151),(24,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,9),(2,14,28),(7,38,28),(18,18,224),(8,312,269),(16,176,46),(19,258,109),(15,61,37),(5,60,29),(6,14,48),(9,24,211),(10,55,241),(20,274,121),(21,87,264),(11,175,130),(12,234,181),(17,263,28),(22,152,119),(23,94,22),(24,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,5,7),(7,6,65),(18,33,262),(8,129,82),(16,106,304),(19,5,185),(15,26,6),(5,69,43),(6,40,11),(9,129,21),(10,81,280),(20,150,315),(21,281,137),(11,59,12),(12,231,189),(17,231,321),(22,249,232),(23,228,159),(24,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,21,4),(7,109,106),(18,44,269),(8,32,307),(16,216,107),(19,6,186),(13,9,128),(3,4,175),(4,188,87),(9,2,189),(10,258,138),(20,214,44),(21,45,223),(11,148,109),(12,26,313),(17,144,244),(22,275,252),(23,216,140),(24,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,21,4),(7,15,106),(18,275,231),(8,238,205),(16,254,141),(19,160,1),(14,75,48),(3,130,41),(4,157,75),(9,122,19),(10,36,230),(20,223,53),(21,3,191),(11,8,305),(12,100,58),(17,42,157),(22,54,34),(23,180,99),(24,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,17,13),(7,49,16),(18,260,213),(8,176,146),(16,131,12),(19,242,97),(13,2,126),(3,74,251),(4,154,82),(9,75,283),(10,49,244),(20,148,314),(21,295,149),(11,149,118),(12,16,314),(17,68,180),(22,212,195),(23,209,128),(24,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,2,22),(7,14,75),(18,112,110),(8,17,15),(16,168,52),(19,22,214),(15,21,8),(5,36,35),(6,71,69),(9,286,173),(10,196,91),(20,282,139),(21,90,271),(11,215,214),(12,223,219),(17,72,190),(22,314,312),(23,95,28),(24,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,17,13),(7,68,16),(18,53,59),(8,128,132),(16,201,103),(19,4,191),(13,29,156),(3,188,202),(4,243,256),(9,298,188),(10,259,150),(20,225,66),(21,31,216),(11,131,137),(12,230,237),(17,26,149),(22,240,243),(23,250,183),(24,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,5,7),(7,24,65),(18,78,100),(8,197,213),(16,122,20),(19,9,202),(13,78,52),(3,229,8),(4,110,148),(9,34,250),(10,191,96),(20,158,327),(21,299,156),(11,180,197),(12,1,23),(17,212,310),(22,36,46),(23,211,136),(24,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,9),(2,23,16),(7,126,125),(18,206,274),(8,48,92),(16,158,60),(19,130,320),(15,53,41),(5,2,38),(6,56,19),(9,239,144),(10,28,249),(20,288,156),(21,92,276),(11,254,306),(12,208,256),(17,216,318),(22,144,170),(23,98,33),(24,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,6,13),(7,1,36),(18,170,248),(8,162,209),(16,309,211),(19,282,134),(14,25,9),(3,154,21),(4,222,100),(9,234,142),(10,298,212),(20,12,234),(21,150,1),(11,202,266),(12,72,127),(17,20,150),(22,281,311),(23,54,313),(24,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,30,25),(7,67,71),(18,239,37),(8,76,147),(16,203,123),(19,218,74),(13,158,137),(3,64,216),(4,81,225),(9,216,123),(10,231,146),(20,236,77),(21,51,243),(11,217,283),(12,327,54),(17,82,211),(22,266,302),(23,223,155),(24,0,128),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_4 : checkRows orbitTable [1952664, 1959930, 1960224, 1962114, 1962690, 1968458, 1969674, 1970348, 1971564, 1972140, 1979070, 1979798, 1981014, 1981590, 2122764, 2123340, 2130030, 2130270, 2139480, 2139774, 2140448, 2140740, 2141664, 2148930, 2149170, 2151114, 2151690, 2157458, 2158620, 2158674, 2159640, 2161140] [
  [(0,0,0),(0,0,1),(1,6,9),(2,30,25),(7,104,71),(18,182,277),(8,288,33),(16,231,161),(19,27,222),(14,65,53),(3,186,84),(4,57,215),(9,37,271),(10,16,240),(20,242,89),(21,9,207),(11,90,153),(12,70,133),(17,312,115),(22,45,76),(23,188,112),(24,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,24,22),(7,64,96),(18,46,172),(8,231,7),(16,236,178),(19,150,8),(13,122,112),(3,204,191),(4,224,218),(9,303,227),(10,254,186),(20,95,289),(21,254,121),(11,228,1),(12,93,202),(17,139,259),(22,27,79),(23,243,182),(24,0,130),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,27,7),(7,111,83),(18,271,126),(8,182,284),(16,296,217),(19,49,237),(14,62,58),(3,44,40),(4,176,169),(9,179,111),(10,125,64),(20,30,247),(21,153,8),(11,246,25),(12,52,167),(17,171,288),(22,110,169),(23,58,319),(24,0,131),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,9),(2,18,19),(7,80,119),(18,11,157),(8,308,108),(16,222,170),(19,133,333),(14,18,14),(3,82,106),(4,9,28),(9,306,236),(10,153,88),(20,250,106),(21,12,215),(11,126,238),(12,50,177),(17,130,252),(22,215,270),(23,189,116),(24,0,132),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,9),(2,14,28),(7,113,28),(18,273,145),(8,249,47),(16,104,36),(19,220,86),(13,64,60),(3,19,45),(4,5,35),(9,253,177),(10,165,103),(20,175,17),(21,308,168),(11,257,54),(12,299,97),(17,148,273),(22,28,91),(23,214,150),(24,0,133),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,32,4),(7,79,89),(18,125,43),(8,95,245),(16,138,77),(19,334,203),(15,44,47),(5,20,47),(6,27,55),(9,134,82),(10,10,265),(20,303,186),(21,100,297),(11,329,154),(12,178,326),(17,153,282),(22,133,216),(23,106,46),(24,0,134),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,15,1),(7,90,132),(18,90,14),(8,207,42),(16,285,224),(19,148,12),(14,11,20),(3,212,60),(4,122,235),(9,131,80),(10,278,219),(20,35,258),(21,154,15),(11,284,119),(12,40,207),(17,297,111),(22,279,17),(23,60,328),(24,0,135),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,9),(2,23,16),(7,51,125),(18,144,77),(8,227,67),(16,70,18),(19,89,294),(15,11,13),(5,31,61),(6,52,17),(9,261,204),(10,35,294),(20,185,38),(21,292,165),(11,198,42),(12,176,2),(17,114,246),(22,237,318),(23,236,177),(24,0,136),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,6,13),(7,59,36),(18,109,47),(8,12,185),(16,215,179),(19,229,110),(14,55,63),(3,234,119),(4,212,96),(9,258,202),(10,306,247),(20,255,118),(21,13,222),(11,161,328),(12,36,212),(17,258,71),(22,40,125),(23,192,124),(24,0,137),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,2,22),(7,91,75),(18,92,31),(8,275,121),(16,94,43),(19,323,187),(13,135,143),(3,181,70),(4,210,102),(9,201,151),(10,5,270),(20,184,36),(21,312,178),(11,291,140),(12,288,130),(17,279,92),(22,197,282),(23,218,158),(24,0,138),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,2,22),(7,108,75),(18,159,149),(8,222,112),(16,180,135),(19,87,298),(13,161,15),(3,27,3),(4,40,19),(9,104,63),(10,213,169),(20,257,128),(21,46,255),(11,276,160),(12,172,45),(17,248,61),(22,229,333),(23,260,206),(24,0,139),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,9),(2,11,10),(7,26,42),(18,249,238),(8,257,149),(16,59,27),(19,183,65),(15,39,50),(5,71,66),(6,41,33),(9,210,169),(10,179,140),(20,197,55),(21,298,173),(11,239,128),(12,160,38),(17,245,57),(22,63,177),(23,239,186),(24,0,140),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,27,7),(7,37,83),(18,199,202),(8,44,262),(16,209,185),(19,336,216),(14,5,23),(3,135,139),(4,159,162),(9,207,167),(10,131,101),(20,266,136),(21,17,231),(11,192,91),(12,27,252),(17,67,221),(22,207,317),(23,195,129),(24,0,141),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,9),(2,23,16),(7,69,125),(18,177,186),(8,292,195),(16,82,49),(19,93,307),(13,48,70),(3,78,89),(4,156,172),(9,153,114),(10,142,109),(20,194,54),(21,316,192),(11,331,223),(12,277,173),(17,87,238),(22,22,137),(23,220,165),(24,0,142),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,9),(2,12,16),(7,100,11),(18,279,139),(8,97,100),(16,89,306),(19,206,168),(14,76,30),(3,143,149),(4,166,174),(9,113,23),(10,116,17),(20,48,336),(21,67,24),(11,98,99),(12,142,144),(17,125,69),(22,319,154),(23,233,217),(24,0,143),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,8,25),(7,130,53),(18,264,127),(8,31,37),(16,275,182),(19,297,257),(13,4,80),(3,85,100),(4,161,182),(9,66,284),(10,126,26),(20,308,276),(21,16,325),(11,227,232),(12,59,68),(17,146,90),(22,135,309),(23,259,241),(24,0,144),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,6,13),(7,59,36),(18,130,47),(8,41,75),(16,95,2),(19,330,299),(13,139,61),(3,158,250),(4,74,177),(9,72,296),(10,51,275),(20,260,230),(21,304,270),(11,236,282),(12,168,211),(17,264,224),(22,304,155),(23,296,286),(24,0,145),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,8,25),(7,17,53),(18,56,253),(8,302,25),(16,39,264),(19,60,21),(13,31,109),(3,200,34),(4,249,90),(9,287,191),(10,27,246),(20,49,6),(21,94,60),(11,206,255),(12,272,315),(17,112,58),(22,171,19),(23,310,294),(24,0,146),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,27,7),(7,37,83),(18,230,202),(8,64,161),(16,83,10),(19,101,69),(13,55,144),(3,48,6),(4,25,244),(9,28,267),(10,192,118),(20,267,245),(21,309,275),(11,274,44),(12,153,250),(17,73,23),(22,127,2),(23,298,289),(24,0,147),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,30,25),(7,85,71),(18,171,155),(8,8,106),(16,143,62),(19,327,304),(14,26,78),(3,164,124),(4,227,192),(9,223,145),(10,69,310),(20,213,183),(21,205,175),(11,289,62),(12,118,213),(17,108,62),(22,213,87),(23,107,91),(24,0,148),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,5,7),(7,46,65),(18,236,217),(8,39,136),(16,232,173),(19,264,232),(15,17,62),(5,15,8),(6,12,73),(9,33,278),(10,137,70),(20,323,300),(21,10,326),(11,209,314),(12,248,12),(17,243,213),(22,173,51),(23,292,280),(24,0,149),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,21,4),(7,15,106),(18,244,231),(8,263,38),(16,41,282),(19,266,233),(13,160,93),(3,73,46),(4,86,62),(9,206,128),(10,8,242),(20,52,24),(21,112,83),(11,301,77),(12,37,141),(17,162,121),(22,196,73),(23,278,262),(24,0,150),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,21,4),(7,55,106),(18,187,178),(8,153,250),(16,73,3),(19,77,58),(14,66,34),(3,194,183),(4,61,52),(9,30,276),(10,98,24),(20,68,34),(21,73,49),(11,167,270),(12,116,224),(17,63,17),(22,310,199),(23,237,227),(24,0,151),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,15,1),(7,13,132),(18,51,93),(8,85,229),(16,75,19),(19,199,174),(13,125,71),(3,214,25),(4,231,55),(9,291,232),(10,25,285),(20,269,254),(21,313,284),(11,315,129),(12,134,282),(17,217,185),(22,298,200),(23,301,293),(24,0,152),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,17,13),(7,105,16),(18,254,21),(8,35,181),(16,25,280),(19,262,238),(13,11,127),(3,244,76),(4,140,229),(9,186,126),(10,9,261),(20,70,45),(21,101,78),(11,286,108),(12,245,55),(17,46,8),(22,166,64),(23,315,305),(24,0,153),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,9),(2,9,31),(7,32,22),(18,17,76),(8,175,320),(16,64,11),(19,175,161),(14,19,83),(3,95,203),(4,16,123),(9,294,240),(10,238,185),(20,76,51),(21,76,57),(11,199,32),(12,103,261),(17,208,177),(22,140,48),(23,240,232),(24,0,154),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,5,7),(7,63,65),(18,276,61),(8,105,264),(16,252,196),(19,271,248),(13,66,16),(3,26,151),(4,13,131),(9,244,182),(10,248,200),(20,331,313),(21,27,6),(11,6,169),(12,18,182),(17,225,202),(22,299,211),(23,270,258),(24,0,155),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,9),(2,23,16),(7,31,125),(18,129,237),(8,279,145),(16,287,239),(19,54,37),(15,45,30),(5,24,1),(6,28,8),(9,125,85),(10,87,45),(20,154,137),(21,155,144),(11,86,271),(12,225,80),(17,228,209),(22,61,327),(23,169,163),(24,0,156),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,5,7),(7,81,65),(18,72,173),(8,60,256),(16,16,290),(19,33,13),(13,85,54),(3,150,98),(4,91,45),(9,136,99),(10,145,105),(20,80,61),(21,104,86),(11,324,190),(12,232,98),(17,195,172),(22,325,257),(23,320,312),(24,0,157),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,6,13),(7,41,36),(18,95,197),(8,62,259),(16,124,79),(19,195,176),(14,12,87),(3,217,165),(4,129,70),(9,120,84),(10,43,6),(20,233,215),(21,210,198),(11,39,233),(12,87,284),(17,39,10),(22,203,134),(23,111,104),(24,0,158),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,30,25),(7,104,71),(18,156,277),(8,304,189),(16,28,305),(19,136,125),(13,140,104),(3,126,90),(4,241,200),(9,107,69),(10,295,251),(20,73,58),(21,119,103),(11,51,250),(12,11,220),(17,101,76),(22,187,120),(23,287,277),(24,0,159),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,26,1),(7,43,112),(18,96,221),(8,131,9),(16,243,204),(19,39,19),(13,136,103),(3,189,170),(4,216,196),(9,190,155),(10,84,48),(20,335,324),(21,33,14),(11,52,259),(12,4,221),(17,15,327),(22,121,62),(23,274,265),(24,0,160),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_5 : checkRows orbitTable [2166908, 2167830, 2168070, 2168124, 2170014, 2170590, 2178248, 2179464, 2180040] [
  [(0,0,0),(0,0,1),(1,0,9),(2,11,10),(7,8,42),(18,229,115),(8,295,212),(16,277,249),(19,153,141),(15,9,74),(5,63,6),(6,15,30),(9,81,57),(10,229,208),(20,168,153),(21,159,151),(11,123,33),(12,209,119),(17,21,1),(22,230,183),(23,172,168),(24,0,161),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,24,22),(7,103,96),(18,247,136),(8,143,58),(16,58,34),(19,70,62),(13,105,84),(3,259,68),(4,132,193),(9,193,165),(10,7,293),(20,285,275),(21,319,305),(11,61,304),(12,111,28),(17,154,141),(22,286,242),(23,309,303),(24,0,162),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,26,1),(7,61,112),(18,163,65),(8,79,1),(16,9,300),(19,135,128),(13,163,134),(3,39,112),(4,46,113),(9,93,67),(10,296,274),(20,87,78),(21,108,96),(11,29,280),(12,217,131),(17,315,303),(22,157,112),(23,324,317),(24,0,163),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,27,7),(7,18,83),(18,181,89),(8,83,3),(16,118,86),(19,305,292),(14,50,40),(3,111,182),(4,71,138),(9,77,55),(10,187,158),(20,241,232),(21,213,204),(11,78,325),(12,74,321),(17,189,174),(22,31,326),(23,113,110),(24,0,164),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,9),(2,18,19),(7,118,119),(18,205,118),(8,219,160),(16,47,29),(19,57,48),(14,6,89),(3,146,233),(4,168,1),(9,194,170),(10,217,193),(20,98,86),(21,80,75),(11,279,201),(12,71,331),(17,145,136),(22,131,94),(23,247,242),(24,0,165),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,9),(2,14,28),(7,19,28),(18,183,108),(8,163,87),(16,229,212),(19,139,132),(13,51,32),(3,86,187),(4,165,10),(9,141,117),(10,225,210),(20,10,337),(21,35,25),(11,88,17),(12,318,259),(17,167,155),(22,288,251),(23,276,272),(24,0,166),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,9),(2,23,16),(7,87,125),(18,69,34),(8,140,114),(16,202,195),(19,3,2),(15,5,2),(5,45,32),(6,25,7),(9,152,139),(10,95,86),(20,21,15),(21,21,19),(11,31,2),(12,192,164),(17,131,124),(22,159,142),(23,302,300),(24,0,167),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,6,13),(7,98,36),(18,28,5),(8,248,226),(16,40,35),(19,157,154),(14,46,44),(3,33,249),(4,118,67),(9,146,137),(10,52,42),(20,107,104),(21,85,82),(11,317,295),(12,51,33),(17,276,272),(22,300,287),(23,251,249),(24,0,168),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,2,22),(7,129,75),(18,12,270),(8,183,170),(16,221,218),(19,236,234),(13,117,115),(3,239,210),(4,115,77),(9,96,91),(10,66,60),(20,18,14),(21,41,38),(11,125,112),(12,303,287),(17,293,290),(22,116,105),(23,283,279),(24,0,169),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (forall_append (checkRows_sound orbitTable_ok rowChunk_4) (checkRows_sound orbitTable_ok rowChunk_5)))))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 :=
  A249609OrbitProof.all_rows
