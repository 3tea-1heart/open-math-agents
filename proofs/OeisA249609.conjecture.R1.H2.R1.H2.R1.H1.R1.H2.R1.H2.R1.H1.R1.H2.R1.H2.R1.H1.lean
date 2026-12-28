import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- Binary long-division shared-orbit parity certificate for column 22 (108 rows, 21 orbits). -/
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
private def orb2 : Orbit := (10082827755, 4709081441, [
  (6935,6057536608,1), (7560,5625702146,0), (14495,5140915903,1), (15120,6542322851,1), (22055,4224295198,0), (22680,7458943556,0), 
  (29615,3307674493,1), (30240,8375564261,1), (37175,2391053788,1), (37800,9292184966,1), (44735,1474433083,0), (45360,125977916,0), 
  (52295,557812378,0), (52920,1042598621,1), (59855,9724019428,1), (60480,1959219326,0), (67415,8807398723,1), (68040,2875840031,0), 
  (74975,7890778018,1), (75600,3792460736,0), (82535,6974157313,0), (83160,4709081441,0)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (1058696914275, 153956195009, [
  (22680,16463089259,0), (45360,937666897784,0), (68040,800173792034,1), (113400,525187580534,1), (143015,309679844737,1), (158760,250201369034,1), 
  (204120,1033912071809,0), (272160,621432754559,0), (294840,483939648809,1), (301775,213434670712,0), (317520,346446543059,0), (340200,208953437309,1), 
  (362880,71460331559,1), (385560,992664140084,0), (430920,717677928584,1), (460535,117189496687,1), (476280,442691717084,1), (498960,305198611334,0), 
  (521640,167705505584,0), (544320,30212399834,0), (567000,951416208359,0), (589680,813923102609,1), (612360,676429996859,0), (619295,20944322662,1), 
  (635040,538936891109,0), (657720,401443785359,1), (680400,263950679609,0), (725760,1047661382384,1), (748440,910168276634,1), (771120,772675170884,0), 
  (778055,983396062912,0), (793800,635182065134,1), (816480,497688959384,0), (839160,360195853634,0), (884520,85209642134,1), (907200,1006413450659,1), 
  (929880,868920344909,1), (936815,887150888887,0), (952560,731427239159,0), (1043280,181454816159,0), (1065960,43961710409,1), (1088640,965165518934,1), 
  (1095575,790905714862,0), (1111320,827672413184,0), (1134000,690179307434,0), (1156680,552686201684,0), (1179360,415193095934,1), (1202040,277699990184,0), 
  (1224720,140206884434,0), (1247400,2713778684,1), (1254335,694660540837,0), (1270080,923917587209,0), (1292760,786424481459,0), (1315440,648931375709,0), 
  (1338120,511438269959,0), (1360800,373945164209,1), (1383480,236452058459,1), (1406160,98958952709,0), (1413095,598415366812,0), (1428840,1020162761234,0), 
  (1451520,882669655484,1), (1474200,745176549734,1), (1496880,607683443984,1), (1519560,470190338234,1), (1542240,332697232484,0), (1564920,195204126734,0), 
  (1571855,502170192787,1), (1587600,57711020984,1), (1610280,978914829509,0), (1632960,841421723759,1), (1678320,566435512259,1), (1701000,428942406509,0), 
  (1730615,405925018762,1), (1746360,153956195009,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (1077858849375, 982666543699, [
  (290435,863081999357,1), (800735,286357524107,0), (850500,1019994988699,1), (2551500,16793029324,0), (3402000,54121474324,1), (3862535,59587220732,0), 
  (5103000,128778364324,0), (5953500,166106809324,0), (6924335,910675766732,0), (7944935,835085665607,0), (8455235,258361190357,0), (8965535,759495564482,1), 
  (10206000,352749034324,0), (11006735,608315362232,0), (12757500,464734369324,1), (16109735,230364856607,0), (16159500,614048149324,0), (16620035,731499230732,1), 
  (17860500,688705039324,1), (18150935,79184654357,1), (20192135,1005863301482,0), (20412000,800690374324,0), (21262500,838018819324,0), (23764235,202368522857,1), 
  (23814000,950004154324,1), (24274535,703502896982,0), (26315735,552322694732,1), (27846635,977866967732,0), (28066500,58787529949,1), (28867235,902276866607,0), 
  (31468500,208101309949,1), (32439335,98782087982,0), (33169500,282758199949,0), (35721000,394743534949,1), (36521735,874280532857,1), (36571500,432071979949,0), 
  (39123000,544057314949,1), (41114435,1073054502482,1), (41624735,496330027232,0), (42135035,997464401357,1), (43375500,730699539949,0), (44176235,846284199107,1), 
  (44226000,768027984949,1), (44686535,269559723857,1), (45707135,193969622732,1), (46777500,880013319949,0), (47748335,42789420482,0), (48478500,954670209949,1), 
  (48768935,1045058168732,1), (50299835,392743592357,0), (51880500,26125140574,0), (53581500,100782030574,0), (54432000,138110475574,1), (55913135,515927460857,0), 
  (56133000,212767365574,1), (56983500,250095810574,1), (57444035,941471733857,1), (58684500,324752700574,0), (58974935,289157157482,1), (59535000,362081145574,0), 
  (59995535,213567056357,1), (61236000,436738035574,0), (62036735,62386854107,0), (62547035,563521228232,1), (64638000,586051815574,0), (66119135,837885298982,0), 
  (66339000,660708705574,0), (66629435,261160823732,1), (67189500,698037150574,0), (67650035,185570722607,1), (69741000,810022485574,1), (70711835,1036659268607,0), 
  (72292500,922007820574,1), (73773635,809888965232,1), (73993500,996664710574,1), (74844000,1033993155574,1), (75304535,157574388857,0), (76545000,30791196199,0), 
  (76835435,583118661857,0), (77395500,68119641199,0), (77856035,507528560732,0), (79096500,142776531199,1), (85050000,404075646199,0), (85510535,479532226982,0), 
  (87041435,905076499982,0), (87601500,516060981199,0), (88062035,829486398857,1), (88572335,252761923607,0), (89082635,753896297732,0), (89302500,590717871199,1), 
  (92704500,740031651199,1), (94405500,814688541199,1), (95256000,852016986199,0), (95716535,801490065107,1), (99798935,499129660607,1), (100359000,1075987656199,1), 
  (100819535,423539559482,1), (102060000,72785696824,0), (103881335,196769256107,1), (104901935,121179154982,1), (106432835,546723427982,0), (106943135,1047857802107,0), 
  (107163000,296756366824,0), (108013500,334084811824,0), (109714500,408741701824,1), (112046135,669907296482,1), (112266000,520727036824,1), (112556435,93182821232,0), 
  (113116500,558055481824,0), (113577035,17592720107,1), (115668000,670040816824,1), (117659435,793091164982,0), (118219500,782026151824,0), (118680035,717501063857,1), 
  (119700635,641910962732,0), (119920500,856683041824,0), (120210935,65186487482,1), (120771000,894011486824,0), (121231535,1067455235732,1), (123783035,339550558232,1), 
  (124293335,840684932357,1), (125023500,2794862449,0), (125313935,765094831232,0), (125824235,188370355982,1), (125874000,40123307449,0), (128375735,538324527857,0), 
  (128425500,152108642449,0), (128886035,1039458901982,1), (130977000,264093977449,1), (132678000,338750867449,0), (132968435,737098497482,0), (135009635,585918295232,1), 
  (135229500,450736202449,0), (135519935,9193819982,1), (136080000,488064647449,1), (136540535,1011462568232,0), (137561135,935872467107,1), (138071435,359147991857,0), 
  (138631500,600049982449,0), (140622935,709102163732,0), (141183000,712035317449,1), (142884000,786692207449,0), (143734500,824020652449,1), (145435500,898677542449,0), 
  (146236235,832286032232,0), (146286000,936005987449,1), (147987000,1010662877449,1), (148277435,681105829982,1), (149298035,605515728857,1), (152870135,879879799607,0), 
  (153090000,156774698074,0), (153890735,804289698482,1), (153940500,194103143074,0), (155641500,268760033074,1), (155931935,653109496232,1), (158483435,1003063668107,0), 
  (159043500,418073813074,0), (160744500,492730703074,0), (161545235,776293364732,0), (161595000,530059148074,1), (163296000,604716038074,1), (164146500,642044483074,1), 
  (166698000,754029818074,0), (167158535,899477233232,0), (168689435,247162656857,0), (170730635,95982454607,0), (171240935,597116828732,0), (171751235,20392353482,1), 
  (171801000,978000488074,0), (173502000,1052657378074,0), (174352500,12126973699,1), (178895435,569120494982,0), (179405735,1070254869107,1), (181156500,310754533699,1), 
  (181446935,919074666857,1), (183708000,422739868699,1), (183998435,191169989357,1), (184558500,460068313699,0), (185529335,616714262357,0), (188591135,389943958982,0), 
  (189661500,684038983699,0), (192213000,796024318699,0), (194714735,1014262201607,1), (195735335,938672100482,1), (196465500,982666543699,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1077858849375, 354846155933, [
  (1311035,976914596719,0), (2816100,343855002683,1), (4252500,490161769058,0), (5443200,398707078808,0), (5707800,737670097433,1), (5953500,975431554058,0), 
  (6048000,403580514683,1), (7188935,121263685219,1), (7238700,312125824433,1), (7359035,380696377969,0), (8334900,792522173558,1), (8379635,859433685094,0), 
  (8939700,797395609433,1), (11321100,614486228933,0), (11611535,399360600469,1), (13218035,813602649844,1), (13388135,1073035342594,0), (14288400,335248722308,0), 
  (16764300,658347151808,1), (17054735,78335973469,0), (17640635,13840715719,1), (17860500,60884651558,0), (19436135,476817123844,1), (21042635,891059173219,0), 
  (21212735,72633016594,1), (22283100,29155473308,0), (22838135,276176731969,1), (24028835,1014346731844,0), (24879335,155792496844,1), (28236600,649740871433,0), 
  (29181600,320524724558,1), (30107700,967965865058,1), (31222800,471704926808,0), (32148900,41287217933,1), (32413500,380250236558,1), (33289835,168753762469,1), 
  (35255435,891162863344,1), (35721000,844781996558,0), (36836100,348521058308,1), (37032035,486978756094,0), (38487335,431089778719,0), (39557700,909380944433,0), 
  (41284535,505642978594,1), (42135035,724947592969,0), (43080035,968619386719,1), (43129800,635016873683,0), (44055900,204599164808,0), (44660700,209472600683,1), 
  (44856635,564435279469,0), (45171000,786197075933,1), (46097100,355779367058,1), (46311935,508546302094,1), (47502635,168857452594,1), (48088535,104362194844,0), 
  (48478500,172869986558,0), (49083300,177743422433,0), (49593600,754467897683,1), (49884035,567338602969,1), (50904635,1046075910094,0), (54306635,845435518219,0), 
  (55157135,1064740132594,1), (56133000,200866320308,1), (59119200,22830375683,1), (59705100,1004361098933,1), (61961135,663459348844,1), (62811635,882763963219,0), 
  (62937000,1064086610933,1), (64127700,972631920683,1), (65608835,957317163094,1), (67113900,794595976058,0), (68644800,369051703058,1), (70636235,960220486594,1), 
  (70976435,401227022719,1), (71026200,186142322558,1), (74208335,1019012787469,0), (74258100,245867834558,1), (74964335,136091373094,1), (75058835,160458552469,0), 
  (75694500,392174600933,1), (76885200,300719910683,0), (77005535,15707137969,0), (77565600,710399594558,1), (77856035,235011752344,0), (78680700,214138656308,0), 
  (81062100,31229275808,0), (81988200,678670416308,1), (83053535,497347768594,0), (83783700,592089161933,0), (84830135,93163661344,1), (85220100,738395928308,0), 
  (85434935,895828918969,1), (85900500,70216762808,0), (86455535,296707376719,1), (86505300,75090198683,0), (86625635,556140069469,0), (87211535,491644811719,0), 
  (88062035,710949426094,1), (88206300,560359983683,0), (88886700,970039667558,0), (89082635,111827883844,0), (90613535,291004419844,1), (92118600,1029765179558,1), 
  (92484635,989046341344,1), (93555000,98213096558,1), (94280135,374163900094,0), (94745700,6758406308,0), (95936400,993162565433,0), (97682135,173523508219,0), 
  (98438135,368460943219,0), (98532635,392828122594,1), (99848700,384708911933,0), (100309235,1066502864719,0), (101329835,467381322469,1), (101549700,869978696933,1), 
  (101644200,298127657558,1), (102834900,206672967308,1), (102860735,646557858469,1), (103881335,47436316219,0), (105676835,510412724344,0), (106357235,470284645969,0), 
  (107163000,746794828433,0), (108693900,321250555433,1), (110685335,724014381844,1), (110779835,748381561219,1), (112606200,790655751308,1), (112870800,51759920558,0), 
  (113116500,289521377183,1), (113577035,822934761094,0), (116128535,402989754844,0), (118484100,1006434901433,1), (118604435,825838084594,0), (119410200,576017192558,1), 
  (119530535,202349362969,0), (120525300,79756254308,0), (121326035,665325771094,0), (121451400,727197394808,0), (122176535,884630385469,1), (122932535,1708971094,0), 
  (123953135,480446278219,0), (124557935,205252686469,0), (124803635,699750892594,0), (130977000,1073418722183,0), (131437535,39037416094,0), (132432300,243068201183,0), 
  (132628235,777207415969,1), (132678000,480829657808,0), (133963200,895382777558,0), (134253635,980751131344,1), (135664200,302793713183,0), (136030235,576567024094,0), 
  (136344600,712473397058,0), (136805135,560806125094,1), (138411635,975048174469,1), (138581735,156622017844,0), (139576500,772198909058,0), (139602335,635359324969,0), 
  (140452835,854663939344,1), (141397835,20476883719,0), (142884000,158871819683,1), (143488800,163745255558,0), (143999100,740469730808,0), (145435500,886776497183,1), 
  (145650335,39141106219,1), (146500835,258445720594,1), (146626200,795321806933,1), (147306600,127142641433,0), (148421700,708740552558,0), (149007600,612412426433,0), 
  (152334000,100286899058,0), (153260100,747728039558,1), (153474935,116597629594,1), (153524700,8832208808,1), (154325435,335902243969,1), (155251535,790272371719,0), 
  (156246300,569692094933,0), (156756600,68557720808,1), (156876935,993816087094,0), (157727435,135261852094,1), (157947300,1054961879933,1), (159138000,963507189683,1), 
  (159383700,123409796933,0), (160278935,793175695219,1), (163926635,9174660094,1), (165722135,472151068219,0), (167158535,626960424844,0), (169880135,466448111344,0), 
  (170100000,378176434058,1), (171385200,792729553808,1), (174132635,485112333844,1), (174302735,744545026594,1), (174522600,346447255808,0), (176998500,669545685308,0), 
  (177244200,907307141933,0), (177508800,168411311183,1), (178189200,578090995058,0), (178385135,503776556344,1), (180180635,966752964469,0), (181156500,298853488433,1), 
  (182127335,822001549969,0), (182221835,846368729344,1), (184653000,697542019058,0), (184773335,426423723094,0), (185238900,601213892933,1), (185623835,645728337469,1), 
  (186209735,581233079719,1), (188225100,423177948308,1), (189195935,704520638344,1), (190632335,859329994969,0), (190852200,478030024433,0), (190946700,984037834433,1), 
  (192137400,892583144183,0), (192597935,503880246469,1), (193448435,723184860844,0), (194374535,99696139219,1), (195104700,613345637558,0), (196465500,354846155933,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 654273122509, [
  (888300,144221397634,0), (2331635,114810806687,1), (3012035,955634030312,1), (3912300,769991302009,1), (5140800,316865455759,0), (5310900,884257819759,0), 
  (5821200,430717213009,1), (7692300,204880120759,0), (8152835,721605418187,1), (8675100,489094753384,1), (10243800,92894785759,0), (10666535,983630364062,0), 
  (11857235,29888594312,0), (12417300,37420568884,0), (12455100,1001842421509,0), (13047935,154005673937,1), (13766135,382849779812,1), (15479100,549753476509,1), 
  (15807335,749601751937,1), (16960235,407839099937,0), (17690400,380842262884,0), (17860500,948234626884,1), (18578700,948649387384,0), (18661235,893108884937,1), 
  (18748800,438182902009,1), (19561500,155005170634,1), (21432600,1007026927759,0), (23814000,327649228759,0), (24274535,554353246562,1), (25805435,559952513312,1), 
  (27714335,912913698812,1), (28066500,500293286884,0), (29245235,918512965562,1), (29635200,104093319259,0), (29717735,813785939312,1), (30228035,97079795312,1), 
  (30315600,217945076509,1), (30946235,325923901187,1), (31128300,1012626194509,0), (31626635,88888275437,1), (32526900,49033862884,1), (34398000,901055620009,0), 
  (34858535,579757327187,1), (34870500,560952010009,1), (36521735,599147380562,1), (38562935,965899352687,0), (38770835,833590753187,1), (39281135,116884609187,1), 
  (39330900,109692586009,1), (41202000,961714343134,1), (43703735,731870740562,0), (47616035,985704166562,0), (48088535,880977140312,1), (48806735,31962396812,1), 
  (49536900,739610095384,1), (49789535,288388075937,0), (51528335,161678743187,0), (52038635,522831448562,0), (53229335,646948528187,0), (53581500,458298786259,1), 
  (53959500,401787668134,1), (54420035,771065607812,1), (58892400,688283483509,0), (59402700,234742876759,0), (59995535,1044289087187,1), (61103700,519372269884,0), 
  (61273800,8905784509,1), (62547035,694334915312,0), (63737735,818451994937,0), (64418135,581416369187,0), (65356200,692016328009,1), (65526300,181549842634,1), 
  (66119135,1066686154187,0), (66339000,976230960634,0), (66667235,815859741812,0), (70371635,124142917937,1), (70591500,71016169384,0), (71442000,752260290634,1), 
  (72160200,752675051134,1), (72280535,477104103437,1), (72790835,838256808812,0), (73471235,601221183062,0), (75014100,811052591509,0), (75694500,924904348759,1), 
  (76495235,146539984937,1), (77905800,755993135134,1), (78075900,245526649759,1), (78964200,813333774259,1), (79935035,505100437187,1), (83216700,985977832384,0), 
  (83507135,877451676062,0), (86108400,930918376009,0), (86228735,1007168022437,0), (86410800,23422402009,0), (87211535,185734852187,0), (87419435,53426252687,0), 
  (87979500,705081283759,0), (91634135,800720983562,1), (92912400,991577099134,0), (93214800,84081125134,1), (94355735,930437329937,1), (94563635,798128730437,0), 
  (94613400,198347642884,1), (95085900,936102882259,0), (95766300,1049954639509,1), (97455335,329656745687,1), (97795535,211138932812,1), (98268035,106411906562,1), 
  (98986235,335256012437,1), (99546300,484843458259,1), (100687235,820525797437,1), (101247300,769472851384,0), (101719800,429369241384,1), (102350435,839915850812,0), 
  (103068635,1068759956687,1), (103118400,543635759134,1), (105499800,942116909509,1), (106180200,1055968666759,0), (107163000,262324450009,0), (107963735,501160212437,0), 
  (108051300,830131574509,0), (108511835,250333800062,1), (112216235,636475825562,1), (113286600,209131415884,0), (113577035,162404574062,0), (113796900,833449658509,0), 
  (114685200,323397933634,1), (114855300,890790297634,0), (116556300,97560841384,1), (117829535,297720187187,1), (118937700,496041991759,1), (119020235,421837266812,1), 
  (119107800,1063434355759,1), (119530535,782989972187,0), (120929135,774798452312,1), (121911935,1031224131437,1), (122472000,668271289384,0), (122970335,63691575062,1), 
  (124161035,187808654687,0), (126554400,273522983509,1), (127865435,573950680187,0), (128583635,802794786062,1), (128633400,501641258509,1), (130504500,275804166259,0), 
  (130977000,1013559405634,1), (131305235,932511132437,1), (131437535,946301919062,0), (134877335,227003521937,1), (135860135,483429201062,0), (136408235,232602788687,0), 
  (136918535,593755494062,1), (138291300,620677522009,1), (139009500,621092282509,1), (140830835,847588920062,0), (141341135,130882776062,1), (141390900,1019573432884,1), 
  (141813635,26155749812,1), (143262000,793736340634,1), (143684735,991096053062,1), (145725935,279989175812,1), (146796300,965965638259,0), (148667400,740128546009,0), 
  (149298035,652340414687,1), (150866735,45960563687,0), (151559100,685069089634,0), (153127800,288869122009,1), (157632935,443301122687,0), (158861435,1033297933937,1), 
  (159081300,746142573259,0), (159674135,810053094812,0), (159761700,859994330509,0), (160392335,1038897200687,1), (162055535,1058287254062,0), (162445500,350979506884,1), 
  (162773735,209272510562,1), (164316600,125142414634,1), (165885300,806801296384,0), (166005635,700141562312,1), (166698000,523623565009,1), (167378400,637475322259,1), 
  (169710035,8424738437,1), (170428235,237268844312,1), (170950500,696267623134,1), (172809635,485503003562,1), (173199600,413919412759,0), (173282135,380775977312,0), 
  (174012300,130741681384,0), (175070700,188082320509,0), (175531235,615219349937,1), (176514035,871645029062,0), (177704735,995762108687,0), (177754500,756926346259,0), 
  (178252835,744935696312,0), (178434900,870778103509,1), (179323200,360726378634,0), (179953835,152346631937,0), (180135900,77548647259,1), (180634235,993169855562,1), 
  (182214900,305666922259,1), (182517300,476029797634,0), (183866135,406180057937,1), (184388400,250192705384,0), (185068800,364044462634,1), (188811000,990229127509,0), 
  (189271535,199733019062,0), (190462235,323850098687,1), (191022300,821317913884,1), (191142635,86814472937,1), (191872800,424703185759,1), (192591000,425117946259,0), 
  (193391735,321257845562,1), (194084100,255791972134,1), (194582435,445374925187,1), (194972400,823599096634,0), (195565235,701800604312,1), (196465500,654273122509,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (3233576548125, 707099733061, [
  (290435,1493845229573,0), (7831535,1959828651323,1), (10716300,3176376369811,1), (12424235,3118876868573,0), (13047935,1479847062698,1), (14288400,2921609732686,0), 
  (17860500,2666843095561,0), (18037535,1301914808198,1), (19171535,3025244685698,1), (24210900,58206930811,0), (24274535,1079499490073,0), (27783000,3037016841811,1), 
  (29377535,2367330842573,0), (31305335,1416699776573,0), (31355100,2782250204686,1), (32148900,1647776547061,1), (36408335,2704531129073,0), (37428935,2962097399573,1), 
  (37542335,1194284458448,1), (38499300,2272716930436,0), (42071400,2017950293311,0), (42135035,2353332675698,0), (42645335,2482115810948,0), (45083435,1660267880198,1), 
  (45643500,1763183656186,1), (50009400,373943361436,1), (53581500,119176724311,1), (64297800,2588453361061,0), (70648200,3213393744436,0), (71108735,1761054681698,0), 
  (71732435,122024875823,0), (77856035,1667422498823,1), (84886835,2004622785323,1), (84936600,2194327195936,1), (91123835,1782207467198,1), (95092835,1346708942198,1), 
  (95652900,1430027284561,0), (95716535,2941255684448,0), (96446700,295553626936,0), (98664935,2248190888948,1), (103767935,302445693323,1), (106369200,665727373186,0), 
  (107163000,2764830263686,0), (111535835,466379780948,1), (113513400,156194098936,1), (114307200,2255296989436,1), (114484235,3006891533573,0), (117149135,1882994268698,1), 
  (117879300,2000530352311,0), (119587235,1061146337948,0), (120210935,2655693080198,1), (120657600,2880237372811,0), (121451400,1745763715186,0), (124690235,2348977690448,0), 
  (125200535,2477760825698,1), (134946000,1861170824311,1), (135739800,726697166686,0), (136540535,309600311948,0), (138518100,1606404187186,0), (141643535,1597431664448,0), 
  (143571335,646800598448,1), (148674335,1934631950948,1), (149808335,424385280323,1), (157349435,890368702073,1), (159504035,2871264850073,0), (159950700,77804364436,1), 
  (160744500,2176907254936,0), (165117335,1054302789698,1), (167045135,103671723698,0), (167094900,2801847638311,0), (168065735,361237994198,0), (170730635,2470917277448,1), 
  (173168735,1649069346698,1), (173792435,10039540823,0), (177761435,2808117563948,0), (184955400,1528014452686,1), (185749200,393540795061,1), (195225035,2185354673198,1), 
  (196465500,2862817431811,1), (199243800,508947904186,1), (202815900,254181267061,0), (202879535,883525153823,1), (207358835,576809764073,1), (209960100,2978224540936,0), 
  (210753900,1843750883311,0), (213532200,2723457903811,0), (218698835,1642225798448,0), (220626635,691594732448,1), (221470200,1079450971936,1), (224312135,3058840286198,0), 
  (228614400,569917697686,0), (231342935,162464024573,1), (231853235,291247159823,1), (232186500,315151060561,0), (232476935,1885793902073,0), (242172635,1099096923698,0), 
  (246474900,2529661060186,1), (250734335,1822646615948,1), (255327035,2981694833198,0), (256461035,1471448162573,0), (257191200,1765361148811,0), (264335400,1255827874561,0), 
  (267113700,2135534895061,0), (267907500,1001061237436,0), (271770035,2101365671948,1), (274257900,1626001620811,0), (278623800,236761326061,1), (282195900,3215571237061,0), 
  (285434735,879170168573,0), (285768000,2960804599936,1), (292118400,352168435186,0), (295690500,97401798061,0), (296484300,2196504688561,0), (299262600,3076211709061,0), 
  (302834700,2821445071936,0), (306406800,2566678434811,0), (309418835,464824429073,0), (309978900,2311911797686,1), (310042535,2059371171323,1), (310772700,1177438140061,1), 
  (320695200,1547611886311,0), (325861835,2818071815948,0), (338505935,1338310042073,0), (338555700,273778700686,1), (339349500,2372881591186,1), (346273835,1502244129698,0), 
  (353637900,1353815042686,0), (356876735,2740926362948,0), (362490035,923964302573,0), (364354200,589515131311,0), (367132500,1469222151811,0), (367593035,2211795655073,0), 
  (368103335,2340578790323,0), (373206335,394833594698,1), (375070500,3058791768061,1), (378309335,1682664947198,0), (381371135,2455363758698,1), (381420900,450155603311,0), 
  (384546335,1460249629073,0), (389358900,2039725219561,1), (391066835,1668666780323,1), (392931000,1784958582436,1), (397190435,3214064403323,0), (399281400,2409898965811,0), 
  (402853500,2155132328686,0), (406425600,1900365691561,0), (408020135,917120754323,0), (409997700,1645599054436,1), (410458235,95272823573,1), (410791500,511125396811,1), 
  (415561235,1383104176073,1), (417141900,1136065780186,0), (417935700,1592122561,1), (420714000,881299143061,0), (421174535,2799718663823,1), (424286100,626532505936,0), 
  (426787835,982756603448,0), (427858200,371765868811,1), (428652000,2470868759311,0), (428942435,2963652751448,1), (435796200,1961335485061,0), (439368300,1706568847936,1), 
  (442146600,2586275868436,0), (442940400,1451802210811,0), (444648335,2256589789073,0), (445718700,2331509231311,0), (450771935,568410863948,0), (453436835,2678090147198,0), 
  (456498635,217212410573,0), (461601635,1505043763073,1), (466194335,2664091980323,0), (469142735,1971027184823,1), (470723400,548142771436,0), (472317935,975913055198,1), 
  (477867600,38609497186,0), (478661400,2137712387686,1), (482233500,1882945750561,0), (482523935,317999212073,1), (484451735,2600944694198,1), (496302035,561567315698,1), 
  (496521900,863879202061,0), (498229835,2844512797823,1), (506508035,3137230020698,1), (507238200,99579290686,0), (514382400,2823622564561,1), (517954500,2568855927436,0), 
  (519775835,18438440948,0), (524304900,3193796310811,0), (524878835,1306269793448,1), (525899435,1563836063948,0), (527316935,484421862698,0), (531449100,2684263036561,0), 
  (535021200,2429496399436,1), (543136235,1243122507323,0), (543646535,1371905642573,0), (546531300,530722830436,1), (549309600,1410429850936,1), (549883535,1149490324448,1), 
  (560599835,620359616573,0), (565192535,1779407833823,1), (567120335,828776767823,0), (567170100,136596665311,1), (570295535,3067239186323,1), (573243935,2374174390823,1), 
  (580898435,1072344871448,0), (581458500,2351106664936,1), (584073635,77230741823,0), (585030600,2096340027811,1), (588602700,1841573390686,0), (589396500,707099733061,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 1391739158539, [
  (6577200,1895051025289,0), (9589235,137476267727,0), (10716300,2156039069914,0), (12757500,1531720827289,1), (13161335,1391712019727,0), (20702435,1883825352977,1), 
  (27449735,3175078479602,0), (31021835,1195737683477,0), (36684900,1578692453914,0), (41334300,2491995074914,0), (41787900,1634685121414,1), (46437300,2547987742414,0), 
  (47457900,619040347039,0), (52454435,2253999099227,0), (56076300,498033971164,1), (63170735,2783129807102,0), (65772000,3191281277914,1), (66742835,803789010977,0), 
  (67813200,2566963035289,0), (70711835,41666592227,1), (76998600,1374319217539,0), (81648000,2287621838539,0), (82101600,1430311885039,1), (88175435,1862050426727,0), 
  (88225200,2790933705289,1), (88572335,3079268804102,0), (90266400,2166615462664,1), (95716535,2354163759977,1), (95936400,1150970688289,1), (98998200,1831281598414,1), 
  (101039400,1206963355789,1), (102463835,411840338477,1), (104101200,1887274265914,0), (106432835,2883294467852,1), (107616600,1710275222539,0), (110004935,903953671727,0), 
  (110678400,2390586132664,1), (113577035,2158189423727,1), (116752235,2195206798352,0), (117149135,178848627602,1), (119920500,2707566844789,0), (123896435,1470101754227,1), 
  (124293335,2687320131602,1), (125023500,2763559512289,0), (131437535,1962215087477,0), (133641900,2642553136414,0), (134208900,1570915694539,1), (134612735,1999232462102,0), 
  (136703700,89287498414,0), (138184835,19891665977,0), (142153835,2491345795352,0), (145889100,2130220228789,1), (149298035,1766240751227,0), (159617435,1078153081727,0), 
  (163189535,2332388833727,0), (167321700,425243503414,1), (168399000,5920637914,1), (171460800,686231548039,1), (173905835,2861519541602,1), (177874835,2099397122852,0), 
  (183141000,1245536082289,0), (187790400,2158838703289,0), (189264600,2606157902539,0), (191766335,2665545205352,1), (202078800,1022187553039,1), (202879535,1178317742477,1), 
  (206054735,1215335117102,1), (208202400,2382809373289,1), (213198935,490230072977,0), (217167935,2961684202352,0), (220959900,2522791042039,1), (231059435,294255736727,0), 
  (234227700,81510739039,0), (240804900,584822605789,0), (242392500,817814316664,1), (257134500,2057429761039,0), (259636235,627412108352,0), (264845700,417466744039,1), 
  (267907500,1097777654164,0), (268361100,240467700664,1), (270352535,1156542816227,0), (271422900,920778610789,0), (274484700,1601089520914,1), (274541400,3110714050789,1), 
  (275562000,1181766655414,1), (277496735,431437772102,0), (277603200,557448412789,0), (277893635,1648656149477,0), (280665000,1237759322914,0), (281068835,1685673524102,1), 
  (285037835,923551105352,1), (285768000,1293751990414,0), (288609935,2177786857352,0), (289283400,1116752947039,1), (291785135,2214804231977,0), (294953400,101108172664,0), 
  (295357235,235463435852,1), (297448200,1853056524664,1), (298929335,1489699187852,1), (306073535,764594143727,0), (306180000,1517722660414,1), (306470435,1981812521102,1), 
  (309695400,1340723617039,1), (310042535,2471724977,0), (313217735,39489099602,1), (316789835,1293724851602,1), (320361935,2547960603602,0), (320758835,531602432852,0), 
  (322963200,2133019862164,1), (327903035,3040073936852,0), (329143500,1769689664164,1), (332205300,2450000574289,0), (343885500,3009305108539,1), (345763535,2844099600602,1), 
  (353070900,1816661290789,1), (355112100,1192343048164,0), (356082935,2156011931102,1), (356479835,139653760352,0), (358173900,1872653958289,0), (359655035,176671134977,0), 
  (363624035,2648125264352,1), (363843900,857009183914,0), (366799235,2685142638977,0), (367196135,668784468227,0), (372008700,1593312761539,1), (373943435,1960037594852,0), 
  (375070500,2273623671664,1), (380627100,1472306385664,0), (384659735,2489168302727,1), (384766200,1733294430289,1), (385056635,472810131977,0), (387261000,251666234164,1), 
  (392200835,2981281635977,1), (392931000,2469598007914,1), (394972200,1845279765289,0), (398487600,1668280721914,1), (399345035,2256176591852,1), (401095800,3205901585539,0), 
  (406092335,313853170352,0), (406652400,2404584299539,0), (409714200,3084895209664,1), (412776000,531629571664,0), (417205535,2060202255602,1), (417425400,1444932192664,1), 
  (418446000,2749561345414,1), (427524935,1372114586102,0), (427921835,2589332963477,0), (428652000,2861546680414,1), (431097035,2626350338102,0), (431493935,609992167352,0), 
  (435066035,1864227919352,1), (435229200,131281999039,0), (438638135,3118463671352,1), (444924900,2824529305789,0), (449354435,414017831102,1), (450027900,2880521973289,0), 
  (452529635,451035205727,0), (452926535,1668253583102,0), (455697900,1864877198914,0), (462275100,2368189065664,1), (463245935,980165913602,1), (470439900,3104492643289,1), 
  (470787035,1472279246852,0), (477534335,2763532373477,0), (481106435,784191577352,0), (483707700,663212340289,1), (484728300,1967841493039,0), (492219635,2530540662602,1), 
  (496465200,803194009039,0), (499363835,1805435618477,1), (502935935,3059671370477,0), (504176400,2396807540164,0), (505650600,2844126739414,1), (506508035,1080330574352,1), 
  (510753600,2900119406914,1), (513255335,2371583700977,0), (513815400,346853768914,0), (515856600,2956112074414,0), (516877200,1027164679039,1), (517224335,1609461282227,0), 
  (520399535,1646478656852,0), (525042000,1763468256664,0), (527940635,2138591990102,0), (529691400,2676770877664,1), (534687935,196268568602,1), (535815000,803816149789,1), 
  (538260035,1450504320602,1), (538309800,2555764501789,1), (539330400,626817106414,1), (541371600,2498863789,0), (542448900,2816752546414,1), (545404235,725399276477,1), 
  (545510700,263486908414,0), (545801135,1942617653852,0), (552945335,1217512609727,1), (556517435,2471748361727,0), (558778500,1055783153539,0), (559232100,198473200039,1), 
  (559692635,2508765736352,0), (566836835,1783660692227,1), (573520500,2295398597914,0), (573981035,1058555648102,1), (574377935,2275774025477,0), (577950035,296433229352,1), 
  (581125235,333450603977,1), (581231700,655435580914,1), (582252300,1960064733664,0), (584697335,1587686355977,1), (588666335,825563937227,0), (589396500,1391739158539,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (14012165041875, 7848171643709, [
  (460535,4585566870037,1), (1311035,5070836655037,1), (1783535,13124967114412,1), (2343600,1039566965834,0), (3912300,7217320923209,1), (4335035,568611427537,1), 
  (4713035,7011915795037,0), (6036035,1539150997537,0), (6414035,7982455365037,0), (9865800,3820432428209,0), (10288535,3965499922537,0), (10848600,8197296294584,1), 
  (11869200,6814277407334,1), (11989535,4936039492537,1), (12077100,10165334867084,1), (14919035,12835153215037,0), (16329600,13744199531459,0), (17142300,9010123184459,1), 
  (18793535,8818197772537,1), (19644035,9303467557537,0), (21905100,11897478405209,1), (22245300,2095028748209,1), (22963500,4754576764334,1), (23606100,4921725245834,1), 
  (24274535,4160955808162,1), (24796800,12649646571959,0), (25137000,2847196914959,0), (25597535,12700356052537,0), (26365500,4815235487459,0), (27008100,4982383968959,1), 
  (27298535,13670895622537,0), (27726300,7641931985084,0), (28368900,7809080466584,1), (31078535,8043114088162,0), (31770900,7869739189709,0), (31929035,8528383873162,0), 
  (33252035,3055619075662,0), (35891100,10589945928959,1), (36231300,787496271959,0), (39425400,11509262577209,1), (39583535,12895811938162,1), (40434035,13381081723162,1), 
  (40906535,7423047140662,0), (41296500,13644449631209,1), (41757035,7908316925662,1), (42135035,339456251287,1), (42607535,8393586710662,1), (43167600,1767471643334,1), 
  (43458035,8878856495662,0), (46387535,2765805176287,0), (47628000,8697393767459,1), (47930400,4654826864084,1), (48561035,11790475205662,0), (49631400,11691238746584,1), 
  (49789535,4706884316287,0), (50519700,9449561934209,1), (51112535,13246284560662,0), (51502500,13826425800584,1), (51963035,13731554345662,0), (52813535,204659088787,1), 
  (54892535,7618503026287,1), (55622700,2534467497959,0), (55743035,8103772811287,1), (55925100,12504065636459,0), (57444035,9074312381287,1), (57493800,4669654551959,1), 
  (58854600,7496351049584,0), (59617535,4086817368787,1), (60725700,9631538103584,1), (60846035,11015391521287,0), (61028100,5588971200209,1), (62218800,13316892526334,1), 
  (62547035,11985931091287,1), (65488500,12518893324334,1), (66421535,7968975648787,0), (66679200,6234649608584,1), (67650035,885384759412,0), (68122535,8939515218787,1), 
  (68500535,1370654544412,0), (68682600,9228494587709,0), (68890500,12579552047459,0), (68973035,9424785003787,1), (69192900,8536985144084,0), (71442000,9122004829334,1), 
  (75354300,8491154108834,1), (76847400,12176508531584,1), (77856035,6708622179412,0), (78416100,4342097447084,1), (78706535,7193891964412,1), (80880035,2206396951912,1), 
  (81730535,2691666736912,0), (83821500,7396601149334,0), (84660035,10590780459412,1), (85510535,11076050244412,1), (87053400,12358484700959,1), (88534535,6573825016912,0), 
  (88584300,10283956370084,1), (89302500,12943504386209,0), (90235535,7544364586912,0), (94015535,1916583052537,0), (95338535,10455983296912,0), (96238800,13923479757584,1), 
  (97467300,1879353288209,0), (97807500,6089068673084,1), (101379600,1248502567709,1), (101670035,6284011117537,0), (102910500,13186139278709,0), (103212900,9143572375334,0), 
  (104694035,1781785890037,1), (105084000,11278759429334,0), (105544535,2267055675037,0), (106395035,2752325460037,1), (109324535,10651439182537,0), (110175035,11136708967537,0), 
  (111207600,2980646105834,1), (112348535,6149213955037,0), (112436100,4948684678334,1), (113577035,13077788107537,1), (114049535,7119753525037,0), (114307200,7083871732334,0), 
  (114900035,7605023310037,1), (115327800,5700852845084,1), (118680035,1977241775662,0), (119032200,1718944664834,1), (119070000,9971226953084,1), (119372400,5928660049709,0), 
  (121961700,10723395119834,1), (122264100,6680828216459,0), (122604300,10890543601334,0), (123492600,8648866788959,1), (124255535,12942990945037,0), (125193600,1673113629584,1), 
  (125484035,5859400055662,0), (126334535,6344669840662,1), (126807035,386635258162,0), (127367100,13777898822084,1), (128035535,7315209410662,1), (129358535,1842444613162,1), 
  (130209035,2327714398162,1), (130769100,13838557545209,1), (131059535,2812984183162,0), (131437535,9256288550662,1), (132288035,9741558335662,1), (133660800,578560670084,0), 
  (135229500,6756314627459,0), (135690035,11682637475662,1), (136892700,5540444221709,1), (137232900,9750159606584,0), (140332500,13853385233084,1), (140634900,9810818329709,0), 
  (141353100,12470366345834,1), (142884000,10395838014959,1), (144667535,10577300743162,1), (147268800,821195562584,1), (147597035,4464249423787,1), (148289400,13450341717209,1), 
  (148629600,3647892060209,0), (149298035,5434788993787,1), (149820300,11375813386334,0), (150160500,1573363729334,1), (152031600,3708550783334,1), (152322035,932563766287,1), 
  (154961100,12713001238334,0), (155263500,8670434334959,1), (155981700,11329982351084,0), (156102035,9316947273787,0), (156492000,10638472907459,0), (156952535,9802217058787,0), 
  (158193000,3662719748084,1), (158495400,13632317886584,0), (159126035,4814722046287,1), (160744500,205172529959,1), (161254800,13525828128209,0), (161677535,6270531401287,1), 
  (164448900,10235429391584,0), (164607035,157480081912,1), (164789100,432979734584,0), (165457535,642749866912,0), (166017600,2401018307084,0), (166780535,9182150111287,0), 
  (167158535,1613289436912,1), (167631035,9667419896287,0), (167680800,1185147901334,1), (168481535,10152689681287,0), (168909300,3153186473834,1), (173962535,5495447716912,1), 
  (174352500,447807422459,0), (174813035,5980717501912,0), (176136035,507952704412,1), (176185800,8342877230084,1), (177837035,1478492274412,1), (178775100,13137612300209,0), 
  (179065535,8407066426912,1), (182007000,4087330809959,0), (182467535,10348145566912,1), (183878100,6222517863959,1), (184180500,2179950960584,0), (184641035,5360650554412,0), 
  (185491535,5845920339412,0), (185749200,8357704917959,1), (186342035,6331190124412,1), (189271535,218138805037,1), (190594535,8757539049412,1), (190972535,1188678375037,0), 
  (191445035,9242808834412,0), (193146035,10213348404412,1), (193524035,2644487730037,1), (193706100,7954661402084,0), (194046300,12164376786959,1), (194934600,9922699974584,0), 
  (196465500,7848171643709,1)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (14012165041875, 2682753306628, [
  (422735,9788086294229,0), (472500,9847222493503,0), (850500,7171498817878,1), (933035,9096576850604,1), (3024000,9301293985378,0), (3314435,10540254460979,0), 
  (4542935,12508293033479,1), (6414035,631315045604,1), (6804000,10568387312878,1), (6924335,13951970643854,0), (8505000,5533713293503,0), (10678500,7663508461003,1), 
  (11479235,13488268404854,1), (11907000,9476530296628,0), (12027335,7036876207604,1), (13608000,4441856277253,1), (14080500,11606325464128,1), (14919035,7789044374354,0), 
  (17130335,121781771354,1), (17300435,9232721984729,1), (17860500,12873418791628,0), (18333000,6025722936628,1), (19561500,7838744772253,1), (20022035,873949938104,1), 
  (20884500,5479794428503,0), (22195535,12978735130604,0), (22403435,2317627548479,0), (22963500,11781561775378,1), (23083835,10737058318229,1), (23436000,4933865920378,1), 
  (24066635,1101757142729,1), (25087235,13730903297354,0), (26838000,8876682923503,0), (27468635,1162415865854,0), (27638735,10273356079229,0), (28066500,10689704759128,1), 
  (29767500,5655030739753,1), (31090500,3296080396003,1), (31468500,620356720378,0), (31941000,7784825907253,0), (32231435,4049771086604,1), (32319000,5109102231628,1), 
  (33459935,6017809659104,0), (34492500,7238897399128,1), (35123135,4801939253354,1), (35721000,9051919234753,1), (36181535,11671202654354,0), (36193500,2204223379753,1), 
  (36571500,13540664746003,1), (37334435,11146841692229,0), (39073235,12423370821104,1), (40824000,7960062218503,1), (41296500,1112366363503,1), (42525000,2925388199128,0), 
  (43628135,11959668582104,0), (45329135,4983915422729,0), (45499235,82690594229,0), (45839435,4292405979104,0), (45927000,6868205202253,0), (46399500,20509347253,0), 
  (46727735,2050729166729,0), (47067935,6260444551604,0), (49801500,3963326350378,0), (50179500,1287602674753,1), (51320435,9839309215979,0), (52341035,8456290328729,1), 
  (52353000,3417397842253,0), (53203500,7906143353503,1), (54004235,7240419922979,1), (56133000,4684491169753,0), (56895935,7992588089729,0), (57444035,1541195892479,1), 
  (58596935,1016834930354,0), (59995535,12095813716229,1), (61998935,1077493653479,1), (62559000,1233683809753,0), (64890635,1829661820229,0), (65488500,12024196667878,0), 
  (67272035,3273339430604,1), (68040000,11478268159753,0), (68890500,1954848629128,1), (70213500,13608063327253,0), (70711835,11586280441979,0), (70881935,6685055613479,0), 
  (71064000,4084643796628,0), (71442000,1408920121003,1), (71864735,11061919479854,1), (72375035,10370410036229,1), (72545135,5469185207729,1), (73603535,12338448608729,0), 
  (73993500,862991612878,1), (75304535,5362695449354,0), (75436835,6221353374479,0), (76545000,317063104753,0), (77856035,1905148231229,0), (78158435,11874746369729,1), 
  (78196235,6114863616104,0), (78366335,1213638787604,0), (81270000,1900929764128,1), (81648000,13237371130378,0), (82751135,5651161377104,1), (84149735,2717975121104,0), 
  (85522500,10332492278503,1), (88924500,263144239753,0), (89302500,11599585606003,1), (90915935,8599175320979,1), (91426235,7907665877354,1), (91464035,2147783123729,0), 
  (91854000,11053657097878,0), (93297335,10042852931354,0), (93845435,3591460734104,0), (94027500,13183452265378,0), (94405500,10507728589753,0), (95256000,984309059128,1), 
  (96018935,1684080884729,0), (96529235,992571441104,1), (96957000,9961800081628,1), (98280000,7602849737878,1), (98910635,2436249051479,0), (99080735,11547189264854,0), 
  (99118535,5787306511229,1), (99130500,12091595249128,1), (99508500,9415871573503,1), (101292035,3879926661854,1), (102010235,6539474677979,1), (103383000,6510992721628,1), 
  (103673435,5323604272229,0), (104233500,10999738232878,0), (106785000,10453809724753,1), (107163000,7778086049128,0), (109336500,9907881216628,0), (110515235,13697204006729,1), 
  (111888000,9361952708503,1), (112266000,6686229032878,1), (112386335,1820226018854,1), (113406935,437207131604,1), (113577035,9548147344979,1), (114439500,8816024200378,0), 
  (115070135,13233501767729,1), (119542500,7724167184128,0), (121243500,2689493164753,0), (122094000,7178238676003,0), (125023500,3956586492253,1), (125496000,11121055679128,1), 
  (125874000,8445332003503,0), (129748500,5540453151628,0), (131777735,3567197244854,1), (132300000,4994524643503,0), (132930635,3042836282729,0), (136080000,6261617971003,0), 
  (136332635,3103495005854,1), (136370435,11355777294104,0), (136502735,12214435219229,0), (136540535,6454552465604,0), (137403000,3902667627253,1), (138253500,8391413138503,1), 
  (138714035,4547172616229,1), (139942535,6515211188729,1), (142153835,12860113627604,0), (142884000,135086935378,1), (143734500,4623832446628,1), (143987135,6743018393354,1), 
  (146198435,13087920832229,0), (147426935,1043794362854,0), (147609000,1718953594753,1), (149638235,7388696801729,1), (151389000,2986046922253,1), (154193135,6924994562729,0), 
  (154873535,1332260290604,1), (155263500,81168070378,0), (156114000,4569913581628,1), (157254935,2775937900979,1), (158483435,4743976473479,1), (160146635,3528106067729,1), 
  (160184435,11780388355979,0), (160366500,13001476096003,0), (161205035,10397369468729,0), (161595000,802332889753,0), (162357935,9873008506604,1), (162445500,5291078401003,0), 
  (162868235,9181499062979,1), (162918000,12455547587878,1), (164739335,11316686116979,0), (165079535,1514236459979,0), (165759935,9933667229729,1), (165847500,9233895404128,1), 
  (166320000,2386199549128,0), (166698000,13722640915378,0), (167548500,4199221384753,0), (168021000,11363690571628,0), (170522735,12821022450479,1), (171751235,776895981104,0), 
  (171801000,12630783899128,0), (173974500,748414024753,0), (174352500,12084855391003,0), (176343935,8565476030354,0), (179065535,206703983729,0), (179077500,13668722050378,0), 
  (182467535,267362706854,0), (183620435,13755166786604,0), (185019035,10821980530604,1), (185881500,7542191014753,1), (187022435,13815825509729,0), (187110000,9355212850378,1), 
  (189283500,11485008017878,1), (189611735,4598395537979,1), (189951935,8808110922854,0), (191835000,10939079509753,0), (192685500,1415659979128,1), (193063500,12752101345378,1), 
  (196465500,2682753306628,0)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (25221897075375, 4250368838038, [
  (3231900,19560630554788,0), (5068980,13926648350938,0), (5631575,11153373085334,1), (5937755,16416123903659,0), (6599880,9231663181063,1), (7960680,5058343030063,1), 
  (12859560,15256287561838,1), (13165740,14317290527863,1), (14204615,7179013546184,0), (16654055,24059123017409,0), (17878775,19888229215334,1), (21008615,20439010421309,1), 
  (23083835,8467404825359,1), (26451815,15913869676184,0), (30175740,12594582791113,0), (31963055,9755796104534,1), (32012820,6960600587263,1), (34598340,24253189375738,1), 
  (35024855,11939510137034,0), (35380800,21853530288913,0), (35399075,15569328128834,0), (36605520,18097542153013,0), (36911700,17158545119038,1), (37168115,23556868789934,1), 
  (37217880,16219548085063,1), (38086655,14123224169534,1), (38392835,19385974987859,0), (38460875,17753042161334,0), (40109580,7351242764188,1), (43953840,20783510412988,1), 
  (45008460,17549187295963,1), (46233180,13793199160063,1), (47340095,19041433440509,0), (52851335,12883359868859,1), (54620375,20870900529959,0), (55538915,11437255909559,1), 
  (58974935,17250787933859,1), (62324640,14887482525238,0), (62342915,24697252784684,0), (63549360,11131494389338,1), (63855540,10192497355363,1), (64111955,7462896370409,1), 
  (64418135,12725647188734,0), (65216340,6019177204363,0), (65710895,6921820560134,1), (71816220,11000471547388,1), (71952300,10583139532288,0), (72428580,9122477479438,1), 
  (73959480,4427492309563,1), (74283935,2947461020984,0), (74590115,8210211839309,1), (75490380,24954404215063,1), (76545000,21720081098038,1), (78075900,17025095928163,1), 
  (78382080,16086098894188,1), (85000235,10590460134734,1), (95392080,14363391157438,1), (95648495,19866392075009,0), (96446700,11129068040413,0), (98283780,5495085836563,0), 
  (99814680,800100666688,0), (100120860,25083000708088,0), (102078275,4274673882959,1), (102128040,18927353485363,0), (102384455,9537424701284,1), (102434220,17988356451388,0), 
  (102758675,13167242693084,1), (103965120,13293371281513,0), (105496020,8598386111638,1), (105802200,7659389077663,0), (106739015,5917312105184,1), (107163000,3486068926663,1), 
  (108864000,23491315813288,1), (110530980,18378998628313,0), (112556435,5021989351859,0), (113100755,17180423815034,1), (114325475,13009530012959,0), (114393515,11376597186434,0), 
  (116468735,24626888665859,0), (119836715,6851456441309,1), (121979975,18468815094209,0), (124191275,3231343845209,1), (126334535,14848702498109,0), (126640715,20111453316434,1), 
  (128409755,2877096902159,1), (130432680,7787985570688,1), (131657400,4031997434788,0), (131963580,3093000400813,0), (132133680,2571335381938,1), (133614815,16678169587559,0), 
  (134276940,21220253219488,0), (137644920,10891285845763,1), (138581735,23583558628109,0), (140724995,9979020205634,1), (141012900,562318472038,0), (141643535,545375585234,1), 
  (141761340,23488889464363,0), (142373700,21610895396413,1), (143786795,12162734238134,0), (144705335,2729089617734,0), (145862015,191128642184,1), (149298035,6004660666484,0), 
  (151067075,13992201327584,0), (158789615,17818553582309,0), (159946295,15280592606759,1), (160744500,15714867508663,1), (160864835,5846947986359,1), (162157595,43121357759,1), 
  (164112480,5385900134938,0), (164282580,4864235116063,0), (164607035,16923230828984,0), (165337200,1629911999038,0), (166376075,24910771490084,1), (167344380,20696161851688,0), 
  (167956740,18818167783738,0), (168705180,16522841700688,0), (170848440,9949862462863,1), (172873895,7686120471509,0), (174949115,20936411950934,0), (178010915,23120125983434,1), 
  (178691315,6790797718184,1), (180460355,14778338379284,1), (181753115,8974511750684,0), (190920240,24059081461738,1), (191226420,23120084427763,1), (192095195,12987692872634,1), 
  (192757320,18425099257888,0), (193811940,15190776140863,0), (201024180,18294076415938,0), (204698340,7026112008238,0), (205752960,3791788891213,1), (209003135,23365187224859,1), 
  (210840215,4497897984059,1), (214514375,17207113653209,1), (218426675,11590115891834,1), (220637975,21574541718209,0), (223069140,1130084120488,1), (224293860,22595993059963,0), 
  (225960840,17483675874988,0), (227185560,13727687739088,0), (227918255,23404008807659,0), (228292475,1811929724084,0), (229805100,5694046448413,0), (230061515,9799470385184,1), 
  (231029820,1938058312513,0), (231286235,5628576583109,0), (231642180,60064244563,0), (232696800,22047638202913,0), (233735675,22508686054334,0), (234533880,16413655999063,0), 
  (235028435,16704859425734,1), (235758600,12657667863163,0), (238090235,18888573458234,1), (245370515,20718040547684,0), (247513775,7113502125209,0), (253943555,16743681008534,0), 
  (256136580,605992752688,0), (256748940,23949895760113,1), (259028280,16959584507188,1), (259640640,15081590439238,1), (261053735,10044531626609,0), (262872540,5169955080613,0), 
  (266240520,20062884782263,0), (266376600,19645552767163,0), (266546700,19123887748288,1), (266852880,18184890714313,1), (267483515,19674710509934,0), (267907500,14950567597288,0), 
  (269438400,10255582427413,0), (271395815,14057712748559,0), (275138015,25133995591184,0), (276907055,7899639176909,1), (280275035,15346104027734,0), (281567795,9542277399134,1), 
  (283643015,22792568878559,0), (284935775,16988742249959,1), (286704815,24976282911059,1), (288285480,2898892486813,1), (288591660,1959895452838,0), (289340100,24886466445163,1), 
  (290447015,10830668678309,0), (291483360,18313487207338,0), (292216055,18818209339409,1), (292590275,22448027331209,0), (293014260,13618502037463,0), (295277855,21001923371909,0), 
  (295327620,6523857780763,1), (296858520,1828872610888,1), (301587300,12548482161538,0), (302388035,14302773989984,1), (303118200,7853496991663,0), (309362135,10869490261109,1), 
  (309668315,16132241079434,0), (310042535,19762059071234,0), (310961075,10328414450834,1), (311811575,2527702656959,0), (319534115,6354054911684,0), (321489000,1957469103913,0), 
  (322902095,13800519762509,0), (323326080,21545383975438,0), (325027080,16328733786688,1), (326557980,11633748616813,1), (328413335,7642446190859,1), (328701240,5060769378988,1), 
  (329449680,2765443295938,1), (329755860,1826446261963,1), (330182375,15629986851959,1), (330538320,24648684250513,1), (331592940,21414361133488,1), (334654740,12024390793738,0), 
  (338755415,11655627312809,0), (341817215,13839341345309,1), (342191435,17469159337109,1), (342497615,22731910155434,0), (351970920,9362686023013,0), (353637900,4250368838038,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (42036495125625, 10161969594428, [
  (4932900,30276402182678,1), (6414035,2813447576629,1), (7994700,9421933172303,1), (11517035,39572633790379,0), (14068535,15915731771629,0), (15309000,31999109919428,1), 
  (19171535,10638422859754,0), (20241900,10077047382053,0), (21723035,29018015966629,0), (22963500,881184956303,0), (26826035,23740707054754,0), (29087100,1208742061178,0), 
  (29377535,83805036004,0), (37032035,13186089231004,1), (37081800,468705639053,1), (41334300,1863856270928,0), (42135035,7908780319129,1), (47798100,32569301916803,1), 
  (49789535,21011064514129,1), (52341035,39390657621004,0), (53581500,2518970480678,1), (56643300,23700996595928,1), (58514400,22633403068928,0), (59995535,10456446690379,0), 
  (65098535,5179137778504,0), (67650035,23558730885379,0), (72753035,18281421973504,1), (75304535,36661015080379,0), (80407535,31383706168504,0), (82668600,35602238073053,0), 
  (82959035,7726804149754,1), (84199500,4156756005053,0), (90323100,4484313109928,1), (90613535,20829088344754,1), (96786900,35189758755803,1), (98268035,33931372539754,0), 
  (113577035,18099445804129,1), (113626800,25581417012803,1), (118680035,12822136892254,0), (121231535,31201729999129,0), (126334535,25924421087254,1), (127404900,36827544280178,1), 
  (128886035,2267519068504,0), (133188300,6777212844053,0), (133989035,39026705282254,0), (136540535,15369803263504,1), (141643535,10092494351629,1), (144195035,28472087458504,1), 
  (148837500,16955746584428,0), (149298035,23194778546629,1), (154961100,17283303689303,0), (156952535,36297062741629,0), (160744500,29269467378803,1), (167158535,25742444917879,1), 
  (167208300,17938417899053,0), (172261535,20465136006004,1), (174813035,38844729112879,0), (179916035,33567420201004,1), (182467535,9910518182254,1), (182517300,39775558224053,1), 
  (187570535,4633209270379,1), (190171800,8657633260928,0), (191362500,30907252903178,0), (194764500,40430672433803,1), (200888100,40758229538678,0), (202879535,30837777660379,0), 
  (208542600,9640304575553,1), (216197100,20558874738053,0), (218918700,11363012312303,1), (225843035,28108135119754,1), (231506100,359519937428,0), (233497535,41210419314754,1), 
  (236049035,17553517296004,1), (243703535,30655801491004,1), (243753300,1014634147178,1), (248806535,25378492579129,0), (251358035,1721590560379,1), (254469600,33115230424928,1), 
  (255660300,13328354941553,1), (256461035,38480776774129,1), (257191200,23919367999178,0), (259062300,22851774472178,1), (266667035,27926158950379,0), (267907500,13983469151303,0), 
  (269778600,12915875624303,1), (270969300,35165495266553,0), (274321535,41028443145379,0), (275902200,13243432729178,0), (287079035,6816923302879,1), (288149400,13898546938928,0), 
  (294733535,19919207497879,1), (296994600,5030241618053,0), (297285035,38298800604754,0), (298525500,15621254675678,1), (303458400,35735687263928,0), (304939535,9364589674129,1), 
  (304989300,4290205195928,1), (309241800,5685355827803,1), (310042535,4087280762254,0), (310772700,16276368885428,0), (312303600,26867381943053,1), (320248535,35569158064129,0), 
  (323360100,5272876510553,1), (331014600,16191446673053,1), (336798000,28177610362553,1), (338669100,27110016835553,1), (341730900,6255547825178,0), (343212035,32839515523504,0), 
  (344452500,39096180525053,0), (350866535,3905304592879,0), (353978100,6910662034928,1), (358230600,8305812666803,1), (359761500,18896825724428,1), (363624035,11730279876004,0), 
  (364694400,39011258312678,1), (365885100,19224382829303,1), (369287100,28747802359928,0), (371278535,24832564071004,1), (375070500,40733966049428,0), (378132300,19879497039053,1), 
  (380003400,18811903512053,1), (381484535,14277946247254,0), (383065200,39993929627303,1), (386587535,9000637335379,1), (390379500,20534611248803,1), (395312400,40649043837053,0), 
  (396793535,40482514637254,1), (401095800,10598712400928,0), (401436000,40976600941928,0), (404157600,31780738516178,0), (405688500,335256448178,0), (411812100,662813553053,0), 
  (412102535,24650587901629,0), (417205535,19373278989754,1), (417935700,990370657928,1), (419466600,11581383715553,1), (419757035,37752872096629,0), (427411535,8818661166004,1), 
  (431713800,12236497925303,1), (435066035,21920945361004,1), (435115800,21759917455928,1), (442720535,35023229556004,0), (450375035,6089018625379,0), (455017500,33333601828178,0), 
  (455478035,811709713504,1), (458079300,12479132817803,0), (463132535,13913993908504,0), (465393600,35056309564928,0), (470326500,13134247027553,1), (470787035,27016278103504,0), 
  (473048100,3938384601803,0), (476450100,13461804132428,0), (480702600,14856954764303,0), (482233500,25447967821928,0), (486826200,15184511869178,0), (488647535,29563944474754,1), 
  (488697300,14116918342178,0), (493290000,3853462389428,1), (493750535,24286635562879,0), (496302035,629733544129,0), (503956535,13732017739129,0), (504006300,35954058667178,0), 
  (509059535,8454708827254,1), (511611035,26834301934129,0), (516253500,36609172876928,1), (516714035,21556993022254,0), (519265535,39936586129129,0), (522377100,36936729981803,1), 
  (524368535,34659277217254,1), (525098700,27740867556053,0), (526629600,38331880613678,1), (528160500,6886398545678,1), (532753200,38659437718553,1), (534574535,24104659393504,0), 
  (535815000,17804968708178,1), (539677535,18827350481629,1), (542229035,37206943588504,0), (546871500,38246958401303,0), (549883535,8272732657879,0), (552995100,38574515506178,0), 
  (554986535,2995423746004,0), (556056900,17720046495803,1), (562641035,16097707941004,0), (563711400,28638616658303,0), (565192535,34477301047879,1), (568304100,18375160705553,1), 
  (571365900,39557186820803,1), (572847035,5543090117254,0), (578680200,20097868442303,0), (579020400,8439261857678,0), (580551300,19030274915303,1), (585604535,13368065400379,1), 
  (588156035,31747658507254,0), (589396500,10161969594428,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (54970801318125, 20209947953281, [
  (2268000,8443711018906,1), (2728535,25682883356033,0), (7144200,40865642994031,1), (10432800,32050219636906,1), (14068535,12092218672283,1), (28243535,22589288476658,1), 
  (29824200,33144876286531,1), (31865400,39046503441031,1), (43552535,9738971285408,0), (44112600,19485465049906,1), (54892535,51119107919783,1), (62256600,35297172211156,1), 
  (63964535,29252415909158,0), (79273535,16402098717908,1), (82895400,21674778349156,0), (94582535,3551781526658,0), (104101200,46338926242156,1), (114994535,23065226150408,0), 
  (116128535,54688640472908,0), (135406535,42578670774158,0), (141069600,24958748298031,1), (141643535,51595045593533,0), (160921535,39485075894783,0), (184955400,41902129483531,0), 
  (186769800,10500819408781,0), (187570535,13044094019783,1), (196642535,46148203327283,1), (199017000,45910582335781,1), (202879535,193776828533,0), (209449800,2780052701281,0), 
  (211491000,8681679855781,1), (211951535,33297886136033,1), (214326000,35201984676406,1), (217054535,10690846632908,0), (232363535,52811330759783,0), (240861600,1981535048656,1), 
  (241088400,39284472277906,1), (247672535,39961013568533,0), (253335600,19723433886781,1), (255150000,43292925130156,0), (257191200,49194552284656,0), (274321535,13520031693533,0), 
  (275788800,29670531268156,1), (277830000,35572158422656,0), (279424535,45883793508533,1), (286788600,24826543388656,0), (288829800,30728170543156,1), (292118400,21912747186031,1), 
  (296994600,54334679161156,0), (301077000,11167132152031,0), (304939535,42790198629158,1), (309468600,17105776681156,0), (310042535,20183159126033,0), (319114535,53287268433533,1), 
  (319674600,46613912453656,1), (321489000,15212602378906,0), (329320535,8073189427283,1), (331921800,27052874062531,1), (337818600,7454818296781,1), (344629535,50193673554158,0), 
  (348251400,19295089980406,1), (349732535,27586634051033,1), (350866535,4239247055408,0), (355969535,36603008870408,1), (360498600,54704852907406,0), (362539800,5635678743781,0), 
  (366175535,46359731182283,0), (367416000,38057610718906,0), (379663200,18496572327781,1), (383745600,30299826636781,0), (386587535,10902374487908,1), (395992800,10738788245656,1), 
  (401896535,53022858614783,0), (404157600,34345296863656,0), (406425600,22579059929281,1), (406999535,30415819111658,1), (408240000,46148551172656,1), (410968535,31156166604158,0), 
  (412102535,7808779608533,1), (414590400,46185568547281,1), (417205535,40172541423533,1), (423549000,35439953513281,1), (426277535,18305849412908,0), (431380535,50669611227908,0), 
  (437617535,4715184729158,0), (446689535,37819294036658,1), (451792535,15212254533533,1), (452926535,46835668856033,0), (458476200,8158148414656,1), (461998535,24968976845408,1), 
  (464373000,43530893967031,0), (470723400,43567911341656,0), (472764600,49469538496156,0), (482410535,44482421469158,1), (483544535,21135034473533,1), (492616535,54239143781033,0), 
  (519265535,27798161906033,1), (524368535,5191122402908,1), (532980000,3684334281406,0), (542959200,50860334142781,1), (549883535,2097527523533,1), (558955535,35201636831033,0), 
  (562350600,51954990792406,0), (564058535,12594597327908,1), (565639200,43139567435281,1), (566433000,8787443783281,0), (569721600,54942821744281,0), (574597800,32393952401281,1), 
  (578680200,44197206710281,0), (579367535,54715081454783,0), (580501535,31367694459158,0), (587071800,50135851239406,0), (600913535,50881139082908,1), (609985535,29014447072283,0), 
  (615088535,6407407569158,1), (615421800,40484892855031,0), (630397535,48527891696033,0), (631531535,25180504700408,1), (638101800,32764126147531,1), (642978000,10215256804531,0), 
  (666118535,220217810408,1), (667252535,31843632132908,1), (673596000,43768862803906,0), (676324535,9976940122283,1), (681760800,12404570103781,0), (683802000,18306197258281,1), 
  (694234800,30146468941906,0), (704440800,4683803396281,1), (705234600,25302481062406,1), (706942535,39247107057908,1), (715440600,54810616834906,1), (717481800,5741442671281,1), 
  (725873400,11680087200406,1), (729729000,41151205598281,1), (733591535,12806125182908,1), (737893800,9786912898156,1), (738694535,45169886997908,0), (748326600,21627184581781,0), 
  (750141000,45196675825156,1), (752409000,33430438890781,1), (760573800,2066146190656,0), (762615000,7967773345156,0), (773281535,20209600107908,1), (778384535,52573361922908,1), 
  (784621535,6618935424158,0), (785862000,38533548392656,0), (793693535,39723044731658,1), (794253600,44472192921781,1), (798796535,17116005228533,0), (799930535,48739419551033,1), 
  (805033535,26132380047908,1), (808315200,48480645774031,0), (815239535,35889102359783,1), (822603600,34821234537406,0), (824311535,14022410349158,0), (829414535,46386172164158,0), 
  (833036400,46661506221031,0), (845283600,27100467829906,1), (845857535,10188467977283,0), (866269535,29701912601033,1), (880444535,40198982405408,1), (893025000,18544166095156,0), 
  (899375400,18581183469781,0), (911062535,14498348022908,0), (922402535,907683339158,0), (935096400,11918056037281,1), (947343600,47327818964281,1), (962092535,8311158264158,1), 
  (967195535,40674920079158,0), (968329535,17327533083533,0), (978535535,27084255395408,0), (998947535,46597700019158,1), (1003476600,44710161758656,1), (1007332200,19210478838406,0), 
  (1013122535,2123968505408,1), (1015723800,25149123367531,1), (1027971000,5588084976406,1), (1028431535,44244452632283,1), (1042259400,46899475057906,0), (1043740535,31394135441033,0), 
  (1047135600,24350605714906,1), (1049977535,40410510260408,0), (1054506600,27338436666781,1), (1059382800,4789567323781,0), (1069815600,16629839007406,0), (1074358535,5693501058533,0), 
  (1079461535,38057262873533,0), (1080595535,14709875877908,0), (1082062800,52039601934406,1), (1084104000,2970427770781,1), (1094770535,25206945682283,1), (1095904535,1859558686658,1), 
  (1098165600,6978880623031,0), (1098392400,44281817852281,0), (1101007535,34223320501658,0), (1102248000,18782134932031,1), (1112680800,30622406615656,0), (1116316535,21373003310408,1), 
  (1131625535,8522686119158,0), (1136728535,40886447934158,1), (1144092600,29823888963031,1), (1145800535,19019755923533,0), (1152037535,28036130742908,0), (1154298600,4361223417406,0), 
  (1162243535,37792853054783,1), (1164731400,16201495101031,0), (1166545800,39770986344406,0), (1166772600,22103122255531,0), (1167346535,15185813551658,0), (1176418535,48289922859158,1), 
  (1178793000,20209947953281,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (79402268570625, 17805899509114, [
  (460535,53659808011577,1), (2161535,74283773874077,1), (2721600,2956644088114,1), (3862535,15505471165952,0), (4422600,73078128020614,1), (5103000,69365814165364,1), 
  (5563535,36129437028452,1), (6123600,63797343382489,1), (6463800,61941186454864,1), (7264535,56753402890952,0), (8965535,77377368753452,1), (10206000,41523460250989,0), 
  (10546200,39667303323364,0), (10886400,37811146395739,1), (11907000,32242675612864,0), (12367535,39223031907827,1), (12587400,28530361757614,0), (12927600,26674204829989,1), 
  (14068535,59846997770327,0), (14968800,15537263264239,1), (15309000,13681106336614,1), (17470535,21692660924702,1), (18030600,78234119486239,1), (19051200,72665648703364,0), 
  (19171535,42316626787202,1), (19731600,68953334848114,0), (20071800,67097177920489,1), (20872535,62940592649702,0), (21772800,57816393282364,0), (22573535,4162289941577,1), 
  (24274535,24786255804077,0), (24494400,42967137861364,1), (24834600,41110980933739,1), (25855200,35542510150864,0), (25975535,45410221666577,0), (26195400,33686353223239,1), 
  (27216000,28117882440364,1), (27676535,66034187529077,1), (27896400,24405568585114,1), (29377535,7255884820952,1), (31638600,3987842381239,1), (31978800,2131685453614,1), 
  (32659200,77821640168989,1), (34020000,70397012458489,0), (34480535,69127782408452,1), (35040600,64828541675614,1), (35380800,62972384747989,1), (35721000,61116227820364,1), 
  (36181535,10349479700327,0), (37422000,51835443182239,1), (37882535,30973445562827,1), (38442600,46266972399364,1), (40143600,36986187761239,1), (41844600,27705403123114,1), 
  (42865200,22136932340239,0), (46387535,54691006304702,0), (47628000,75553003924114,1), (48088535,75314972167202,0), (48648600,69984533141239,0), (49789535,16536669459077,1), 
  (50009400,62559905430739,1), (52050600,51422963864989,0), (52731000,47710650009739,1), (53191535,57784601184077,1), (54091800,40286022299239,1), (54892535,78408567046577,0), 
  (55452600,32861394588739,0), (56593535,19630264338452,0), (57493800,21724453022989,0), (58294535,40254230200952,1), (58514400,16155982240114,0), (59535000,10587511457239,1), 
  (59995535,60878196063452,1), (60215400,6875197601989,1), (61696535,2099893355327,0), (61916400,76996681534489,1), (63397535,22723859217827,1), (65098535,43347825080327,1), 
  (66679200,51010484547739,1), (66799535,63971790942827,1), (67699800,45442013764864,0), (68500535,5193488234702,0), (70201535,25817454097202,1), (70421400,30592758343864,0), 
  (70761600,28736601416239,1), (71902535,46441419959702,0), (72802800,17599659850489,1), (73143000,15743502922864,0), (73603535,67065385822202,1), (73823400,12031189067614,1), 
  (74844000,6462718284739,0), (77565600,71015731434364,0), (78706535,49535014839077,0), (79266600,61734946796239,0), (79606800,59878789868614,0), (79947000,58022632940989,0), 
  (80407535,70158980701577,0), (80967600,52454162158114,1), (81988200,46885691375239,0), (82108535,11380677993452,0), (82668600,43173377519989,0), (83008800,41317220592364,1), 
  (83809535,32004643855952,1), (85050000,30180279026614,1), (85510535,52628609718452,1), (86751000,20899494388489,0), (88452000,11618709750364,0), (88912535,14474272872827,1), 
  (89472600,6050238967489,1), (90613535,35098238735327,0), (91854000,72459409044739,1), (92314535,55722204597827,0), (93214800,65034781334239,1), (93895200,61322467478989,1), 
  (94015535,76346170460327,0), (95256000,53897839768489,1), (95716535,17567867752202,0), (96276600,48329368985614,0), (97417535,38191833614702,0), (97637400,40904741275114,0), 
  (97977600,39048584347489,0), (98317800,37192427419864,0), (99118535,58815799477202,0), (100819535,37496769077,0), (102400200,14918544288364,1), (102520535,20661462631577,1), 
  (103080600,11206230433114,1), (105121800,69288867364,0), (105462000,77615400510364,0), (105922535,61909394356577,1), (107163000,68334615872239,0), (107623535,3131091648452,0), 
  (109324535,23755057510952,0), (109544400,55341517378864,0), (111025535,44379023373452,1), (111245400,46060732740739,0), (112726535,65002989235952,0), (113286600,34923791174989,1), 
  (114307200,29355320392114,1), (116008200,20074535753989,0), (116128535,26848652390327,1), (116348400,18218378826364,0), (117028800,14506064971114,0), (117829535,47472618252827,0), 
  (118729800,5225280332989,0), (119070000,3369123405364,1), (119530535,68096584115327,0), (120430800,75346764265489,0), (121231535,9318281407202,0), (122932535,29942247269702,1), 
  (123492600,58641351916864,1), (124633535,50566213132202,0), (126334535,71190178994702,1), (127575000,36367468785364,0), (128035535,12411876286577,1), (129736535,33035842149077,0), 
  (130296600,21518213364364,1), (130636800,19662056436739,0), (130977000,17805899509114,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (79402268570625, 68219891090041, [
  (120335,67755571160213,0), (453600,10197800463541,0), (460535,56824869253088,1), (1600200,48802809155791,0), (1701000,9441588381916,1), (2608200,52201944270166,1), 
  (6476400,60283483485916,1), (7050335,21542610616463,0), (7491335,69130502217713,0), (7503935,6968341406963,0), (7604735,65486934915338,0), (7723800,59527271404291,1), 
  (7837200,45021748747666,1), (8290800,66401926691791,0), (8625335,32694829193963,0), (9771935,13499263930088,1), (9998735,6212129325338,0), (11120135,31938617112338,0), 
  (11460335,21007915205213,0), (11573735,17364347902838,1), (11907000,53783114986291,1), (12367535,71261645356838,0), (13620600,19860510395416,1), (14288400,66776213479666,1), 
  (14868000,19104298313791,1), (17029535,18517762289963,1), (18030600,64507577234791,1), (18276935,57840790534463,1), (19177200,23710317356416,1), (19278000,63751365153166,0), 
  (19410935,21405117510713,0), (19524335,17761550208338,1), (19731600,5729274526666,0), (19738535,72636576414338,0), (19857600,16079449987291,1), (20311200,37459627931416,1), 
  (21212735,25270201483463,0), (21326135,21626634181088,1), (21905735,20648905429088,1), (22573535,60949662425588,0), (23480735,31801124006588,0), (23594135,28157556704213,0), 
  (25288200,9579081487666,0), (25867800,41309434892416,0), (26082000,66844960032541,1), (26208000,77195135493166,1), (30164400,21059755817791,0), (30403800,16904408621791,0), 
  (30524135,61346864731088,1), (30750935,54059730126338,0), (31305335,18601785854588,0), (32104800,37528374484291,1), (32212535,68855516006213,1), (32225135,6693355195463,1), 
  (33346535,32419842982463,1), (34266335,20511412323338,0), (34820735,64455736622213,1), (35047535,57168602017463,1), (35721000,24909562778791,0), (35841335,31663630900838,0), 
  (36061200,60795263379541,1), (36181535,20732928993713,1), (42090935,7312074171338,0), (42197400,16973155174666,0), (42298200,57014202971416,1), (42991200,74239033719541,0), 
  (43205400,20372290289041,1), (43325735,29394994655963,0), (43338335,46635102415838,0), (43444800,16216943093041,0), (43545600,56257990889791,1), (43552535,22107860051213,0), 
  (43659000,41752468233166,0), (44112600,63132646177291,1), (44125200,8586075723916,0), (44245535,17486563996838,0), (45492935,56809592241338,1), (45719735,49522457636588,1), 
  (45833135,45878890334213,1), (47408135,57031108911713,0), (47980800,71214185393041,1), (48088535,35169705097463,1), (49102200,60107797850791,1), (49228200,70457973311416,1), 
  (49896000,37971407825041,1), (50022000,48321583285666,1), (50236200,73857108425791,0), (53877600,31547424384166,0), (53997935,21748850275088,0), (54217800,67433124984916,0), 
  (54338135,10818148367963,0), (54779135,58406039969213,1), (55472135,53784743914838,1), (55698935,46497609310088,1), (56133000,34190347416916,0), (57047135,64936962492338,0), 
  (57966935,53028531833213,0), (58080335,49384964530838,1), (59315135,71467885015463,0), (59655335,60537183108338,1), (59875200,31921711172041,1), (59988600,17416188515416,0), 
  (61021800,70526719864291,0), (61702200,62895852495166,0), (65885400,57151696077166,0), (66011400,67501871537791,1), (66471935,17967789866963,0), (66686135,72842816072963,1), 
  (66799535,69199248770588,1), (66805200,45365481512041,1), (66812135,7037087959838,0), (67026335,61912114165838,1), (67926600,34259093969791,0), (67933535,32763575746838,1), 
  (67946135,50003683506713,1), (70541735,28363796362838,0), (70655135,24720229060463,0), (71794800,42340633185541,1), (71908200,27835110528916,1), (72702000,5698720503166,0), 
  (72916200,31234245643291,0), (73155600,27078898447291,0), (73495800,62964599048041,0), (74289600,40828209022291,0), (76564535,11299374238088,1), (77565600,71725965286666,1), 
  (77585135,57909537087338,0), (77691600,2673872176666,1), (77698535,54265969784963,0), (77811935,50622402482588,0), (78019200,13703874660166,1), (78719135,21473864063588,0), 
  (78939000,1917660095041,1), (79059335,10543162156463,1), (79273535,65418188362463,1), (79279200,37803360695791,0), (79732800,59183538639916,1), (79947000,5316795209416,1), 
  (80294135,32626082641088,0), (81327335,17074084679588,0), (81554135,9786950074838,1), (83129135,20939168652338,0), (83349000,46564726934416,1), (83928600,78295080339166,1), 
  (85957200,30546780114541,0), (88698335,18449015737088,1), (90285935,46841342074463,1), (90613535,18670532407463,0), (91287000,63407632388791,0), (91306535,14049236353088,0), 
  (91747535,61637127954338,0), (93687935,16936591573838,0), (93801335,13293024271463,1), (95596200,68013651431416,1), (95722200,78363826892041,1), (95936400,24497083461541,0), 
  (96856200,12710868896416,0), (96969600,77607614810416,0), (97309800,34091046840541,0), (97524000,59626571980666,0), (97637400,45121049324041,1), (98103600,11954656814791,1), 
  (98217000,76851402728791,1), (101505600,53202588539791,1), (102306335,57634550875838,0), (102520535,33107308511213,0), (102533135,50347416271088,1), (102753000,52446376458166,0), 
  (102860735,22176606604088,1), (102967200,77981901598291,1), (103546800,30309986432416,1), (103667135,13911743247338,1), (103780535,10268175944963,1), (103881335,68786769453338,1), 
  (107163000,17691174726916,1), (107623535,27951317045588,0), (107730000,24565830014416,1), (107742600,49421528131666,1), (109897200,12023403367666,1), (113306135,21817596827963,1), 
  (113419535,18174029525588,1), (113967000,20784769606291,0), (114666935,57497057770088,0), (114886800,8998555041166,1), (115000200,73895300955166,0), (115007135,46566355862963,0), 
  (115101000,34534080181291,0), (115554600,55914258125416,0), (115668000,41408735468791,0), (116128535,72292843649963,0), (116582135,57718574440463,0), (117048335,60384412990838,1), 
  (117275135,53097278386088,0), (118623335,71536631568338,0), (119410200,39140099223916,1), (119536200,49490274684541,0), (119750400,75025799824666,0), (120330000,27353884658791,1), 
  (120544200,52889409798916,1), (121237200,70114240547041,1), (121451400,16247497116541,0), (124419335,61759344048338,0), (124646135,54472209443588,1), (125193600,13978860871666,1), 
  (125319600,24329036332291,0), (125647200,35359038815791,1), (126221135,65624428021088,0), (126441000,13222648790041,0), (126914135,61003131966713,1), (127020600,44953002194791,0), 
  (127027535,57359564664338,0), (128489135,72155350544213,1), (128602535,68511783241838,1), (129522335,56603352582713,0), (130190135,17501841008588,0), (130977000,68219891090041,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (126109485376875, 88912703055112, [
  (340200,8855320274737,0), (29887835,30739317447716,1), (35210700,63144877471612,1), (38612700,19227961929112,0), (52050600,72753219214612,0), (57444035,72994183976591,0), 
  (59705100,100049644620862,1), (59995535,27864093971591,0), (78366335,56034004990841,1), (80407535,45151830062216,0), (82959035,21740057216,0), (98778335,73321741081466,0), 
  (105922535,98288871519716,1), (121741835,45479387167091,1), (126334535,115576607610341,0), (140112635,73649298186341,0), (142664135,28519208181341,1), (145775700,23049461485987,0), 
  (159553800,122626821367987,0), (161034935,56689119200591,1), (170220335,70774074710216,1), (183998435,28846765286216,1), (186039635,17964590357591,0), (200888100,43030444883362,0), 
  (216147335,15089366881466,0), (220449600,42727151267737,0), (245744735,46462058481716,1), (252598500,106928343823237,0), (266716800,338835547987,0), (275852435,43586835005591,1), 
  (282025800,54931686360487,1), (283556700,9947177290987,1), (298865700,64540028103487,0), (310042535,18947261672216,0), (321829200,20319818945362,0), (333006035,117214393134716,0), 
  (338669100,29928160688362,0), (346323600,57224586094612,1), (351376835,19274818777091,0), (363163500,66832927837612,0), (381534300,31456760511112,0), (392711135,19602375881966,1), 
  (395262635,100581771253841,0), (399564900,76137975964987,1), (421337700,122954378472862,1), (422818835,16727152405841,0), (433244700,95354659450987,1), (440899200,122651084857237,0), 
  (443230835,34014888496466,0), (454967735,2969754001091,1), (470787035,76269755025341,0), (482233500,43054708372612,0), (482523935,45224620529966,1), (487166400,80262769137487,0), 
  (496011600,16522582877737,0), (500944500,53730643642612,0), (510080135,87479487058841,1), (533043635,59637133144466,0), (535815000,108020200839487,0), (537345900,63035691769987,1), 
  (542278800,100243752534862,0), (543809700,55259243465362,0), (567233735,34997559811091,1), (574377935,59964690249341,0), (581011835,119179735763966,1), (583613100,20647376050237,1), 
  (593989200,38032166097862,0), (601643700,65328591504112,1), (608568035,35325116915966,0), (616952700,119921442316612,1), (622346135,119507292868841,1), (634083035,88462158373466,0), 
  (635323500,84545274990112,0), (641447100,30716724088987,1), (654495035,105749894464091,0), (658287000,40325065831987,0), (668273135,63822585040091,0), (675126900,49933407574987,1), 
  (687714300,114437893746112,0), (700422035,50065186635341,1), (701152200,41853665654737,0), (704554200,124046235489112,0), (714200135,8137877211341,0), (725937035,103202228092841,0), 
  (727978235,92320053164216,0), (729048600,34841517261487,1), (735122435,117287183602466,0), (741756335,50392743740216,1), (744357600,89434368073987,1), (745888500,44449859004487,1), 
  (754733700,106819158121612,1), (758085935,89444829688091,0), (776456735,117614740707341,1), (782289900,53754907131862,0), (783090635,50720300845091,0), (792276035,64805256354716,1), 
  (796868735,8792991421091,0), (802531800,19446333332362,0), (803722500,54519207043237,0), (808655400,91727267808112,1), (826976435,5917767944966,0), (838203035,9120548525966,0), 
  (838933200,28751381459737,0), (842795735,79217768969216,1), (861896700,110640657678487,1), (865298700,66723742135987,1), (882088835,90427501002716,0), (888722735,23533061140466,1), 
  (889793100,103628509285237,1), (895576500,3747855787612,1), (895866935,48500191578716,0), (906633000,113236851028237,1), (923423135,90755058107591,0), (925003800,77860683701737,0), 
  (949498200,114765450850987,0), (950979335,6900439259591,0), (953020535,122127749707841,1), (963276300,88233325356112,1), (964807200,43248816286612,1), (969350135,35070350278841,0), 
  (989762135,52358086369466,1), (999677700,97538373483487,0), (1003079700,53621457940987,0), (1016517600,107146715226487,0), (1021450500,18245290614487,0), (1022641200,53318164325362,0), 
  (1038240635,77652773912591,1), (1056611435,105822684931841,0), (1079284500,28314638653237,0), (1087279200,101663166655987,0), (1090801535,81183111598466,0), (1103778900,65219405802487,1), 
  (1107131135,120235197546341,0), (1110242700,57442957497862,1), (1118357735,123437978127341,1), (1148465435,120562754651216,0), (1150046100,22831090082737,1), (1155099335,53668314788966,1), 
  (1160422200,40215880130362,0), (1163484000,76356347368237,1), (1165355100,77423940895237,0), (1166886000,32439431825737,0), (1177262100,49824221873362,0), (1178793000,4839712803862,1), 
  (1182195000,87032282638237,1), (1184916600,77120647279612,1), (1196433635,53995871893841,0), (1203577835,78963002332091,1), (1210211735,12068562469841,0), (1217065500,15212354458237,0), 
  (1226541335,51120648417716,1), (1231183800,34732331559862,0), (1244621700,88257588845362,0), (1244912135,79290559436966,0), (1246492800,89325182372362,1), (1248023700,44340673302862,1), 
  (1265324135,96578295527591,0), (1272468335,121545425965841,0), (1274509535,110663251037216,0), (1284425100,53645721430237,1), (1290839135,23605851608216,0), (1303136100,64321656700237,1), 
  (1304667000,19337147630737,1), (1311251135,40893587698841,0), (1332173435,23933408713091,0), (1336766135,94030629156341,1), (1339537500,73626704827612,1), (1364031900,110531471976862,1), 
  (1378100435,94358186261216,1), (1380141635,83476011332591,0), (1387335600,112363365415237,0), (1405656635,10503567413216,0), (1426068635,27791303503841,0), (1435254035,41876259013466,1), 
  (1446700500,77448204384487,0), (1451633400,114656265149362,0), (1460478600,50916078889612,0), (1468473300,124264606892362,1), (1478849400,15539911563112,1), (1491436800,80044397734237,0), 
  (1504144535,84458682647216,0), (1506696035,39328592642216,1), (1506745800,8527763169862,0), (1517922635,42531373223216,1), (1525066835,67498503661466,1), (1532771100,448021249612,1), 
  (1545478835,84786239752091,0), (1546549200,100025381131612,1), (1548030335,39656149747091,0), (1552623035,109753370190341,0), (1566110700,99722087515987,1), (1566401135,67826060766341,0), 
  (1573035035,931620904091,1), (1584481500,64345920189487,0), (1589364635,39983706851966,0), (1599790500,118938771001987,0), (1606254300,111162322697362,0), (1607445000,20125711031362,0), 
  (1612328135,12141352937591,1), (1616920835,82238573380841,0), (1622754000,74718561843862,0), (1639593900,84326903586862,0), (1662847835,26553865552091,1), (1681218635,54723776571341,1), 
  (1693515600,69235013273362,1), (1699589435,82893687590591,1), (1722552935,55051333676216,0), (1727145635,125148554119466,0), (1740923735,83221244695466,0), (1756743035,30411760342841,1), 
  (1759294535,111391155714716,0), (1760535000,61616277648862,1), (1768189500,88912703055112,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (126109485376875, 121072738758904, [
  (10206000,124712262146404,1), (19391400,27100244893654,0), (23984100,104403721644154,0), (25465235,44021720357672,1), (30057935,71208960062297,0), (42354900,35289172515529,0), 
  (45196835,67411723994672,0), (53021435,81035673208547,0), (65318400,43478100137404,0), (102010235,34740935719547,0), (106652700,108661964007529,1), (108133835,28954093533422,1), 
  (119410200,113211368241904,1), (121741835,58130939356547,0), (123442835,77541730756547,1), (124002900,64405359615529,1), (137050835,106718576579672,0), (138801600,19238874376654,0), 
  (149298035,95144892207422,0), (152359835,29196728425922,0), (160744500,52285746735154,1), (169929900,80783214859279,0), (170950500,55925270122654,1), (177024335,58434232972172,1), 
  (178555235,25460151081422,0), (183708000,60474674357029,1), (186209735,112808712381422,1), (190802435,13886466709172,0), (192333335,107021870195297,0), (203099400,92611665868654,0), 
  (211264200,19857593352529,0), (244433700,31686044361904,1), (253619100,60183512486029,1), (255100235,16179366443297,1), (268878335,97741085557172,0), (275001935,91954243371047,0), 
  (280154700,44424376218154,0), (282486335,808446003422,1), (284187335,20219237403422,1), (290360700,48063899605654,0), (296264435,82370165117297,1), (299546100,76561367729779,0), 
  (310042535,37822398854297,1), (321489000,109608240088279,0), (337768835,1111739619047,0), (345473100,92939222973529,1), (351546935,82673458732922,1), (360732335,10938452765297,1), 
  (366685835,78876222665297,1), (368436600,101128150595404,0), (380463935,34328456402297,0), (381994835,1354374511547,1), (385786800,56871546203404,1), (391400100,109317078217279,1), 
  (414363600,117506005839154,0), (423499235,46205434390172,1), (435746435,34631750017922,0), (437277335,1657668127172,0), (438638135,42408198322547,0), (451105200,105386392958779,0), 
  (457008935,25047671764172,1), (458539835,118183075250297,0), (474068700,113575320580654,0), (486826200,118124724815029,0), (498513335,69898731642797,0), (507698735,124273211052047,0), 
  (512291435,25350965379797,1), (513822335,118486368865922,0), (519995700,3843690447529,1), (523567800,106005111934654,1), (524588400,81147167198029,0), (546531300,114194039556529,1), 
  (551124000,65388030930154,0), (579700800,126022490565904,0), (584243735,114992426413922,0), (585604535,29633471232422,1), (597051000,81765886173904,0), (599382635,111195190346297,0), 
  (601643700,32959877547529,1), (603975335,12272944674047,0), (642978000,98143741417654,0), (647570700,49337732791279,1), (660788735,105711641775797,1), (661348800,29029192289029,1), 
  (668443235,66950717698922,0), (680740200,61166183800654,1), (688174835,90340721335922,1), (688905000,114521596661404,0), (725086535,108004541509922,1), (731259900,28738030418029,1), 
  (734832000,4789966528279,1), (757795500,12978894150154,1), (760127135,53872696993172,0), (764719835,81059936697797,1), (777186900,45115885661779,0), (789944400,49665289896154,1), 
  (790965000,24807345159529,0), (806224235,125910996576422,0), (812907900,57854217518029,1), (813708635,34765199208797,0), (821533235,48389148422672,0), (822894035,89139678618047,1), 
  (829017635,83352836431922,1), (868020300,102729540885904,0), (868991135,35068492824422,0), (869040900,77871596149279,0), (872613000,53923532259529,1), (882769235,116630211938297,0), 
  (896597100,37254515144779,1), (899439035,79858893979922,0), (901189800,114557991895279,1), (910375200,16945974642529,1), (928746000,73940910890779,1), (942524100,53632370388529,1), 
  (964467000,86679242747029,0), (966968735,68588503223297,0), (969860435,76364951527922,0), (973652400,115176710871154,0), (983638535,31817185264922,0), (988451100,70010225632279,0), 
  (1006821900,895676503654,0), (1014986700,54251089364404,1), (1029735635,103855484848172,0), (1038921035,32120478880547,0), (1043513735,59307718585172,0), (1046575535,119469040180547,1), 
  (1048156200,66079540373779,0), (1057341600,94577008497904,0), (1058652635,55510482517547,0), (1067838035,109884961926797,0), (1121419535,90777464142422,1), (1130604935,19042458174797,0), 
  (1172159100,9412161230404,0), (1184356535,52319833681172,1), (1189509300,91265042215279,0), (1194102000,42459033588904,1), (1199665535,100907470904297,1), (1205619035,42735755427422,1), 
  (1218086100,25790016474154,0), (1219397135,124297474541297,0), (1220928035,91323392650547,0), (1228582535,52562468573672,0), (1244621700,10030880206279,1), (1249214400,87334356956779,0), 
  (1254777935,48825891229172,0), (1268556035,4278124966172,0), (1274509535,72215894866172,0), (1277571335,6267731084672,1), (1277791200,21859331215654,0), (1285956000,75214744076404,0), 
  (1290548700,26408735450029,0), (1305127535,43281683935547,0), (1323718200,38237186459404,0), (1328310900,115540663209904,0), (1350253800,22478050191529,0), (1374018035,72761823374297,1), 
  (1374237900,5809033076779,1), (1381672535,34000899297422,1), (1386995400,10358437311154,0), (1409958900,18547364933029,0), (1415522435,117612883252922,0), (1415572200,70992896946904,0), 
  (1420164900,22186888320529,1), (1429300535,73065116989922,1), (1430831435,40091035099172,1), (1432922400,26736292554904,1), (1435254035,14893401513047,0), (1443128400,30375815942404,1), 
  (1452093935,30506956845422,1), (1456686635,57694196550047,0), (1458217535,24720114659297,1), (1465071300,63422688300904,0), (1466091900,38564743564279,0), (1484462700,95559679812529,0), 
  (1502833500,26445130683904,0), (1505845535,63784332351797,1), (1511969135,57997490165672,0), (1515591000,30994534918279,1), (1534762535,15439330021172,1), (1562488835,104838156162797,0), 
  (1570703400,75869858286154,0), (1583751335,95254077909047,0), (1591575935,108878027122922,0), (1593666900,84058785908029,1), (1594687500,59200841171404,1), (1599060335,17732229755297,0), 
  (1605183935,11945387569172,0), (1607445000,63750245405779,0), (1616630400,92247713529904,0), (1626836400,95887236917404,1), (1639033835,95557371524672,0), (1646688335,56796447447797,1), 
  (1654342835,18035523370922,0), (1660466435,12248681184797,1), (1663578000,83767624037029,0), (1666419935,80186451084797,1), (1672763400,112265092161154,0), (1699299000,96505955893279,1), 
  (1700319600,71648011156654,0), (1704912300,22842002530279,1), (1715578835,86276586886547,1), (1722262500,104694883515154,1), (1723233335,47515662809672,0), (1731447900,7082866262404,1), 
  (1732468500,108334406902654,0), (1737011435,2967896546672,0), (1741653900,10722389649904,1), (1742964935,70905666446672,0), (1744495835,37931584555922,1), (1754411400,15271793884279,0), 
  (1756743035,26357900183672,0), (1765928435,80732379592922,1), (1768189500,121072738758904,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (126109485376875, 37234793345642, [
  (290435,82482539290006,0), (6924335,17589837290881,1), (27846635,16643561210131,1), (32439335,68725140885256,1), (41624735,46778814858631,0), (56983500,125007965707517,0), 
  (57444035,86049272209756,0), (59995535,2886162805381,0), (61236000,69444575325017,1), (64638000,50215760094392,1), (73773635,33021416453881,1), (95256000,3265908395642,0), 
  (112556435,80480801426881,0), (119700635,49399271697631,0), (125874000,82425542073767,1), (135519935,88669729048756,0), (138071435,5506619644381,1), (141183000,58950616224392,1), 
  (145435500,3387225841892,0), (149298035,118804982697256,1), (158483435,96858656670631,0), (160744500,106021785369392,1), (179405735,95912380589881,1), (183708000,7754653906892,1), 
  (188591135,73966054563256,1), (199017000,110389213434392,0), (206671500,35597007821267,0), (214326000,86914287585017,1), (229635000,63439361735642,1), (241152035,25451207807881,0), 
  (244944000,39964435886267,1), (252598500,91281715650017,1), (264115535,33640135429756,1), (273300935,11693809403131,1), (296264435,19882737025006,1), (303408635,114910692672631,1), 
  (310042535,50017990673506,0), (321489000,48699292016267,1), (349335635,5179062539506,0), (363163500,33837904850642,0), (386127000,61680258765017,0), (405688500,108751427910017,0), 
  (409040735,51692171431756,0), (416745000,14730407066267,0), (424399500,66047686830017,1), (429452735,16934723081131,0), (432054000,117364966593767,0), (434045435,69016302756256,0), 
  (439708500,42572760980642,0), (447363000,93890040744392,0), (454967735,68070026675506,0), (459560435,120151606350631,0), (462672000,70415114895017,0), (466924500,14851724512517,1), 
  (470787035,107340484026631,1), (479972435,85394158000006,0), (482233500,117486284040017,0), (485635500,98257468809392,1), (493750535,115529411648506,1), (505197000,19219152577517,0), 
  (505487435,10419976217506,1), (508599000,126099822723767,0), (512851500,70536432341267,1), (521306735,49690433568631,0), (523908000,102624896874392,1), (528160500,47061506491892,0), 
  (535815000,98378786255642,0), (546821735,100825737163006,1), (546871500,4357765411892,0), (551414435,26797831461256,1), (566433000,51428934556892,1), (574087500,102746214320642,1), 
  (574377935,34986759083131,0), (590197235,74257216434256,1), (597341435,43175686705006,0), (615712235,125392520028631,0), (631531535,38553492002881,1), (634083035,81499867975381,0), 
  (642978000,60163790686892,0), (650632500,111481070450642,0), (665941500,88006144601267,1), (695829335,11038695193381,1), (707616000,73144757435642,1), (715270500,124462037199392,0), 
  (725937035,114255578462881,0), (730579500,100987111350017,0), (753543000,2719979887517,1), (758085935,100498180058131,0), (761197500,54037259651267,1), (794827535,12712875951631,0), 
  (796868735,21848079654256,1), (803722500,2841297333767,1), (804012935,116876035301881,0), (807124500,109721967480017,0), (830088000,11454836017517,1), (831569135,51037057222006,0), 
  (833610335,60172260924631,1), (836161835,103118636897131,1), (841995000,7208725398767,0), (845397000,114089395545017,0), (856573835,68361188546506,1), (861166535,120442768221631,0), 
  (863718035,37279658817256,1), (864958500,35051079313142,1), (872903435,15333332790631,0), (887922000,62893433227517,0), (895576500,114210712991267,0), (907093535,10711138088506,0), 
  (909645035,53657514061006,1), (911686235,62792717763631,1), (918830435,31711188034381,0), (923423135,83792767709506,1), (933849000,118578141056267,0), (941793935,39900115656256,1), 
  (949158000,95103215206892,1), (953020535,27088993332256,0), (957613235,79170573007381,0), (964757435,48089043278131,0), (971391335,109305826655881,0), (987430500,99470643271892,1), 
  (995085000,24678437658767,1), (998947535,43466848576006,0), (1006091735,12385318846756,1), (1010394000,1203511809392,0), (1038240635,124737405818881,0), (1044874535,59844703819756,0), 
  (1052068500,112451610020642,1), (1059723000,37659404407517,1), (1067377500,88976684171267,0), (1067838035,68033631441631,1), (1070389535,110980007414131,1), (1082686500,65501758321892,0), 
  (1090341000,116819038085642,0), (1099986935,54276233036881,1), (1102538435,97222609009381,1), (1120959000,69869186386892,1), (1122950435,62465160658756,1), (1128613500,121186466150642,0), 
  (1143872735,61518884578006,1), (1153058135,39572558551381,1), (1163484000,18673224069392,0), (1166886000,125553894215642,0), (1174540500,50761688602517,0), (1178062835,56896689875881,1), 
  (1178793000,121307783596892,0), (1182195000,102078968366267,0), (1182655535,108978269551006,0), (1189799735,77896739821756,1), (1198985135,55950413795131,1), (1232374500,102200285812517,0), 
  (1240029000,27408080199392,1), (1244912135,72328269038881,1), (1251085500,59496544732517,0), (1266394500,36021618883142,1), (1267875635,80517196660756,1), (1274509535,15624494661631,1), 
  (1283694935,119787654011881,0), (1285956000,83092788028142,0), (1290839135,88706124282631,0), (1313802635,96895051904506,1), (1325029235,84083929580506,0), (1331883000,12668010480017,1), 
  (1350544235,9109747798006,1), (1373507735,17298675419881,1), (1381212000,49123903078142,0), (1396521000,25648977228767,0), (1411830000,2174051379392,1), (1419434735,33676530663631,0), 
  (1424027435,85758110338756,0), (1427139000,104808610906892,0), (1442448000,81333685057517,1), (1450102500,6541479444392,0), (1469664000,53612648589392,0), (1479139835,80189639555881,1), 
  (1488375000,10908907509392,1), (1496029500,62226187273142,1), (1499551835,45432191205256,0), (1503684000,113543467036892,0), (1504144535,97513770880381,1), (1507936500,57980076654392,1), 
  (1511338500,38751261423767,1), (1518993000,90068541187517,0), (1530900000,85822430568767,0), (1534302000,66593615338142,0), (1549611000,43118689488767,1), (1554664235,39863720422381,1), 
  (1559256935,91945300097506,1), (1572574500,70961043403142,0), (1576827000,15397653020642,1), (1580179235,90999024016756,0), (1587883500,47486117553767,0), (1592136000,118032212548142,0), 
  (1595998535,4159995991006,0), (1600591235,56241575666131,0), (1607445000,94557286698767,0), (1615099500,19765081085642,1), (1630408500,122399640613142,1), (1630698935,33348973558756,0), 
  (1638063000,47607435000017,0), (1660296335,102754684558381,1), (1676625935,49726828802506,0), (1690404035,79862082451006,0), (1697037935,14969380451881,1), (1714608000,56342291130017,1), 
  (1720001435,23158308073756,1), (1733319000,13638550050017,0), (1742964935,31347235695631,0), (1768189500,37234793345642,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (2143861251406875, 1072749672519326, [
  (4202735,1792795065583468,0), (46727735,548138725781593,0), (59315135,968661389717968,0), (60895800,1931944090351076,0), (91513800,279964424764826,0), (102180335,1995116170694593,0), 
  (107963735,2014502698605343,0), (122131800,771846010585451,1), (134379000,968598644913701,1), (141643535,1749072257954968,1), (143564400,44232494956451,1), (145045535,877709700264343,0), 
  (184508735,631665787524718,0), (187910735,1904164481240968,1), (213985800,103629516640451,1), (226233000,300382150968701,1), (232696800,523327221942326,1), (243023135,1080030805375468,1), 
  (269098200,989016371117576,0), (288609935,980623289918218,0), (296654400,359779172652701,1), (304259135,402533526792343,0), (310042535,421920054703093,1), (315365400,779476877954576,0), 
  (330334200,1972779542758826,0), (342921600,150239679489701,0), (355168800,346992313817951,1), (367416000,543744948146201,1), (376601400,1763240049595826,1), (398034000,1035626533966826,1), 
  (408360335,751491029185843,0), (428652000,1527508119787451,1), (429452735,65537924599093,1), (447022800,1822637071279826,0), (459270000,2019389705608076,1), (469596335,73993750602718,0), 
  (484565135,1385265500140468,1), (489888000,367410040021826,1), (549203135,1980266915273593,1), (560309400,426807061705826,0), (610439135,1302769636690468,0), (625748135,597430004192968,0), 
  (642978000,682956717718076,0), (662489735,1477248387887218,1), (683582135,791295283300468,0), (690045935,1065181549954468,1), (716121000,1738903769878076,1), (742096535,1239660301151218,0), 
  (786542400,1798300791562076,0), (790745135,141640358631718,1), (824424935,2020071169388218,0), (851981135,1608004331455468,1), (864568535,2028526995391843,1), (899829000,402470781988076,0), 
  (907433735,911120524961593,1), (912076200,599223416316326,0), (942694200,1091105002136951,0), (964126800,363491486507951,0), (968669735,233623246378468,0), (973312200,1582986587957576,1), 
  (994744800,855373072328576,0), (998146800,2101060610423576,1), (1005411335,1113441630072718,1), (1008132935,2131440585045718,1), (1010394000,153951993344951,1), (1011534935,1260078027355093,0), 
  (1025362800,1347254658149201,1), (1044874535,867397717333093,1), (1048276535,2139896411049343,1), (1055980800,1839136243969826,1), (1071630000,1137715164986201,1), (1095784200,1406651679833201,1), 
  (1106110535,189900438749968,0), (1109512535,1462399132466218,1), (1112234135,336536836032343,0), (1120618800,1924725702299201,1), (1126402200,1898533265653826,0), (1127883335,1902308324313343,1), 
  (1132866000,2121478336627451,0), (1152377735,344992662035968,0), (1167346535,1656264411573718,0), (1173470135,1802900808856093,0), (1191840935,98948749296343,1), (1225520735,1977379560052843,1), 
  (1228582535,978767132990593,0), (1285956000,293163762916826,0), (1289818535,301269854407468,0), (1307388600,1709411498694701,1), (1326900335,1308338107473343,1), (1393919735,650227356800968,1), 
  (1427599535,384796916150593,1), (1470464735,1411251697127218,1), (1488835535,1851160888974343,1), (1518652800,1887602563746701,1), (1585672200,701312047335701,1), (1595998535,1201505964305593,1), 
  (1601321400,2143752219758951,0), (1607104800,2117559783113576,1), (1628537400,1389946267484576,0), (1641124800,1711267655622326,0), (1648049135,1375984715502343,1), (1654172735,1522621112784718,1), 
  (1683990000,256040624364326,1), (1686711600,1252590654840326,1), (1688192735,1384440541505968,0), (1715408735,845123834201593,0), (1720391400,721729773539576,1), (1732978800,1043051161677326,1), 
  (1733779535,1285033026048718,0), (1736040600,20308694555951,1), (1738762200,1016858725031951,1), (1749428735,706943262922843,0), (1763596800,1534932747497951,1), (1769380200,1508740310852576,0), 
  (1770521135,20990158336093,0), (1810664735,29445984339718,0), (1815647400,1299200817689576,0), (1846265400,1791082403510201,0), (1871900735,1495809957163468,0), (1873481400,1037276451235826,1), 
  (1896395135,2082355546292968,0), (1904099400,1529158037056451,0), (1917487535,1396402441706218,0), (1919748600,827736958072826,1), (1969538135,1570881192902968,1), (2070917735,901839740323468,1), 
  (2110380935,655795827583843,1), (2132153735,224342461740343,0), (2137937135,243728989651093,1), (2150524535,664251653587468,1), (2189987735,418207740847843,1), (2198032200,1963498758120701,0), 
  (2217543935,6140902915093,1), (2219464800,1235885242491701,0), (2244299400,1753959264957701,0), (2254625735,1013209155980968,1), (2271515400,1000153312683326,0), (2291367335,1893027539675218,0), 
  (2297490935,2039663936957593,1), (2309738135,189075480115468,0), (2326968000,2010108920969951,1), (2329689600,862797700039076,1), (2330830535,1646983626935593,0), (2334232535,775621069244968,1), 
  (2341936800,1059550334367326,0), (2352603335,1215530261092093,1), (2357586000,358129255383701,0), (2363369400,331936818738326,0), (2372554800,1551431920187951,0), (2379018600,1774376991161576,1), 
  (2393987400,823818404558951,1), (2413839335,538032982508968,0), (2434931735,1995941129329093,0), (2438333735,1124578571638468,1), (2453302535,291989069769343,0), (2464408800,883215426242951,1), 
  (2470872600,1106160497216576,1), (2480058000,181794347259326,1), (2483119800,1302913131544826,1), (2493446135,300444895772968,0), (2516459400,647483496434576,1), (2547077400,1139365082255201,1), 
  (2562726600,437944003271576,0), (2571912000,1657439104721201,0), (2574973800,634696637599826,1), (2575774535,1080855764009968,1), (2605591800,1126578223420451,0), (2612856335,2087924017075843,0), 
  (2618639735,2107310544986593,1), (2652319535,1841880104336218,0), (2658783335,2115766370990218,0), (2674092335,1410426738492718,1), (2697445800,458361729475451,0), (2720019335,1438269092407093,0), 
  (2728063800,950243315296076,1), (2735328335,732929459909593,0), (2796564335,55432181326468,0), (2799626135,1200681005671093,1), (2841010200,1573705803319451,0), (2860862135,523183727087968,0), 
  (2871628200,2065587389140076,0), (2876171135,1961705345997343,1), (2881954535,1981091873908093,0), (2902246200,413607723553826,0), (2923678800,1829855459331701,1), (2932864200,905489309374451,0), 
  (2939328000,1128434380348076,1), (2954296800,177875793745451,0), (2966544000,374628428073701,1), (2974148735,20165199701593,1), (3015532800,1161638965386701,0), (3021996600,1384584036360326,0), 
  (3027780000,1358391599714951,0), (3074847935,1240485259785718,0), (3080971535,1387121657068093,0), (3107386800,493422471441701,1), (3119634000,690175105769951,1), (3150252000,1182056691590576,0), 
  (3153654000,283882978278701,0), (3154454735,1002897173049718,0), (3182351135,718080204488593,0), (3190055400,749572127453951,0), (3203443535,32127099901843,1), (3214890000,1267646149919951,1), 
  (3270002400,9171752990201,0), (3294156600,278108267837201,0), (3314008535,654970868949343,1), (3338162735,1114266588707218,1), (3371041800,560450360494826,1), (3399398735,436769310124093,1), 
  (3418109735,1003928371342843,0), (3423092400,324718430686451,0), (3442263935,1463224091100718,1), (3453710400,816600016507076,0), (3479345735,326431092759718,0), (3536379000,1072749672519326,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (2143861251406875, 1, [
  (310042535,1274521148313368,1), (671334935,218367856494743,1), (677458535,745516423940243,1), (681200735,2020489993559993,1), (708076535,1237398009760868,1), (724065935,1422807462864743,0), 
  (736313135,333243346348868,1), (738694535,1729279595581493,0), (750941735,639715479065618,1), (754683935,1914689048685368,1), (763188935,1694012613956618,0), (769312535,77299929995243,0), 
  (773054735,1352273499614993,1), (785301935,262709383099118,1), (793806935,42032948370368,0), (797549135,1317006517990118,1), (799930535,569181515815868,1), (815919935,754590968919743,1), 
  (885660935,1517677705832243,1), (904031735,955262156761868,1), (910155335,1482410724207368,1), (916278935,2009559291652868,0), (926144735,1667820177311243,0), (932268335,51107493349868,0), 
  (934649735,1447143742582493,0), (953020535,884728193512118,1), (956762735,15840511724993,1), (1311931535,576399903867743,0), (1320436535,355723469138993,1), (1324178735,1630697038758743,0), 
  (1332683735,1410020604029993,0), (1338807335,1937169171475493,1), (1367043935,1033014508063493,1), (1373167535,1560163075508993,1), (1379291135,2087311642954493,1), (1381672535,1339486640780243,1), 
  (1393919735,249922524264368,0), (1409909135,435331977368243,1), (1416032735,962480544813743,1), (1440527135,927213563188868,1), (1442908535,179388561014618,0), (1446650735,1454362130634368,1), 
  (1465021535,891946581563993,1), (1495639535,1383828167384618,0), (1522515335,600736183585493,0), (1559256935,1619766336851618,0), (1562999135,750878655064493,1), (1569122735,1278027222509993,0), 
  (1577627735,1057350787781243,1), (1593617135,1242760240885118,1), (1595998535,494935238710868,1), (1599740735,1769908808330618,1), (1957290935,1582643198299118,1), (1979403935,151339967441618,0), 
  (1981785335,1547376216674243,1), (1994032535,457812100158368,1), (2016145535,1170370120707743,1), (2052887135,45539022566993,0), (2073639335,879159722729243,0), (2079762935,1406308290174743,1), 
  (2101875935,2118866310724118,1), (2107999535,502153626762743,1), (2132493935,466886645137868,0), (2165493335,210943228784243,0), (2171616935,738091796229743,1), (2205977135,361085700263243,1), 
  (2224347935,1942531402599743,1), (2236595135,852967286083868,0), (2242718735,1380115853529368,0), (2597887535,1940675245672118,1), (2618639735,630434694427493,0), (2624763335,1157583261872993,1), 
  (2637010535,68019145357118,1), (2665247135,1307725733351993,1), (2667628535,559900731177743,0), (2683617935,745310184281618,0), (2714235935,1237191770102243,0), (2722740935,1016515335373493,1), 
  (2732606735,674776221031868,1), (2775471935,77093690336618,1), (2781595535,604242257782118,1), (2790100535,383565823053368,0), (2832965735,1929744543764993,0), (2845212935,840180427249118,1), 
  (2861202335,1025589880352993,0), (2863583735,277764878178743,1), (2867325935,1552738447798493,1), (2881954535,1859210580515243,0), (2885696735,990322898728118,0), (3243246935,803057288696618,1), 
  (3249370535,1330205856142118,1), (3261617735,240641739626243,0), (3308225135,917932778550743,0), (3338843135,1409814364371368,1), (3357213935,847398815300993,1), (3365718935,626722380572243,0), 
  (3369461135,1901695950191993,1), (3375584735,284983266230618,1), (3387831935,1339280401121618,0), (3400079135,249716284605743,1), (3418449935,1831161986942243,1), (3457572935,2102367138034118,1), 
  (3463696535,485654454072743,1), (3482067335,2067100156409243,0), (3488190935,450387472447868,1), (3504180335,635796925551743,0), (3510303935,1162945492997243,0), (3524932535,1469417625713993,0), 
  (3536379000,1,1)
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

private lemma rowChunk_0 : checkRows orbitTable [1187167, 1298677, 1300567, 1301722, 1310017, 1314952, 1318732, 1319467, 1323247, 1324402, 1327027, 1328917, 1330072, 1333852, 1336477, 1337632, 1338367, 1343302, 1364827, 1370497, 1372387, 1374277, 1377322, 1379212, 1379947, 1385617, 1386772, 1496392, 1499017, 1500172, 1502797, 1504687] [
  [(0,0,0),(0,0,1),(1,0,7),(2,0,5),(3,0,38),(14,0,58),(4,0,110),(12,0,99),(16,0,34),(11,0,194),(5,0,128),(6,0,125),(7,0,119),(8,0,104),(17,0,43),(18,0,37),(9,0,118),(10,0,137),(13,0,53),(15,0,82),(19,0,23),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,20,15),(3,13,43),(14,23,45),(4,98,177),(12,171,7),(16,91,173),(11,74,51),(5,181,49),(6,207,85),(7,176,199),(8,84,118),(17,144,20),(18,106,187),(9,15,100),(10,178,62),(13,12,135),(15,87,108),(19,159,200),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,14,1),(3,72,67),(14,37,60),(4,176,77),(12,131,159),(16,150,15),(11,98,75),(5,162,40),(6,183,68),(7,43,78),(8,111,143),(17,73,142),(18,24,102),(9,81,168),(10,113,199),(13,196,113),(15,138,166),(19,28,68),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,14,1),(3,61,67),(14,122,152),(4,146,39),(12,15,43),(16,162,25),(11,30,11),(5,57,158),(6,55,155),(7,193,18),(8,19,54),(17,112,183),(18,138,5),(9,154,47),(10,146,32),(13,66,180),(15,162,202),(19,99,140),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,6,19),(3,58,16),(14,88,153),(4,4,119),(12,125,163),(16,212,80),(11,189,190),(5,79,214),(6,77,205),(7,7,58),(8,4,45),(17,77,152),(18,26,108),(9,167,89),(10,167,90),(13,77,198),(15,160,34),(19,30,73),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,16,13),(3,12,59),(14,41,124),(4,127,68),(12,117,161),(16,123,208),(11,166,175),(5,167,95),(6,117,51),(7,111,157),(8,156,208),(17,154,39),(18,178,52),(9,161,99),(10,67,203),(13,107,18),(15,75,180),(19,58,105),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,4,7),(3,52,24),(14,61,1),(4,93,45),(12,42,87),(16,19,111),(11,208,4),(5,134,73),(6,71,19),(7,59,109),(8,198,39),(17,199,85),(18,12,96),(9,83,20),(10,138,77),(13,48,178),(15,171,89),(19,19,63),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,20,15),(3,44,43),(14,146,86),(4,19,164),(12,119,169),(16,59,159),(11,72,93),(5,6,174),(6,179,134),(7,186,32),(8,92,151),(17,81,158),(18,28,116),(9,51,1),(10,14,177),(13,162,88),(15,187,114),(19,32,81),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,8,9),(3,9,10),(14,9,126),(4,174,145),(12,44,91),(16,177,49),(11,117,134),(5,191,156),(6,140,98),(7,130,190),(8,135,196),(17,122,212),(18,72,161),(9,173,134),(10,91,51),(13,116,26),(15,71,15),(19,205,37),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,8,9),(3,2,10),(14,92,56),(4,143,108),(12,111,167),(16,188,58),(11,48,80),(5,84,53),(6,5,182),(7,81,133),(8,46,99),(17,157,48),(18,182,61),(9,48,14),(10,131,96),(13,183,117),(15,104,49),(19,61,112),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,18,3),(3,49,51),(14,33,2),(4,147,123),(12,153,25),(16,70,170),(11,150,181),(5,165,139),(6,94,69),(7,85,139),(8,172,26),(17,159,52),(18,113,203),(9,88,63),(10,150,136),(13,59,195),(15,170,139),(19,165,208),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,12,11),(3,33,73),(14,44,22),(4,33,18),(12,113,176),(16,129,10),(11,164,203),(5,146,129),(6,74,56),(7,159,9),(8,197,53),(17,88,171),(18,29,122),(9,145,123),(10,81,66),(13,28,170),(15,5,190),(19,35,85),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,12,11),(3,21,73),(14,128,112),(4,182,173),(12,191,57),(16,141,21),(11,115,149),(5,39,28),(6,156,142),(7,103,167),(8,98,165),(17,127,8),(18,143,23),(9,18,6),(10,128,107),(13,119,35),(15,35,8),(19,107,160),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,0,5),(3,63,38),(14,151,150),(4,157,156),(12,106,174),(16,35,133),(11,147,193),(5,13,12),(6,112,111),(7,45,117),(8,140,5),(17,163,58),(18,184,70),(9,140,139),(10,187,185),(13,65,202),(15,136,132),(19,67,116),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,10,21),(3,37,5),(14,85,93),(4,161,167),(12,148,29),(16,139,23),(11,29,84),(5,80,89),(6,200,206),(7,53,122),(8,62,133),(17,166,62),(18,115,207),(9,179,186),(10,210,7),(13,154,85),(15,199,212),(19,167,210),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,10,21),(3,27,5),(14,14,30),(4,125,137),(12,35,96),(16,155,30),(11,187,16),(5,194,207),(6,66,81),(7,197,71),(8,178,48),(17,3,101),(18,15,112),(9,52,68),(10,40,55),(13,15,161),(15,12,31),(19,25,78),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,4,7),(3,19,24),(14,96,115),(4,48,64),(12,109,181),(16,201,75),(11,47,111),(5,67,81),(6,174,190),(7,125,198),(8,75,158),(17,91,179),(18,31,126),(9,29,42),(10,145,158),(13,126,51),(15,30,55),(19,38,87),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,14,1),(3,48,67),(14,52,82),(4,171,10),(12,103,179),(16,106,204),(11,25,101),(5,149,184),(6,1,38),(7,10,98),(8,27,106),(17,173,68),(18,185,75),(9,21,59),(10,33,71),(13,158,94),(15,157,209),(19,70,119),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,8,9),(3,2,10),(14,92,56),(4,15,108),(12,136,41),(16,126,16),(11,109,214),(5,68,183),(6,86,191),(7,164,63),(8,144,43),(17,181,87),(18,121,13),(9,38,146),(10,189,84),(13,193,151),(15,65,18),(19,173,2),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,12,11),(3,21,73),(14,128,112),(4,62,173),(12,22,118),(16,74,187),(11,160,67),(5,26,157),(6,21,149),(7,184,95),(8,206,102),(17,143,51),(18,80,186),(9,10,137),(10,180,102),(13,125,76),(15,2,194),(19,212,50),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,6,19),(3,6,16),(14,139,132),(4,142,72),(12,170,80),(16,132,27),(11,182,94),(5,11,145),(6,212,136),(7,57,169),(8,12,124),(17,72,170),(18,204,101),(9,76,204),(10,114,29),(13,100,42),(15,47,41),(19,88,133),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,0,5),(3,63,38),(14,151,150),(4,29,156),(12,130,47),(16,191,83),(11,200,121),(5,209,141),(6,187,120),(7,127,35),(8,31,147),(17,189,94),(18,124,21),(9,130,65),(10,36,173),(13,74,22),(15,101,99),(19,175,7),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,16,13),(3,34,59),(14,87,100),(4,73,16),(12,162,77),(16,38,158),(11,158,81),(5,85,29),(6,41,184),(7,148,64),(8,166,72),(17,149,57),(18,153,43),(9,72,8),(10,209,153),(13,128,87),(15,178,192),(19,120,178),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,10,21),(3,15,5),(14,99,119),(4,153,99),(12,123,46),(16,100,209),(11,179,105),(5,70,20),(6,15,168),(7,20,137),(8,188,95),(17,74,177),(18,69,174),(9,124,82),(10,144,93),(13,105,54),(15,7,39),(19,206,46),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,4,7),(3,8,24),(14,27,51),(4,78,30),(12,16,124),(16,146,39),(11,44,184),(5,168,113),(6,126,73),(7,153,74),(8,78,6),(17,151,61),(18,81,194),(9,103,55),(10,28,192),(13,207,165),(15,27,60),(19,214,52),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,8,9),(3,32,10),(14,57,103),(4,122,94),(12,84,17),(16,99,210),(11,106,34),(5,121,83),(6,60,29),(7,177,100),(8,148,66),(17,115,19),(18,38,156),(9,84,46),(10,21,201),(13,139,98),(15,175,22),(19,43,96),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,8,9),(3,20,10),(14,145,38),(4,86,63),(12,157,83),(16,109,9),(11,38,196),(5,14,200),(6,143,115),(7,121,40),(8,56,185),(17,153,67),(18,154,51),(9,159,131),(10,68,35),(13,4,169),(15,205,56),(19,122,180),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,12,11),(3,54,73),(14,154,156),(4,104,44),(12,178,34),(16,145,84),(11,95,27),(5,201,135),(6,158,89),(7,206,55),(8,132,181),(17,175,126),(18,133,78),(9,110,45),(10,103,26),(13,31,60),(15,25,26),(19,189,48),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,0,5),(3,29,38),(14,91,105),(4,107,57),(12,32,70),(16,28,193),(11,191,132),(5,62,1),(6,32,181),(7,0,60),(8,57,104),(17,178,130),(18,60,7),(9,149,94),(10,134,72),(13,123,153),(15,95,109),(19,65,143),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,0,5),(3,18,38),(14,20,40),(4,76,24),(12,97,143),(16,37,203),(11,130,77),(5,176,119),(6,116,58),(7,158,204),(8,169,14),(17,11,165),(18,172,123),(9,22,182),(10,165,116),(13,197,14),(15,124,146),(19,137,3),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,10,21),(3,71,5),(14,113,141),(4,82,35),(12,139,192),(16,143,88),(11,8,176),(5,30,199),(6,202,157),(7,161,1),(8,87,150),(17,13,169),(18,104,46),(9,66,16),(10,195,147),(13,72,101),(15,188,9),(19,24,101),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,4,7),(3,52,24),(14,125,1),(4,158,121),(12,100,150),(16,202,149),(11,31,199),(5,18,190),(6,176,141),(7,28,90),(8,112,168),(17,135,93),(18,22,177),(9,120,87),(10,130,83),(13,41,81),(15,24,68),(19,110,194),(20,0,32),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [1513402, 1515292, 1517182, 1517917, 1521697, 1526632, 1528522, 1536082, 1536817, 1537972, 1543642, 1553092, 1561387, 1572727, 1573882, 1575772, 1578397, 1583332, 1584067, 1585222, 1695577, 1702402, 1703137, 1706917, 1713742, 1725082, 1731487, 1733377, 1740202, 1742092, 1749652, 1759837] [
  [(0,0,0),(0,0,1),(1,5,7),(2,2,17),(3,45,31),(14,94,7),(4,56,49),(12,18,73),(16,4,172),(11,49,14),(5,63,59),(6,169,164),(7,76,134),(8,94,164),(17,71,15),(18,6,169),(9,30,19),(10,82,75),(13,21,57),(15,36,127),(19,98,190),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,18,3),(3,28,51),(14,107,28),(4,139,136),(12,165,40),(16,56,13),(11,70,43),(5,50,45),(6,153,151),(7,145,2),(8,113,187),(17,185,137),(18,136,85),(9,92,91),(10,5,4),(13,1,27),(15,86,181),(19,193,53),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,12,11),(3,11,73),(14,120,49),(4,25,28),(12,126,2),(16,118,64),(11,92,65),(5,33,37),(6,131,138),(7,15,93),(8,136,2),(17,109,66),(18,44,3),(9,150,153),(10,148,151),(13,179,13),(15,137,28),(19,56,138),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,6,19),(3,6,16),(14,48,132),(4,142,149),(12,21,80),(16,167,117),(11,168,151),(5,127,133),(6,28,36),(7,150,11),(8,44,110),(17,188,141),(18,67,20),(9,125,133),(10,37,47),(13,91,122),(15,149,53),(19,71,155),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,16,13),(3,42,59),(14,65,10),(4,105,126),(12,128,11),(16,55,14),(11,209,195),(5,90,118),(6,197,2),(7,101,174),(8,73,155),(17,31,187),(18,107,64),(9,39,61),(10,109,132),(13,25,73),(15,33,174),(19,29,115),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,4,7),(3,1,24),(14,17,137),(4,37,74),(12,121,9),(16,183,136),(11,188,183),(5,179,212),(6,23,59),(7,192,73),(8,23,105),(17,114,75),(18,47,11),(9,35,75),(10,205,34),(13,61,110),(15,159,107),(19,57,146),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,20,15),(3,56,43),(14,29,155),(4,118,159),(12,82,160),(16,24,200),(11,204,207),(5,161,202),(6,214,48),(7,66,143),(8,49,126),(17,32,194),(18,176,139),(9,97,138),(10,142,181),(13,30,86),(15,210,165),(19,148,18),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,18,3),(3,62,51),(14,71,70),(4,53,115),(12,115,14),(16,31,207),(11,66,85),(5,98,171),(6,127,196),(7,163,47),(8,116,7),(17,120,83),(18,50,14),(9,126,198),(10,63,139),(13,157,191),(15,184,183),(19,60,152),(20,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,12,11),(3,54,73),(14,154,156),(4,170,44),(12,10,89),(16,76,36),(11,148,161),(5,187,43),(6,26,95),(7,94,180),(8,22,114),(17,198,156),(18,71,30),(9,104,178),(10,161,18),(13,40,97),(15,208,213),(19,79,166),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,12,11),(3,41,73),(14,81,89),(4,135,14),(12,75,164),(16,89,46),(11,91,113),(5,76,163),(6,103,178),(7,29,123),(8,141,24),(17,40,206),(18,181,148),(9,190,57),(10,198,69),(13,127,168),(15,23,32),(19,151,22),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,16,13),(3,68,59),(14,116,147),(4,178,81),(12,149,54),(16,40,8),(11,143,173),(5,35,137),(6,42,139),(7,56,155),(8,201,81),(17,205,164),(18,142,103),(9,160,49),(10,194,79),(13,44,104),(15,168,211),(19,197,69),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,8,9),(3,53,10),(14,12,78),(4,5,120),(12,144,59),(16,112,72),(11,20,79),(5,180,87),(6,144,62),(7,25,129),(8,76,202),(17,1,176),(18,146,109),(9,44,174),(10,44,169),(13,142,187),(15,198,76),(19,198,74),(20,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,0,5),(3,50,38),(14,140,80),(4,55,9),(12,69,183),(16,168,135),(11,185,33),(5,203,150),(6,165,114),(7,49,170),(8,65,194),(17,172,140),(18,32,2),(9,56,2),(10,70,10),(13,152,203),(15,197,116),(19,124,213),(20,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,8,9),(3,20,10),(14,53,38),(4,151,140),(12,30,147),(16,68,42),(11,86,171),(5,114,100),(6,39,24),(7,97,19),(8,184,108),(17,99,80),(18,162,137),(9,210,195),(10,59,43),(13,204,64),(15,61,42),(19,209,90),(20,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,8,9),(3,9,10),(14,136,126),(4,111,102),(12,95,36),(16,79,53),(11,17,122),(5,5,213),(6,118,106),(7,34,172),(8,80,16),(17,133,116),(18,62,36),(9,86,78),(10,99,89),(13,80,149),(15,90,77),(19,72,171),(20,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,2,17),(3,70,31),(14,148,144),(4,3,183),(12,60,188),(16,137,116),(11,41,135),(5,206,204),(6,92,91),(7,115,41),(8,109,42),(17,63,36),(18,188,164),(9,144,141),(10,17,13),(13,43,121),(15,144,140),(19,161,39),(20,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,12,11),(3,41,73),(14,81,89),(4,7,14),(12,98,39),(16,26,2),(11,139,21),(5,64,69),(6,180,186),(7,120,51),(8,33,171),(17,64,41),(18,120,91),(9,185,188),(10,52,61),(13,136,200),(15,204,1),(19,40,129),(20,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,0,5),(3,0,38),(14,36,58),(4,129,150),(12,90,37),(16,152,128),(11,125,10),(5,144,173),(6,7,31),(7,208,149),(8,190,123),(17,139,125),(18,65,39),(9,175,201),(10,156,174),(13,163,20),(15,118,152),(19,77,174),(20,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,16,13),(3,68,59),(14,116,147),(4,52,81),(12,175,114),(16,198,174),(11,198,102),(5,22,44),(6,119,147),(7,135,82),(8,79,28),(17,21,211),(18,79,55),(9,152,181),(10,46,74),(13,56,137),(15,143,176),(19,86,183),(20,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,16,13),(3,55,59),(14,47,77),(4,17,42),(12,55,193),(16,205,185),(11,137,35),(5,130,164),(6,199,17),(7,86,24),(8,1,146),(17,69,47),(18,191,168),(9,26,60),(10,85,120),(13,141,2),(15,164,214),(19,162,41),(20,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,14,1),(3,7,67),(14,138,130),(4,154,148),(12,151,27),(16,67,95),(11,55,167),(5,193,186),(6,113,101),(7,102,168),(8,191,51),(17,160,186),(18,183,205),(9,163,155),(10,3,207),(13,70,205),(15,6,207),(19,17,131),(20,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,18,3),(3,17,51),(14,98,117),(4,163,175),(12,104,177),(16,33,57),(11,52,177),(5,42,60),(6,129,146),(7,70,136),(8,154,18),(17,168,193),(18,40,73),(9,12,28),(10,38,58),(13,75,6),(15,179,203),(19,134,44),(20,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,12,11),(3,11,73),(14,24,49),(4,90,101),(12,189,66),(16,78,108),(11,131,45),(5,136,154),(6,27,46),(7,196,72),(8,58,131),(17,53,78),(18,57,82),(9,200,9),(10,143,159),(13,174,118),(15,201,11),(19,150,51),(20,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,0,5),(3,50,38),(14,50,80),(4,55,84),(12,105,183),(16,196,6),(11,169,96),(5,104,138),(6,192,12),(7,142,13),(8,89,174),(17,92,119),(18,99,130),(9,107,143),(10,204,24),(13,134,67),(15,85,135),(19,103,10),(20,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,4,7),(3,64,24),(14,6,68),(4,69,114),(12,64,142),(16,163,190),(11,165,107),(5,169,10),(6,210,52),(7,112,195),(8,61,149),(17,97,124),(18,171,202),(9,164,11),(10,25,88),(13,140,78),(15,46,129),(19,9,130),(20,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,12,11),(3,33,73),(14,74,22),(4,162,54),(12,23,108),(16,61,101),(11,68,19),(5,71,177),(6,79,172),(7,156,50),(8,175,67),(17,18,56),(18,87,125),(9,108,205),(10,12,119),(13,194,147),(15,123,50),(19,95,6),(20,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,10,21),(3,47,5),(14,34,4),(4,133,47),(12,173,76),(16,60,104),(11,206,174),(5,122,25),(6,124,30),(7,107,207),(8,138,40),(17,70,103),(18,66,97),(9,62,176),(10,123,15),(13,17,172),(15,67,37),(19,157,64),(20,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,4,7),(3,30,24),(14,46,25),(4,22,134),(12,132,45),(16,122,164),(11,6,197),(5,106,17),(6,100,13),(7,181,87),(8,159,60),(17,184,17),(18,192,16),(9,117,34),(10,42,164),(13,201,160),(15,121,96),(19,27,153),(20,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,8,9),(3,40,10),(14,3,11),(4,31,165),(12,85,5),(16,82,127),(11,2,211),(5,172,105),(6,121,54),(7,144,61),(8,119,32),(17,190,29),(18,45,88),(9,177,111),(10,76,6),(13,208,164),(15,84,93),(19,145,55),(20,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,2,17),(3,25,31),(14,15,31),(4,109,61),(12,49,156),(16,142,182),(11,23,13),(5,155,93),(6,97,43),(7,12,132),(8,142,55),(17,113,146),(18,175,8),(9,27,184),(10,208,157),(13,177,144),(15,133,150),(19,16,144),(20,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,0,5),(3,29,38),(14,59,105),(4,46,20),(12,78,13),(16,156,199),(11,110,119),(5,88,61),(6,8,189),(7,118,33),(8,11,139),(17,197,35),(18,49,93),(9,64,31),(10,140,106),(13,93,38),(15,110,172),(19,149,59),(20,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,8,9),(3,9,10),(14,43,126),(4,174,179),(12,155,91),(16,44,97),(11,62,99),(5,107,112),(6,10,16),(7,3,147),(8,10,153),(17,84,129),(18,72,119),(9,127,134),(10,91,98),(13,69,26),(15,156,57),(19,163,83),(20,0,64),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [1761727, 1772332, 1778002, 1781782, 1783672, 1893292, 1899697, 1901587, 1905367, 1914082, 1914817, 1919752, 1929202, 1931827, 1934872, 1948102, 1949992, 1952617, 1965847, 1969627, 1974562, 1975297, 1976452, 1980967, 1982122, 2092477, 2094367, 2098147, 2112532, 2121982, 2127652, 2130277] [
  [(0,0,0),(0,0,1),(1,5,7),(2,2,17),(3,70,31),(14,54,144),(4,67,79),(12,116,58),(16,105,157),(11,88,123),(5,86,103),(6,203,215),(7,91,23),(8,29,170),(17,204,49),(18,199,34),(9,192,202),(10,9,20),(13,36,11),(15,206,117),(19,34,169),(20,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,16,13),(3,42,59),(14,39,10),(4,43,89),(12,187,137),(16,180,20),(11,127,172),(5,126,178),(6,171,9),(7,202,151),(8,35,192),(17,50,98),(18,95,155),(9,156,206),(10,122,162),(13,206,175),(15,48,16),(19,111,31),(20,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,20,15),(3,69,43),(14,67,64),(4,91,155),(12,67,28),(16,134,192),(11,178,24),(5,74,148),(6,110,175),(7,21,182),(8,82,50),(17,6,65),(18,58,114),(9,128,199),(10,112,172),(13,138,115),(15,196,193),(19,156,80),(20,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,8,9),(3,32,10),(14,90,103),(4,60,132),(12,182,140),(16,29,87),(11,215,76),(5,46,131),(6,64,148),(7,175,128),(8,128,77),(17,55,108),(18,100,160),(9,40,121),(10,171,45),(13,92,62),(15,81,97),(19,114,36),(20,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,2,17),(3,14,31),(14,102,123),(4,141,27),(12,141,102),(16,86,148),(11,15,103),(5,31,124),(6,49,135),(7,42,205),(8,152,107),(17,174,28),(18,18,76),(9,102,191),(10,104,191),(13,58,34),(15,128,153),(19,202,121),(20,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,6,19),(3,46,16),(14,111,83),(4,160,12),(12,158,48),(16,125,11),(11,73,146),(5,7,58),(6,61,107),(7,131,8),(8,17,100),(17,195,89),(18,206,90),(9,58,101),(10,141,184),(13,99,143),(15,163,125),(19,47,207),(20,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,4,7),(3,64,24),(14,69,68),(4,130,2),(12,120,19),(16,124,12),(11,210,82),(5,51,123),(6,104,170),(7,89,178),(8,193,70),(17,37,132),(18,180,74),(9,5,79),(10,16,97),(13,132,171),(15,113,112),(19,97,45),(20,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,20,15),(3,44,43),(14,79,86),(4,19,88),(12,81,169),(16,179,63),(11,7,108),(5,34,117),(6,83,160),(7,162,48),(8,3,88),(17,155,59),(18,92,200),(9,69,142),(10,160,19),(13,109,159),(15,161,169),(19,192,127),(20,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,8,9),(3,9,10),(14,104,126),(4,174,70),(12,6,91),(16,73,181),(11,53,153),(5,3,96),(6,44,130),(7,110,200),(8,41,137),(17,202,102),(18,141,33),(9,187,70),(10,11,108),(13,50,111),(15,45,72),(19,141,91),(20,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,6,19),(3,6,16),(14,76,132),(4,80,180),(12,107,24),(16,98,206),(11,69,186),(5,56,182),(6,34,154),(7,146,54),(8,21,129),(17,128,27),(18,128,25),(9,95,3),(10,190,101),(13,24,96),(15,52,130),(19,132,89),(20,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,0,5),(3,0,38),(14,0,58),(4,0,110),(12,0,99),(16,144,34),(11,152,50),(5,142,54),(6,145,53),(7,79,183),(8,134,38),(17,0,110),(18,145,37),(9,74,193),(10,78,197),(13,146,192),(15,73,151),(19,147,93),(20,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,10,21),(3,27,5),(14,109,30),(4,125,59),(12,186,96),(16,45,166),(11,129,36),(5,9,152),(6,177,109),(7,173,83),(8,74,200),(17,90,192),(18,84,198),(9,71,203),(10,182,115),(13,167,16),(15,200,91),(19,185,126),(20,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,2,17),(3,14,31),(14,5,123),(4,141,100),(12,180,102),(16,119,17),(11,5,154),(5,147,108),(6,72,33),(7,138,62),(8,177,90),(17,95,203),(18,86,201),(9,157,116),(10,30,200),(13,39,114),(15,13,167),(19,188,128),(20,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,12,11),(3,66,73),(14,101,66),(4,144,112),(12,33,145),(16,3,121),(11,116,39),(5,4,189),(6,161,132),(7,140,68),(8,96,20),(17,96,209),(18,19,134),(9,196,166),(10,64,27),(13,131,188),(15,83,38),(19,62,13),(20,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,6,19),(3,36,16),(14,42,19),(4,181,168),(12,62,185),(16,66,189),(11,64,3),(5,102,75),(6,6,201),(7,166,92),(8,25,161),(17,60,161),(18,41,163),(9,129,109),(10,22,1),(13,176,32),(15,158,134),(19,11,182),(20,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,8,9),(3,65,10),(14,118,149),(4,169,1),(12,168,110),(16,32,161),(11,201,170),(5,210,23),(6,67,93),(7,81,14),(8,162,99),(17,106,12),(18,89,1),(9,136,162),(10,155,179),(13,10,90),(15,66,115),(19,191,136),(20,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,2,17),(3,45,31),(14,129,7),(4,56,87),(12,129,73),(16,90,211),(11,1,192),(5,192,15),(6,50,80),(7,154,99),(8,182,120),(17,23,134),(18,6,131),(9,197,19),(10,82,124),(13,190,57),(15,120,173),(19,54,12),(20,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,12,11),(3,21,73),(14,63,112),(4,62,97),(12,172,118),(16,194,102),(11,112,83),(5,55,97),(6,137,173),(7,159,105),(8,101,53),(17,26,138),(18,151,59),(9,23,73),(10,117,154),(13,68,150),(15,182,40),(19,158,109),(20,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,14,1),(3,48,67),(14,143,82),(4,41,124),(12,86,52),(16,160,65),(11,18,28),(5,166,36),(6,194,70),(7,77,31),(8,30,203),(17,79,196),(18,196,110),(9,32,114),(10,23,125),(13,108,182),(15,102,19),(19,117,75),(20,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,2,17),(3,14,31),(14,5,123),(4,13,100),(12,12,166),(16,48,184),(11,60,78),(5,132,21),(6,152,45),(7,16,187),(8,68,34),(17,118,38),(18,27,157),(9,151,41),(10,100,196),(13,49,145),(15,195,142),(19,76,33),(20,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,12,11),(3,41,73),(14,114,89),(4,135,50),(12,3,164),(16,176,93),(11,40,58),(5,211,120),(6,185,96),(7,116,88),(8,15,199),(17,200,123),(18,181,98),(9,147,57),(10,198,110),(13,89,168),(15,106,78),(19,104,66),(20,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,6,19),(3,36,16),(14,42,19),(4,58,168),(12,79,56),(16,7,138),(11,128,142),(5,82,208),(6,87,208),(7,39,5),(8,125,93),(17,82,208),(18,197,117),(9,122,36),(10,94,206),(13,184,71),(15,126,100),(19,118,82),(20,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,6,19),(3,26,16),(14,127,108),(4,23,138),(12,152,127),(16,18,154),(11,57,90),(5,195,110),(6,166,82),(7,188,165),(8,37,8),(17,121,45),(18,94,17),(9,208,119),(10,133,41),(13,55,156),(15,155,141),(19,196,154),(20,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,10,21),(3,60,5),(14,72,73),(4,103,40),(12,154,134),(16,175,96),(11,180,213),(5,38,185),(6,22,163),(7,67,38),(8,186,163),(17,44,167),(18,158,77),(9,98,25),(10,86,8),(13,120,209),(15,59,62),(19,164,123),(20,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,10,21),(3,47,5),(14,158,4),(4,71,11),(12,38,20),(16,186,107),(11,124,155),(5,151,78),(6,99,40),(7,209,191),(8,83,69),(17,86,5),(18,53,190),(9,183,112),(10,129,57),(13,189,84),(15,88,98),(19,21,201),(20,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,8,9),(3,2,10),(14,92,56),(4,15,108),(12,136,41),(16,47,16),(11,32,71),(5,215,109),(6,14,123),(7,26,126),(8,71,180),(17,181,148),(18,42,13),(9,105,7),(10,49,152),(13,129,79),(15,145,92),(19,94,84),(20,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,2,17),(3,57,31),(14,106,75),(4,92,6),(12,94,4),(16,110,69),(11,54,100),(5,198,101),(6,204,108),(7,104,203),(8,85,204),(17,107,76),(18,173,147),(9,169,77),(10,186,92),(13,106,45),(15,189,148),(19,187,170),(20,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,12,11),(3,21,73),(14,128,112),(4,62,173),(12,22,118),(16,5,187),(11,97,136),(5,170,77),(6,162,76),(7,46,160),(8,130,36),(17,143,117),(18,9,186),(9,85,207),(10,39,166),(13,47,5),(15,74,51),(19,135,125),(20,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,14,1),(3,39,67),(14,134,16),(4,8,166),(12,8,122),(16,197,169),(11,163,26),(5,175,140),(6,90,57),(7,114,30),(8,173,86),(17,33,4),(18,165,140),(9,170,135),(10,202,168),(13,166,130),(15,14,63),(19,179,168),(20,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,6,19),(3,26,16),(14,32,108),(4,23,21),(12,1,127),(16,41,22),(11,46,141),(5,94,91),(6,195,193),(7,84,4),(8,63,205),(17,42,10),(18,166,149),(9,54,53),(10,60,56),(13,37,9),(15,44,147),(19,181,172),(20,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,10,21),(3,47,5),(14,62,4),(4,71,85),(12,71,20),(16,1,195),(11,114,212),(5,48,65),(6,133,150),(7,106,36),(8,115,59),(17,207,180),(18,127,105),(9,24,43),(10,53,73),(13,173,155),(15,185,111),(19,4,211),(20,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,20,15),(3,23,43),(14,157,110),(4,75,95),(12,112,61),(16,103,77),(11,205,104),(5,125,153),(6,4,35),(7,108,44),(8,47,195),(17,210,182),(18,54,35),(9,67,93),(10,80,111),(13,46,19),(15,43,191),(19,100,92),(20,0,96),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [2131432, 2133322, 2137102, 2140882, 2146552, 2158627, 2160517, 2166187, 2168077, 2173012, 2174902, 2179417] [
  [(0,0,0),(0,0,1),(1,6,7),(2,20,15),(3,13,43),(14,84,45),(4,36,66),(12,190,133),(16,114,92),(11,145,42),(5,19,52),(6,88,122),(7,52,194),(8,160,97),(17,46,25),(18,167,152),(9,148,180),(10,126,149),(13,133,102),(15,70,10),(19,184,176),(20,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,14,1),(3,72,67),(14,95,60),(4,113,152),(12,146,93),(16,171,151),(11,162,63),(5,2,41),(6,63,102),(7,124,75),(8,179,117),(17,162,145),(18,83,68),(9,209,37),(10,48,87),(13,112,83),(15,122,69),(19,49,42),(20,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,2,17),(3,35,31),(14,121,97),(4,83,131),(12,68,26),(16,62,43),(11,202,120),(5,188,27),(6,25,75),(7,76,17),(8,9,164),(17,2,191),(18,129,111),(9,115,171),(10,118,163),(13,52,23),(15,4,186),(19,5,215),(20,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,12,11),(3,3,73),(14,142,135),(4,51,106),(12,184,138),(16,178,165),(11,22,156),(5,160,8),(6,188,47),(7,15,179),(8,52,2),(17,54,34),(18,170,159),(9,33,96),(10,176,31),(13,8,186),(15,103,94),(19,186,177),(20,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,16,13),(3,22,59),(14,18,35),(4,96,172),(12,65,31),(16,130,120),(11,89,9),(5,115,197),(6,128,211),(7,37,201),(8,103,64),(17,9,201),(18,132,118),(9,4,90),(10,170,50),(13,148,124),(15,29,54),(19,8,1),(20,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,18,3),(3,62,51),(14,8,70),(4,116,38),(12,101,72),(16,81,71),(11,61,12),(5,111,24),(6,105,20),(7,6,189),(8,122,91),(17,16,7),(18,63,48),(9,132,50),(10,54,175),(13,103,95),(15,131,215),(19,108,102),(20,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,12,11),(3,41,73),(14,21,89),(4,7,128),(12,63,39),(16,140,131),(11,87,37),(5,92,16),(6,84,3),(7,94,65),(8,145,114),(17,136,131),(18,189,179),(9,194,113),(10,193,121),(13,82,63),(15,177,58),(19,199,195),(20,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,16,13),(3,68,59),(14,55,147),(4,52,184),(12,135,114),(16,94,85),(11,140,118),(5,47,205),(6,18,167),(7,113,96),(8,207,183),(17,104,100),(18,150,144),(9,165,106),(10,188,135),(13,3,199),(15,105,20),(19,26,20),(20,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,10,21),(3,47,5),(14,62,4),(4,133,85),(12,92,76),(16,153,147),(11,159,133),(5,32,196),(6,209,159),(7,185,171),(8,13,209),(17,22,14),(18,66,56),(9,17,176),(10,123,65),(13,181,172),(15,154,80),(19,113,106),(20,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,20,15),(3,4,43),(14,13,133),(4,65,32),(12,88,74),(16,54,50),(11,138,126),(5,116,72),(6,37,213),(7,80,69),(8,167,157),(17,111,105),(18,10,4),(9,13,189),(10,2,183),(13,7,210),(15,64,17),(19,142,139),(20,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,14,1),(3,61,67),(14,26,152),(4,146,117),(12,51,43),(16,115,113),(11,157,144),(5,99,66),(6,11,198),(7,152,141),(8,189,176),(17,30,24),(18,138,135),(9,80,47),(10,146,127),(13,185,180),(15,119,79),(19,15,14),(20,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,18,3),(3,17,51),(14,131,117),(4,34,26),(12,53,50),(16,52,51),(11,59,56),(5,159,143),(6,78,65),(7,27,22),(8,127,121),(17,150,147),(18,195,193),(9,172,158),(10,105,95),(13,33,29),(15,21,3),(19,204,203),(20,0,108),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (checkRows_sound orbitTable_ok rowChunk_3)))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 :=
  A249609OrbitProof.all_rows
