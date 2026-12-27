import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Tactic

/- Binary long-division shared-orbit parity certificate for column 22 (129 rows, 21 orbits). -/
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
private def orb1 : Orbit := (3556553, 837105, [
  (360,190459,1), (720,3100366,1), (1080,2453720,0), (1440,1807074,1), (1800,1160428,0), (2160,513782,0), 
  (2520,3423689,1), (2639,2945577,1), (2880,2777043,1), (3240,2130397,1), (3600,1483751,1), (3960,837105,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 1546193531, [
  (1199,1110416248,0), (7560,5212676351,0), (8759,2943657658,1), (15120,8879159171,1), (16319,4776899068,1), (22680,2462814236,1), 
  (23879,6610140478,0), (30240,6129297056,1), (31439,8443381888,1), (37800,9795779876,0), (38999,193795543,1), (45360,3379434941,1), 
  (46559,2027036953,0), (52920,7045917761,1), (54119,3860278363,0), (60480,629572826,0), (61679,5693519773,1), (68040,4296055646,0), 
  (69239,7526761183,0), (75600,7962538466,1), (76799,9360002593,0), (83160,1546193531,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 74150666206, [
  (522900,265493510206,1), (980219,192901719203,0), (1134000,25934758081,1), (1190700,185202790081,1), (1547219,270669312953,0), (1757700,340737977581,0), 
  (1944119,109534858703,0), (2114219,348436906703,1), (2223900,13526506456,0), (2324700,136986881956,1), (2511119,187302452453,1), (2794619,226186249328,0), 
  (2835000,133254037456,0), (2908019,26167998203,1), (2977319,323101952828,1), (3357900,324596881456,0), (3361619,303953843078,1), (3402000,288789224956,1), 
  (3458700,88770973831,1), (3924900,120845785831,1), (4098719,261337201703,0), (4491900,276380973331,1), (4536000,240573316831,1), (4892519,298354576328,0), 
  (5346119,216854138078,0), (5443200,273857846956,1), (5896800,110856970456,0), (6083219,174237496703,0), (7030800,62641062331,0), (7047119,90870636203,1), 
  (7444019,289022465078,0), (7500719,9370197953,1), (7711200,177426030706,1), (7897619,207522026828,1), (8177400,209500842706,1), (8363819,343321527203,1), 
  (8845200,129210122581,1), (8861519,124155166328,0), (8930819,61802837828,1), (9015300,247727935456,0), (9072000,47709684331,1), (9311400,161284934581,1), 
  (9412200,284745310081,0), (9497819,139570431578,0), (9882119,120422321828,0), (10052219,38086703,1), (10149300,199512027331,0), (10206000,358780059331,1), 
  (10846019,37055461328,0), (11113200,32778306331,0), (11340000,310564151206,1), (11850300,306831306706,1), (12247200,343848681331,0), (12474000,262348243081,1), 
  (12603719,349992258578,1), (12713400,16637210206,1), (12814200,140097585706,0), (12899819,246889710953,1), (12984300,258615398581,1), (13397519,27723350078,1), 
  (13454219,107357366078,1), (13891500,291899928706,0), (13964519,105490943828,1), (14021219,185124959828,1), (14033819,43138615328,0), (14588219,262892553578,0), 
  (14981400,279491677081,0), (14985119,101758099328,1), (15025500,243684020581,0), (15155219,340660147328,1), (15548400,75740581456,0), (16386300,113967674206,1), 
  (16572719,175792848578,1), (16799519,135042629453,0), (16969619,14658394328,1), (17139719,253560442328,0), (17860500,302787391831,1), (17990219,10925549828,1), 
  (18103619,170193581828,1), (18427500,99036296206,1), (18569819,305993082203,0), (18954119,286844972453,0), (19136819,24474392828,0), (20088119,83093876828,0), 
  (20128500,206355575581,0), (20554319,218893377203,1), (20695500,2604479956,1), (20938619,199745267453,0), (21035700,239640105706,0), (21108719,79361032328,0), 
  (21121319,296660970953,0), (21501900,271714917706,0), (21829500,313674854956,1), (22068900,67963822081,1), (22169700,191424197581,0), (22339800,309942010456,0), 
  (22396500,109923759331,0), (22923119,112645562453,1), (23036519,271913594453,0), (23093219,351547610453,1), (23105819,209561265953,0), (24057119,268180749953,1), 
  (24227219,147796514828,0), (24664500,13491943081,1), (25004700,250527568831,0), (25657319,200229154703,1), (25798500,324562318081,1), (25871519,301465280078,1), 
  (26037900,78851285206,0), (26138700,202311660706,1), (26211719,60696809828,1), (26438519,19946590703,1), (26507819,316880545328,1), (26705700,357846848206,0), 
  (26875800,117078377956,1), (27175619,336616232453,0), (27783000,150362908081,1), (28026119,93981339953,0), (28196219,332883387953,1), (28305900,341705752081,0), 
  (28576800,224397657331,1), (28593119,171748933703,0), (29160119,249516527453,0), (30006900,89738748331,1), (30010619,6881634953,0), (30618000,209466279331,0), 
  (30844800,127965841081,0), (31043819,220448729078,1), (31241700,164983215706,1), (31525200,242750809456,1), (31752000,161250371206,1), (32165219,158683977953,0), 
  (32177819,16697633453,1), (32562119,356835806828,0), (32659200,194534901331,1), (32744819,94465227203,0), (32886000,113034463081,0), (33028319,133349024078,0), 
  (33696119,153084711203,1), (34149719,71584272953,1), (34546619,269736101828,0), (35113619,347503695578,1), (36247619,143752599953,0), (36288000,327673021831,1), 
  (36628200,205422364456,0), (36701219,62252161703,1), (36713819,279552100328,1), (37094400,237497176456,0), (37762200,157206456331,0), (37835219,217787349203,0), 
  (37989000,75706018081,1), (38232119,56652894953,0), (38556000,231241205581,1), (38629019,254804723828,1), (38795400,344816455831,0), (39082619,173304285578,0), 
  (39265319,270219989078,0), (39649619,251071879328,0), (39973500,260792891206,0), (40030200,60774640081,0), (40386719,208455237953,0), (41107500,212576983081,1), 
  (41164200,12558731956,0), (41634119,163972174328,0), (41804219,43587939203,0), (42201119,241739768078,1), (42241500,164361074956,1), (42667319,18252985328,1), 
  (42768119,319507361828,0), (42808500,319896262456,0), (43221719,238006923578,0), (43898400,307488010831,1), (44355719,34255827953,0), (44509500,67929258706,0), 
  (44582519,352791891953,1), (44651819,290439563453,0), (44736300,345715103581,1), (44752619,232407656828,0), (45032400,259272102706,1), (45218819,8920874078,0), 
  (45643500,19713350581,0), (45773219,228674812328,1), (45870300,297499195456,0), (46437300,93748099831,1), (46567019,265692186953,0), (47117700,208533068206,1), 
  (47757719,141575107328,1), (48150900,36856784581,0), (48324719,219342701078,1), (48337319,77356356578,0), (48721619,58208246828,1), (49045500,234351909331,0), 
  (49118519,256360075703,1), (49385700,112101251956,1), (49612500,30600813706,0), (49685519,334127669453,1), (49754819,271775340953,1), (50139119,252627231203,0), 
  (50252519,52608980078,1), (50536019,91492776953,0), (50689800,182403156706,0), (50876219,210010589828,1), (50985900,95960155831,1), (51086700,219420531331,0), 
  (51823800,134187248581,0), (51880500,293455280581,1), (52119900,47744247706,0), (52293719,45143291078,0), (52390800,289722436081,0), (52787700,326739810706,0), 
  (52873319,340210823453,0), (53921700,278523902581,0), (54278219,317329869203,0), (54290819,175343524703,1), (54387900,310598714581,0), (54432000,274791058081,0), 
  (54488700,74772806956,0), (54658800,193290619831,1), (54675119,156195414953,0), (54954900,106847618956,0), (54999000,71039962456,1), (55055700,230307994456,0), 
  (55566000,226575149956,1), (55639019,72828554453,1), (56133000,22824054331,1), (56655900,214166898331,0), (56756700,337627273831,1), (56829719,307997757953,0), 
  (57789900,165950990206,1), (57963719,104246662328,1), (58060800,48642895456,0), (58360619,302398491203,1), (58741200,163427863831,0), (58814219,220898052953,1), 
  (58826819,78911708453,1), (58927619,20879801828,1), (58968000,81927425581,0), (59774400,351037863331,1), (59875200,115211955706,0), (59948219,17146957328,0), 
  (60442200,270747143206,1), (60612300,29978672956,1), (60908400,302821955206,0), (61009200,66996047581,0), (61576200,222531235081,0), (61762619,50431487453,1), 
  (61932719,289333535453,1), (62159519,248583316328,0), (62370000,296565984331,1), (62710200,174315326956,1), (63463619,283734268703,0), (63844200,126099418831,1), 
  (64014300,244617231706,0), (64711019,239251205078,1), (64780319,176898876578,0), (64881119,118866969953,0), (64978200,77883510706,1), (65488500,74150666206,0)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 275672135818, [
  (340200,174885334318,1), (567000,347218322068,0), (1083600,300626892568,1), (1093619,189303514709,1), (1190700,282204613693,1), (1417500,95251318318,1), 
  (1433819,138910113959,1), (1603919,113713413584,0), (1701000,131024411443,0), (1934100,48659888818,0), (2120519,329941887584,1), (2170919,149486506709,1), 
  (2227619,260849700959,1), (2268000,202570597693,0), (2324700,66010703068,0), (3418319,84472798334,0), (3871919,256805786084,1), (3912300,194482767943,1), 
  (3928619,8882697209,0), (4485600,11331443818,1), (4536000,129469059568,0), (4552319,156018984584,0), (5046300,337575140443,0), (5052600,82877630068,1), 
  (5103000,201015245818,0), (5522519,185294163209,0), (5629619,116201976584,1), (5670000,272561432068,1), (5896800,85608136693,0), (6237000,344107618318,0), 
  (6656519,256840349459,0), (6747300,192927416068,1), (6940019,95083754459,1), (6990419,273914656709,0), (7047119,25991567834,0), (7314300,264473602318,1), 
  (7597800,300246695443,0), (7881300,336019788568,1), (8124419,345460842959,1), (8357519,4873345709,0), (8731800,84052784818,1), (9315119,169083940334,1), 
  (9825419,93493839209,0), (10108919,291023527334,1), (10789319,190236725834,0), (11242919,3283430459,1), (11356319,226009818959,0), (11866619,150419717834,1), 
  (12150119,347949405959,1), (12247200,240210113068,0), (12423600,294405485068,1), (12433619,186192810959,0), (12814200,311756299318,1), (12893519,291058090709,1), 
  (12943919,110602709834,0), (12990600,6665388193,1), (13097700,347529392443,0), (13460519,326831183834,1), (13567619,257738997209,1), (13891500,232122283318,0), 
  (14231700,131335481818,1), (14985119,167528588459,0), (15309000,51701465818,0), (15542100,328623226318,0), (15552119,203301681584,1), (15819300,259807546693,0), 
  (15876000,123247652068,0), (15892319,152908280834,0), (15932700,345974040568,1), (16392600,76656222568,1), (16443000,194793838318,1), (16579019,343940054459,1), 
  (16953300,43613636068,0), (16959600,148202408818,0), (17243100,183975501943,0), (17253119,310620960959,0), (17309819,62697872084,0), (17520300,115159822318,0), 
  (17526600,219748595068,1), (17713019,56199957584,1), (17803800,150932915443,1), (18144000,50146113943,0), (18654300,258252194818,0), (18994500,157465393318,0), 
  (19010819,170017151459,0), (19221300,329798381068,0), (19278000,193238486443,1), (19294319,8260556459,1), (19504800,6285191068,1), (19697519,1762641959,0), 
  (21398519,109081921334,1), (21505619,39989734709,0), (21789119,237519422834,1), (22129319,187126022084,1), (22412819,25369427084,1), (22532519,180628107584,0), 
  (22923119,309065609084,0), (23490119,344838702209,0), (24113819,132688706459,1), (24154200,305534891818,0), (24517019,126190791959,1), (24721200,17794794943,0), 
  (24907619,254628293459,1), (25571700,125114074318,1), (25934519,35980383209,1), (26031600,215082539443,1), (26138700,196660260568,0), (26218019,233510071334,0), 
  (26315100,250855632568,0), (26325119,164417884709,0), (26892119,200190977834,1), (27216000,117026244568,1), (27232319,149797577084,0), (27499500,152799337693,1), 
  (27783000,188572430818,1), (27839700,52012536193,1), (28066500,224345523943,0), (28299600,141981001318,1), (28309619,109980569084,1), (28366319,221343763334,0), 
  (28649819,59587168334,1), (28860300,108938414818,1), (29427300,180484601068,1), (29433600,285073373818,0), (29484000,43924706443,1), (30284100,33106370068,0), 
  (30350819,166906447709,1), (30470519,322165128209,1), (31185000,258563265193,0), (31411800,71609969818,1), (31768319,76696038959,0), (31938419,51499338584,1), 
  (31978800,143156156068,1), (32051819,274225727084,0), (32335319,112469132084,1), (32845619,36879030959,1), (33112800,286248528568,0), (33129119,234408719084,0), 
  (33679800,357794714818,1), (33752819,22258723334,0), (33922919,356348306084,0), (34263119,305954905334,1), (35170319,291334597709,0), (35290019,87306995084,1), 
  (35573519,284836683209,0), (37274519,32869679459,1), (37324919,211700581709,0), (38005319,110913780209,1), (38975519,140188958834,0), (39356100,99986500693,1), 
  (39649619,106869865334,1), (39690000,253897209568,1), (39706319,218233059584,1), (39876419,193036359209,1), (40257000,325443395818,1), (40773600,278851966318,0), 
  (40783619,178416051584,1), (41340600,350398152568,0), (41674500,145022578318,0), (41958000,180795671443,0), (42014700,44235776818,0), (42201119,88205642834,1), 
  (42468300,29615469193,1), (42474600,134204241943,0), (42581700,115781963068,1), (42758100,169977335068,0), (42808500,288114950818,1), (42865200,151555056193,0), 
  (43035300,101161655443,0), (43092000,323888043943,0), (43108319,73585335209,1), (43228019,228844015709,0), (43278419,48388634834,1), (43318800,136934748568,1), 
  (43511519,67087420709,0), (43602300,172707841693,0), (43608600,277296614443,1), (43659000,36147947068,0), (43885800,208480934818,1), (43902119,195524922209,0), 
  (43942500,71921040193,1), (44175600,348842800693,1), (44452800,280027121068,0), (45019800,351573307318,1), (45076500,215013412693,0), (45586800,63833210443,0), 
  (45603119,302844201584,0), (45643500,286559598943,1), (46437300,171152489818,0), (46510319,288223893959,1), (46720800,206925582943,0), (46963919,101270598584,0), 
  (47004300,242698676068,0), (47571300,314244862318,0), (47587619,248406885959,0), (47927819,198013485209,1), (48211319,36256890209,1), (49628819,305332764584,0), 
  (49798919,280136064209,0), (49952700,327309818068,1), (50032019,298834850084,1), (50706119,265515756584,1), (51166019,11094753209,1), (51499919,28169060459,0), 
  (51653700,182662093693,1), (51783419,225698748584,1), (52113600,272630558818,1), (52463819,124911947084,1), (52680600,344176745068,1), (52731000,103028077693,0), 
  (52917419,297244934834,0), (53298000,174574263943,1), (53541119,85094939084,0), (53824619,282624627209,0), (53865000,246120450193,0), (54148500,281893543318,1), 
  (54164819,232231226459,1), (54381600,199529020693,1), (54999000,29926539568,1), (55339200,288426021193,0), (55515600,342621393193,1), (55566000,101472725818,1), 
  (55582319,142020817709,0), (55799100,19108203193,1), (55865819,339550505834,1), (55906200,685924318,1), (56149319,177793910834,1), (56359800,345351899818,1), 
  (56659619,102203809709,0), (56926800,57611802943,1), (57226619,137976902834,0), (57267000,316111284568,1), (57550500,351884377693,1), (57566819,87583502084,0), 
  (57736919,62386801709,0), (57850319,285113190209,0), (58253519,278615275709,0), (58344300,236477268568,1), (58684500,135690467068,1), (58911300,308023454818,0), 
  (59194800,343796547943,0), (59778119,119312680334,1), (60061619,316842368459,0), (60685319,104692372709,1), (61088519,98194458209,0), (61138919,277025360459,1), 
  (61372019,295724146334,1), (61462800,270695009818,0), (62102819,14481963959,0), (62896619,136421550959,1), (63180119,333951239084,0), (63463619,172194644084,0), 
  (63560700,247986872443,0), (63803819,121801243334,1), (64087319,319330931459,1), (64207019,115303328834,1), (64881119,81984235334,1), (65488500,275672135818,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1058696914275, 83545217099, [
  (22680,427277981474,0), (45360,771010745849,0), (61679,747538006387,0), (68040,56046595949,0), (113400,743512124699,0), (136080,28547974799,1), 
  (158760,372280739174,1), (181440,716013503549,0), (204120,1049353649,0), (220439,362557310287,0), (226800,344782118024,1), (249480,688514882399,1), 
  (272160,1032247646774,0), (294840,317283496874,1), (317520,661016261249,0), (340200,1004749025624,0), (362880,289784875724,0), (379199,1036273528462,1), 
  (385560,633517640099,1), (408240,977250404474,1), (430920,262286254574,1), (453600,606019018949,1), (476280,949751783324,0), (521640,578520397799,0), 
  (537959,651292832362,0), (544320,922253162174,0), (567000,207289012274,0), (612360,894754541024,1), (635040,179790391124,1), (657720,523523155499,1), 
  (680400,867255919874,0), (696719,266312136262,0), (703080,152291769974,1), (725760,496024534349,1), (748440,839757298724,0), (771120,124793148824,1), 
  (793800,468525913199,0), (816480,812258677574,1), (839160,97294527674,0), (855479,940028354437,1), (861840,441027292049,1), (907200,69795906524,0), 
  (929880,413528670899,1), (952560,757261435274,1), (975240,42297285374,1), (997920,386030049749,1), (1014239,555047658337,0), (1020600,729762814124,1), 
  (1043280,14798664224,0), (1065960,358531428599,0), (1088640,702264192974,0), (1111320,1045996957349,0), (1156680,674765571824,1), (1172999,170066962237,1), 
  (1202040,303534186299,1), (1224720,647266950674,1), (1247400,990999715049,0), (1270080,276035565149,1), (1292760,619768329524,1), (1331759,843783180412,1), 
  (1338120,248536943999,0), (1360800,592269708374,0), (1383480,936002472749,1), (1406160,221038322849,0), (1428840,564771087224,0), (1451520,908503851599,1), 
  (1474200,193539701699,1), (1490519,458802484312,0), (1496880,537272466074,1), (1542240,166041080549,0), (1564920,509773844924,1), (1587600,853506609299,0), 
  (1610280,138542459399,0), (1632960,482275223774,1), (1649279,73821788212,1), (1655640,826007988149,0), (1678320,111043838249,0), (1701000,454776602624,1), 
  (1723680,798509366999,1), (1746360,83545217099,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 61652149399, [
  (469919,525219455912,1), (980219,536417989412,0), (1490519,547616522912,0), (2551500,173637484399,0), (5103000,285622819399,0), (6804000,360279709399,0), 
  (7654500,397608154399,0), (8124419,693197458412,1), (8634719,704395991912,1), (9145019,715594525412,0), (10206000,509593489399,0), (12717119,793984259912,1), 
  (13227419,805182793412,0), (14248019,827579860412,1), (14458500,696235714399,1), (15309000,733564159399,0), (16289219,872373994412,1), (17010000,808221049399,0), 
  (17820119,905969594912,1), (17860500,845549494399,0), (18840719,928366661912,0), (20371619,961962262412,1), (20412000,957534829399,1), (22923119,1017954929912,1), 
  (22963500,1069520164399,1), (25474619,1073947597412,0), (27005519,29684348537,0), (28066500,215631985024,1), (29046719,74478482537,0), (29557019,85677016037,1), 
  (30577619,108074083037,0), (31087919,119272616537,1), (32108519,141669683537,1), (32319000,402274210024,1), (33169500,439602655024,0), (35721000,551587990024,1), 
  (36190919,231257951537,0), (37211519,253655018537,0), (38232119,276052085537,0), (38272500,663573325024,0), (40783619,332044753037,1), (40824000,775558660024,0), 
  (41293919,343243286537,0), (43335119,388037420537,1), (43375500,887543995024,1), (44355719,410434487537,0), (44866019,421633021037,0), (45886619,444030088037,0), 
  (45927000,999529330024,1), (46907219,466427155037,1), (47417519,477625688537,1), (48478500,33655815649,0), (51030000,145641150649,1), (52010219,578412490037,0), 
  (53581500,257626485649,0), (54051419,623206624037,0), (54561719,634405157537,0), (55072019,645603691037,1), (56092619,668000758037,1), (56133000,369611820649,1), 
  (57834000,444268710649,0), (58644119,723993425537,0), (58684500,481597155649,1), (59154419,735191959037,0), (60385500,556254045649,1), (61236000,593582490649,0), 
  (62216219,802383160037,1), (62726519,813581693537,0), (63747119,835978760537,0), (63787500,705567825649,0), (65278019,869574361037,0), (66339000,817553160649,1), 
  (67829519,925567028537,1), (68890500,929538495649,1), (70591500,1004195385649,1), (71401619,1003956763037,0), (71442000,1041523830649,0), (72422219,1026353830037,1), 
  (72932519,1037552363537,1), (73143000,38321871274,1), (73993500,75650316274,1), (76504619,38083248662,0), (76545000,187635651274,1), (77014919,49281782162,1), 
  (78246000,262292541274,1), (79096500,299620986274,1), (80587019,127671516662,1), (81648000,411606321274,1), (83138519,183664184162,1), (84159119,206061251162,0), 
  (85690019,239656851662,1), (86751000,635576991274,1), (88452000,710233881274,1), (89262119,318046586162,0), (89302500,747562326274,1), (90793019,351642186662,1), 
  (91813619,374039253662,1), (91854000,859547661274,0), (92834219,396436320662,0), (96106500,1046189886274,0), (96916619,486024588662,1), (96957000,5659481899,0), 
  (99508500,117644816899,0), (99978419,553215789662,1), (100999019,575612856662,0), (102019619,598009923662,1), (102060000,229630151899,0), (103550519,631605524162,1), 
  (103761000,304287041899,1), (104611500,341615486899,1), (105591719,676399658162,0), (106102019,687598191662,0), (107163000,453600821899,1), (107632919,721193792162,0), 
  (109714500,565586156899,1), (112225619,821980593662,1), (112266000,677571491899,0), (112735919,833179127162,0), (114817500,789556826899,0), (117328619,933965928662,1), 
  (117369000,901542161899,1), (117838919,945164462162,0), (119880119,989958596162,0), (119920500,1013527496899,1), (121411019,1023554196662,0), (121621500,10325537524,1), 
  (125023500,159639317524,0), (125493419,35283615287,0), (127575000,271624652524,0), (129276000,346281542524,0), (130086119,136070416787,1), (130126500,383609987524,0), 
  (132637619,192063084287,0), (134168519,225658684787,0), (134379000,570252212524,1), (135189119,248055751787,1), (135699419,259254285287,0), (136930500,682237547524,0), 
  (137781000,719565992524,1), (139271519,337644019787,0), (139482000,794222882524,1), (141312719,382438153787,1), (141823019,393636687287,1), (142884000,943536662524,0), 
  (144374519,449629354787,0), (144585000,1018193552524,0), (145435500,1055521997524,0), (146415719,494423488787,0), (147946619,528019089287,0), (149477519,561614689787,1), 
  (149688000,164305373149,1), (151008419,595210290287,1), (152029019,617607357287,0), (152239500,276290708149,1), (153049619,640004424287,0), (153090000,313619153149,0), 
  (155641500,425604488149,0), (156111419,707195625287,0), (157132019,729592692287,0), (158193000,537589823149,0), (158662919,763188292787,1), (159173219,774386826287,0), 
  (159683519,785585359787,1), (159894000,612246713149,0), (160704119,807982426787,1), (160744500,649575158149,1), (161214419,819180960287,0), (162235019,841578027287,1), 
  (163255619,863975094287,0), (163296000,761560493149,0), (163765919,875173627787,1), (166317419,931166295287,1), (167338019,953563362287,0), (167548500,948202718149,1), 
  (168358619,975960429287,0), (168399000,985531163149,1), (169889519,1009556029787,0), (170910119,1031953096787,1), (170950500,19657648774,1), (171930719,1054350163787,0), 
  (175203000,206299873774,0), (176053500,243628318774,1), (177033719,88476649412,1), (177544019,99675182912,0), (178564619,122072249912,0), (178605000,355613653774,1), 
  (179074919,133270783412,0), (180095519,155667850412,0), (181116119,178064917412,1), (181156500,467598988774,0), (181626419,189263450912,1), (182857500,542255878774,0), 
  (183667619,234057584912,0), (183708000,579584323774,0), (184177919,245256118412,1), (185409000,654241213774,0), (186259500,691569658774,0), (188770619,346042919912,0), 
  (188811000,803554993774,1), (190301519,379638520412,0), (191362500,915540328774,0), (191832419,413234120912,0), (193914000,1027525663774,0), (194894219,480425321912,1), 
  (196465500,61652149399,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (3233576548125, 445261142026, [
  (793800,1923778634401,0), (3572100,2248225035526,1), (14288400,1189963619776,0), (17860500,2992927513276,1), (18654300,1237868457526,1), (22923119,2262159075488,1), 
  (25077719,2805910090988,0), (25474619,2906074751738,1), (30577619,960329556113,1), (32148900,504053442901,1), (33129119,1604245232363,0), (35170319,2119377773363,1), 
  (35721000,2307017336401,1), (37721819,2763293449613,1), (39293100,876404681776,0), (43335119,946331389238,1), (45886619,1590247065488,0), (46396919,1719030200738,1), 
  (48438119,2234162741738,0), (48948419,2362945876988,1), (50009400,3051719814151,0), (50989619,2878078417988,0), (53581500,1621107159526,1), (54051419,417200681363,0), 
  (54375300,3099624651901,0), (56602919,1061116357613,1), (67869900,2365809637276,0), (70891319,1433467596488,1), (72235800,2413714475026,1), (75014100,2738160876151,1), 
  (78545819,131638077113,1), (85730400,1679899460401,1), (86313719,2092003580363,1), (90096300,1727804298151,1), (91813619,246423045488,1), (92874600,2052250699276,1), 
  (93968219,790174060988,0), (94365119,890338721738,1), (96916619,1534254397988,0), (99978419,2306953209488,0), (102529919,2950868885738,1), (103590900,993989283526,1), 
  (104571119,232424878613,0), (105081419,361208013863,1), (107163000,2796953177026,1), (107632919,1005123690113,1), (109674119,1520256231113,0), (110184419,1649039366363,0), 
  (110735100,1366340522401,0), (115287419,2936870718863,0), (125023500,2111043000151,0), (125817300,355983944401,0), (128595600,680430345526,1), (132127319,719561085863,1), 
  (134792219,1392095236613,0), (139311900,2855745477901,0), (142333319,61647242738,1), (142884000,1425132823276,0), (143677800,2903650315651,0), (145395119,834346054238,0), 
  (147946619,1478261730488,1), (152652719,2665928422238,1), (155601119,176432211113,1), (157172400,2169835301026,1), (158662919,949131022613,0), (160744500,739222646401,0), 
  (161214419,1593046698863,0), (161538300,2217740138776,1), (163255619,2108179239863,0), (171420419,935132855738,1), (175032900,1483925124151,1), (178605000,53312469526,0), 
  (179398800,1531829961901,1), (181626419,277219012613,1), (192893400,798014947276,1), (193476719,34273049738,1), (195914819,649570251488,0), (196465500,2600978840776,1), 
  (198466319,1293485927738,0), (200037600,1170366186151,1), (201528119,2066184739238,0), (204079619,2710100415488,1), (208785719,664190559113,1), (210753900,112104770401,1), 
  (211734119,1408270896113,1), (214326000,1915068663901,0), (215119800,160009608151,0), (216837119,2696102248613,0), (217347419,2824885383863,1), (217898100,484456009276,0), 
  (219388619,106441376738,1), (222450419,879140188238,0), (230104919,2810887216988,1), (232656419,221226345113,0), (232980300,2707675979401,0), (235207919,865142021363,1), 
  (235758600,3032122380526,0), (246474900,1973860964776,0), (249496319,1237493260238,1), (250047000,543248310151,0), (250840800,2021765802526,1), (252047819,1881408936488,0), 
  (260212619,708362552363,0), (262764119,1352278228613,1), (265315619,1996193904863,1), (267470219,2539944920363,0), (267907500,3090914681401,0), (270418619,50448709238,1), 
  (270928919,179231844488,1), (272970119,694364385488,1), (276031919,1467063196988,1), (278583419,2110978873238,0), (280624619,2626111414238,0), (282195900,602040611026,1), 
  (283686419,165233677613,0), (285768000,2405004504526,0), (286237919,809149353863,0), (286561800,649945448776,0), (289340100,974391849901,0), (300056400,3149706982276,0), 
  (303628500,1719094327651,1), (307200600,288481673026,0), (315948719,1840036576613,0), (317916900,2463796805401,1), (321489000,1033184150776,0), (322282800,2511701643151,0), 
  (324000119,638371717988,0), (325061100,2836148044276,0), (329613419,2054986205738,0), (331257719,2469954085988,1), (332164919,2698901881988,1), (333695819,3085251287738,0), 
  (333809219,3113869762238,1), (335777400,1777886628526,0), (339349500,347273973901,0), (340143300,1825791466276,1), (353637900,1091976451651,0), (357210000,2894940345151,1), 
  (360782100,1464327690526,1), (366978719,1784043909113,0), (369530219,2427959585363,0), (375070500,2209030168276,1), (375864300,453971112526,0), (380133119,1870210402988,0), 
  (384839219,3057877094738,0), (387390719,468216222863,0), (389358900,2953732646026,0), (389828819,1083513424613,1), (389942219,1112131899113,0), (390849419,1341079695113,1), 
  (392380319,1727429100863,1), (392931000,1523119991401,1), (393400919,1984995371363,0), (393724800,3001637483776,1), (395952419,2628911047613,1), (396503100,92507336776,1), 
  (403096619,1198298392988,1), (407219400,2267822469151,0), (408709919,2614912880738,0), (411261419,25252008863,1), (411585300,2315727306901,0), (413812919,669167685113,0), 
  (428214719,1070137398488,1), (429445800,1629817130026,1), (438420719,412223555363,1), (440858819,1027520757113,1), (441369119,1156303892363,0), (442940400,896002115401,1), 
  (443523719,1700054907863,1), (443920619,1800219568613,0), (445961819,2315352109613,1), (446512500,2698966008901,0), (460800900,210091938526,1), (462291419,3202835889488,0), 
  (464842919,613175017613,0), (478661400,2757758309776,1), (485805600,3130109548651,0), (494440319,1615443765863,0), (494553719,1644062240363,1), (496521900,2071848132901,1), 
  (497105219,2287977916613,0), (499543319,2903275118363,1), (500094000,641235478276,0), (500887800,2119752970651,0), (502208219,342232720988,0), (503666100,2444199371776,1), 
  (505156619,1086313057988,0), (507197819,1601445598988,0), (507311219,1630064073488,0), (509862719,2273979749738,0), (510259619,2374144410488,1), (515362619,428399214863,1), 
  (517954500,3188901849526,0), (518748300,1433842793776,0), (520465619,1716230567363,0), (520975919,1845013702613,0), (523017119,2360146243613,0), (528630419,543184183238,1), 
  (533733419,1831015535738,0), (539387100,1072379018026,0), (545583719,1588069572863,0), (548135219,2231985249113,1), (550573319,2847282450863,0), (553124819,257621578988,0), 
  (553675500,1817081495776,0), (554469300,62022440026,1), (555789719,930155729738,0), (560779319,2189368607738,0), (560892719,2217987082238,0), (561289619,2318151742988,0), 
  (567963900,2561783973526,1), (571536000,1131171318901,1), (574557419,2432936711363,1), (576598619,2948069252363,1), (581701619,1002324056738,1), (582211919,1131107191988,0), 
  (585824400,1875873796651,0), (589396500,445261142026,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 1265174830474, [
  (1530900,870426524599,0), (5062619,1139657628887,1), (9185400,2130261543349,0), (14288400,1892292706474,0), (20412000,313299482974,1), (22923119,1531606301387,0), 
  (25515000,75330646099,1), (27045900,2914158888349,0), (33169500,1335165664849,0), (33639419,1766775504887,0), (36417719,31313882762,1), (38272500,1097196827974,0), 
  (42751800,2936244884974,1), (49499100,2513811315724,0), (51499919,2158724177387,1), (54278219,423262555262,1), (57663900,1486345867099,0), (60612300,486565681849,0), 
  (65318400,2746180885849,0), (65788319,2472283115387,0), (69360419,2550672849887,0), (69911100,1561935968224,0), (70421400,2508212048974,1), (72138719,815211227762,0), 
  (75014100,1323967131349,0), (76504619,2707452318887,0), (83648819,2864231787887,0), (87220919,2942621522387,1), (89302500,1951085007349,1), (89999219,1207159900262,1), 
  (93781800,556556516224,1), (98884800,318587679349,1), (101039400,1080399027724,0), (101509319,22603912262,0), (102060000,2972951189224,0), (105632100,3129730658224,1), 
  (107859719,1599108572762,0), (108693900,2340234046474,0), (112225619,257773115762,1), (126554400,3124131391474,1), (130086119,649721788262,1), (132678000,1545138167974,1), 
  (134208900,1150389862099,0), (137157300,150609676849,1), (139311900,912421025224,0), (140802419,884890991762,1), (142260300,3146217388099,1), (142884000,1069200494224,1), 
  (143580719,2383005917762,1), (145435500,2567004349849,0), (147946619,1041670460762,0), (149914800,1172475858724,0), (155090819,1198449929762,1), (156662100,750042289474,0), 
  (158662919,1276839664262,1), (164826900,2956153388974,0), (165807119,1433619133262,1), (167775300,1956373203724,1), (168399000,3112932857974,0), (172951319,1590398602262,1), 
  (176523419,1668788336762,1), (179301719,3166903262762,0), (179625600,1295970797599,0), (181156500,901222491724,1), (183667619,1825567805762,0), (188811000,2161057510474,0), 
  (190811819,1982347274762,0), (193914000,1923088673599,1), (194383919,2060737009262,1), (197162219,325275387137,0), (199017000,1685119836724,0), (201528119,2217516478262,1), 
  (203496300,290591345599,1), (208202400,2550206549599,0), (210243600,3101734324474,1), (211774500,2706986018599,0), (215022719,717224059637,1), (218408400,2074268875849,0), 
  (219388619,2609465150762,0), (223001100,890023958224,0), (223908300,2572292546224,0), (226062900,100527346474,0), (230104919,2844634354262,0), (230655600,2149858976974,1), 
  (235758600,1911890140099,1), (237249119,3001413823262,0), (242392500,1279172997349,1), (244944000,2776976852974,1), (247965419,3006478637,1), (250743719,1501121404637,0), 
  (254526300,1144479524974,1), (255109619,159785947637,1), (262253819,316565416637,1), (265825919,394955151137,1), (266376600,484077118849,1), (267907500,89328812974,0), 
  (268604219,1893070077137,1), (272970119,551734620137,1), (277489800,1690408033099,1), (283686419,786903823637,0), (284237100,1267974463849,1), (285768000,873226157974,1), 
  (286788600,2765778319474,1), (287298900,478477852099,1), (288319500,2371030013599,0), (290247300,2712274214974,1), (290830619,943683292637,0), (297901800,738532685599,1), 
  (310659300,1760398867474,0), (311283000,2916958521724,0), (317916900,2284241378974,1), (319407419,1570801168637,0), (326551619,1727580637637,1), (330164100,2359831480099,0), 
  (330674400,72531012724,0), (333695819,1884360106637,1), (337267919,1962749841137,1), (340046219,227288219012,1), (341901000,1489145500474,1), (342921600,148121113849,0), 
  (344412119,2119529310137,0), (351086400,2354232213349,0), (351556319,2276308779137,1), (355128419,2354698513637,1), (357906719,619236891512,0), (362272619,2511477982637,0), 
  (366792300,2376318209974,0), (368946900,3138129558349,0), (369416819,2668257451637,0), (372519000,61332479224,1), (372988919,2746647186137,0), (373539600,1953884640724,1), 
  (375767219,1011185564012,1), (376998300,1900380536224,0), (380133119,2903426655137,1), (383745600,1477946966974,1), (385276500,1083198661099,1), (386807400,688450355224,1), 
  (387277319,3060206124137,1), (390849419,3138595858637,0), (391400100,2737781985724,1), (392931000,2343033679849,0), (393627719,1403134236512,0), (394461900,1948285373974,1), 
  (397993619,61798779512,0), (405137819,218578248512,0), (405688500,131323313599,0), (408709919,296967983012,1), (410791500,3126931024849,0), (411488219,1795082909012,1), 
  (415270800,1732402533724,0), (415854119,453747452012,0), (419976900,758441189599,1), (420373800,1494433696849,1), (422998319,610526921012,1), (423549000,915220658599,1), 
  (425079900,520472352724,1), (426570419,688916655512,0), (427121100,1072000127599,0), (429348719,2187031581512,0), (430182900,282503515849,1), (433714619,845696124512,1), 
  (437837400,1542338534599,1), (442940400,1304369697724,0), (449064000,2958953022349,0), (454167000,2720984185474,1), (455697900,2326235879599,0), (458646300,1326455694349,1), 
  (458719319,1394424266012,0), (459270000,2483015348599,1), (462291419,1472814000512,0), (465069719,2970928926512,1), (469435619,1629593469512,1), (473558400,3110133224599,0), 
  (480151919,1864762673012,0), (482930219,129301050887,0), (484161300,136611509974,0), (486315900,898422858349,1), (489264300,3132219221224,1), (490908600,2947754488849,1), 
  (491418900,660454021474,0), (492439500,2553006182974,1), (494440319,2178321611012,0), (496918800,1158477691849,1), (498012419,2256711345512,1), (499073400,1920289040224,1), 
  (500790719,521249723387,0), (509676300,2180343873724,0), (510300000,103326979849,1), (511830900,2942155222099,1), (515403000,3098934691099,1), (515872919,2648660018012,1), 
  (517954500,1363161998599,1), (518651219,913198395887,1), (523017119,2805439487012,1), (527536800,2964241218724,0), (528160500,887224324849,0), (540877619,3197388159512,0), 
  (548021819,120591080387,1), (550103400,2774177219599,0), (552144600,92128446349,0), (553675500,2930956688599,1), (555206400,2536208382724,0), (558154800,1536428197474,0), 
  (561330000,957215159224,0), (563257800,1298459360599,0), (565882319,512539752887,1), (567963900,324498016474,0), (569454419,590929487387,1), (570912300,2558294379349,0), 
  (571536000,481277485474,0), (572232719,2089044413387,1), (576598619,747708956387,1), (579190500,1741112504224,0), (580721400,1346364198349,1), (585824400,1108395361474,1), 
  (587314919,982878159887,1), (589396500,1265174830474,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (14012165041875, 11154785118874, [
  (810119,6079699264337,1), (850500,10002269379499,1), (2700119,9469847901212,1), (3402000,6544722161374,1), (3572100,6314219013499,1), (5062619,10204492436837,0), 
  (5103000,4239690682624,1), (5913119,2622152046212,1), (10035900,11567264436124,0), (10165619,6746945218712,0), (10735200,1278197022499,0), (11016119,13176769869962,1), 
  (11226600,9953742400999,0), (11866619,5594429479337,1), (12587400,8109717217999,1), (12906119,2554753464962,0), (14418119,10871738391212,1), (14987700,9527783367499,0), 
  (15479100,4191163704124,0), (15838200,8375267628124,0), (16119119,9719222651837,1), (17820119,8566706912462,1), (18670619,984366521837,0), (19521119,7414191173087,0), 
  (20371619,13844015824337,0), (21942900,9444209126749,0), (22923119,5109159694337,0), (23112119,9651824070587,1), (23773619,11538984345587,0), (24624119,3956643954962,0), 
  (24664500,5756158760749,0), (25193700,9709759536874,0), (25515000,4603643021374,1), (26514119,7346792591837,0), (27175619,9233952866837,0), (27364619,13776617243087,0), 
  (27745200,6252212318749,0), (28236600,915592655374,0), (28876619,8081437127462,1), (29767500,12853229366374,0), (31617119,3889245373712,1), (32148900,9626185296124,0), 
  (32278619,5776405648712,1), (32848200,13349282924374,0), (33129119,12206230299962,0), (33979619,4623889909337,0), (34830119,11053714560587,1), (34870500,5938134930124,0), 
  (37592100,2250084564124,0), (37951200,6434188488124,0), (39082619,1166342691212,0), (39803400,13265708683624,0), (40143600,12804702387874,0), (40994100,11652186648499,1), 
  (42695100,9347155169749,1), (44185619,11720960514962,1), (44755200,11226227614999,0), (45076500,6120111099499,1), (45225119,8681284500587,1), (45246600,5889607951624,1), 
  (46607400,4045582768624,0), (46926119,7528768761212,0), (47306700,7768680396874,1), (47628000,2662563881374,0), (50179500,13217181705124,1), (52690619,5958381818087,0), 
  (52731000,9759634486999,0), (53541119,12388206469337,0), (54391619,4805866078712,0), (55452600,6071584120999,0), (56281619,8196014715587,0), (56943119,10083174990587,0), 
  (56983500,3997055790124,0), (58644119,8930659251212,0), (59494619,1348318860587,1), (59535000,539508571999,0), (59683619,5890983236837,1), (62256600,10863623247874,1), 
  (62615700,1035562129999,1), (63747119,5473112033087,1), (64467900,7867082325499,0), (65637119,8863260669962,0), (66168900,5562050846749,1), (69419700,5827601256874,1), 
  (69911100,490981593499,1), (70740119,5405713451837,1), (72252119,13722698378087,0), (73102619,6140357987462,0), (73993500,8971071086374,1), (74142119,3100681973087,1), 
  (74844000,7818555346999,1), (75014100,7588052199124,0), (76504619,3835326508712,0), (76545000,5513523868249,1), (77355119,10265151159962,1), (79625700,6009577426249,1), 
  (80095619,6072959406212,0), (80757119,7960119681212,0), (81326700,3704545947499,0), (81477900,12841097621749,1), (81607619,377779290587,0), (82458119,6807603941837,1), 
  (83308619,13237428593087,1), (84029400,9383550403624,1), (84348119,10197752578712,1), (85198619,2615412188087,1), (85860119,4502572463087,1), (86429700,10801616553124,0), 
  (86921100,5464996889749,1), (87561119,3350056723712,0), (88411619,9779881374962,0), (89262119,2197540984337,1), (90963119,1045025244962,1), (91532700,3886522116874,1), 
  (93384900,10718042312374,0), (94405500,9335023425124,0), (95215619,5169818417462,0), (96106500,7029991946374,0), (96276600,6799488798499,1), (96635700,10983592722499,0), 
  (96916619,4017302678087,0), (96957000,5877476206999,0), (97956119,977626663712,1), (98658000,3572444728249,0), (98828100,3341941580374,1), (99678600,2189425840999,1), 
  (101169119,8142095850587,1), (101209500,114897510124,0), (101738700,4068498286249,1), (103439700,1763466807499,0), (103761000,10669515333874,1), (104781600,9286496446624,1), 
  (105421619,12266889023087,1), (106272119,4684548632462,1), (106312500,7211968115749,0), (106482600,6981464967874,1), (107122619,11114373283712,0), (109034100,3523917749749,0), 
  (110394900,1679892566749,0), (111585600,66370531624,1), (112414619,12199490441837,0), (113076119,74485674962,0), (113116500,12004007242624,0), (113265119,4617150051212,1), 
  (114777119,12934134977462,1), (115627619,5351794586837,0), (115668000,8546460024499,0), (116688600,7163441137249,0), (118368119,1159602833087,0), (118389600,4858409658499,0), 
  (118748700,9042513582499,1), (119070000,3936397066999,1), (120941100,1400862440374,0), (121581119,8324072019962,1), (123282119,7171556280587,1), (123471119,11714220656837,1), 
  (123492600,11955480264124,1), (124132619,13601380931837,0), (124343100,10802964524749,1), (124983119,6019040541212,1), (125833619,12448865192462,1), (125874000,8728436193874,0), 
  (128255400,5501392123624,0), (130977000,1813341757624,1), (132678000,13520475320749,0), (133488119,256461844337,0), (133528500,12367959581374,0), (133698600,12137456433499,1), 
  (134338619,6686286495587,0), (135059400,10293431250499,0), (136228619,10076435132462,0), (136250100,8679909215374,1), (137079119,2494094741837,0), (138631500,5452865145124,0), 
  (138801600,5222361997249,1), (140332500,3147833666374,0), (140861700,7101434442499,1), (141353100,1764814779124,0), (142843619,923707798712,0), (142884000,13702451490124,1), 
  (143694119,7353532449962,0), (144544619,13783357101212,0), (145114200,1338855745624,0), (145395119,6201016710587,0), (146966400,8170375941124,0), (147946619,11478325622462,1), 
  (148157100,6556853905999,1), (148797119,3895985231837,0), (152199119,1590953753087,0), (152919900,102765765499,0), (153900119,438438013712,1), (154791000,11579396180749,1), 
  (156640619,10258411301837,1), (157172400,8352352110499,1), (157302119,12145571576837,1), (157342500,8121848962624,1), (159003119,10993055837462,1), (159894000,4664301744499,0), 
  (160042619,7953379823087,0), (162405119,8688024358712,1), (162974700,5160355302499,1), (163255619,1105683968087,1), (166017600,10378353462874,0), (166657619,12812817531212,1), 
  (167508119,5230477140587,0), (167718600,8073321984124,0), (168077700,12257425908124,0), (168358619,11660301791837,0), (169209119,4077961401212,1), (169778700,9952394429374,0), 
  (171630900,2771749582999,0), (171760619,9355270313087,1), (175032900,12173851667374,1), (176863619,5897723094962,0), (177714119,12327547746212,0), (177754500,8485801301374,1), 
  (177924600,8255298153499,0), (178564619,4745207355587,0), (179455500,6180769822624,0), (180476100,4797750935374,1), (181305119,553015601837,0), (182007000,2723222604499,1), 
  (183027600,1340203717249,1), (183667619,1287660137462,0), (185579100,11894821540999,0), (186219119,6564969049337,0), (186788700,914244683749,0), (187069619,12994793700587,0), 
  (187639200,13773893986249,0), (187920119,5412453309962,0), (188640900,7745764879249,1), (189340200,11468862507499,1), (189810119,8802601946837,0), (189831600,6132242844124,1), 
  (190660619,1220261556212,1), (191192400,4288217661124,1), (191322119,3107421831212,0), (192213000,2905198773874,0), (192383100,2674695625999,1), (192742200,6858799549999,1), 
  (193023119,1954906091837,0), (194724119,802390352462,1), (195574619,7232215003712,1), (196425119,13662039654962,1), (196465500,11154785118874,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (14012165041875, 12998428360403, [
  (850500,10693396881653,0), (1701000,8388365402903,0), (2551500,6083333924153,0), (2740500,5571104706653,0), (3402000,3778302445403,0), (4212119,2600722695814,1), 
  (4252500,1473270966653,0), (4441500,961041749153,0), (5913119,295691217064,1), (6142500,10363143833528,0), (6593519,13385843667439,0), (6612419,4018788845314,1), 
  (8464619,10850309040814,1), (8505000,3960278614778,1), (10864919,12268375190314,0), (11056500,11057349220403,0), (11907000,8752317741653,1), (12096000,8240088524153,1), 
  (14248019,3013202013064,1), (14458500,1837223305403,1), (15438719,1399679977939,1), (17860500,6629262432278,0), (18670619,11032285210189,1), (19351019,10110272618689,0), 
  (19561500,2019199474778,1), (19750500,1506970257278,0), (20412000,13726333037903,1), (21262500,11421301559153,1), (22113000,9116270080403,1), (22923119,5269706513314,1), 
  (23773619,4117190773939,1), (24664500,2201175644153,1), (26325119,659643555814,1), (26365500,11603277728528,1), (28026119,12366777118939,0), (28066500,6993214771028,1), 
  (28725419,2077709705314,0), (28917000,4688183292278,1), (29767500,2383151813528,1), (31258019,7987217309314,1), (31657500,11273024680403,0), (33299219,5221179534814,0), 
  (33828419,9174780310939,0), (35529419,6869748832189,1), (35721000,260096504153,1), (37422000,9662198588528,1), (38272500,7357167109778,0), (39123000,5052135631028,0), 
  (40103219,10013218661689,1), (40613519,9321709218064,1), (42525000,9844174757903,0), (43165019,5864161999939,1), (43375500,7539143279153,0), (44015519,4711646260564,1), 
  (44226000,5234111800403,1), (46777500,12331182406028,1), (47587619,13883245197064,0), (47817000,9513921709778,1), (48438119,12730729457689,1), (49118519,11808716866189,1), 
  (50819519,9503685387439,1), (51880500,12513158575403,1), (52010219,7890163352314,1), (52539419,11843764128439,1), (52690619,6968150760814,1), (52731000,10208127096653,0), 
  (53371019,6046138169314,0), (53389919,10691248389064,0), (53581500,7903095617903,1), (54432000,5598064139153,1), (55090919,8386216910314,1), (55282500,3293032660403,1), 
  (55471500,2780803442903,1), (55922519,2588590951189,1), (56133000,988001181653,1), (56322000,475771964153,1), (57793619,53056324564,0), (57963719,13834718218564,0), 
  (58492919,3776153952814,1), (60385500,3475008829778,1), (61025519,9685661556814,1), (61236000,1169977351028,0), (62086500,12877110914153,0), (62216219,8072139521689,1), 
  (62726519,7380630078064,1), (63787500,8267047956653,1), (63976500,7754818739153,1), (64638000,5962016477903,1), (65278019,3923082859939,1), (65488500,3656984999153,1), 
  (67829519,465535641814,1), (67999619,235032493939,0), (68680019,13325184944314,1), (70551119,10789650317689,1), (72481500,12728834035403,0), (72951419,12207716467189,0), 
  (73102619,7332103099564,1), (73332000,10423802556653,0), (75654119,3874555881439,0), (76674719,2491536994189,1), (77203919,6445137770314,0), (77395500,13423039422278,0), 
  (78035519,647511811189,0), (78054419,5292622030939,1), (79285500,8300747247278,0), (79906619,12124142226439,1), (79947000,6507944986028,1), (80076719,11893639078564,1), 
  (80587019,11202129634939,1), (80986500,3690684289778,0), (81648000,1897882028528,0), (81837000,1385652811028,0), (82458119,8666595008314,0), (83138519,7744582416814,0), 
  (85690019,4287035198689,0), (87409919,6627113939689,1), (87601500,13786991761028,1), (88452000,11481960282278,1), (89302500,9176928803528,0), (89961419,3169566721564,0), 
  (90342000,6359668107278,1), (91192500,4054636628528,1), (92494019,9079074325564,0), (92704500,13968967930403,1), (93555000,11663936451653,1), (93684719,7465552290439,0), 
  (95064419,10266637327189,0), (96106500,4748842015403,1), (96236219,4008005072314,1), (96916619,3085992480814,1), (96957000,2443810536653,0), (97767119,1933476741439,1), 
  (97807500,138779057903,1), (98847000,11333683403528,1), (99468119,13640610304564,1), (99697500,9028651924778,0), (100167419,3351542890939,1), (104611500,9722857311653,1), 
  (105462000,7417825832903,0), (106971419,8143582017814,1), (107163000,2807762875403,0), (109522919,4686034799689,1), (109714500,9904833481028,1), (110354519,12900573882439,1), 
  (110565000,7599802002278,1), (111415500,5294770523528,1), (111545219,11287051847314,1), (112055519,10595542403689,0), (112266000,2989739044778,1), (113116500,684707566028,1), 
  (114096719,7829504629189,0), (114817500,10086809650403,0), (116707500,4964517475403,0), (117328619,3449944819564,0), (119029619,1144913340814,1), (119880119,14004562643314,1), 
  (121581119,11699531164564,1), (122261519,10777518573064,1), (122472000,3353691383528,1), (123322500,1048659904778,0), (123452219,9163996537939,1), (124132619,8241983946439,1), 
  (124813019,7319971354939,0), (124831919,11965081574689,1), (126684119,4784436728314,0), (127364519,3862424136814,1), (127575000,3535667552903,0), (129235619,1326889510189,0), 
  (129276000,12937769637278,0), (129916019,404876918689,1), (130977000,8327706679778,0), (131166000,7815477462278,1), (131635919,2744955659689,0), (131827500,6022675201028,0), 
  (133528500,1412612243528,0), (133658219,9345972707314,1), (134168519,8654463263689,1), (136039619,6118928637064,0), (136720019,5196916045564,0), (136930500,6204651370403,0), 
  (137781000,3899619891653,0), (138591119,2661381418939,0), (139482000,13301721976028,0), (141183000,8691659018528,1), (141312719,12985496094814,0), (141841919,2926931829064,0), 
  (141993119,12063483503314,1), (142222500,5874398322278,0), (143542919,621900350314,0), (144374519,8836439433064,0), (145435500,11178666666653,0), (146286000,8873635187903,1), 
  (147136500,6568603709153,0), (148116719,3765370179814,1), (148645919,7718970955939,1), (148797119,2843357588314,1), (148837500,1958540751653,0), (149026500,1446311534153,0), 
  (150727500,10848413618528,0), (152029019,12475962820564,0), (153748919,803876519689,0), (153900119,9940428193939,0), (154791000,13847650484153,0), (155601119,7635396715189,1), 
  (156281519,6713384123689,0), (156451619,6482880975814,0), (156681000,8725358309153,0), (158193000,4627524569153,1), (158851919,7900947125314,0), (161554619,13579951581439,0), 
  (163255619,11274920102689,1), (163954919,985852689064,0), (164146500,2504469259778,0), (165186000,13699373605403,1), (165655919,12692986252189,1), (165807119,7817372884564,0), 
  (165977219,7586869736689,1), (166698000,9601539865403,1), (167678219,5281838257939,0), (169039019,3437813074939,0), (169249500,2686445429153,1), (171801000,9783516034778,0), 
  (172651500,7478484556028,0), (177714119,5694317575189,0), (178394519,4772304983689,1), (180265619,2236770357064,1), (180306000,745366289153,1), (180946019,1314757765564,1), 
  (180964919,5959867985314,0), (181156500,12452499852278,0), (181796519,162242026189,0), (182007000,10147468373528,0), (182817119,12791388180814,1), (182987219,12560885032939,0), 
  (183497519,11869375589314,1), (184747500,2720144719778,1), (185538719,9103337814814,1), (186049019,8411828371189,1), (189661500,3414350106653,1), (190512000,1109318627903,0), 
  (190701000,597089410403,1), (193063500,8206389233528,1), (194894219,10437829723564,0), (196255019,8593804540564,0), (196465500,12998428360403,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (25221897075375, 20583369987412, [
  (265799,22614491364581,0), (3021419,6695216067656,1), (3061800,2021800711162,1), (4286520,4685931830812,0), (4858499,21304262945081,1), (5130659,7588112472056,0), 
  (5817420,20627044268062,1), (6123600,8682128510287,1), (7614119,5384987648156,0), (7654500,24623240947537,1), (10410120,18006587429062,0), (10675919,21326100085406,1), 
  (10982099,2742693668831,1), (18608940,9218351622712,1), (21432600,16761870430537,0), (22923119,9424858608281,1), (24494400,23422198229662,0), (25719120,864432273937,0), 
  (26025300,14141413591537,1), (28740539,9446695748606,0), (29046719,16085186407406,1), (29325240,19918550381962,1), (29352899,22723677066206,1), (33333239,8136467329106,1), 
  (33639419,14774957987906,0), (33917940,17298093542962,1), (35448840,8017308904837,1), (36741600,24841612350787,0), (37007399,12132664008581,1), (39456839,14796795128231,1), 
  (39763019,21435285787031,0), (39803400,6280043074537,1), (40109580,19557024392137,0), (41872259,22328182191431,1), (44355719,20125057367531,0), (45620820,6323717355187,1), 
  (46464959,21017953771931,1), (47151720,22264829792437,0), (49526759,11737169133806,0), (53581500,23640569632912,1), (56643300,5079000356662,0), (58174200,21020112793912,1), 
  (59398920,23684243913562,0), (59664719,24164928327656,0), (63032699,21522634348331,1), (64563599,4271293491581,1), (65482139,24186765467981,1), (65788319,5603359051406,0), 
  (67319219,13573915270031,1), (67597740,14896008107212,0), (67897559,6496255455806,0), (69128640,5615223469087,0), (70381019,4293130631906,0), (70659540,21556335906337,0), 
  (70727580,10494611157262,1), (71952300,13158742276912,0), (72258480,1213826519137,1), (75014100,19819070076037,0), (75279899,9621392871206,0), (77769720,13202416557562,0), 
  (78613859,11846354835431,0), (80791139,3004739352731,1), (80831520,19862744356687,0), (81097319,9643230011531,1), (82906740,22975750027462,0), (83852939,18945851789981,0), 
  (86268359,1255341777806,0), (87567480,9293568439387,0), (88445639,17635623370481,1), (90323100,2676914920912,1), (90629280,15953896238512,1), (90861059,25167010433681,0), 
  (93650699,4380479193206,1), (93922859,15886225795556,1), (94609620,12001373839687,1), (96140520,2720589201562,1), (96712499,20321591630456,0), (99161939,22985722750106,0), 
  (100999019,12372872552156,0), (101305199,19011363210956,1), (102808440,3213138033337,0), (103754639,21675494330606,1), (104060819,3092087914031,1), (107122619,19033200351281,1), 
  (107163000,1475872203037,1), (108959699,8420350153331,1), (109231859,19926096755681,1), (110530980,21413181319762,0), (111449520,10800331121812,0), (121179240,17953207752712,1), 
  (122125439,16434580652606,0), (122431619,23073071311406,1), (122778180,22832595440887,1), (125187239,7153796014481,1), (125533800,16215941922412,0), (127330499,3179436475331,0), 
  (129779939,5843567594981,1), (130086119,12482058253781,0), (132195359,13374954658181,1), (132882120,6978831564937,1), (133147919,3201273615656,1), (134413020,22919944002187,0), 
  (135257159,4094170020056,1), (140802419,17832157633406,1), (141080940,23412492833962,0), (141108599,24470648292206,1), (145129320,8398245686062,0), (145395119,16521929213906,0), 
  (146660220,24339358123312,0), (148150739,602653916981,1), (149722020,5777788847062,0), (150028200,19054770164662,1), (153049619,5930916156281,0), (153328140,24831906955087,1), 
  (155805239,15233537934731,0), (157920840,22211450116087,1), (157988880,11149725367012,0), (158220659,22764924997931,1), (158867039,5952753296606,0), (163459739,4642524877106,0), 
  (163500120,23138315405437,1), (164344259,4203355721681,0), (166521539,20583637314356,1), (169583339,11302852676231,1), (171420419,690002478281,0), (171726599,7328493137081,1), 
  (174828780,9948682649137,0), (177237839,711839618606,0), (177584400,3332029130662,1), (179115300,19273141567912,0), (181870920,12656488049437,0), (183708000,16652684728912,0), 
  (184892339,15342723636356,0), (185238900,7371900090787,0), (186463620,10036031210437,0), (187954139,6061938998231,1), (187994520,755246572312,1), (189791219,20670985875656,1), 
  (190069740,3868252243087,1), (190097399,2087579459081,1), (193159199,18028691896331,0), (194662440,1247795404087,0), (197486100,8791314211912,1), (198024059,3002313003806,1), 
  (199017000,24732426649162,0), (199323180,12787510891387,0), (203303520,8834988492562,1), (203569319,16740300617156,1), (205100219,24710856835781,0), (205378740,11947994163337,0), 
  (205406399,6127450419206,0), (205678559,17633197021556,0), (210271259,16322968602056,1), (210917639,24732693976106,1), (211502340,46752686212,0), (214326000,7590271494037,0), 
  (215816519,4839059140031,1), (216163080,11586468173512,1), (217925759,5731955544431,0), (218572139,14141680918481,1), (218918700,4969814655037,0), (220143420,7633945774687,1), 
  (223164839,12831452498981,0), (223749540,1466166807337,0), (226226639,3550667860856,1), (226811340,8126494606462,1), (228342240,24067607043712,1), (229594619,908373881531,0), 
  (231125519,8878930100156,1), (231165900,6389228776162,1), (231472080,19666210093762,1), (231703859,1801270285931,0), (233002980,10385425455637,0), (233881139,18181551878606,0), 
  (235758600,3768771937162,0), (238514220,22374015494062,1), (243651240,6925451888587,1), (244597439,23531651258231,1), (248005800,5188186058287,0), (248243940,4304995049587,0), 
  (249496319,3638016422156,0), (249536700,21129298495537,1), (250074659,21782253683306,1), (251067600,11848513857412,0), (251373780,25125495175012,1), (252251939,12940638200606,1), 
  (254129400,18508841656537,1), (255313739,3659853562481,0), (255354120,21172972776187,1), (256885020,11892188138062,1), (257150819,18268900439906,0), (257456999,24907391098706,0), 
  (258960240,15005193808837,0), (259906439,2349625142981,0), (260212619,8988115801781,1), (262022040,21665521607962,1), (262321859,9881012206181,1), (262968239,18290737580231,0), 
  (263274419,24929228239031,0), (263552940,12384736969837,1), (265151880,17264124658012,0), (266030039,9009952942106,1), (267867119,23618999819531,0), (270663120,4030817621062,1), 
  (272194020,19971930058312,1), (273724920,10691145420187,1), (275255820,1410360782062,0), (275521619,13027986761906,1), (281339039,13049823902231,1), (283754459,20581210965431,0), 
  (285931739,11739595482731,0), (286584480,13442625101137,1), (289033920,18770887340437,1), (289299719,9097301503406,1), (290830619,17067857722031,0), (290871000,22767084019912,1), 
  (292095720,209318064187,1), (294198599,14425563742706,1), (294470759,709413269681,1), (295157520,6869645863312,1), (296648039,17089694862356,1), (296954219,23728185521156,0), 
  (297300780,24142823860387,0), (299063459,24621081925556,1), (300294540,16642979333212,1), (302125259,15340297287431,1), (303118200,24186498141037,1), (305873820,17569844622562,1), 
  (307364339,22439794241981,0), (307404720,8289059984437,1), (310466520,14949387783562,1), (312541740,18062393454337,1), (315325019,18487271843156,0), (315671580,13660996504387,1), 
  (318733380,20321324303512,0), (319611539,10538552764856,1), (321489000,13704670785037,1), (322979519,7896258785531,1), (323019900,4423886146912,0), (324244620,7088017266562,0), 
  (324550800,20364998584162,1), (325088759,8789155189931,1), (325775520,23029129703812,1), (326081700,11084213946037,1), (327266039,25169436782606,0), (328150559,24730267627181,0), 
  (332471099,11914292605331,1), (335573280,19120281585637,0), (338328900,12503628067162,0), (339553620,15167759186812,0), (342921600,9883171228162,1), (344452500,602386590037,0), 
  (345636839,19928523104606,0), (348052259,2238013092431,1), (350882280,1978126430512,1), (352345140,3759066541462,0), (353597519,15976000705781,0), (353637900,20583369987412,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (42036495125625, 8001375436433, [
  (6123600,12150432098183,1), (6293700,588879470558,0), (7614119,18242708498704,1), (15268619,31344992693704,0), (21432600,22523073752558,1), (22923119,2410781763079,1), 
  (28026119,39169967976829,1), (29087100,6691147016933,0), (30577619,15513065958079,0), (32148900,8765675347808,1), (35680619,10235757046204,0), (38232119,28615350153079,0), 
  (45886619,41717634348079,0), (47457900,19138317002183,0), (52050600,1231861935683,1), (53581500,23287373663933,1), (55112400,3306390266558,1), (59875200,15874877698058,0), 
  (61195619,25885707612454,1), (68850119,38987991807454,1), (68890500,33660015318308,1), (75014100,37809071980058,0), (75184200,26247519352433,1), (76504619,10053780876829,1), 
  (84159119,23156065071829,0), (84199500,1996161847058,0), (90323100,6145218508808,0), (91813619,36258349266829,1), (96916619,30981040354954,1), (99468119,7324138336204,0), 
  (99508500,12368803501433,1), (105632100,16517860163183,0), (105802200,4956307535558,1), (113456700,31160875925558,1), (114777119,33528706726204,1), (114817500,22741445155808,1), 
  (121111200,15328949189933,0), (122431619,4594495795579,0), (130086119,17696779990579,1), (130126500,33114086810183,0), (136250100,37263143471933,0), (136420200,25701590844308,1), 
  (137740619,30799064185579,1), (142843619,25521755273704,0), (143904600,21431216736308,1), (146966400,23505745067183,1), (151729200,36074232498683,1), (153049619,14967137449954,1), 
  (153090000,27654801728933,1), (160704119,28069421644954,1), (160744500,11822874993308,1), (162275400,33878386721558,0), (166868100,15971931655058,1), (168358619,41171705839954,0), 
  (174522600,140004919433,0), (176013119,12237494909329,1), (176053500,22195516647683,0), (177584400,2214533250308,1), (182177100,26344573309433,1), (183667619,25339779104329,1), 
  (189831600,10512646573808,0), (191322119,38442063299329,1), (191362500,32568158302058,0), (198976619,9507852368704,0), (206631119,22610136563704,1), (206671500,904304830808,0), 
  (208202400,22959816559058,0), (211734119,17332827651829,0), (214285619,35712420758704,0), (220449600,31257929882558,0), (220619700,19696377254933,0), (221940119,6778209828079,0), 
  (227043119,1500900916204,0), (229594619,19880494023079,1), (229635000,37481514875183,1), (235758600,41630571536933,0), (237249119,32982778218079,1), (237289500,21649588139558,0), 
  (242352119,27705469306204,0), (243413100,25798644801308,0), (250006619,40807753501204,0), (251067600,9966718065683,1), (252558119,17150851482454,0), (257661119,11873542570579,1), 
  (260212619,30253135677454,0), (261783900,38245814786558,1), (266546700,8777807092433,0), (267867119,1318924746829,0), (274031100,4507432984433,0), (275521619,14421208941829,1), 
  (275562000,26562944712683,0), (283176119,27523493136829,0), (284747400,32786529705308,0), (288279119,22246184224954,1), (290830619,40625777331829,0), (290871000,36935586367058,0), 
  (298485119,11691566401204,0), (303588119,6414257489329,0), (304649100,25252716293183,0), (306139619,24793850596204,0), (313834500,31476301285808,1), (315365400,11495317888433,0), 
  (321448619,8961923860579,1), (321489000,15644374550183,0), (327612600,19793431211933,1), (327782700,8231878584308,0), (329103119,22064208055579,1), (329143500,41848942940183,1), 
  (335437200,34436446974308,1), (336757619,35166492250579,0), (342921600,30166072866308,0), (344412119,6232281319954,0), (344452500,10185089468933,1), (350576100,14334146130683,1), 
  (353637900,16408674461558,0), (357169619,14057256603079,1), (358230600,40538714520683,0), (364824119,27159540798079,1), (368946900,26781316115933,1), (373539600,8874861049433,0), 
  (373709700,39349803547433,1), (375030119,16604922974329,0), (375070500,30930372777683,0), (382684619,29707207169329,1), (389018700,7685950076183,1), (390339119,772996238704,0), 
  (390379500,41303014432058,1), (396503100,3415575968183,1), (397993619,13875280433704,1), (404157600,29620144358183,0), (405648119,26977564628704,1), (405688500,9639160960808,0), 
  (410751119,21700255716829,0), (411812100,13788217622558,1), (413302619,40079848823704,0), (419636700,28431233384933,0), (420957119,11145637893079,1), (420997500,20011802615183,0), 
  (422528400,30819217808,0), (427291200,12599306649308,1), (428652000,4179875879558,1), (430182900,26235387607808,0), (434945700,38803875039308,0), (436266119,37350206283079,1), 
  (436306500,30384444269558,0), (442430100,34533500931308,1), (442600200,22971948303683,1), (443920619,8415995352454,0), (450254700,7140021568058,0), (451575119,21518279547454,1), 
  (451615500,40757085923933,1), (457739100,2869647460058,1), (457909200,33344589958058,0), (459229619,34620563742454,1), (459270000,24925159188308,1), (465393600,29074215850058,1), 
  (465563700,17512663222433,1), (466884119,5686352811829,0), (471987119,409043899954,1), (473218200,1680736486808,1), (474538619,18788637006829,0), (474579000,35297800842683,1), 
  (479641619,13511328094954,1), (480872700,27885304876808,1), (482193119,31890921201829,1), (482233500,19465874107058,1), (487296119,26613612289954,0), (489847619,2956710271204,0), 
  (494950619,39715896484954,0), (497502119,16058994466204,1), (497542500,29838515761433,0), (499073400,9857532364058,1), (502605119,10781685554329,0), (503666100,33987572423183,1), 
  (505156619,29161278661204,0), (510259619,23883969749329,1), (511320600,18155645687558,0), (512811119,227067730579,1), (512851500,40211157415808,1), (517914119,36986253944329,0), 
  (520465619,13329351925579,1), (522036900,4398247282808,1), (525568619,8052043013704,0), (528120119,26431636120579,1), (533223119,21154327208704,0), (535774619,39533920315579,0), 
  (535815000,34751872334558,1), (541938600,38900928996308,0), (542108700,27339376368683,0), (543429119,10599709384954,1), (543469500,18919945598933,0), (552654900,25143530591558,0), 
  (557247600,7237075525058,1), (558738119,36804277774954,0), (563841119,31526968863079,1), (566433000,13460660517683,1), (567963900,35516172245933,0), (572556600,17609717179433,0), 
  (574047119,20972351039329,1), (579150119,15695042127454,0), (581742000,23833302172058,0), (583272900,3852318774683,1), (587865600,27982358833808,1), (588035700,16420806206183,0), 
  (589396500,8001375436433,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (54970801318125, 12397429695016, [
  (1020600,5353552123516,0), (7614119,13315232297858,0), (15309000,16680868758766,1), (17820119,33066645758483,1), (21432600,29388404647891,0), (22923119,15456951829733,0), 
  (29597400,28008185394016,0), (35721000,40715721283141,0), (41844600,53423257172266,1), (45927000,25247746886266,1), (55906200,47992279495141,0), (58644119,2130696964733,0), 
  (66112200,32524305098266,0), (71442000,14063211553141,1), (73953119,4272416496608,1), (76318200,17056330701391,1), (84159119,24023829957233,0), (87771600,11302773045391,1), 
  (89262119,6414136028483,1), (94365119,43775243417858,0), (118389600,19869651172891,0), (126554400,18489431919016,0), (130086119,30448988552858,0), (132678000,31196967808141,0), 
  (135189119,12839294624108,0), (136323119,8926029306608,1), (136760400,3021457522141,1), (142657200,53941500417016,0), (145395119,32590708084733,0), (147987000,35480406871891,0), 
  (150498119,14981014155983,1), (152863200,38473526020141,1), (154110600,48187942761016,0), (155601119,52342121545358,1), (160704119,34732427616608,1), (163069200,23005551623266,1), 
  (164316600,32719968364141,0), (165807119,17122733687858,1), (174522600,17251993967266,1), (178605000,44047284999391,1), (181116119,19264453219733,0), (194934600,41286846491641,0), 
  (202662119,54854014823483,0), (211734119,23547892283483,0), (218408400,44190066301516,1), (221940119,43299305744108,1), (224532000,1926800872516,0), (228177119,21776346497858,0), 
  (237249119,45441025275983,0), (247455119,10221637418483,0), (249820200,28954772545141,1), (257661119,29973050879108,1), (271479600,7733240492266,1), (280665000,54279944985016,1), 
  (283176119,51866183871608,1), (286788600,12016679556016,1), (288279119,34256489942858,1), (289413119,30343224625358,0), (293382119,16646796014108,0), (295747200,41805089736391,1), 
  (296994600,51519506477266,0), (299619119,50094638085983,0), (305953200,26337115339516,1), (308691119,18788515545983,1), (311283000,7876021794391,0), (315365400,34671312826516,0), 
  (316159200,10869140942641,0), (321489000,47378848715641,1), (325571400,19203338429641,1), (327612600,5115583286641,1), (329103119,3320541149108,0), (331695000,31910874318766,0), 
  (349515119,42823368070358,1), (350649119,38910102752858,0), (351086400,8018803096516,0), (351880200,39187432530766,0), (354618119,25213674141608,1), (355752119,21300408824108,0), 
  (363333600,33433874874766,0), (364824119,44965087602233,0), (369927119,27355393673483,0), (387828000,29293217113141,1), (393951600,42000753002266,1), (395442119,49248526665983,1), 
  (398034000,13825242716266,0), (404157600,26532778605391,0), (415854119,33780552269108,0), (426060119,53531965729733,0), (427631400,29435998415266,0), (429672600,15348243272266,0), 
  (433755000,42143534304391,1), (436266119,18312577872233,1), (437400119,14399312554733,0), (439878600,54851070193516,0), (442503119,51760419944108,0), (446472119,38063991332858,1), 
  (450084600,39383095796641,1), (451575119,20454297404108,1), (456678119,2844603475358,1), (458249400,38002876542766,1), (459043200,14200704658891,0), (461781119,40205710864733,1), 
  (470496600,8447147002891,1), (474579000,35242438035016,0), (484558200,3016169325766,0), (497502119,26879455999733,0), (500094000,24057902701891,0), (502605119,9269762070983,0), 
  (503739119,5356496753483,0), (504970200,27051021850141,1), (512811119,29021175531608,1), (513945119,25107910214108,0), (514382400,35385219337141,1), (523017119,48772588992233,0), 
  (528120119,31162895063483,0), (530712000,32624780829391,1), (533223119,13553201134733,0), (534794400,4449270543391,0), (536835600,45332316718516,1), (540918000,17156806432516,0), 
  (543429119,33304614595358,0), (550897200,39901339041391,1), (551124000,1688832035641,0), (561103200,24433364644516,0), (568944119,226946269733,1), (572556600,18679806988516,1), 
  (574047119,37588053659108,1), (579150119,19978359730358,1), (582762600,3211832591641,0), (584253119,2368665801608,0), (586845000,30007123623766,1), (591721200,33000242772016,0), 
  (592968600,42714659512891,0), (594459119,22120079262233,1), (595593119,18206813944733,1), (599562119,4510385333483,0), (601927200,17532268375141,0), (603174600,27246685116016,1), 
  (607257000,54041976148141,0), (617236200,21815707438891,0), (623586600,51281537640391,1), (627442200,6347733042016,1), (628689600,16062149782891,1), (636854400,14681930529016,1), 
  (646623119,7022278611608,1), (649101600,40097002307266,0), (650592119,48296651318483,1), (651726119,44383386000983,0), (653184000,11921492021266,0), (665901119,50438370850358,0), 
  (671004119,32828676921608,0), (673596000,35956344545641,1), (676107119,15218982992858,1), (679719600,48663880434766,1), (683802000,20488370148766,0), (686313119,34970396453483,1), 
  (709317000,9303834815641,0), (716931119,39253835517233,0), (718065119,35340570199733,0), (725646600,6543396307891,1), (727137119,4034447659733,0), (732240119,41395555049108,1), 
  (734605200,36331806488266,0), (735852600,46046223229141,1), (737343119,23785861120358,0), (744017400,44666003975266,0), (756264600,15110274435391,1), (757755119,8317886723483,0), 
  (765450000,6686177610016,0), (767961119,28069300184108,0), (769532400,33481468642141,0), (779738400,18013494245266,0), (780532200,49182123679516,0), (785862000,30721030134391,1), 
  (789507119,8688060469733,0), (791985600,43428566023516,1), (798579119,32352739247858,0), (808785119,52104152708483,1), (816480000,39287908261891,1), (824094119,54245872240358,0), 
  (826459200,7061639552641,0), (835871400,15395837039641,0), (852201000,12635398531891,0), (856283400,39430689564016,1), (864918119,23309923446608,1), (868530600,9874960024141,0), 
  (871155119,1786964200358,1), (875124119,43061336907233,1), (876695400,8494740770266,1), (882819000,21202276659391,1), (885330119,7841949049733,1), (890433119,45203056439108,0), 
  (891567119,41289791121608,0), (893025000,5734302262516,1), (900639119,9983668581608,0), (908334000,10017741326266,0), (936360119,51628215034733,0), (942597119,30105255788483,1), 
  (943034400,45379910485891,0), (945075600,31292155342891,1), (951669119,53769934566608,1), (952803119,49856669249108,1), (959137200,25861177665766,1), (961875119,18550546709108,0), 
  (963446400,14443961692141,1), (968112119,51998388780983,1), (974673000,46902911041891,1), (982287119,3082572312233,0), (989755200,34428055793266,0), (1001208600,28674498137266,1), 
  (1005291000,498987851266,0), (1007802119,24975705304733,0), (1010167200,3492106999516,0), (1023111119,27117424836608,0), (1024245119,23204159519108,1), (1028214119,9507730907858,1), 
  (1033317119,46868838297233,0), (1035909000,9065865978766,1), (1038420119,29259144368483,0), (1039554119,25345879050983,0), (1045888200,31810398587641,0), (1048626119,49010557829108,0), 
  (1061424000,52852131963766,0), (1081836000,21916183170016,1), (1094553119,464915106608,0), (1099656119,37826022495983,1), (1100790119,33912757178483,1), (1102021200,29192741382016,1), 
  (1108371600,3687770265391,0), (1109862119,2606634638483,0), (1110996119,53664170639108,0), (1114965119,39967742027858,1), (1117557000,50234474758141,1), (1120068119,22358048099108,1), 
  (1144092600,32006061853516,1), (1150686119,26641487162858,0), (1156923119,5118527916608,1), (1162026119,42479635305983,0), (1164504600,1070113059766,1), (1165995119,28783206694733,0), 
  (1167129119,24869941377233,0), (1168587000,27865404091891,1), (1172669400,54660695124016,0), (1176201119,48534620155358,1), (1178793000,12397429695016,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (79402268570625, 50463056622604, [
  (1020600,52112973891604,0), (2511119,62403281454827,1), (3402000,3027935138854,0), (3742200,30045330418729,1), (4082400,57062725698604,1), (4422600,4677852407854,0), 
  (5913119,38685720712952,0), (6804000,34995082225729,0), (7614119,66528074627327,1), (7824600,36644999494729,1), (8505000,11277521483854,0), (9315119,14968159971077,0), 
  (10886400,41594751301729,1), (11016119,42810513885452,1), (11226600,68612146581604,0), (12717119,70652867799827,0), (13608000,19527107828854,0), (14418119,19092953143577,1), 
  (15309000,75211815657604,0), (15989400,49844337646729,0), (16119119,46935307057952,1), (16329600,76861732926604,1), (17010000,51494254915729,0), (17820119,74777660972327,1), 
  (19731600,29426611442854,0), (20412000,4059133431979,1), (21222119,51060100230452,0), (21432600,5709050700979,0), (22923119,78902454144827,0), (23814000,36026280518854,1), 
  (24624119,27342539488577,0), (26195400,66343510336729,1), (26325119,55184893402952,1), (26535600,13958637045979,1), (27216000,67993427605729,0), (27896400,42625949594854,0), 
  (28026119,3624978746702,1), (28236600,69643344874729,1), (28917000,44275866863854,0), (29727119,31467332661077,0), (30958200,47575701401854,0), (33129119,7749771919202,0), 
  (34360200,140579918104,0), (34830119,35592125833577,0), (35040600,54175370477854,0), (35721000,28807892466979,0), (36061200,55825287746854,1), (36401400,3440414456104,1), 
  (36531119,63434479747952,0), (36741600,30457809735979,0), (37762200,32107727004979,0), (38102400,59125122284854,1), (38232119,11874565091702,0), (39463200,8390166263104,1), 
  (39803400,35407561542979,0), (39933119,39716919006077,1), (40824000,37057478811979,0), (41634119,67559272920452,1), (43335119,15999358264202,1), (44226000,69024625898854,1), 
  (44566200,16639752608104,0), (44906400,43657147887979,0), (45036119,43841712178577,1), (45246600,70674543167854,1), (46737119,71684066092952,1), (48308400,75624294974854,1), 
  (48438119,20124151436702,0), (50139119,47966505351077,0), (51370200,1171778211229,0), (51840119,75808859265452,1), (53541119,24248944609202,0), (55452600,7771447287229,0), 
  (56473200,9421364556229,1), (56813400,36438759836104,1), (56943119,531383867327,0), (57153600,63456155115979,0), (58514400,12721199094229,1), (58644119,28373737781702,1), 
  (58854600,39738594374104,1), (59535000,14371116363229,0), (60345119,56216091696077,0), (61236000,70055824191979,1), (62046119,4656177039827,1), (62937000,46338263450104,0), 
  (63277200,73355658729979,0), (63747119,32498530954202,0), (63957600,47988180719104,0), (64638000,22620702708229,1), (65448119,60340884868577,0), (66339000,78305410536979,1), 
  (67149119,8780970212327,1), (68040000,54587849795104,0), (68850119,36623324126702,0), (69060600,56237767064104,1), (70421400,5502811042354,0), (70551119,64465678041077,0), 
  (70761600,32520206322229,0), (72252119,12905763384827,1), (73143000,62837436140104,1), (73483200,10452562849354,1), (73823400,37469958129229,1), (73953119,40748117299202,0), 
  (74163600,64487353409104,0), (74844000,39119875398229,0), (75524400,13752397387354,0), (75654119,68590471213577,1), (75864600,40769792667229,1), (76885200,42419709936229,0), 
  (77355119,17030556557327,1), (79056119,44872910471702,1), (79947000,47369461743229,1), (80287200,74386857023104,0), (80757119,72715264386077,0), (80967600,49019379012229,1), 
  (81988200,50669296281229,0), (82458119,21155349729827,1), (82668600,25301818270354,0), (83349000,79336608830104,0), (84029400,53969130819229,1), (84159119,48997703644202,0), 
  (84369600,1584257528479,1), (85860119,76840057558577,0), (87561119,25280142902327,0), (87771600,33551404615354,1), (88452000,8183926604479,1), (88792200,35201321884354,1), 
  (89262119,53122496816702,0), (90153000,63868634433229,0), (90963119,1562582160452,0), (91173600,65518551702229,0), (92664119,29404936074827,0), (92874600,41800990960354,0), 
  (93895200,43450908229354,1), (94365119,57247289989202,1), (94575600,18083430218479,0), (95256000,72118220778229,0), (95936400,46750742767354,0), (96066119,5687375332952,1), 
  (96276600,73768138047229,1), (96957000,48400660036354,0), (97767119,33529729247327,0), (98658000,24683099294479,0), (98998200,51700494574354,0), (99468119,61372083161702,1), 
  (100359000,965538552604,1), (101169119,9812168505452,1), (102870119,37654522419827,0), (103080600,58300163650354,0), (104101200,59950080919354,1), (104781600,34582602908479,0), 
  (106272119,13936961677952,1), (107163000,64899832726354,0), (107973119,41779315592327,1), (110905200,44482106522479,0), (111245400,71499501802354,0), (111585600,19114628511604,0), 
  (112266000,73149419071354,1), (113076119,45904108764827,0), (113967000,49431858329479,1), (114777119,73746462679202,0), (114987600,51081775598479,0), (116008200,52731692867479,1), 
  (116478119,22186548022952,0), (118179119,50028901937327,1), (118389600,3646654114729,1), (119070000,57681444674479,0), (119410200,5296571383729,1), (119880119,77871255851702,0), 
  (120771000,33963883932604,1), (121111200,60981279212479,0), (121581119,26311341195452,1), (122812200,37263718470604,1), (123152400,64281113750479,1), (123282119,54153695109827,1), 
  (123492600,11896240459729,1), (124983119,2593780453577,0), (125874000,42213470277604,0), (126684119,30436134367952,0), (127915200,45513304815604,1), (128385119,58278488282327,1), 
  (128595600,20145826804729,1), (129616200,21795744073729,0), (130086119,6718573626077,1), (130296600,75830534633479,0), (130977000,50463056622604,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (126109485376875, 28948645234627, [
  (3061800,7766619119377,1), (3231900,118687160225752,0), (10886400,65732094937627,0), (17309819,104505143509826,1), (22923119,106106533800326,0), (33679800,48165328720627,0), 
  (55072019,57955639383701,0), (63236819,71749433022326,1), (78035519,41577784139951,1), (81137700,98172380064877,1), (84199500,76990353949627,1), (91813619,56972968069076,0), 
  (99508500,97189708750252,1), (107163000,44234643462127,0), (109163819,38993722534826,1), (122472000,64433998262752,1), (125703900,28063027877002,0), (128555219,55990296754451,0), 
  (130126500,11478932974627,0), (137740619,24217257581576,0), (163806300,30695616460627,1), (169889519,102175848541826,1), (171630900,88661092278877,0), (172991700,93259023491752,1), 
  (178054319,115969642180451,0), (179285400,35706026990752,1), (183667619,117571032470951,0), (195955200,60503313004252,1), (197445719,6856731023201,0), (203609700,7548247716127,1), 
  (206671500,112475706977752,1), (211264200,80702667804877,0), (223981319,83213931692951,0), (229594619,84815321983451,1), (237289500,26764931202127,0), (243372719,100210505912576,0), 
  (244944000,99919351290877,1), (252558119,68437466739701,0), (252598500,46964286002752,1), (255830400,10593315617002,1), (263484900,83747735705752,0), (266336219,83832650668826,1), 
  (267907500,67163640803377,1), (270969300,45981614688127,1), (284707019,20286572323076,1), (286448400,50992025218252,0), (292871819,34080365961701,1), (298485119,35681756252201,0), 
  (303118200,75789311231752,0), (307670519,3908717079326,1), (309411900,18236314730752,1), (310772700,22834245943627,0), (324550800,53624613801877,0), (333736200,116188020833002,0), 
  (344412119,2926045764701,0), (359761500,62250284230252,0), (367375619,112657675897826,1), (375070500,82449639030877,1), (376561019,80884636724951,0), (381153719,1943374450076,0), 
  (384725819,94678430363576,0), (390379500,102648993831502,1), (393611400,66278023445752,1), (398034000,49693928543377,0), (401095800,28511902428127,1), (401265900,13322958157627,0), 
  (407689319,78300575119826,1), (408920400,86477378246377,0), (413302619,79901965410326,1), (424229400,106676733047002,0), (427080719,95297149339451,1), (430652819,61922719876076,1), 
  (431713800,68910612029377,0), (440899200,5364533683627,1), (445451519,31751070993701,0), (447192900,73921022559502,1), (459229619,47146254922826,0), (482193119,30768399679076,1), 
  (499543319,12789154144826,1), (505156619,14390544435326,0), (520506000,85179281571502,0), (535815000,105378636372127,0), (545470319,106142929034201,1), (546701400,16052600698252,0), 
  (554185800,104395965057502,1), (564861719,123139503253826,1), (571025700,114004306800502,0), (577319400,56451310299502,0), (578680200,61049241512377,0), (586334700,8094176224252,0), 
  (592458300,91839609370627,1), (606196019,43215569664326,1), (610788719,90383792766326,1), (620014500,27310859710252,1), (624607200,121647305914252,0), (627669000,100465279799002,1), 
  (633752219,74005937522576,1), (660287819,24253652815451,0), (665901119,25855043105951,1), (676657800,13771832708752,0), (683251319,7875797571701,1), (702642719,24872371791326,0), 
  (707275800,54170542310002,0), (708806700,43579529252377,1), (711828119,119208817995326,1), (714930300,1215477021877,1), (715100400,112136018128252,1), (722584800,74369897110627,1), 
  (747079200,31023173565502,0), (748569719,118226146680701,1), (750141000,9841147450252,1), (765450000,30040502250877,1), (788413500,123394277140252,0), (789904019,38302213091201,1), 
  (794496719,85470436193201,1), (803682119,53697397020326,1), (806784300,122411605825627,1), (838933200,26109816992377,1), (849609119,20941686532826,0), (854242200,46309171793002,0), 
  (863387219,36336870461951,1), (877205700,13553461305502,0), (884860200,86707881394252,0), (886350719,19959015218201,1), (887922000,65525855279002,0), (927685019,66144567005576,1), 
  (933849000,14434304002,1), (935849819,79938360644201,0), (941463119,81539750934701,1), (941503500,73168854392752,0), (952389900,109952304095752,0), (955241219,96934934863826,1), 
  (967528800,19231117790002,0), (967698900,4042173519502,1), (981776819,47182650156701,1), (987390119,48784040447201,0), (999677700,49038814333627,0), (1004740319,30804794912951,1), 
  (1007332200,122193234422377,1), (1014986700,69238169134252,1), (1024131719,47801369132576,1), (1027703819,14426939669201,0), (1033317119,16028329959701,0), (1041012000,15300432531502,0), 
  (1042502519,110364776163701,1), (1048666500,88454852620252,1), (1070058719,15045658645076,1), (1071630000,55699142132752,1), (1090170900,39527526547627,0), (1111393019,61231210432451,0), 
  (1113134400,6771816060127,0), (1115985719,108399433534451,0), (1125171119,76626394361576,1), (1134356519,44853355188701,0), (1137458700,104723522162377,0), (1142521319,58647148827326,1), 
  (1148134619,60248539117826,1), (1171138500,123940205648377,0), (1178793000,70985140360252,0), (1180283519,12097644701201,0), (1184876219,59265867803201,1), (1194061619,27492828630326,1), 
  (1207839719,42888012559451,1), (1209411000,111383849961502,0), (1211411819,9513583096076,1), (1220297400,22057814287627,0), (1227951900,95212234376377,1), (1230803219,26510157315701,1), 
  (1249174019,89073564346826,1), (1253766719,10132302071951,0), (1257338819,102867357985451,1), (1267585200,87253809902377,1), (1275239700,34298744614252,0), (1276730219,119863932205076,0), 
  (1285915619,88090893032201,0), (1301265000,106470493388377,1), (1331842619,55335182544701,1), (1345620719,70730366473826,1), (1350253800,19777046298127,1), (1350423900,4588102027627,1), 
  (1354806119,38957327300951,0), (1357908300,92931466386877,0), (1363991519,7184288128076,0), (1368584219,54352511230076,1), (1374748200,102539808129877,1), (1377769619,22579472057201,0), 
  (1381041900,44986811628877,1), (1390057200,122739162930502,1), (1391547719,37974655986326,0), (1396180800,80375110700002,1), (1405366200,16829032354252,0), (1409918519,100538063017451,1), 
  (1428329700,110182807243627,0), (1431391500,89000781128377,1), (1435984200,57227741955502,1), (1437474719,5218945498826,1), (1462009500,3290005352752,0), (1464010319,81576146168576,1), 
  (1492587119,66799681215326,0), (1492627500,43688714954002,1), (1506365219,82194865144451,1), (1509937319,48820435681076,0), (1510998300,42706043639377,1), (1511168400,27517099368877,1), 
  (1515550619,50421825971576,1), (1526307300,62905398440002,1), (1527838200,52314385382377,1), (1529328719,65817009900701,0), (1534131900,120870874258252,0), (1543147200,72513740183002,0), 
  (1550801700,19558674894877,1), (1552292219,49439154656951,0), (1555864319,16064725193576,1), (1566110700,39758029695502,0), (1570663019,112002561688076,1), (1575255719,33061299413201,1), 
  (1578827819,125796355326701,1), (1598219219,16683444169451,0), (1601791319,109418500082951,0), (1607404619,111019890373451,0), (1607445000,6019647893377,1), (1622754000,26219002694002,1), 
  (1625985900,115957517685127,0), (1630368119,94642035129701,1), (1644146219,110037219058826,1), (1650310200,87799738410502,0), (1653331619,78264179885951,1), (1667109719,93659363815076,0), 
  (1673273700,55044027923002,1), (1676295119,61886324642201,1), (1679397300,12679975692502,0), (1680928200,2088962634877,1), (1688582700,75243382723627,0), (1696237200,22288317435502,0), 
  (1699258619,45508469398451,0), (1706953500,74260711409002,0), (1713036719,60903653327576,0), (1714608000,21305646120877,1), (1745185619,12752758910951,0), (1745226000,61704355722127,0), 
  (1752880500,8749290434002,0), (1754371019,107089205114951,1), (1758963719,28147942840076,0), (1768149119,122484389044076,0), (1768189500,28948645234627,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (126109485376875, 88948181583739, [
  (7614119,115367048389832,0), (8164800,62052103750114,0), (9185400,105981151037239,0), (10675919,118205876632082,1), (15268619,122464118995457,0), (22923119,3451704224207,1), 
  (22963500,5421119840614,0), (31128300,104634527383864,1), (32148900,22454089294114,1), (54091800,21107465640739,0), (68890500,90585967108114,1), (75824219,122561172952457,1), 
  (77055300,63689889274489,1), (78075900,107618936561614,1), (82668600,116135421288364,1), (84159119,60228269069207,0), (88751819,64486511432582,0), (96406319,71583582038207,0), 
  (137781000,92223752632489,1), (140802419,112746591550832,0), (144714719,60325323026207,1), (146966400,109256722085989,1), (148456919,119843662156457,0), (152369219,67422393631832,1), 
  (156111419,831247385207,0), (160744500,8696690889364,1), (168358619,12186560354207,1), (168909300,107910098432614,0), (174522600,34246145069614,0), (214836300,66965460323239,1), 
  (218878319,59027226351332,1), (220449600,119410992337114,0), (221259719,5186543705582,0), (225001919,64704882835832,0), (229635000,10334476413739,1), (237249119,76060195804832,1), 
  (238820400,27367445867239,1), (241841819,80318438168207,1), (244903619,83157266410457,1), (249496319,87415508773832,0), (266376600,78466354227739,0), (275562000,95499323681239,0), 
  (307710900,29005231391614,1), (321489000,54554685571864,1), (329653800,27658607738239,0), (330674400,71587655025364,0), (344452500,97137109205614,1), (352617300,70241031371989,1), 
  (353637900,114170078659114,0), (366695219,13921399835582,1), (378091919,80536809571457,0), (385746419,87633880177082,0), (390379500,56192471096239,1), (397993619,98989193146082,0), 
  (399564900,73225440549739,0), (413343000,98774894729989,1), (459270000,57830256620614,0), (469945919,39592171462082,1), (473858219,113280388314332,0), (477600419,46689242067707,1), 
  (482193119,50947484431082,1), (482233500,100412680254364,0), (491418900,117445649707864,1), (505197000,16885618511239,0), (514382400,33918587964739,0), (525058319,90691079822582,1), 
  (531181919,96368736307082,1), (536325300,32571964311364,1), (537345900,76501011598489,0), (538836419,103465806912707,1), (541938600,85017496325239,0), (542748719,51044538388082,0), 
  (551083619,114821119881707,1), (551124000,102050465778739,0), (558738119,121918190487332,0), (560309400,119083435232239,1), (564902100,1490434582114,1), (596330219,100724032627457,1), 
  (597051000,61105827669364,0), (600072419,34132886380832,0), (601603319,35552300501957,0), (604665119,38391128744207,0), (610829100,86655281849614,0), (611639219,114918173838707,0), 
  (612319619,45488199349832,1), (623035919,55424098197707,1), (626948219,3002829673082,0), (627628619,59682340561082,1), (629199900,120721220756614,0), (630690419,62521168803332,1), 
  (642978000,20161189559989,0), (652163400,37194159013489,0), (674106300,35847535360114,1), (685802819,113620077163832,1), (691926419,119297733648332,0), (699580919,285318877082,0), 
  (701111819,1704732998207,0), (703493219,73973535729332,1), (707235419,7382389482707,1), (725646600,47348429264614,1), (734832000,64381398718114,0), (744017400,81414368171614,0), 
  (757074719,123653029968707,1), (757755119,54223055479832,1), (760816919,57061883722082,0), (771573600,6403791155239,1), (773064119,68417196691082,0), (780718619,75514267296707,0), 
  (780759000,23436760608739,0), (783780419,78353095538957,1), (788373119,82611337902332,1), (789944400,40469730062239,1), (791434919,85450166144582,0), (803722500,66019184242489,0), 
  (817500600,91568638422739,0), (826686000,108601607876239,1), (835871400,125634577329739,1), (841954619,6181346764832,0), (846547319,10439589128207,1), (860325419,23214316218332,1), 
  (861856319,24633730339457,1), (867979919,30311386823957,0), (880777800,40760891933239,0), (895576500,110239393400614,0), (904761900,1162877477239,0), (909354600,9679362203989,0), 
  (910845119,70054982215457,0), (923092319,81410295184457,0), (926154119,84249123426707,0), (926704800,125925739200739,0), (933128219,34666683144332,0), (941503500,69294755291239,0), 
  (972631800,84981101091364,0), (973652400,2800663001614,0), (978245100,11317147728364,0), (995044619,22013273500457,1), (995595300,1454039348239,0), (996615900,45383086635364,0), 
  (998106419,24852101742707,0), (1002699119,29110344106082,1), (1007291819,33368586469457,0), (1009673219,105637389200582,1), (1018558800,44036462981989,1), (1042542900,4438448525989,1), 
  (1056321000,29987902706239,0), (1063254719,29207398063082,1), (1065506400,47020872159739,0), (1074651419,95822807798957,0), (1078563719,43401539274332,1), (1079284500,72570326339989,0), 
  (1083836819,104339292525707,1), (1094553119,114275191373582,0), (1110412800,88256672140114,0), (1111433400,6076234050364,1), (1139799719,100178104119332,1), (1148175000,74208111864364,1), 
  (1156339800,47312034030739,0), (1157360400,91241081317864,1), (1158850919,47781099083957,1), (1184916600,16230504301489,0), (1194102000,33263473754989,1), (1203287400,50296443208489,0), 
  (1207880100,58812927935239,1), (1221617819,105977078050082,0), (1227741419,111654734534582,1), (1232334119,115912976897957,1), (1239308219,66330536615582,1), (1239988619,123010047503582,1), 
  (1240029000,118428321022489,0), (1243050419,125848875745832,1), (1247643119,3997632732332,1), (1285956000,77483682913114,1), (1293570119,46580056366082,1), (1295141400,94516652366614,1), 
  (1296631919,49418884608332,1), (1301224619,53677126971707,1), (1308919500,120066106546864,0), (1316533619,67871268182957,0), (1317084300,93170028713239,0), (1318104900,10989590623489,0), 
  (1324188119,74968338788582,0), (1328780819,79226581151957,1), (1340047800,9642966970114,0), (1368624600,104670922617739,1), (1369434719,60871251534332,0), (1370115119,117550762422332,0), 
  (1374707819,121809004785707,0), (1377810000,121703892071239,1), (1388485919,8474246498957,1), (1396140419,15571317104582,1), (1400733119,19829559467957,0), (1414551600,63726284508364,0), 
  (1423737000,80759253961864,1), (1432922400,97792223415364,1), (1446660119,62411983101707,0), (1454314619,69509053707332,1), (1455885900,14265161672239,1), (1465030919,79444952555207,1), 
  (1469623619,83703194918582,0), (1469664000,39814615852489,1), (1477828800,12918538018864,1), (1480339919,93639093766457,0), (1501812900,99430008939739,1), (1515591000,124979463119989,1), 
  (1522524719,76703178269957,1), (1523205119,7273203781082,0), (1527797819,11531446144457,1), (1529369100,24419431923364,0), (1530179219,83800248875582,0), (1530859619,14370274386707,0), 
  (1533921419,17209102628957,1), (1535452319,18628516750082,0), (1543106819,25725587355707,0), (1549230419,31403243840207,1), (1556884919,38500314445832,1), (1561518000,84034825010614,1), 
  (1593666900,17540732720989,1), (1599069719,21564398949332,0), (1606724219,28661469554957,0), (1607404619,85340980442957,1), (1607445000,43090186901239,0), (1615059119,92438051048582,0), 
  (1616630400,60123156354739,1), (1618120919,95276879290832,1), (1621223100,68639641081489,0), (1625775419,102373949896457,0), (1639593900,102705579988489,0), (1661536800,101358956335114,1), 
  (1683269219,99632175611207,1), (1683949619,30202201122332,0), (1684500300,17831894591989,0), (1690113600,70277426605864,0), (1690923719,106729246216832,0), (1694665919,40138099970207,1), 
  (1703851319,48654584696957,0), (1706232719,120923387428082,1), (1707463800,60414318225739,1), (1708484400,104343365512864,0), (1730427300,102996741859489,1), (1753390800,19469680116364,1), 
  (1754411400,63398727403489,1), (1759814219,44493396290582,1), (1763556419,104011735420832,1), (1767468719,51590466896207,1), (1768189500,88948181583739,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (126109485376875, 30859522960067, [
  (9145019,37820066679796,0), (17010000,121968925093817,1), (22923119,113813315010796,1), (32108519,80402490313546,1), (32319000,52636004561942,1), (45886619,30286253267671,1), 
  (53581500,103468014540692,1), (55072019,122984913947296,0), (68890500,34135094008817,0), (91813619,115451100535171,1), (91854000,119299941276317,0), (99508500,21578738321942,0), 
  (100999019,82040275837921,1), (105591719,65334863489296,0), (107163000,49967020744442,1), (107632919,85934565862546,0), (139482000,71743502346317,0), (153090000,94187229902567,0), 
  (160704119,117088886059546,1), (160744500,122575512325067,0), (169889519,83678061362296,0), (183667619,33561824316421,1), (185409000,115963711504442,1), (197445719,109555072647421,0), 
  (206671500,40686236106317,1), (214326000,69074518528817,1), (237289500,28129880419442,1), (243372719,68610434538046,1), (244944000,56518162841942,1), (252558119,35199609840796,0), 
  (252598500,84906445264442,1), (260253000,113294727686942,1), (261743519,1788785143546,0), (275562000,43961807155067,0), (283216500,72350089577567,0), (289299719,27665796428671,1), 
  (298485119,120364457108296,0), (306180000,31405451468192,1), (313834500,59793733890692,0), (314304419,90847922435671,0), (321489000,88182016313192,0), (330634019,3426570667921,1), 
  (344412119,79419818998921,0), (352107000,75625660626317,0), (353597519,46008994301671,1), (359761500,104013943048817,0), (360231419,49903284326296,0), (367375619,122002242632671,0), 
  (376561019,88591417935421,0), (382725000,63069304939442,0), (398034000,119845869784442,0), (406158419,8958646216921,1), (407389500,56457504118817,1), (413302619,81057604523296,1), 
  (422488019,47646779826046,0), (428652000,107289514097567,0), (429121919,51541069850671,0), (436266119,123640028157046,1), (443961000,37956593565692,0), (452085419,94123493484421,0), 
  (459270000,94733158410692,1), (466924500,123121440833192,1), (474579000,25400237878817,1), (482193119,82695390047671,1), (505156619,125277813681421,1), (505197000,12843882191942,0), 
  (514342019,91866988984171,0), (514552500,75565001903192,1), (528120119,41750751938296,1), (537305519,8339927241046,0), (543939419,12234217265671,0), (545170500,63008646216317,1), 
  (560269019,50922350874796,1), (560479500,119785211061317,0), (564861719,34216938526171,1), (574047119,806113828921,1), (583232519,93504774508546,1), (587825219,76799362159921,1), 
  (589396500,72896018085692,0), (589866419,97399064533171,1), (597051000,101284300508192,1), (606406500,37895934842567,1), (612360000,31951379976317,1), (619974119,85970961096421,1), 
  (621715500,94672499687567,0), (627669000,88727944821317,1), (633752219,35854724050546,1), (642978000,19395024289442,0), (652123019,95142560032921,1), (665901119,45026322987046,1), 
  (667642500,12783223468817,0), (675086519,11615498289796,0), (681250500,35226951025067,1), (704214000,120391798292567,1), (719523000,51058877760692,0), (734832000,107835442605692,0), 
  (748569719,122657356842421,0), (750141000,38502522073817,1), (750610919,17147573838796,0), (757755119,89246532145171,0), (765450000,95279086918817,0), (766940519,55835707447921,0), 
  (773574419,59729997472546,0), (794496719,81712718733046,0), (796068000,82722731231942,1), (803682119,48301894035796,1), (812867519,14891069338546,0), (826645619,90884317669546,0), 
  (840423719,40768080623671,1), (849609119,7357255926421,1), (857304000,57610019858192,1), (858794519,100055916606046,0), (872613000,114386584703192,1), (881968500,50998219037567,0), 
  (887922000,45053664171317,0), (903231000,101830229016317,0), (911355419,63005568521296,0), (918499619,8995041450796,1), (927685019,101693702130421,0), (932277719,84988289781796,1), 
  (949158000,19940952797567,1), (964426619,94159888718296,1), (964467000,76717517642567,1), (989131500,70105716821942,0), (996575519,103331487654796,0), (1001168219,86626075306171,0), 
  (1010394000,120937726800692,0), (1019539019,19804425911671,0), (1025703000,51604806268817,0), (1041012000,108381371113817,1), (1056321000,39048450581942,0), (1065466019,104969273179171,0), 
  (1071630000,95825015426942,1), (1079244119,54853036133296,1), (1086939000,26492094895067,0), (1088429519,21442211436046,0), (1095063419,25336501460671,1), (1102207619,97435459767046,0), 
  (1109902500,111656942162567,1), (1111603500,19880294074442,1), (1118026919,67918925094421,1), (1126912500,76656858919442,0), (1134356519,106607058703546,0), (1140990419,110501348728171,0), 
  (1142221500,7323938387567,1), (1157530500,64100503232567,0), (1163484000,58155948366317,1), (1163953919,26974286985046,0), (1171098119,99073245291421,0), (1178793000,114932513211317,0), 
  (1180283519,65662420594171,1), (1186917419,69556710618796,1), (1194102000,45599592679442,0), (1207839719,91539431879296,1), (1209880919,112139134252546,0), (1217025119,58128607182046,0), 
  (1217065500,4654954570067,1), (1224720000,33043236992567,1), (1226210519,24717782484796,0), (1230803219,8012370136171,0), (1232844419,28612072509421,0), (1240029000,89819801837567,1), 
  (1247683500,118208084260067,0), (1249384500,26431436171942,1), (1255338000,20486881305692,0), (1255807919,71194496143171,1), (1262952119,17183969072671,1), (1270647000,77263446150692,0), 
  (1278771419,113776919776921,0), (1308879119,102348816340171,0), (1316574000,121483655308817,1), (1318064519,68937991642921,0), (1331842619,18821754597046,0), (1341028019,111520415276671,1), 
  (1347192000,108927299621942,1), (1362501000,39594379090067,0), (1370155500,67982661512567,1), (1370625419,31887643558171,1), (1377810000,96370943935067,1), (1391547719,53870364818671,0), 
  (1393119000,27038023403192,1), (1400733119,20459540121421,1), (1408428000,83814588248192,0), (1416552419,117052490825671,1), (1433092500,77202787427567,1), (1437474719,12925726709296,0), 
  (1446660119,105624387388921,0), (1448401500,7869866895692,1), (1455845519,72213562691671,0), (1463710500,64646431740692,0), (1478809019,114795986325421,1), (1479019500,121422996585692,1), 
  (1492587119,64679749279546,1), (1500282000,46145521187567,0), (1509637500,108866640898817,1), (1524736019,73851348216046,1), (1524946500,39533720366942,1), (1530900000,33589165500692,1), 
  (1531369919,77745638240671,1), (1538514119,23735111170171,1), (1538554500,61977447923192,1), (1546209000,90365730345692,1), (1552292219,99728359501171,1), (1554333419,120328061874421,1), 
  (1561518000,21032809813817,0), (1569172500,49421092236317,1), (1584441119,108899958437671,1), (1592136000,8476454126942,1), (1599790500,36864736549442,0), (1607445000,65253018971942,0), 
  (1616590019,118071557374171,1), (1630368119,67955320328296,1), (1632109500,58641218151317,0), (1639553519,34544495631046,1), (1644146219,17839083282421,0), (1653372000,109473228130067,1), 
  (1662517019,77126919264796,0), (1668681000,40140307598192,1), (1683990000,96916872443192,0), (1691644500,125305154865692,1), (1693345500,33528506777567,0), (1699299000,27583951911317,0), 
  (1708654500,90305071622567,0), (1713036719,19476868806796,1), (1714608000,84360516756317,0), (1729917000,15027596224442,0), (1731407519,78764704789171,1), (1738041419,82658994813796,0), 
  (1752880500,100192443491942,1), (1754581500,8415795403817,0), (1760535000,2471240537567,0), (1768189500,30859522960067,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (238206805711875, 157612367638433, [
  (2511119,20326554348454,0), (4460400,83732738815433,1), (10033319,114142683505204,1), (10206000,182361126673433,1), (10335719,125096300929954,1), (11016119,30638537279704,0), 
  (12247200,92028156195683,0), (14418119,34763330452204,0), (16799519,180574769100079,1), (18711000,202985092535933,1), (21222119,43012916797204,1), (21470400,124980670540433,1), 
  (22923119,45075313383454,1), (27216000,223609058398433,0), (28026119,51262503142204,0), (28576800,83984809509308,0), (28706519,195011545203829,0), (29257200,133276087920683,0), 
  (30618000,231858644743433,1), (31978800,92234395854308,0), (32659200,141525674265683,0), (33809519,201198734962579,1), (34149719,153969853137454,1), (37762200,153900053783183,1), 
  (38232119,63636882659704,0), (38480400,166228602265433,0), (39933119,65699279245954,0), (40181400,170353395437933,0), (44226000,26650184411558,1), (44355719,166344232654954,0), 
  (46985400,186852568127933,1), (50689800,137607120751808,0), (51159719,174593818999954,0), (51840119,80136055349704,0), (52731000,47274150274058,0), (54772200,195147985508183,1), 
  (56133000,55523736619058,1), (56262719,180781008758704,1), (56943119,86323245108454,1), (64638000,76147702481558,0), (65998800,174730259304308,0), (67699800,178855052476808,0), 
  (68850119,100760021212204,0), (69098400,2268073658558,0), (69530519,6302257561954,0), (69568319,186326564023954,1), (72932519,10427050734454,0), (74503800,195354225166808,0), 
  (74671319,192513753782704,1), (75184200,6438697866308,1), (76885200,10563491038808,1), (77603400,22892039521058,0), (79774319,198700943541454,0), (80076719,209654560966204,1), 
  (80287200,18813077383808,0), (81475319,200763340127704,0), (82706400,35266419038558,0), (85860119,121383987074704,1), (86540519,26926223424454,0), (86880719,217904147311204,1), 
  (90153000,138019600069058,0), (91681319,213137719645204,1), (91983719,224091337069954,0), (92664119,129633573419704,0), (93214800,2520144352433,1), (98658000,158643565931558,1), 
  (101719800,23144110214933,1), (103588319,227574495748954,1), (103890719,321307461829,0), (104571119,144070349523454,1), (105289319,229636892335204,0), (108221400,97138316626058,0), 
  (110224800,43768076077433,1), (110392319,235824082093954,1), (110905200,93059354488808,0), (111623400,105387902971058,0), (117196319,5866862727079,1), (117369000,204016290829058,1), 
  (119410200,113683320351308,1), (122131800,72641628284933,1), (122601719,23007669910579,0), (124173000,220515463519058,1), (125874000,224640256691558,0), (127402319,18241242244579,1), 
  (129276000,232889843036558,1), (131317200,142556872558808,1), (137570519,88798121011954,1), (139141800,113889560009933,1), (139611719,43631635773079,0), (139822200,163180838421308,1), 
  (144374519,97047707356954,1), (146286000,35930969049683,0), (148327200,183804804283808,1), (154791000,56554934912183,1), (154920719,62193205049329,1), (159251400,220882111801058,0), 
  (161935200,216803149663808,1), (163123319,61551570555829,0), (163425719,72505187980579,0), (164656800,175761457597433,1), (166698000,85428487119683,1), (167508119,220379023214704,1), 
  (172611119,226566212973454,1), (173161800,196385423459933,0), (173842200,7469896159433,1), (176261400,23923237814183,0), (178734719,91066757256829,0), (178945200,19844275676933,1), 
  (180095519,140358035668204,1), (180133319,82175536418329,1), (181116119,236878195904704,1), (181666800,217009389322433,1), (182347200,28093862021933,0), (184048200,32218655194433,1), 
  (184766400,44547203676683,1), (187450200,40468241539433,1), (190641719,105503533360579,0), (190852200,48717827884433,0), (195955200,61092207401933,0), (197316000,159674764224683,1), 
  (197445719,113753119705579,0), (202419000,172049143742183,0), (202548719,119940309464329,1), (203229119,25482545814079,0), (208332119,31669735572829,1), (209050319,117236278384579,1), 
  (209563200,94090552781933,0), (210924000,192673109604683,1), (213683400,114668687609183,1), (214326000,200922695949683,1), (220239119,46106511676579,0), (221470200,122964104989433,0), 
  (222658319,133735451074579,1), (222831000,221546661812183,0), (225342119,52293701435329,0), (229294800,94296792440558,0), (230693400,155916619334183,0), (233166719,157063448016829,0), 
  (233377200,151837657196933,1), (234565319,148172227178329,1), (235796400,168290998851683,1), (238269719,163250637775579,1), (238480200,164212036714433,1), (242902800,127295137820558,1), 
  (243032519,216666709359454,1), (243583200,176586416231933,0), (244733519,218729105945704,1), (244771319,160546606695829,0), (246472319,162609003282079,1), (249404400,201289344231683,0), 
  (250176719,177687413879329,0), (250857119,83229650229079,1), (255279719,183874603638079,1), (261063119,95604029746579,0), (261311400,230162896439183,0), (261781319,181170572558329,0), 
  (261954000,78210099067808,0), (265356000,86459685412808,1), (266846519,7333455855079,0), (267397200,234333520646933,1), (269816400,12580056589808,1), (273218400,20829642934808,1), 
  (273861000,107083651275308,1), (274671119,112103202436579,1), (278753519,21770231958829,0), (279093719,212748155845579,1), (279774119,118290392195329,1), (280454519,23832628545079,0), 
  (280492319,203856935007079,0), (281005200,29125060315058,1), (282366000,127707617137808,1), (283424400,45578401969808,1), (284877119,124477581954079,1), (285897719,220997742190579,1), 
  (286108200,41499439832558,0), (286578119,126539978540329,1), (287296319,212106521352079,1), (288829800,457747766183,0), (289510200,49749026177558,1), (291000719,227184931949329,1), 
  (291681119,132727168299079,1), (291929400,66202367832308,0), (294613200,62123405695058,0), (297502319,224480900869579,0), (297804719,235434518294329,0), (300736800,29331299973683,1), 
  (301887119,145101547816579,0), (303118200,82747371557558,1), (303588119,147163944402829,0), (304479000,181329928380308,1), (308010719,9602092099954,0), (308939400,107450299557308,1), 
  (309582000,193704307897808,0), (309711719,11664488686204,0), (314344800,62329645353683,0), (314474519,65080560270079,1), (315025200,111620923765058,0), (315495119,161600720506579,0), 
  (316386000,210203480587808,1), (318087000,214328273760308,1), (319577519,71267750028829,0), (319917719,24038868203704,0), (320598119,167787910265329,0), (321316319,15147647365204,0), 
  (323530200,132244889627558,0), (324891000,230827446450308,0), (325701119,173975100024079,1), (325949400,148698231282308,0), (326419319,21334837123954,1), (326721719,32288454548704,0), 
  (328633200,144619269145058,0), (331824719,38475644307454,1), (332505119,182224686369079,0), (333223319,29584423468954,1), (333396000,13244606600933,0), (336457800,115951956596183,0), 
  (337856400,177571783489808,0), (338288519,93954112477579,1), (338499000,25618986118433,0), (342711119,194599065886579,0), (343602000,37993365635933,0), (343731719,52912420411204,1), 
  (344412119,196661462472829,0), (345432719,54974816997454,1), (345643200,185867200870058,1), (350195519,108390888581329,0), (350406000,54492538325933,0), (350535719,61162006756204,1), 
  (352107000,58617331498433,1), (354148200,206491166732558,1), (354618119,209035841990329,1), (355298519,114578078340079,1), (355336319,56395579090204,1), (355638719,67349196514954,1), 
  (359969400,231194094732308,1), (360612000,79241297360933,1), (362442719,75598782859954,1), (366055200,235364718940058,0), (367416000,95740470050933,1), (367545719,81785972618704,0), 
  (368226119,225535014680329,1), (368474400,13611254882933,1), (372308519,135202044202579,0), (372648719,87973162377454,0), (373329119,231722204439079,0), (374009519,137264440788829,0), 
  (374560200,17781879090683,1), (376979400,34235220745433,0), (378432119,237909394197829,1), (381024000,128738815430933,1), (386256719,104472335067454,0), (387487800,1488946059308,0), 
  (389529000,149362781293433,1), (389658719,108597128239954,0), (391057319,99705907401454,1), (392040119,16201761175954,1), (392758319,101768303987704,0), (392931000,157612367638433,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (2143861251406875, 2132326206569906, [
  (4552319,650783596592803,0), (22923119,1480485743241178,1), (33809519,939931597985053,1), (38232119,385353155942428,1), (56602919,1215055302590803,1), (65788319,557975750211553,0), 
  (95045519,847123751603803,1), (99468119,292545309561178,1), (127024319,465167903830303,0), (133147919,27114868910803,1), (142333319,1513896567938428,0), (171460800,1183830016553531,1), 
  (180646200,2013532163201906,1), (183708000,1575479128282406,0), (214326000,1482671281901156,0), (255619919,1985360427555178,1), (263314800,905406477409781,1), (264675600,948923045379656,1), 
  (264805319,1328280875175928,0), (283176119,14121770417428,1), (293932800,812598631028531,0), (306180000,1204247742757406,1), (326041319,1235473028794678,1), (355168800,626982938266031,0), 
  (378091919,1799744734792678,0), (385786800,534175091884781,1), (390339119,923638664953678,1), (424018919,658208224303303,0), (428652000,833016357232406,1), (433204319,1128671924053,0), 
  (448513319,1049857336032178,0), (451575119,830830818572428,0), (462461519,290276673316303,0), (477640800,255751552741031,1), (479001600,299268120710906,0), (489888000,647400664469906,0), 
  (520506000,554592818088656,0), (540237600,113652427948406,1), (548062200,899838006626906,1), (551124000,461784971707406,0), (555676319,1959374230568428,1), (569494800,2121189265004156,0), 
  (570855600,20844581567156,0), (570985319,864241643269678,1), (589356119,1693943789918053,0), (630730800,1935573572241656,0), (630860519,1106985721471303,0), (635283119,552407279428678,0), 
  (662709600,1886282293830281,0), (668962919,286976838778303,1), (678148319,1773758537805928,0), (691966800,1749957879479156,1), (693327600,1793474447449031,1), (704214000,2141606991208031,1), 
  (730198919,194168992397053,0), (739384319,1680950691424678,1), (745507919,1242897656505178,1), (754693319,585818104125928,0), (762388200,250183081958156,1), (765450000,1955991298445531,0), 
  (785181600,1515050908305281,0), (796068000,1863183452064281,1), (814438800,1378726493954156,0), (823624200,64567389195656,0), (845056800,1285918647572906,1), (857304000,1677567759301781,1), 
  (861856319,1495334998662178,1), (880227119,181175893903678,1), (884860200,2022812947840031,0), (906292800,1100302954810406,0), (918540000,1491952066539281,0), (949158000,1399144220158031,0), 
  (990451919,871666270980178,1), (1002699119,2139421452548053,1), (1010394000,1213528527395531,1), (1028764800,729071569285406,1), (1051687919,778858424598928,1), (1059512519,457330796802553,0), 
  (1063935119,2046613606166803,1), (1068568200,1465965869552531,0), (1097614919,1781183165516428,0), (1120618800,450648030141656,1), (1125171119,1953805759785553,1), (1181854800,265032337379156,1), 
  (1181984519,271715104040053,1), (1183345319,2080024430864053,1), (1191040200,1094734484027531,0), (1194102000,656681449108031,0), (1197293519,1320443768148178,0), (1201716119,765865326105553,1), 
  (1212472800,172224490997906,1), (1213833600,215741058967781,1), (1221658200,1001926637646281,1), (1224720000,563873602726781,0), (1229272319,938487920374678,0), (1243220519,178907257658803,0), 
  (1258529519,1227635921766928,1), (1273708800,2130470049642281,1), (1285956000,378257909964281,0), (1319765519,1134828075385678,1), (1334944800,1944854356879781,1), (1351744319,752872227612178,1), 
  (1381001519,1042020229004428,1), (1385424119,487441786961803,0), (1408428000,7026524439281,1), (1412980319,660064381230928,0), (1426798800,1666430817736031,0), (1426928519,2044344969921928,0), 
  (1428159600,1709947385705906,0), (1431351119,1489766527879303,0), (1439046000,2058079929464906,0), (1488164519,1951537123540678,0), (1500282000,1872464236702406,0), (1503473519,856404536241928,1), 
  (1507896119,301826094199303,0), (1512529200,120252097024406,0), (1553823119,1304150835116803,1), (1564709519,763596689860678,0), (1615059119,1211342988735553,0), (1633429919,2041045135383928,1), 
  (1641124800,1016775893067281,0), (1671872519,1673113584396928,0), (1673103600,967484614655906,1), (1673233319,1337561659814053,0), (1703721600,874676768274656,0), (1714608000,1222809312033656,0), 
  (1726855200,1614458423762531,1), (1734339600,781868921893406,1), (1737531119,1025727295973053,1), (1752840119,2074455960081178,1), (1764957600,689061075512156,0), (1775844000,1037193619271156,0), 
  (1780396319,103217302943428,1), (1788091200,1428842731000031,0), (1806462000,944385772889906,1), (1860003119,840111603210553,0), (1875312119,1888840267318678,1), (1886068800,274313122017281,1), 
  (1898316000,665962233746156,1), (1921239119,747303756829303,0), (1936548119,1796032420937428,1), (1948665600,132213997224656,0), (1954918919,481873316178928,0), (1964104319,1968655015206553,0), 
  (1993361519,113941765191928,1), (1997784119,1703224574556178,0), (2016154919,389065469797678,0), (2025340319,1875847168825303,0), (2033035200,686379959950031,0), (2040649319,780714581526553,0), 
  (2043711119,561688064066803,0), (2051406000,201923001839906,0), (2059020119,1610416728174928,1), (2062081919,1391390210715178,1), (2069776800,1861327295136656,0), (2146321800,1629307679183531,1), 
  (2147812319,1690231476062803,0), (2176939800,1536499832802281,0), (2184553919,1205774517952678,0), (2193739319,548694965573428,1), (2209048319,1597423629681553,1), (2238305519,1886571631073803,1), 
  (2254975319,455887119192178,0), (2299541519,1793763784692553,1), (2316081600,1162381092056531,1), (2346699600,1069573245675281,1), (2357586000,1417705789434281,1), (2369833200,1809354901163156,1), 
  (2377317600,976765399294031,1), (2392756319,1319000090537803,0), (2407935600,883957552912781,1), (2411127119,4840985779303,0), (2421883800,794037061752281,0), (2431069200,1623739208400656,1), 
  (2449440000,1139282250290531,0), (2452501800,701229215371031,1), (2469171600,698341860150281,1), (2472363119,2055894390804928,0), (2483249519,1515340245548803,0), (2492305200,1438123515638156,1), 
  (2499789600,605534013769031,0), (2506042919,1790463950154553,0), (2510676000,953666557528031,1), (2529176519,373803735059428,1), (2576464319,1040576551394053,1), (2594835119,1870278698042428,0), 
  (2605721519,1329724552786303,1), (2610144119,775146110743678,1), (2633148000,582435172003031,0), (2666957519,1236916706405053,0), (2674441919,463311746902678,0), (2676013200,881276437350656,1), 
  (2694384000,396819479240531,0), (2698936319,854960858631553,0), (2714115600,2099740340507156,0), (2725002000,304011632859281,0), (2728063800,2009819849346656,1), (2732616119,589530417981178,1), 
  (2744863319,1857285599549053,1), (2755620000,211203786478031,0), (2786238000,118395940096781,1), (2789299800,1824204156584156,1), (2798485200,510045051825656,1), (2806099319,1764477753167803,1), 
  (2819917800,1731396310202906,1), (2821408319,669345165869053,0), (2829103200,417237205444406,0), (2836587600,1728508954982156,0), (2839779119,1499047312517428,0), (2850535800,1638588463821656,0), 
  (2855088119,403914725218678,0), (2867205600,1635701108600906,1), (2881153800,1545780617440406,1), (2901015119,1406239466136178,1), (2957828519,1868010061797553,1), (2959059600,1357277569457156,0), 
  (3012811200,2004251378563781,1), (3020295600,1171661876694656,0), (3023487119,1220623773373678,1), (3034243800,1081741385534156,0), (3050913600,1078854030313406,1), (3061800000,1426986574072406,0), 
  (3066352319,298113780344053,1), (3095479800,896125692771656,0), (3095609519,587261781736303,1), (3123036000,1241370881309906,1), (3127588319,205305933962803,1), (3156715800,710510000009156,0), 
  (3161268119,2083736744719303,0), (3184272000,1055755188547406,1), (3187333800,617702153627906,1), (3222504119,1990928898338053,1), (3240874919,676769793579553,0), (3248569800,432086460865406,1), 
  (3250060319,19690241200303,0), (3265239600,429199105644656,1), (3279317519,308838242592553,1), (3283740119,1898121051956803,1), (3337362000,591715956641156,1), (3344976119,1805313205575553,0), 
  (3348037919,1586286688115803,1), (3357093600,150775566500906,0), (3357223319,929207135736553,0), (3367980000,498908110259906,1), (3398598000,406100263878656,0), (3429216000,313292417497406,0), 
  (3432277800,2019100633984781,0), (3441463200,704941529226281,1), (3447716519,1125547290747553,0), (3452139119,570968848704928,0), (3470509919,1400670995353303,1), (3472081200,612133682845031,0), 
  (3479695319,743591442974053,1), (3493513800,1833484941222281,1), (3495004319,1792320107082178,1), (3508952519,1032739444366303,0), (3524131800,1740677094841031,1), (3536379000,2132326206569906,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (2143861251406875, 1, [
  (22923119,1682218119244163,1), (47417519,2036744092420538,1), (78035519,1943936246039288,1), (120900719,956460760542788,0), (206631119,1125371040956663,1), (237249119,1032563194575413,1), 
  (322979519,1201473474989288,1), (329103119,754139655431663,0), (335226719,306805835874038,1), (353597519,1108665628608038,0), (366184919,70042707772538,0), (396462719,121190143111538,1), 
  (451575119,382908269906663,0), (512811119,197292577144163,1), (543429119,104484730762913,1), (574047119,11676884381663,1), (580510919,1564249034510663,0), (629159519,273395011176788,1), 
  (641406719,1522588623468413,1), (641746919,1378633341748163,0), (672364919,1285825495366913,1), (690395519,87779318414288,1), (721013519,2138832723439913,1), (727137119,1691498903882288,0), 
  (751631519,2046024877058663,0), (764218919,1007401956223163,1), (782249519,1953217030677413,1), (788373119,1505883211119788,1), (794836919,914594109841913,0), (818991119,1413075364738538,1), 
  (880227119,1227459671976038,0), (886690919,636170570698163,0), (935339519,1489177798771163,0), (941463119,1041843979213538,1), (972081119,949036132832288,0), (978204719,501702313274663,1), 
  (996575519,1303562106008663,1), (1033317119,763420440069788,1), (1039440719,316086620512163,1), (1057811519,1117946413246163,1), (1088429519,1025138566864913,0), (1100676719,130470927749663,1), 
  (1149665519,839522874102413,0), (1217025119,206573361782288,0), (1247643119,113765515401038,1), (1284384719,1717485100869038,0), (1308879119,2072011074045413,0), (1315342919,1480721972767538,0), 
  (1333373519,282675795814913,0), (1394609519,97060103052413,1), (1406856719,1346253715344038,1), (1425227519,4252256671163,0), (1431351119,1700779688520413,0), (1437474719,1253445868962788,1), 
  (1461969119,1607971842139163,1), (1523205119,1422356149376663,0), (1529668919,831067048098788,0), (1608935519,1591266429790538,1), (1621182719,696598790675288,1), (1700789519,1312842890646788,1), 
  (1731407519,1220035044265538,0), (1737531119,772701224707913,0), (1774612919,88604277048788,0), (1792643519,1034419351503038,0), (1798767119,587085531945413,0), (1805230919,2139657682074413,0), 
  (1823261519,941611505121788,0), (1829385119,494277685564163,0), (1835848919,2046849835693163,1), (1866466919,1954041989311913,0), (1915115519,663187965978038,1), (1921239119,215854146420413,1), 
  (2006969519,384764426834288,1), (2049834719,1541150192744663,0), (2050174919,1397194911024413,0), (2068205519,199148734071788,0), (2074329119,1895676165921038,1), (2080452719,1448342346363413,1), 
  (2129441519,13533041309288,1), (2251913519,1786162907191163,1), (2282531519,1693355060809913,1), (2325396719,705879575313413,0), (2343767519,1507739368047413,0), (2380509119,967597702108538,0), 
  (2417590919,283500754449413,0), (2448208919,190692908068163,0), (2466239519,1136507982522413,1), (2472363119,689174162964788,1), (2478826919,97885061686913,0), (2509444919,5077215305663,1), 
  (2533599119,503558470202288,0), (2558093519,858084443378663,0), (2570680919,1963322773950038,1), (2601298919,1870514927568788,0), (2619329519,672468750616163,0), (2649947519,579660904234913,1), 
  (2656071119,132327084677288,1), (2692812719,1736046670145288,0), (2711183519,394045211472413,0), (2717307119,2090572643321663,0), (2747925119,1997764796940413,1), (2772419519,208429518709913,1), 
  (2778543119,1904956950559163,1), (2809161119,1812149104177913,1), (2815624919,1220860002900038,1), (2864273519,2073867230973038,0), (2907138719,1086391745476538,0), (2938096919,849628617375038,0), 
  (2968374719,900776052714038,0), (2968714919,756820770993788,0), (3029610719,715160359951538,1), (3060568919,478397231850038,0), (3078599519,1424212306304288,1), (3084723119,976878486746663,0), 
  (3121804919,292781539087538,1), (3145959119,791262793984163,0), (3152422919,199973692706288,0), (3207195119,605647101221663,1), (3213318719,158313281664038,1), (3323543519,681749535254288,1), 
  (3335790719,1930943147545913,0), (3360285119,141607869315413,0), (3366408719,1838135301164663,1), (3366748919,1694180019444413,0), (3390903119,48800022934163,0), (3421521119,2099853427959788,0), 
  (3452139119,2007045581578538,1), (3458602919,1415756480300663,1), (3507251519,124902456966788,0), (3536379000,1,1)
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

private lemma rowChunk_0 : checkRows orbitTable [1098550, 1106110, 1115560, 1128790, 1155250, 1164700, 1191160, 1193050, 1194940, 1200610, 1204495, 1213840, 1230850, 1249750, 1259200, 1268650, 1270645, 1285660, 1289440, 1289545, 1298995, 1304560, 1314010, 1315900, 1323460, 1327345, 1332910, 1334800, 1336795, 1344250, 1363150, 1365145] [
  [(0,0,0),(0,0,1),(1,0,8),(2,0,15),(5,0,10),(14,0,29),(6,0,24),(12,0,6),(15,0,5),(11,0,16),(3,0,98),(4,0,97),(7,0,6),(8,0,6),(16,0,6),(17,0,3),(9,0,27),(10,0,30),(13,0,6),(18,0,13),(19,0,2),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,3),(5,5,18),(14,50,120),(6,132,184),(12,32,48),(15,10,18),(11,250,24),(3,130,61),(4,122,45),(7,114,129),(8,78,94),(16,102,113),(17,95,102),(9,119,181),(10,239,50),(13,141,151),(18,50,81),(19,156,160),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,12,21),(5,71,47),(14,117,40),(6,147,27),(12,27,54),(15,95,102),(11,107,163),(3,26,78),(4,66,120),(7,75,109),(8,181,209),(16,112,122),(17,96,107),(9,150,244),(10,230,85),(13,229,2),(18,160,224),(19,158,163),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,14,11),(5,22,40),(14,20,7),(6,129,54),(12,139,190),(15,53,75),(11,223,46),(3,242,200),(4,200,154),(7,200,28),(8,101,146),(16,163,182),(17,139,160),(9,231,142),(10,221,126),(13,27,52),(18,186,17),(19,116,120),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,18,13),(5,79,25),(14,17,127),(6,98,106),(12,171,35),(15,200,235),(11,179,79),(3,159,198),(4,210,250),(7,23,103),(8,170,26),(16,42,61),(17,11,37),(9,165,179),(10,191,204),(13,123,168),(18,239,111),(19,14,27),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,9),(5,65,54),(14,80,44),(6,113,149),(12,166,39),(15,43,80),(11,40,215),(3,62,219),(4,152,62),(7,205,81),(8,48,135),(16,44,75),(17,15,43),(9,192,243),(10,180,224),(13,218,20),(18,101,6),(19,15,32),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,14,11),(5,44,40),(14,76,164),(6,77,3),(12,193,95),(15,195,243),(11,4,245),(3,233,213),(4,163,148),(7,27,150),(8,111,15),(16,158,202),(17,111,151),(9,125,39),(10,150,52),(13,53,134),(18,139,99),(19,173,199),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,8,19),(5,26,60),(14,90,2),(6,156,94),(12,145,56),(15,19,77),(11,129,113),(3,3,12),(4,2,13),(7,116,8),(8,130,39),(16,57,111),(17,18,64),(9,31,195),(10,146,57),(13,24,102),(18,227,176),(19,22,48),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,2,5),(5,6,3),(14,105,24),(6,40,183),(12,102,19),(15,91,126),(11,255,247),(3,40,74),(4,100,132),(7,186,99),(8,159,60),(16,208,18),(17,157,203),(9,185,112),(10,143,63),(13,243,71),(18,48,9),(19,127,154),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,6,7),(5,30,68),(14,148,86),(6,92,51),(12,188,100),(15,32,86),(11,121,120),(3,135,234),(4,123,223),(7,211,131),(8,1,124),(16,162,215),(17,113,159),(9,153,101),(10,138,89),(13,167,230),(18,21,251),(19,176,204),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,12,21),(5,71,47),(14,73,40),(6,15,195),(12,204,118),(15,26,83),(11,150,159),(3,238,138),(4,51,203),(7,1,140),(8,99,16),(16,183,236),(17,53,103),(9,227,199),(10,105,64),(13,137,206),(18,162,149),(19,18,47),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,8,19),(5,59,60),(14,48,56),(6,74,78),(12,93,28),(15,231,50),(11,234,5),(3,96,108),(4,253,8),(7,128,54),(8,136,67),(16,225,40),(17,163,215),(9,236,242),(10,124,129),(13,205,41),(18,41,45),(19,134,159),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,3),(5,52,18),(14,166,65),(6,20,82),(12,123,77),(15,82,136),(11,85,149),(3,117,88),(4,60,35),(7,193,144),(8,102,51),(16,91,152),(17,26,90),(9,143,212),(10,102,178),(13,194,38),(18,215,256),(19,29,68),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,4,17),(5,24,75),(14,111,93),(6,52,175),(12,113,88),(15,222,57),(11,56,169),(3,162,125),(4,212,162),(7,135,104),(8,87,57),(16,101,171),(17,29,100),(9,196,98),(10,80,226),(13,155,4),(18,206,34),(19,36,74),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,18,13),(5,11,25),(14,177,18),(6,70,19),(12,108,92),(15,64,129),(11,170,49),(3,69,141),(4,155,242),(7,100,82),(8,191,173),(16,109,181),(17,32,106),(9,219,166),(10,62,9),(13,242,117),(18,82,164),(19,37,79),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,9),(5,77,54),(14,57,129),(6,86,69),(12,101,97),(15,130,205),(11,28,191),(3,216,156),(4,112,48),(7,66,60),(8,71,65),(16,116,191),(17,34,110),(9,7,226),(10,53,35),(13,104,222),(18,199,70),(19,40,83),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,15),(5,57,10),(14,162,58),(6,126,118),(12,164,159),(15,76,142),(11,193,99),(3,35,255),(4,207,172),(7,206,201),(8,154,150),(16,228,59),(17,68,137),(9,183,171),(10,26,15),(13,101,220),(18,31,140),(19,35,78),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,15),(5,69,10),(14,175,141),(6,28,73),(12,130,148),(15,214,71),(11,131,82),(3,239,140),(4,169,77),(7,137,153),(8,33,46),(16,223,60),(17,127,214),(9,157,202),(10,36,91),(13,86,217),(18,118,23),(19,197,243),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,9),(5,31,54),(14,13,180),(6,201,50),(12,52,69),(15,108,183),(11,127,86),(3,47,248),(4,102,46),(7,80,102),(8,75,93),(16,32,121),(17,177,28),(9,211,35),(10,32,100),(13,22,170),(18,20,168),(19,149,191),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,6,7),(5,30,68),(14,108,86),(6,154,8),(12,149,173),(15,209,67),(11,164,118),(3,92,36),(4,106,54),(7,143,163),(8,134,160),(16,240,87),(17,72,152),(9,232,59),(10,4,71),(13,51,193),(18,26,177),(19,38,85),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,3),(5,17,18),(14,172,12),(6,174,56),(12,143,180),(15,51,135),(11,22,254),(3,243,58),(4,56,128),(7,118,141),(8,18,49),(16,8,98),(17,74,161),(9,18,123),(10,241,101),(13,163,48),(18,137,77),(19,43,96),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,6,7),(5,42,68),(14,121,168),(6,63,163),(12,120,161),(15,123,216),(11,109,97),(3,33,171),(4,73,208),(7,71,111),(8,17,55),(16,238,90),(17,130,227),(9,206,87),(10,16,148),(13,42,191),(18,113,60),(19,202,253),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,3),(5,28,18),(14,184,89),(6,81,10),(12,117,168),(15,193,60),(11,228,236),(3,186,187),(4,18,22),(7,32,89),(8,115,171),(16,241,99),(17,131,1),(9,234,160),(10,3,177),(13,154,46),(18,247,194),(19,205,1),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,14,11),(5,9,40),(14,11,113),(6,157,101),(12,78,122),(15,16,119),(11,95,108),(3,221,246),(4,114,142),(7,121,167),(8,137,195),(16,145,5),(17,44,134),(9,147,72),(10,1,182),(13,120,19),(18,66,27),(19,54,110),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,12,21),(5,15,47),(14,64,14),(6,95,58),(12,111,175),(15,30,132),(11,89,115),(3,89,208),(4,228,94),(7,217,65),(8,4,61),(16,9,110),(17,133,8),(9,19,215),(10,240,205),(13,239,165),(18,105,89),(19,210,6),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,18,13),(5,56,25),(14,182,153),(6,18,202),(12,125,195),(15,23,128),(11,114,153),(3,188,113),(4,150,80),(7,5,76),(8,106,172),(16,28,131),(17,82,178),(9,99,77),(10,214,189),(13,213,135),(18,12,257),(19,49,108),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,4,17),(5,1,75),(14,130,123),(6,110,105),(12,105,181),(15,109,208),(11,204,253),(3,241,228),(4,174,153),(7,180,40),(8,104,175),(16,14,120),(17,135,13),(9,49,46),(10,232,225),(13,103,15),(18,238,237),(19,213,9),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,3),(5,62,18),(14,145,147),(6,197,198),(12,66,131),(15,164,34),(11,70,125),(3,13,25),(4,6,19),(7,51,127),(8,119,198),(16,156,27),(17,50,149),(9,198,200),(10,227,233),(13,72,234),(18,61,64),(19,60,117),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,9),(5,43,54),(14,61,71),(6,34,43),(12,121,200),(15,107,202),(11,232,37),(3,94,128),(4,109,144),(7,194,55),(8,206,62),(16,30,142),(17,85,184),(9,130,141),(10,207,215),(13,67,231),(18,129,133),(19,53,112),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,12,21),(5,50,47),(14,19,67),(6,5,39),(12,63,137),(15,241,116),(11,182,9),(3,167,45),(4,215,92),(7,13,105),(8,7,92),(16,161,39),(17,51,156),(9,222,23),(10,222,13),(13,179,99),(18,171,198),(19,62,119),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,18,13),(5,23,25),(14,152,96),(6,36,131),(12,51,150),(15,148,27),(11,156,25),(3,223,82),(4,115,229),(7,172,61),(8,211,98),(16,172,54),(17,56,170),(9,40,158),(10,203,65),(13,139,64),(18,163,241),(19,66,129),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,8,19),(5,2,60),(14,69,27),(6,85,187),(12,106,11),(15,88,198),(11,65,197),(3,42,176),(4,209,96),(7,101,202),(8,73,187),(16,48,167),(17,91,204),(9,210,90),(10,172,44),(13,132,62),(18,2,71),(19,61,122),(20,0,32),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [1380160, 1382050, 1391500, 1393390, 1399060, 1410400, 1412290, 1417960, 1427410, 1431190, 1446310, 1467100, 1476550, 1487890, 1495450, 1497445, 1503010, 1521910, 1525690, 1531360, 1533250, 1535140, 1542700, 1561600, 1563595, 1588060, 1591840, 1616410, 1625860, 1627750, 1639195, 1644760] [
  [(0,0,0),(0,0,1),(1,10,8),(2,8,19),(5,14,60),(14,79,109),(6,190,134),(12,82,3),(15,234,121),(11,7,174),(3,244,64),(4,176,249),(7,21,155),(8,174,83),(16,43,170),(17,147,42),(9,187,127),(10,183,123),(13,119,59),(18,93,185),(19,220,30),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,2,5),(5,74,3),(14,92,131),(6,72,26),(12,40,165),(15,62,177),(11,130,44),(3,18,118),(4,9,110),(7,107,9),(8,197,107),(16,188,73),(17,61,182),(9,89,45),(10,181,130),(13,85,35),(18,158,15),(19,71,136),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,16,1),(5,61,32),(14,159,53),(6,88,76),(12,36,170),(15,127,20),(11,249,181),(3,170,134),(4,216,180),(7,72,210),(8,76,2),(16,193,88),(17,63,187),(9,118,107),(10,169,155),(13,190,153),(18,40,152),(19,72,140),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,9),(5,43,54),(14,173,71),(6,170,162),(12,202,124),(15,190,92),(11,117,59),(3,201,185),(4,50,39),(7,156,77),(8,95,20),(16,100,235),(17,201,97),(9,26,22),(10,167,161),(13,166,121),(18,112,246),(19,168,241),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,14,11),(5,66,40),(14,25,144),(6,16,30),(12,70,12),(15,140,36),(11,240,194),(3,37,100),(4,78,131),(7,173,112),(8,161,89),(16,55,190),(17,153,55),(9,239,10),(10,159,179),(13,70,29),(18,90,228),(19,224,41),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,15),(5,35,10),(14,104,81),(6,117,169),(12,26,184),(15,39,175),(11,227,208),(3,225,164),(4,117,59),(7,0,170),(8,59,6),(16,204,108),(17,66,200),(9,176,237),(10,149,211),(13,152,115),(18,37,189),(19,75,151),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,16,1),(5,16,32),(14,119,106),(6,203,57),(12,192,135),(15,106,242),(11,93,80),(3,253,224),(4,205,173),(7,90,31),(8,80,27),(16,115,17),(17,206,109),(9,83,155),(10,145,219),(13,118,84),(18,104,22),(19,174,251),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,3),(5,41,18),(14,156,171),(6,49,125),(12,61,20),(15,54,189),(11,213,211),(3,95,132),(4,230,7),(7,114,67),(8,138,94),(16,63,214),(17,158,67),(9,53,146),(10,139,228),(13,21,244),(18,86,5),(19,228,51),(20,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,12,21),(5,27,47),(14,34,91),(6,66,173),(12,55,25),(15,122,29),(11,75,91),(3,245,146),(4,179,85),(7,75,41),(8,23,209),(16,69,226),(17,162,73),(9,78,208),(10,131,11),(13,138,111),(18,205,138),(19,231,56),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,15),(5,69,10),(14,62,141),(6,28,148),(12,182,148),(15,6,154),(11,68,96),(3,52,254),(4,104,55),(7,15,203),(8,63,34),(16,126,38),(17,209,120),(9,139,43),(10,125,21),(13,69,50),(18,100,59),(19,180,5),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,18,13),(5,79,25),(14,165,127),(6,98,68),(12,45,35),(15,28,178),(11,43,110),(3,43,182),(4,81,217),(7,3,213),(8,8,217),(16,89,4),(17,168,89),(9,136,95),(10,107,61),(13,83,80),(18,197,174),(19,234,67),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,18,13),(5,34,25),(14,125,178),(6,7,48),(12,201,9),(15,240,162),(11,143,257),(3,126,17),(4,63,213),(7,23,35),(8,12,26),(16,7,168),(17,81,6),(9,94,145),(10,82,135),(13,10,17),(18,19,43),(19,88,172),(20,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,9),(5,21,54),(14,3,98),(6,25,97),(12,196,13),(15,81,244),(11,3,138),(3,23,34),(4,14,27),(7,205,11),(8,110,135),(16,11,178),(17,83,10),(9,124,205),(10,66,157),(13,116,136),(18,134,181),(19,94,178),(20,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,18,13),(5,67,25),(14,77,42),(6,124,29),(12,142,186),(15,206,145),(11,248,151),(3,205,112),(4,53,211),(7,36,79),(8,14,53),(16,160,97),(17,220,154),(9,61,189),(10,51,194),(13,189,208),(18,88,147),(19,192,28),(20,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,16,1),(5,72,32),(14,136,134),(6,55,193),(12,187,24),(15,221,157),(11,237,157),(3,77,75),(4,159,157),(7,142,187),(8,96,145),(16,26,199),(17,88,22),(9,180,93),(10,45,216),(13,68,98),(18,130,223),(19,99,186),(20,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,6,7),(5,53,68),(14,54,63),(6,100,37),(12,34,81),(15,151,98),(11,139,72),(3,148,168),(4,3,31),(7,73,123),(8,179,11),(16,137,72),(17,114,57),(9,108,34),(10,18,195),(13,63,95),(18,217,56),(19,92,184),(20,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,14,11),(5,78,40),(14,1,31),(6,194,143),(12,15,65),(15,233,170),(11,230,165),(3,194,32),(4,23,121),(7,27,92),(8,178,15),(16,125,58),(17,176,119),(9,55,1),(10,38,235),(13,200,226),(18,179,33),(19,247,95),(20,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,3),(5,52,18),(14,132,65),(6,20,38),(12,5,77),(15,139,97),(11,205,186),(3,250,73),(4,183,254),(7,176,44),(8,164,21),(16,138,86),(17,181,128),(9,109,134),(10,17,40),(13,164,201),(18,170,69),(19,254,102),(20,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,8,19),(5,14,60),(14,155,109),(6,190,17),(12,119,3),(15,21,215),(11,201,192),(3,59,175),(4,107,235),(7,128,204),(8,201,67),(16,184,141),(17,229,180),(9,170,204),(10,14,49),(13,100,156),(18,80,226),(19,203,50),(20,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,12,21),(5,38,47),(14,10,174),(6,35,89),(12,1,83),(15,211,163),(11,60,69),(3,145,90),(4,130,68),(7,147,18),(8,40,131),(16,144,96),(17,183,132),(9,138,197),(10,5,67),(13,9,57),(18,55,210),(19,257,106),(20,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,6,7),(5,20,68),(14,23,9),(6,119,178),(12,162,43),(15,37,230),(11,184,203),(3,174,142),(4,219,187),(7,4,108),(8,64,162),(16,47,1),(17,94,48),(9,48,113),(10,2,77),(13,224,34),(18,120,39),(19,105,209),(20,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,15),(5,0,10),(14,32,29),(6,0,67),(12,115,6),(15,103,59),(11,55,73),(3,209,193),(4,57,43),(7,97,178),(8,85,183),(16,192,151),(17,0,186),(9,194,27),(10,0,84),(13,199,6),(18,195,109),(19,207,55),(20,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,3),(5,5,18),(14,84,120),(6,132,22),(12,155,48),(15,113,78),(11,41,83),(3,80,158),(4,160,251),(7,193,85),(8,166,51),(16,53,16),(17,95,54),(9,73,181),(10,239,106),(13,82,151),(18,253,167),(19,111,214),(20,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,4,17),(5,58,75),(14,30,151),(6,166,116),(12,141,60),(15,14,224),(11,15,98),(3,131,191),(4,67,136),(7,135,38),(8,149,57),(16,62,36),(17,98,65),(9,128,66),(10,223,162),(13,40,114),(18,250,213),(19,113,219),(20,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,16,1),(5,39,32),(14,143,75),(6,6,167),(12,2,116),(15,187,156),(11,177,6),(3,203,39),(4,156,256),(7,59,179),(8,13,143),(16,179,149),(17,124,99),(9,57,3),(10,198,140),(13,36,112),(18,76,46),(19,109,215),(20,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,8,19),(5,37,60),(14,28,78),(6,127,168),(12,174,112),(15,173,152),(11,243,123),(3,50,189),(4,83,225),(7,168,115),(8,216,158),(16,180,159),(17,194,174),(9,60,102),(10,197,238),(13,133,214),(18,36,63),(19,12,133),(20,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,18,13),(5,79,25),(14,55,127),(6,98,142),(12,86,35),(15,73,45),(11,235,126),(3,115,49),(4,1,199),(7,119,57),(8,36,199),(16,232,213),(17,11,224),(9,115,179),(10,191,243),(13,66,168),(18,178,218),(19,217,81),(20,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,6,7),(5,76,68),(14,38,33),(6,179,108),(12,152,126),(15,155,147),(11,76,20),(3,252,247),(4,184,171),(7,71,46),(8,82,55),(16,197,189),(17,202,191),(9,140,56),(10,160,74),(13,186,44),(18,143,240),(19,17,144),(20,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,3),(5,62,18),(14,103,147),(6,197,150),(12,146,131),(15,232,225),(11,189,160),(3,149,2),(4,133,244),(7,32,20),(8,186,171),(16,203,198),(17,205,196),(9,168,121),(10,152,103),(13,39,161),(18,24,121),(19,21,148),(20,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,14,11),(5,44,40),(14,118,164),(6,77,41),(12,104,95),(15,58,55),(11,58,35),(3,181,68),(4,222,103),(7,121,110),(8,202,195),(16,114,107),(17,111,108),(9,76,39),(10,150,113),(13,8,134),(18,94,203),(19,126,250),(20,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,18,13),(5,11,25),(14,100,18),(6,130,137),(12,160,163),(15,70,72),(11,81,87),(3,155,180),(4,10,40),(7,5,7),(8,168,172),(16,231,233),(17,140,141),(9,32,41),(10,110,116),(13,110,227),(18,52,169),(19,123,249),(20,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,4,17),(5,36,75),(14,45,176),(6,23,47),(12,134,144),(15,137,141),(11,162,178),(3,204,46),(4,29,127),(7,180,196),(8,167,175),(16,217,224),(17,208,211),(9,217,8),(10,133,158),(13,235,128),(18,18,151),(19,24,157),(20,0,64),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [1646650, 1648645, 1654210, 1656100, 1658095, 1667545, 1682560, 1684450, 1710910, 1724140, 1724245, 1729810, 1731700, 1733590, 1748710, 1786510, 1795960, 1809190, 1814860, 1826200, 1837645, 1847095, 1852660, 1854550, 1856545, 1865995, 1873450, 1881010, 1884895, 1894345, 1899910, 1909360] [
  [(0,0,0),(0,0,1),(1,6,8),(2,20,3),(5,17,18),(14,60,12),(6,107,133),(12,96,103),(15,197,199),(11,32,53),(3,237,102),(4,125,243),(7,51,63),(8,189,198),(16,124,129),(17,115,118),(9,131,169),(10,128,165),(13,211,96),(18,92,245),(19,132,4),(20,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,9),(5,77,54),(14,167,129),(6,146,191),(12,153,169),(15,134,138),(11,196,224),(3,56,197),(4,218,105),(7,194,207),(8,47,62),(16,239,244),(17,142,148),(9,63,105),(10,95,142),(13,209,93),(18,161,74),(19,125,256),(20,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,18,13),(5,23,25),(14,114,96),(6,36,96),(12,128,150),(15,210,218),(11,18,62),(3,105,66),(4,238,196),(7,158,174),(8,45,69),(16,227,234),(17,210,217),(9,5,74),(10,119,190),(13,97,225),(18,132,54),(19,26,161),(20,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,12,21),(5,4,47),(14,128,122),(6,121,185),(12,91,110),(15,35,48),(11,145,195),(3,137,122),(4,71,49),(7,13,39),(8,68,92),(16,132,140),(17,116,122),(9,162,228),(10,117,196),(13,65,204),(18,219,124),(19,135,8),(20,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,2,5),(5,63,3),(14,43,49),(6,164,32),(12,147,176),(15,204,217),(11,50,103),(3,207,214),(4,158,175),(7,164,181),(8,151,176),(16,2,12),(17,145,155),(9,84,173),(10,87,173),(13,60,202),(18,44,214),(19,128,3),(20,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,16,1),(5,51,32),(14,112,158),(6,181,84),(12,140,183),(15,46,61),(11,166,242),(3,109,235),(4,118,245),(7,136,165),(8,32,70),(16,10,24),(17,146,166),(9,114,233),(10,73,201),(13,173,58),(18,155,98),(19,131,7),(20,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,16,1),(5,61,32),(14,124,53),(6,88,33),(12,114,170),(15,191,212),(11,111,221),(3,53,119),(4,86,143),(7,56,117),(8,128,192),(16,3,25),(17,216,4),(9,85,25),(10,86,19),(13,160,55),(18,7,234),(19,34,170),(20,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,9),(5,43,54),(14,140,71),(6,170,123),(12,75,124),(15,13,38),(11,239,92),(3,85,166),(4,167,257),(7,138,191),(8,156,213),(16,150,166),(17,121,138),(9,238,188),(10,83,23),(13,131,31),(18,85,58),(19,139,20),(20,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,14,11),(5,22,40),(14,135,7),(6,129,177),(12,99,190),(15,172,201),(11,206,119),(3,257,165),(4,186,95),(7,173,48),(8,3,89),(16,22,52),(17,222,21),(9,172,218),(10,47,109),(13,210,147),(18,119,142),(19,42,185),(20,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,16,1),(5,51,32),(14,36,158),(6,115,204),(12,14,107),(15,133,169),(11,57,1),(3,218,38),(4,61,141),(7,90,182),(8,141,27),(16,77,119),(17,38,78),(9,9,117),(10,34,147),(13,7,195),(18,136,196),(19,248,143),(20,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,12,21),(5,50,47),(14,133,67),(6,75,158),(12,109,7),(15,3,47),(11,90,39),(3,1,86),(4,64,145),(7,154,33),(8,204,90),(16,45,84),(17,164,199),(9,37,144),(10,8,120),(13,32,215),(18,141,204),(19,142,33),(20,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,3),(5,73,18),(14,72,37),(6,160,71),(12,89,199),(15,90,124),(11,176,133),(3,57,202),(4,89,234),(7,114,216),(8,203,94),(16,37,70),(17,226,33),(9,220,110),(10,28,163),(13,176,108),(18,116,180),(19,46,194),(20,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,14,11),(5,55,40),(14,88,59),(6,45,155),(12,49,154),(15,146,181),(11,42,12),(3,87,256),(4,170,93),(7,183,88),(8,5,113),(16,177,222),(17,129,173),(9,135,24),(10,25,168),(13,149,81),(18,190,11),(19,152,45),(20,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,8,19),(5,37,60),(14,101,78),(6,127,46),(12,10,112),(15,203,7),(11,171,140),(3,121,60),(4,5,204),(7,53,166),(8,25,139),(16,83,128),(17,41,87),(9,42,186),(10,22,176),(13,113,49),(18,16,91),(19,252,147),(20,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,4,17),(5,48,75),(14,22,68),(6,199,159),(12,80,4),(15,229,42),(11,147,154),(3,110,240),(4,240,113),(7,42,175),(8,190,100),(16,46,95),(17,231,45),(9,38,241),(10,7,220),(13,129,77),(18,108,222),(19,52,206),(20,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,16,1),(5,72,32),(14,94,134),(6,55,145),(12,59,24),(15,52,115),(11,100,198),(3,210,55),(4,32,134),(7,134,93),(8,157,112),(16,65,139),(17,7,70),(9,148,12),(10,218,81),(13,37,12),(18,97,38),(19,63,223),(20,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,8,19),(5,59,60),(14,161,56),(6,74,200),(12,53,28),(15,120,184),(11,217,78),(3,114,76),(4,241,198),(7,98,70),(8,38,10),(16,76,148),(17,9,77),(9,175,80),(10,208,114),(13,146,127),(18,230,166),(19,65,227),(20,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,9),(5,8,54),(14,66,21),(6,53,21),(12,172,158),(15,85,150),(11,71,218),(3,72,196),(4,116,246),(7,2,208),(8,180,169),(16,135,212),(17,59,126),(9,15,214),(10,192,151),(13,184,180),(18,252,232),(19,13,182),(20,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,14,11),(5,33,40),(14,107,83),(6,103,91),(12,41,38),(15,24,110),(11,190,94),(3,160,111),(4,137,88),(7,27,24),(8,19,15),(16,92,165),(17,12,92),(9,223,209),(10,184,166),(13,94,88),(18,225,212),(19,70,235),(20,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,15),(5,0,10),(14,0,29),(6,0,24),(12,0,6),(15,159,5),(11,175,104),(3,93,178),(4,178,4),(7,78,91),(8,142,152),(16,0,85),(17,150,3),(9,164,191),(10,171,202),(13,174,178),(18,157,173),(19,167,90),(20,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,4,17),(5,48,75),(14,170,68),(6,61,122),(12,47,68),(15,167,15),(11,200,152),(3,67,44),(4,221,201),(7,184,209),(8,108,125),(16,123,209),(17,185,40),(9,120,193),(10,134,209),(13,16,26),(18,115,148),(19,165,89),(20,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,18,13),(5,34,25),(14,47,178),(6,80,171),(12,42,73),(15,2,101),(11,52,34),(3,215,65),(4,164,11),(7,161,185),(8,210,24),(16,130,219),(17,188,47),(9,151,16),(10,121,229),(13,124,148),(18,248,49),(19,166,97),(20,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,4,17),(5,58,75),(14,181,151),(6,166,79),(12,22,60),(15,89,174),(11,135,128),(3,4,173),(4,189,99),(7,120,159),(8,208,28),(16,117,211),(17,20,112),(9,92,224),(10,141,24),(13,5,23),(18,211,30),(19,76,255),(20,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,3),(5,41,18),(14,8,171),(6,49,165),(12,191,20),(15,144,239),(11,8,2),(3,41,232),(4,21,214),(7,193,16),(8,9,51),(16,19,118),(17,158,19),(9,2,146),(10,139,31),(13,223,244),(18,35,102),(19,175,104),(20,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,9),(5,21,54),(14,115,98),(6,93,13),(12,37,79),(15,84,171),(11,167,172),(3,120,81),(4,124,90),(7,126,169),(8,91,133),(16,133,229),(17,190,52),(9,177,82),(10,112,12),(13,221,241),(18,106,184),(19,169,100),(20,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,2,5),(5,6,3),(14,179,24),(6,109,64),(12,33,84),(15,149,8),(11,26,51),(3,9,101),(4,70,146),(7,95,145),(8,196,30),(16,143,242),(17,192,60),(9,201,149),(10,98,37),(13,76,109),(18,242,84),(19,171,103),(20,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,4,17),(5,13,75),(14,142,16),(6,83,59),(12,179,30),(15,56,153),(11,241,21),(3,97,7),(4,181,98),(7,135,192),(8,214,57),(16,35,136),(17,165,30),(9,58,30),(10,118,92),(13,183,216),(18,29,131),(19,183,115),(20,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,2,5),(5,19,3),(14,6,102),(6,11,14),(12,8,74),(15,74,168),(11,231,30),(3,212,230),(4,36,47),(7,10,94),(8,74,148),(16,134,243),(17,25,125),(9,178,184),(10,111,115),(13,61,106),(18,79,202),(19,82,11),(20,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,8,19),(5,59,60),(14,126,56),(6,135,152),(12,23,94),(15,68,165),(11,256,74),(3,71,133),(4,224,33),(7,25,106),(8,177,37),(16,153,21),(17,195,71),(9,11,36),(10,76,96),(13,28,78),(18,235,110),(19,177,114),(20,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,15),(5,46,10),(14,4,163),(6,151,1),(12,18,98),(15,131,4),(11,116,210),(3,220,147),(4,166,101),(7,206,83),(8,58,150),(16,157,33),(17,197,80),(9,44,97),(10,58,127),(13,142,187),(18,96,3),(19,181,118),(20,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,8,19),(5,70,60),(14,139,138),(6,42,112),(12,203,85),(15,207,93),(11,207,47),(3,6,5),(4,191,190),(7,168,50),(8,56,158),(16,147,23),(17,27,136),(9,225,69),(10,88,170),(13,18,73),(18,75,244),(19,84,19),(20,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,15),(5,57,10),(14,15,58),(6,60,153),(12,198,90),(15,49,161),(11,63,188),(3,163,28),(4,139,255),(7,137,26),(8,163,46),(16,154,34),(17,31,143),(9,13,137),(10,75,200),(13,126,185),(18,188,123),(19,91,23),(20,0,96),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [1911250, 1922590, 1928260, 1930150, 1939600, 1947160, 1949050, 1958500, 1960495, 1975510, 1988740, 1998295, 2007640, 2007745, 2026540, 2036095, 2041660, 2043550, 2054995, 2062450, 2064445, 2081350, 2083240, 2117260, 2121040, 2128600, 2130490, 2130595, 2138050, 2147500, 2156950, 2158945] [
  [(0,0,0),(0,0,1),(1,7,8),(2,16,1),(5,39,32),(14,26,75),(6,139,44),(12,151,50),(15,112,227),(11,187,64),(3,192,84),(4,232,119),(7,212,113),(8,182,72),(16,56,176),(17,171,58),(9,167,51),(10,70,206),(13,91,162),(18,14,207),(19,189,130),(20,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,2,5),(5,6,3),(14,105,24),(6,40,183),(12,102,19),(15,1,126),(11,173,77),(3,127,154),(4,15,44),(7,49,171),(8,84,207),(16,208,94),(17,86,203),(9,100,29),(10,55,234),(13,172,232),(18,216,165),(19,39,233),(20,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,6,7),(5,30,68),(14,148,86),(6,92,51),(12,188,100),(15,188,86),(11,36,209),(3,217,70),(4,37,140),(7,71,198),(8,144,55),(16,162,51),(17,35,159),(9,70,21),(10,48,244),(13,79,158),(18,183,153),(19,98,31),(20,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,15),(5,12,10),(14,157,110),(6,176,136),(12,138,62),(15,11,143),(11,161,84),(3,249,123),(4,129,252),(7,152,69),(8,165,79),(16,64,196),(17,175,69),(9,216,182),(10,46,6),(13,47,130),(18,10,249),(19,193,137),(20,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,14,11),(5,78,40),(14,35,31),(6,194,189),(12,132,65),(15,96,220),(11,17,222),(3,144,139),(4,82,65),(7,121,43),(8,42,195),(16,74,210),(17,176,76),(9,4,1),(10,38,33),(13,157,226),(18,128,125),(19,196,141),(20,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,12,21),(5,4,47),(14,87,122),(6,121,140),(12,177,110),(15,104,237),(11,11,229),(3,10,103),(4,193,16),(7,217,160),(8,122,61),(16,174,67),(17,39,172),(9,126,154),(10,29,54),(13,33,125),(18,175,191),(19,101,44),(20,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,6,7),(5,64,68),(14,99,146),(6,4,31),(12,127,72),(15,158,69),(11,132,101),(3,48,152),(4,25,138),(7,86,17),(8,147,86),(16,79,220),(17,179,84),(9,33,68),(10,27,59),(13,3,92),(18,4,25),(19,200,146),(20,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,3),(5,52,18),(14,166,65),(6,20,82),(12,123,77),(15,238,136),(11,251,238),(3,195,169),(4,233,202),(7,51,214),(8,29,198),(16,91,230),(17,181,90),(9,64,134),(10,17,94),(13,107,201),(18,122,154),(19,201,153),(20,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,9),(5,31,54),(14,85,180),(6,65,128),(12,189,133),(15,166,79),(11,155,144),(3,16,15),(4,74,72),(7,194,146),(8,109,62),(16,201,103),(17,213,117),(9,229,71),(10,236,68),(13,105,198),(18,208,255),(19,195,145),(20,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,9),(5,43,54),(14,97,71),(6,170,87),(12,156,124),(15,87,228),(11,102,124),(3,222,150),(4,38,227),(7,124,96),(8,215,185),(16,194,105),(17,46,189),(9,203,103),(10,242,144),(13,90,197),(18,51,117),(19,107,58),(20,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,12,21),(5,71,47),(14,5,40),(6,147,111),(12,67,54),(15,44,192),(11,212,13),(3,177,24),(4,161,12),(7,30,12),(8,132,116),(16,15,164),(17,96,14),(9,52,244),(10,230,185),(13,144,2),(18,73,159),(19,59,10),(20,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,15),(5,57,10),(14,162,58),(6,126,118),(12,164,159),(15,223,142),(11,105,183),(3,124,91),(4,126,91),(7,68,62),(8,81,77),(16,228,146),(17,221,137),(9,96,86),(10,199,186),(13,13,145),(18,192,68),(19,208,162),(20,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,18,13),(5,45,25),(14,137,70),(6,182,2),(12,58,64),(15,182,114),(11,185,29),(3,231,63),(4,69,147),(7,177,188),(8,114,123),(16,29,187),(17,101,24),(9,104,133),(10,213,237),(13,89,219),(18,67,201),(19,64,16),(20,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,14,11),(5,44,40),(14,41,164),(6,138,161),(12,157,167),(15,66,219),(11,225,67),(3,20,106),(4,75,149),(7,29,37),(8,184,194),(16,237,155),(17,223,144),(9,129,156),(10,188,212),(13,122,238),(18,72,209),(19,212,164),(20,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,2,5),(5,19,3),(14,74,102),(6,11,99),(12,46,74),(15,100,22),(11,158,45),(3,27,99),(4,220,34),(7,122,148),(8,103,129),(16,41,207),(17,105,36),(9,163,17),(10,193,42),(13,45,192),(18,65,243),(19,69,25),(20,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,12,21),(5,4,47),(14,51,122),(6,192,104),(12,136,185),(15,41,213),(11,54,226),(3,226,157),(4,177,108),(7,154,189),(8,44,90),(16,13,185),(17,230,169),(9,207,106),(10,153,43),(13,181,74),(18,182,126),(19,216,179),(20,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,3),(5,28,18),(14,184,89),(6,81,10),(12,117,168),(15,118,60),(11,137,66),(3,19,21),(4,194,197),(7,114,162),(8,43,94),(16,241,175),(17,62,1),(9,159,75),(10,175,93),(13,56,212),(18,146,107),(19,121,86),(20,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,14,11),(5,9,40),(14,11,113),(6,157,101),(12,78,122),(15,176,119),(11,10,199),(3,51,79),(4,28,52),(7,183,19),(8,66,113),(16,145,82),(17,198,134),(9,65,230),(10,174,97),(13,30,188),(18,236,187),(19,222,188),(20,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,18,13),(5,56,25),(14,182,153),(6,18,202),(12,125,195),(15,180,128),(11,27,246),(3,22,190),(4,79,247),(7,87,149),(8,31,97),(16,28,205),(17,2,178),(9,20,235),(10,136,104),(13,140,43),(18,172,156),(19,218,187),(20,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,3),(5,62,18),(14,145,147),(6,197,198),(12,66,131),(15,94,34),(11,244,214),(3,104,116),(4,185,195),(7,125,195),(8,50,121),(16,156,104),(17,205,149),(9,116,121),(10,152,154),(13,233,161),(18,229,231),(19,226,198),(20,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,9),(5,43,54),(14,61,71),(6,34,43),(12,121,200),(15,17,202),(11,142,122),(3,172,211),(4,20,58),(7,52,130),(8,127,212),(16,30,218),(17,5,184),(9,50,62),(10,122,137),(13,228,159),(18,57,62),(19,221,190),(20,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,4,17),(5,36,75),(14,82,176),(6,23,90),(12,57,144),(15,236,186),(11,216,233),(3,151,143),(4,84,76),(7,58,157),(8,35,126),(16,169,127),(17,208,167),(9,174,8),(10,133,210),(13,196,128),(18,221,8),(19,230,211),(20,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,3),(5,17,18),(14,95,12),(6,107,180),(12,17,103),(15,65,9),(11,88,106),(3,183,199),(4,165,192),(7,139,14),(8,54,155),(16,71,31),(17,115,75),(9,81,169),(10,128,217),(13,171,96),(18,42,87),(19,80,57),(20,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,15),(5,0,10),(14,150,29),(6,0,188),(12,76,6),(15,226,196),(11,38,136),(3,227,161),(4,41,236),(7,64,199),(8,200,117),(16,49,20),(17,79,49),(9,132,111),(10,90,60),(13,143,87),(18,127,254),(19,138,124),(20,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,9),(5,43,54),(14,173,71),(6,170,162),(12,202,124),(15,117,92),(11,33,141),(3,29,14),(4,226,206),(7,2,151),(8,22,169),(16,100,66),(17,121,97),(9,190,188),(10,83,78),(13,75,31),(18,32,145),(19,87,73),(20,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,8,19),(5,49,60),(14,39,160),(6,102,120),(12,31,178),(15,125,105),(11,19,148),(3,153,236),(4,87,151),(7,116,47),(8,105,39),(16,200,173),(17,218,193),(9,67,88),(10,72,99),(13,207,177),(18,83,220),(19,239,229),(20,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,2,5),(5,29,3),(14,52,183),(6,186,9),(12,197,129),(15,179,160),(11,146,23),(3,184,31),(4,168,17),(7,186,132),(8,120,60),(16,106,81),(17,123,104),(9,213,6),(10,69,108),(13,182,150),(18,144,47),(19,93,77),(20,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,3),(5,28,18),(14,149,89),(6,141,172),(12,87,29),(15,63,33),(11,180,61),(3,229,83),(4,182,26),(7,34,190),(8,188,118),(16,68,50),(17,17,228),(9,240,28),(10,41,79),(13,203,175),(18,150,53),(19,236,225),(20,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,15),(5,35,10),(14,104,81),(6,117,169),(12,26,184),(15,194,175),(11,134,31),(3,54,251),(4,30,231),(7,78,22),(8,205,152),(16,204,186),(17,219,200),(9,91,161),(10,56,132),(13,54,25),(18,200,103),(19,244,232),(20,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,14,11),(5,22,40),(14,169,7),(6,129,12),(12,21,190),(15,31,12),(11,252,168),(3,206,11),(4,239,42),(7,45,215),(8,88,41),(16,216,195),(17,222,207),(9,122,218),(10,47,156),(13,169,147),(18,78,1),(19,245,238),(20,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,6,7),(5,7,68),(14,46,116),(6,144,62),(12,16,194),(15,111,99),(11,112,48),(3,107,30),(4,188,111),(7,4,197),(8,193,162),(16,221,206),(17,225,212),(9,152,47),(10,39,187),(13,14,240),(18,193,135),(19,246,240),(20,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,18,13),(5,67,25),(14,154,42),(6,196,114),(12,71,44),(15,40,25),(11,14,219),(3,179,136),(4,24,237),(7,161,133),(8,52,24),(16,93,78),(17,23,16),(9,79,221),(10,10,164),(13,11,237),(18,28,233),(19,242,237),(20,0,128),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_4 : checkRows orbitTable [2173960] [
  [(0,0,0),(0,0,1),(1,1,8),(2,18,13),(5,79,25),(14,165,127),(6,98,68),(12,45,35),(15,185,178),(11,220,202),(3,129,8),(4,248,135),(7,84,74),(8,153,140),(16,89,80),(17,93,89),(9,54,14),(10,20,231),(13,1,236),(18,114,95),(19,155,150),(20,0,129),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (checkRows_sound orbitTable_ok rowChunk_4))))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 :=
  A249609OrbitProof.all_rows
