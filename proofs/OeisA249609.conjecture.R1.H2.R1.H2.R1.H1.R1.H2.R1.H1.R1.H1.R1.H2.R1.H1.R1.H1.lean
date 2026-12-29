import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Tactic

/- Binary long-division shared-orbit parity certificate for column 22 (106 rows, 21 orbits). -/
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
private def orb1 : Orbit := (3556553, 1935475, [
  (360,2258798,0), (455,35670,0), (720,2582121,0), (1080,2905444,1), (1440,3228767,0), (1800,3552090,0), 
  (2160,318860,0), (2520,642183,0), (2880,965506,0), (3240,1288829,0), (3600,1612152,1), (3960,1935475,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 5625702146, [
  (6935,5140915903,1), (7560,6542322851,1), (14495,4224295198,0), (15120,7458943556,0), (22055,3307674493,1), (22680,8375564261,1), 
  (29615,2391053788,1), (30240,9292184966,1), (37175,1474433083,0), (37800,125977916,0), (44735,557812378,0), (45360,1042598621,1), 
  (52295,9724019428,1), (52920,1959219326,0), (59855,8807398723,1), (60480,2875840031,0), (67415,7890778018,1), (68040,3792460736,0), 
  (74975,6974157313,0), (75600,4709081441,0), (82535,6057536608,1), (83160,5625702146,0)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (1058696914275, 690179307434, [
  (22680,552686201684,0), (45360,415193095934,1), (68040,277699990184,0), (120335,694660540837,0), (136080,923917587209,0), (181440,648931375709,0), 
  (204120,511438269959,0), (226800,373945164209,1), (249480,236452058459,1), (272160,98958952709,0), (279095,598415366812,0), (294840,1020162761234,0), 
  (340200,745176549734,1), (408240,332697232484,0), (430920,195204126734,0), (437855,502170192787,1), (453600,57711020984,1), (476280,978914829509,0), 
  (498960,841421723759,1), (521640,703928618009,1), (544320,566435512259,1), (567000,428942406509,0), (589680,291449300759,0), (596615,405925018762,1), 
  (635040,16463089259,1), (657720,937666897784,1), (703080,662680686284,0), (755375,309679844737,0), (771120,250201369034,0), (793800,112708263284,1), 
  (816480,1033912071809,1), (861840,758925860309,0), (907200,483939648809,0), (914135,213434670712,1), (929880,346446543059,1), (952560,208953437309,0), 
  (975240,71460331559,0), (1020600,855171034334,1), (1043280,717677928584,0), (1065960,580184822834,0), (1072895,117189496687,0), (1088640,442691717084,0), 
  (1134000,167705505584,1), (1156680,30212399834,1), (1202040,813923102609,0), (1224720,676429996859,1), (1231655,20944322662,0), (1247400,538936891109,1), 
  (1270080,401443785359,0), (1292760,263950679609,1), (1315440,126457573859,0), (1338120,1047661382384,0), (1383480,772675170884,1), (1390415,983396062912,1), 
  (1406160,635182065134,0), (1428840,497688959384,1), (1451520,360195853634,1), (1496880,85209642134,0), (1519560,1006413450659,0), (1542240,868920344909,0), 
  (1549175,887150888887,1), (1564920,731427239159,1), (1587600,593934133409,0), (1610280,456441027659,0), (1655640,181454816159,1), (1678320,43961710409,0), 
  (1707935,790905714862,1), (1723680,827672413184,1), (1746360,690179307434,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (1077858849375, 992620795699, [
  (2551500,26747281324,0), (3402000,64075726324,1), (5103000,138732616324,1), (5953500,176061061324,1), (7003715,277212055082,0), (10575815,551576125832,0), 
  (11056500,400031731324,0), (11596415,475986024707,0), (13608000,512017066324,0), (15309000,586673956324,0), (16699415,98035519082,1), (17720015,22445417957,0), 
  (19761215,949124065082,1), (20412000,810644626324,0), (21262500,847973071324,1), (22963500,922629961324,1), (24864215,571173559457,0), (26365500,1071943741324,0), 
  (27926015,344403256082,0), (28066500,68741781949,0), (29967215,193223053832,0), (30618000,180727116949,0), (33029015,1044311599832,0), (33169500,292712451949,1), 
  (34559915,391997023457,1), (35580515,316406922332,1), (35721000,404697786949,1), (37621715,165226720082,1), (38272500,516683121949,1), (39662915,14046517832,1), 
  (40683515,1016315266082,1), (40824000,628668456949,0), (41674500,665996901949,1), (42724715,865135063832,0), (43375500,740653791949,0), (43745315,789544962707,1), 
  (45927000,852639126949,0), (48478500,964624461949,0), (49329000,1001952906949,0), (50889515,260414254832,1), (51030000,1076609796949,0), (53951315,33643951457,1), 
  (56133000,222721617574,0), (56502815,383598123332,0), (58684500,334706952574,1), (59535000,372035397574,0), (60585215,81237718832,1), (61236000,446692287574,0), 
  (61605815,5647617707,1), (62626415,1007916365957,1), (63787500,558677622574,0), (65688215,781146062582,0), (66708815,705555961457,1), (67189500,707991402574,1), 
  (67729415,629965860332,1), (68750015,554375759207,1), (68890500,782648292574,1), (73853015,176425253582,1), (74844000,1043947407574,0), (75383915,601969526582,1), 
  (76545000,40745448199,1), (78445715,375199223207,0), (79466315,299609122082,0), (80486915,224019020957,1), (81648000,264716118199,1), (82498500,302044563199,1), 
  (83548715,1075107566957,0), (84569315,999517465832,1), (85589915,923927364707,0), (86610515,848337263582,0), (86751000,488686788199,1), (90153000,638000568199,0), 
  (90692915,545976859082,0), (91854000,712657458199,1), (93754715,319206555707,0), (94405500,824642793199,0), (94775315,243616454582,0), (95256000,861971238199,1), 
  (96957000,936628128199,0), (97326815,593570626457,0), (97807500,973956573199,0), (98347415,517980525332,1), (99508500,1048613463199,1), (101409215,291210221957,1), 
  (103450415,140030019707,1), (104471015,64439918582,0), (104611500,194725283824,1), (107163000,306710618824,0), (108553415,839938363457,1), (109574015,764348262332,1), 
  (109714500,418695953824,1), (111615215,613168060082,0), (113116500,568009733824,1), (113656415,461987857832,1), (114817500,642666623824,1), (117369000,754651958824,0), 
  (119269715,585171726332,0), (122472000,978622628824,1), (124372715,207221220707,1), (126413915,56041018457,1), (127434515,1058309766707,1), (127575000,124734449449,1), 
  (129475715,907129564457,0), (130496315,831539463332,1), (131516915,755949362207,0), (134578715,529179058832,0), (136619915,377998856582,0), (137130215,879133230707,0), 
  (140332500,684661124449,0), (143734500,833974904449,0), (144274415,350002522832,1), (145295015,274412421707,0), (145435500,908631794449,1), (146286000,945960239449,0), 
  (147336215,123232219457,0), (148356815,47642118332,1), (149377415,1049910866582,0), (152439215,823140563207,0), (153090000,166728950074,0), (153940500,204057395074,1), 
  (154480415,671960360957,0), (155501015,596370259832,1), (158193000,390699620074,1), (159043500,428028065074,0), (160093715,795144229457,0), (160744500,502684955074,0), 
  (162134915,643964027207,1), (162645215,67239551957,0), (163296000,614670290074,1), (165196715,417193723832,1), (165847500,726655625074,0), (166217315,341603622707,1), 
  (166698000,763984070074,1), (168258515,190423420457,0), (168399000,838640960074,0), (169249500,875969405074,0), (170299715,39243218207,0), (170950500,950626295074,1), 
  (172340915,965921865332,1), (173361515,890331764207,0), (173502000,1062611630074,1), (176053500,96738115699,1), (177443915,587971359707,1), (178464515,512381258582,0), 
  (178605000,208723450699,0), (179995415,937925531582,0), (181156500,320708785699,0), (183057215,711155228207,0), (184558500,470022565699,0), (186119015,484384924832,1), 
  (188160215,333204722582,0), (188811000,656664790699,0), (190201415,182024520332,1), (191222015,106434419207,0), (193914000,880635460699,1), (196325015,806342762957,1), 
  (196465500,992620795699,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1077858849375, 976668922883, [
  (1428215,972255453769,1), (1730615,834658657894,1), (1900715,16232501269,1), (1938515,672694682644,0), (4792415,115152880519,1), (5103000,276760579133,1), 
  (5273100,109715787758,0), (5813015,593890187644,1), (6501600,220664221508,1), (8194415,992371338019,1), (9215015,393249795769,0), (9525600,245031400883,1), 
  (9555215,912115181269,1), (10754100,355979834633,1), (10886400,1064390768633,0), (12077100,972936078383,1), (12106715,492170175019,1), (12285000,1008294411008,0), 
  (13305600,6025662758,0), (13437900,714436596758,0), (14185715,1028248121269,0), (16737215,608303115019,0), (17587715,827607729394,1), (19089000,793655852258,0), 
  (20412000,332753246633,0), (20951915,1048364005519,0), (21462215,748803234394,1), (21500015,327406566394,0), (21802415,189809770519,1), (22113000,818023031633,0), 
  (23843615,69425535394,1), (25374515,248602071394,0), (26195400,42524586758,1), (27386100,1028928745883,0), (27755915,647083221769,1), (28776515,47961679519,1), 
  (29087100,436339681508,0), (30277800,344884991258,1), (30447900,177840199883,1), (31668215,146882058769,0), (32178515,925180137019,1), (34257515,383399233894,1), 
  (34398000,849648519758,0), (36231300,965470389383,0), (36949500,499694347883,1), (37149215,482319613144,0), (39803400,691106318633,0), (40513415,703075889269,1), 
  (40551215,281679221269,1), (43915415,502435497394,0), (43923600,118010997758,1), (45756900,233832867383,1), (46947600,142378177133,0), (48308400,961737544883,1), 
  (51540300,1021463056883,1), (52560900,19194308633,1), (52731000,930008366633,0), (53308715,337671888769,0), (53959500,1040956800383,0), (54091800,671508885008,0), 
  (55142015,379251628894,1), (55282500,580054194758,0), (56511000,691002628508,1), (56672915,558428164894,0), (56710715,137031496894,1), (57523415,777732779269,0), 
  (59535000,715369807883,0), (60074915,357787773019,1), (60623015,714689183269,0), (60895800,456870326258,0), (62256600,198370844633,1), (63476915,157147381144,1), 
  (64497515,635884688269,1), (65318400,425141148008,1), (66878915,1034365838644,0), (67389215,734805067519,1), (67729415,175811603644,0), (67737600,444634891508,0), 
  (67899515,435244296394,0), (68239715,954109681894,1), (70421400,803091653633,1), (71641715,753469290019,1), (71820000,746995296008,1), (72322115,713341211644,1), 
  (72870215,1070242621894,0), (73691100,1065220289633,0), (75014100,604317684008,0), (76072500,882310909133,1), (76272215,869602230019,1), (77395500,421408303508,1), 
  (79266600,739633297133,1), (79636415,12499656769,0), (80146715,790797735019,0), (80457300,648178606883,0), (81035015,588705681394,0), (81818100,389679125258,0), 
  (82026000,425037457883,0), (82528115,111420036019,1), (83046600,500627559008,0), (83378615,330724650394,1), (84879900,616449428633,0), (85598100,150673387133,1), 
  (90863015,967174637644,1), (91203215,408181173769,0), (91551600,771258785258,0), (94265015,766534245769,0), (94405500,962670756008,1), (94575600,795625964633,0), 
  (95285615,167412703519,0), (95634000,1073619189758,1), (95795915,945710781769,1), (95804100,906574398383,0), (96344015,224753342644,0), (96957000,612716584133,0), 
  (98317800,354217102508,0), (98355600,556620226508,0), (98828100,930941577758,1), (100188900,672442096133,0), (102740400,322487924258,0), (103110215,244869226894,1), 
  (103620515,1023167305144,1), (106852415,563094220519,1), (109714500,1018663423508,1), (109884600,851618632133,1), (112266000,668709251633,0), (112295615,242069593519,1), 
  (112776300,167574877508,1), (113826515,421246129519,0), (114677015,640550743894,0), (118049400,378480591758,0), (118249115,699343044769,0), (119269715,100221502519,0), 
  (122709515,556043292019,0), (125023500,1074656091008,0), (126073715,776799568144,0), (126252000,107745675383,1), (126584015,477238797019,1), (126724500,482067026633,1), 
  (126924215,996104182519,1), (128085300,223567545008,1), (128152715,235018665019,0), (129105900,299157646133,1), (129986015,276598405144,1), (130836515,495903019519,1), 
  (133226100,803921174633,1), (133388015,75958013269,0), (134238515,295262627644,1), (136317515,831340573894,0), (137610900,569788872383,0), (139171415,273798771769,1), 
  (140162400,219834700508,1), (141561000,163738342883,0), (142033500,538059694133,0), (143083715,851456458144,0), (143394300,279560212508,1), (144755100,21060730883,1), 
  (145813500,299053956008,1), (145945800,1007464890008,0), (145975415,950376837394,1), (146966400,5196141758,1), (149887715,450175674394,1), (150198300,64921653758,1), 
  (150398015,150614903269,1), (152477015,686692849519,0), (152919900,625781539883,1), (153800015,1027833360769,0), (153970115,209407204144,0), (154110600,534326849633,0), 
  (154620900,33192475508,0), (154820615,428711818519,0), (157342500,594052361633,1), (158222615,228071426644,0), (158430515,66107451394,1), (159894000,244098189758,1), 
  (161122500,355046623508,1), (162645215,506168341894,0), (164316600,212369011508,0), (165536915,605088721144,0), (168126215,841605896269,1), (168569100,347684624633,1), 
  (169449215,104887558144,1), (169759800,256229934383,0), (169959515,883185636394,1), (171120600,1075589302133,1), (171528215,640965504394,1), (173361515,682545244519,1), 
  (174079715,221020498144,0), (174862800,634180440008,1), (174930215,440325112519,0), (175440515,140764341394,1), (176933615,741337545394,1), (178132500,896309076008,0), 
  (178332215,239684720644,0), (180854100,379310112758,1), (181394015,598037792644,1), (181696415,460440996769,1), (182244515,817342407019,0), (182546915,679745611144,1), 
  (183708000,570722083508,1), (183878100,403677292133,0), (185608715,1038098683144,0), (186429600,53723120258,1), (188811000,948672589133,1), (188981100,781627797758,0), 
  (190541615,1016634827269,0), (190682100,189038733383,1), (192042900,1008398101133,0), (193943615,815994435394,0), (194151515,654030460144,0), (195993000,602347571633,1), 
  (196163100,435302780258,1), (196465500,976668922883,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 929245508659, [
  (170100,418779023284,0), (199715,200223818987,1), (2070815,87305272862,1), (2551500,817260173659,0), (3261515,211422352487,0), (4422600,591423081409,0), 
  (4622315,815209950362,0), (5953500,308660110534,0), (7684115,826408483862,0), (10206000,481304168659,1), (12568500,936503817409,1), (12587400,879785319034,1), 
  (13437900,483170590909,1), (13618715,675124591487,1), (14458500,653948226784,1), (14949900,257126118409,0), (16340315,804840937862,0), (16821000,31289026159,0), 
  (17209715,741486271487,0), (17379815,143297940362,1), (19202400,429770176534,0), (19761215,391532099612,0), (20241900,543829314034,1), (21092400,147214585909,1), 
  (21122015,995319697487,1), (21632315,278613553487,1), (22604400,999028962784,0), (22993115,882401151362,1), (24475500,773191870534,1), (25544615,532446979487,0), 
  (28746900,889117430284,0), (29257200,435576823534,1), (30258900,663072957784,1), (31479215,381163087112,1), (31649315,860833605362,1), (32518715,797478938987,0), 
  (32688815,199290607862,1), (34190100,722072638909,1), (35070215,447524767112,1), (35580515,808677472487,0), (35891100,1006702032034,1), (36061200,496235546659,0), 
  (37762200,780864939784,1), (38453315,646195046612,0), (38763900,1008361074034,0), (40853615,588439646987,0), (42705815,781510659737,1), (43545600,670746027034,0), 
  (44236715,787109926487,1), (45257315,431556487862,1), (45416700,444908934784,1), (46418400,672405069034,1), (47827715,853471606487,1), (48478500,957241842409,0), 
  (49528715,260882542112,1), (50349600,731404750159,1), (50889515,864670139987,0), (51040715,572471367737,0), (51910115,509116701362,0), (55093500,507226699909,0), 
  (55962900,53893473409,0), (56133000,621285837409,0), (59364900,623152259659,1), (60385500,793929895534,1), (60415115,779747927612,0), (62766900,114552196534,1), 
  (62966615,429793755737,0), (63598500,852514816159,1), (64837715,316875209612,1), (66198515,920662807487,0), (66349715,628464035237,0), (67000500,343914753034,0), 
  (67019400,287196254659,1), (67529700,911514497284,1), (67559315,446591555987,1), (68750015,570708635612,1), (68901215,278509863362,0), (69770615,215155196987,1), 
  (70402500,913173539284,0), (70421400,856455040909,0), (71782200,6299706034,0), (73002515,706024248737,0), (74333700,972173220409,0), (74673900,1029099099034,0), 
  (75724115,835740595112,0), (75875315,543541822862,0), (76034700,178943764159,0), (76914815,959857674737,0), (77425115,243151530737,0), (78057000,577217534284,0), 
  (78907500,180602806159,0), (78926400,123884307784,0), (80146715,372867877112,0), (80438400,975698684659,0), (82698215,22913705237,1), (82838700,239602487284,1), 
  (83689200,920846608534,1), (85220100,638083637659,0), (85911215,819772315862,0), (87120815,637899836612,0), (88462715,469818143987,1), (89472600,810727695784,1), 
  (91343700,584890603534,1), (91373315,773215449737,0), (91854000,131349996784,0), (92345400,812386737784,0), (92564015,897332529362,0), (93924815,423261277862,1), 
  (94405500,19364661784,0), (95256000,700608783034,0), (96106500,303994054909,0), (96276600,871386418909,1), (97127100,474771690784,1), (97667015,197424185612,0), 
  (99689315,870165716612,0), (101889900,193875142159,0), (103761000,1045896899284,1), (103771715,525810811487,1), (104781600,138815685784,1), (105642815,412892265362,0), 
  (106512215,349537598987,1), (106682315,829208117237,1), (108024215,661126424612,0), (109233815,479253945362,1), (109544400,935777986534,1), (111415500,709940894284,0), 
  (111615215,727488104612,1), (111785315,129299773487,1), (112927500,483896421784,0), (112946400,427177923409,0), (113486315,614569558487,0), (113977715,203852973362,0), 
  (114847115,140498306987,1), (114998315,926158384112,1), (116348400,996436709659,0), (117549815,576204212237,0), (118710900,373777509034,1), (119269715,755484438362,1), 
  (120582000,147940416784,1), (121451400,772466039659,1), (122112900,943036295284,1), (123492600,36162462034,0), (123503315,118930760987,1), (123984000,717199203034,0), 
  (124372715,55576094612,1), (124542815,535246612862,0), (125363700,888184219159,0), (127215900,719065625284,0), (127585715,852434705237,1), (127755815,254246374112,1), 
  (128795315,670562225987,1), (130156115,196490974487,0), (130307315,982151051612,0), (131346815,320608054112,0), (132707615,924395651987,1), (134019900,779724348409,1), 
  (136250100,554094636409,0), (139652100,45494573284,1), (139681715,111568762112,0), (141382715,596838547112,1), (142033500,443975723659,0), (143054100,614753359534,0), 
  (144925200,388916267284,0), (145435500,1013234509909,0), (145465115,252483641987,1), (146655815,376600721612,1), (147306600,787397417659,1), (148356815,861870506612,1), 
  (149547515,985987586237,0), (149717615,387799255112,1), (150708600,278797354534,1), (152069400,506500869034,0), (153090000,677278504909,0), (155501015,528714134987,1), 
  (156321900,679144927159,0), (157342500,849922563034,0), (158203715,964420040237,0), (159073115,901065373862,1), (160744500,341322499909,1), (163976400,343188922159,1), 
  (165026615,443791922612,0), (165177815,151593150362,0), (166217315,567909002237,1), (166509000,287922085534,0), (166527900,231203587159,0), (167578115,93837750737,0), 
  (170761500,460566143659,0), (170810015,584706802487,0), (171830615,229153363862,1), (172000715,708823882112,1), (173361515,234752630612,1), (173512715,1020412707737,0), 
  (174163500,1029824929909,0), (174552215,358869710237,0), (175032900,576491703409,1), (177074100,918046975159,0), (177765215,77869471487,0), (178804715,494185323362,0), 
  (179266500,805854259909,1), (180165515,20114071862,0), (180797400,523091289034,0), (181526315,623901669737,0), (181647900,126476560909,0), (184588115,635100203237,1), 
  (189691115,1013050708862,1), (189831600,358120300159,0), (190852200,528897936034,0), (192383100,246134965159,0), (193074215,133862138987,1), (193233600,927379086409,0), 
  (194283815,1029848509112,1), (196465500,929245508659,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (3233576548125, 1529611280611, [
  (3969000,2324396088736,1), (6550115,421108672373,0), (10716300,765311369236,1), (11113200,1814862814486,1), (14147915,1619973897623,0), (17860500,255778094986,0), 
  (20328215,664676775998,1), (20781815,60578107748,1), (21432600,1011457861,0), (21829500,1050562903111,1), (25004700,2979821368861,1), (25431215,1952508128498,0), 
  (25884815,1348409460248,1), (26962115,2338857534248,1), (32518715,3022590218498,0), (42865200,1705988183236,1), (46296815,32581773998,0), (46834200,2500772991361,1), 
  (57013115,2737027614248,1), (57153600,686921634736,0), (60131615,1009031681123,1), (60725700,432154997611,1), (61605815,662499283373,1), (62116115,791282418623,1), 
  (64297800,177388360486,1), (67219115,2079113771123,1), (71442000,2901431634361,0), (75014100,2646664997236,1), (75411000,462639894361,1), (79466315,1936332468998,1), 
  (80486915,2193898739498,1), (82158300,2137131722986,0), (85646615,981035347373,0), (86100215,376936679123,1), (93271500,2422383256861,0), (95852615,323121504248,1), 
  (96306215,2952599384123,1), (100018800,863298537361,1), (100415700,1912849982611,0), (107163000,353765263111,1), (113656415,864072886373,0), (113713115,1596954689873,1), 
  (115697615,1379205427373,0), (117879300,2823041899861,0), (120290315,2538253644623,0), (120800615,2667036779873,0), (125023500,2313508625611,1), (128595600,2058741988486,0), 
  (132167700,1803975351361,0), (132594215,3128354145998,1), (139681715,964859687873,1), (149434115,911044512998,0), (150028200,530142165736,0), (153600300,275375528611,0), 
  (153997200,1324926973861,0), (154990715,1594777197248,0), (164713500,560627062486,0), (167888700,2489885528236,1), (168768815,1838345300873,1), (171857700,51093788236,0), 
  (174382115,21383240498,0), (178605000,1725585616861,0), (178974815,1180431457748,0), (182177100,1470818979736,0), (182574000,2520370424986,0), (189321300,961285705486,1), 
  (189691115,651300749873,0), (189718200,2010837150736,0), (201484715,1112618115998,0), (202958915,766085718248,0), (207181800,2921029067986,0), (208118615,2786798874248,0), 
  (214326000,2411495793736,1), (215206115,623304416123,0), (217898100,2156729156611,0), (220309115,1911135768623,0), (220819415,2039918903873,0), (221470200,1901962519486,1), 
  (232186500,1137662608111,0), (232556315,1768354466498,0), (235758600,882895970986,0), (237205715,426707939123,0), (238736615,813057344873,1), (239190215,208958676623,1), 
  (239330700,628129333861,0), (242902800,373362696736,1), (243299700,1422914141986,0), (244293215,1496790029123,1), (246334415,2011922570123,1), (250047000,3097405970611,1), 
  (257050715,1482791862248,0), (257191200,2587872696361,1), (260169215,2988372477248,0), (261160200,149080956361,0), (261700115,141145334873,0), (267907500,1823572784986,0), 
  (273890615,2499058777373,1), (275051700,1314039510736,1), (278623800,1059272873611,0), (278993615,553313581748,1), (279020700,2108824318861,0), (286137815,2356277475248,0), 
  (289340100,294972962236,1), (290787215,1014630947873,1), (292912200,40206325111,1), (295890215,2302462300373,0), (296343815,1698363632123,0), (296484300,3019016236111,1), 
  (307597500,70691221861,0), (310121915,1941931735748,1), (315224915,3229763088248,1), (315735215,124969675373,1), (321489000,1235649776236,0), (322369115,1799150433623,0), 
  (325941215,2700632380373,1), (327472115,3086981786123,0), (328633200,726116501986,0), (339719315,2944200483998,1), (343291415,612105882623,1), (344368715,1602553956623,1), 
  (344822315,998455288373,1), (345899615,1988903362373,0), (346493700,2685859864486,0), (349471715,2890385309123,1), (349925315,2286286640873,0), (350065800,2431093227361,0), 
  (350462700,247068124486,0), (351456215,2672636046623,0), (355028315,340541445248,0), (360782100,1666793315986,0), (361662215,2014722203498,0), (363703415,2529854744498,1), 
  (364354200,1412026678861,1), (368806415,584109548873,1), (379039500,1442511575611,1), (382214700,138193493236,0), (386183700,932978301361,1), (389275115,1163666123,1), 
  (396362615,1071245756123,0), (396900000,168678389986,0), (398403815,1586378297123,0), (414363600,1078870307236,0), (414760500,2128421752486,0), (414790115,3206743880498,1), 
  (415243715,2602645212248,0), (421507800,569337032986,1), (428652000,59803758736,0), (432224100,3038613669736,0), (432621000,854588566861,0), (435796200,2783847032611,0), 
  (445861715,628903682873,1), (449944115,1659168764873,0), (450084600,1764780484111,1), (455047115,2947000117373,0), (457228800,1255247209861,0), (457625700,2304798655111,1), 
  (463268615,2506835536748,0), (463722215,1902736868498,1), (464373000,745713935611,0), (479031215,2532654377873,1), (481072415,3047786918873,1), (485665115,973258587998,1), 
  (487252715,2092489797248,0), (489377700,2195924023861,1), (492355715,146744601623,0), (492949800,1941157386736,1), (496381415,444127880123,0), (497458715,1434575954123,1), 
  (500094000,1431624112486,0), (502561715,2722407306623,0), (503015315,2118308638373,1), (503525615,2247091773623,1), (504063000,2226408920611,1), (507238200,922090838236,1), 
  (508628615,301346577998,1), (510810300,667324201111,1), (511207200,1716875646361,0), (513731615,1589177930498,1), (521526600,3136600837861,0), (521923500,952575734986,0), 
  (525098700,2881834200736,1), (528530315,2090312304623,0), (528670800,2627067563611,1), (532612715,3120577386623,0), (535815000,2117534289361,0), (539246615,1561181596748,0), 
  (539387100,1862767652236,0), (542959200,1608001015111,0), (544349615,2849012949248,1), (546531300,1353234377986,0), (549962915,1032050888873,0), (551040215,2022498962873,0), 
  (553675500,843701103736,0), (556143215,76753767248,0), (556596815,2706231647123,1), (557644500,1638485911861,0), (561699815,760486451498,1), (564391800,79401192361,1), 
  (568333715,2434667209748,1), (575505000,364652726236,0), (582111815,2678235313373,0), (582252300,2039144554861,0), (586194215,474923847248,1), (589396500,1529611280611,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 252869039614, [
  (510300,905183615989,0), (1390415,1213012458302,0), (3061800,933179949739,1), (7938000,1417827593989,1), (22963500,504836043364,0), (29967215,1546168829927,0), 
  (31951715,1165107620552,0), (33453000,1697790931489,1), (33539315,2800404581927,1), (33679800,1269135954739,1), (37111415,821063785802,0), (38556000,1753783598989,0), 
  (44255615,95958741677,1), (46240115,2948474080427,1), (47827715,1350194493677,0), (49812215,969133284302,1), (52050600,2117424867364,1), (58174200,244470139489,1), 
  (62116115,3133560953552,1), (63277200,300462806989,1), (64100615,2752499744177,0), (65828700,328459140739,0), (68890500,1008770050864,0), (79380000,2201724938989,0), 
  (83548715,958245821177,0), (85533215,577184611802,1), (90692915,233140777052,0), (97837115,2741612281052,0), (101549700,720407813239,1), (104981315,2016507236927,1), 
  (107163000,1428715057114,0), (108553415,37166440802,1), (109204200,804396814489,0), (112776300,2137022300989,0), (114590700,1941359035114,1), (115327800,2165018634739,1), 
  (121254215,185235939302,1), (122841815,1820532900677,0), (123492600,2901322212364,0), (126413915,3074768652677,1), (133558115,2349663608552,0), (135542615,1968602399177,0), 
  (137130215,370322812427,1), (137781000,1764671062114,0), (140702315,1624558564427,1), (144274415,2878794316427,1), (144925200,1196345486989,1), (151418615,2153689272302,1), 
  (153403115,1772628062927,0), (154990715,174348476177,0), (155925000,3041614951489,0), (158562815,1428584228177,1), (158703300,2640956308489,1), (161254800,2668952642239,0), 
  (163806300,2696948975989,0), (169279115,1957714936052,0), (171263615,1576653726677,1), (172851215,3211950688052,1), (172991700,1504305158239,0), (175543200,1532301491989,1), 
  (178605000,2212612402114,0), (179995415,2486845643927,0), (188584200,2753252713864,1), (189124115,1380679390427,0), (190711715,3015976351802,1), (191646000,199987075864,1), 
  (192383100,423646675489,0), (192696215,2634915142427,1), (194197500,227983409614,1), (194283815,1036635555677,1), (197855915,2290871307677,0), (205140600,563628344239,0), 
  (206984615,1184705054177,1), (210556715,2438940806177,1), (212144315,840661219427,1), (215716415,2094896971427,0), (221470200,2036235499489,0), (221980500,2688550075864,1), 
  (222860615,1369791927302,0), (227593800,163280771614,0), (228417215,2242966469927,1), (229408200,3201194053864,1), (229635000,2772539077114,0), (232696800,219273439114,0), 
  (240721115,1173817591052,1), (240861600,955577016739,0), (242676000,759913750864,0), (242705615,792756381677,1), (244293215,2428053343052,0), (247865315,448712546927,0), 
  (251067600,1067562351739,1), (251437415,1702948298927,0), (262153715,2232079006802,1), (262294200,2484176839489,0), (262577700,331569844489,1), (265129200,359566178239,1), 
  (265356000,3164487749614,1), (273010500,14900202739,1), (273520800,667214779114,0), (276072300,695211112864,0), (276442115,781868918552,0), (278426615,400807709177,0), 
  (279134100,1375522022989,0), (280948500,1179858757114,0), (284237100,1431514690489,0), (287158415,1310999626427,0), (297874715,1840130334302,0), (300850200,751514850739,0), 
  (301587300,975174450364,0), (303401700,779511184489,0), (308504700,835503851989,1), (311283000,434845208989,1), (311566500,1515814762114,0), (312163115,389920246052,0), 
  (314344800,1115156119114,0), (315735215,1644155998052,0), (319307315,2898391750052,1), (319958100,1823463362989,0), (327612600,1907452364239,1), (330023615,193945909802,0), 
  (331184700,6501302614,1), (333736200,34497636364,0), (335580215,1067120452427,0), (336798000,714808546489,1), (337167815,2702417413802,1), (347884115,3231548121677,0), 
  (349328700,1283445191989,0), (349868615,2850486912302,1), (351456215,1252207325552,1), (352390500,1963756102114,1), (354942000,1991752435864,0), (365885100,2327397370489,0), 
  (371301215,675171779927,1), (376460915,331127945177,1), (377111700,510435310114,0), (380173500,1190746220239,0), (382214700,566427977614,1), (382725000,1218742553989,1), 
  (383605115,2839599449177,1), (387177215,860258653052,1), (387828000,1274735221489,1), (389161715,479197443677,0), (390152700,1731386531989,1), (390749315,2114494405052,0), 
  (391400100,2607360707989,1), (407022215,283223107427,0), (412181915,3172755820802,1), (417935700,958376650114,1), (419326115,2447650776677,1), (422898215,468309980552,0), 
  (423038700,1014369317614,0), (426100500,1694680227739,0), (426470315,1722545732552,0), (429162300,2374991137864,0), (434265300,2430983805364,0), (436816800,2458980139114,0), 
  (437186615,2251676440427,0), (439878600,3139291049239,1), (444330815,1526571396302,0), (455047115,2055702104177,0), (461594700,2515283876989,0), (462191315,1330597060052,1), 
  (462331800,2738943476614,1), (467208000,3223591120864,1), (474892115,1478666558552,0), (480051815,1134622723802,0), (489377700,1742273995114,1), (490768115,1663753431677,0), 
  (491929200,1770270328864,1), (492752615,1282692222302,1), (496324715,2536927974302,0), (497032200,1826262996364,1), (497542500,2478577572739,1), (497912315,938648387552,0), 
  (500094000,2506573906489,0), (500604300,3158888482864,0), (508032000,437955912739,0), (510583500,465952246489,1), (513135000,493948580239,0), (514185215,2340953638052,0), 
  (526489115,1271804759177,0), (526629600,857589848614,0), (528473615,890743549802,0), (530061215,2526040511177,1), (533036700,65604673864,1), (533633315,546699715052,0), 
  (537856200,2274204336364,1), (543979800,401249608489,1), (544349615,1075830422927,1), (550897200,261579010114,0), (551493815,350725378802,0), (562210115,879856086677,1), 
  (567766715,1753030629302,0), (569354315,154751042552,1), (572926415,1408986794552,1), (576128700,2694149342614,0), (578680200,2722145676364,0), (578963700,569538681364,1), 
  (583642715,1938117502427,1), (585627215,1557056293052,0), (586845000,224872705864,1), (587214815,3192353254427,1), (587355300,877187282239,1), (589396500,252869039614,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (14012165041875, 3294004576259, [
  (850500,6812210517509,0), (1050215,804955785787,1), (1900715,1290225570787,1), (4762800,6181359797009,1), (5491715,6452956894537,1), (6342215,6938226679537,0), 
  (7003715,4201844280787,1), (7854215,4687114065787,0), (7994700,11143243348634,0), (9555215,5657653635787,0), (10716300,2784471302009,1), (12757500,18433527509,0), 
  (13097700,4228148912384,1), (15508715,9054542130787,0), (17209715,10025081700787,0), (17860500,7115504133134,1), (21772800,6484653412634,0), (22623300,10002859353884,0), 
  (23152500,13437491054384,1), (23163215,13421970195787,0), (24013715,13907239980787,1), (24494400,12138046407884,1), (26875800,13581724018259,1), (27915300,2312681233259,1), 
  (29257200,1013236586759,1), (29767500,321727143134,0), (29967215,3291963433912,0), (31006715,6998885402662,0), (33369215,5233042573912,1), (34209000,3125508123134,0), 
  (34719300,2433998679509,0), (35059500,6643714064384,1), (35070215,6203582143912,1), (37810715,10881043682662,0), (37932300,3269741087009,1), (38782800,6787947028259,0), 
  (39511715,11851583252662,0), (39822300,9531069285134,0), (40173215,9115200853912,0), (41023715,9600470638912,1), (45416700,11810489303009,1), (45927000,11118979859384,1), 
  (46267200,1316530202384,1), (46977215,12997359133912,0), (47166215,2206846275787,1), (48678215,13967898703912,1), (49528715,441003447037,1), (51030000,4203885423134,0), 
  (51219000,3428801738759,0), (51418715,4633195200787,0), (51729300,2737292295134,0), (53071200,1437847648634,0), (53119715,5603734770787,0), (53781215,2867352372037,1), 
  (54631715,3352622157037,1), (55482215,3837891942037,1), (56332715,4323161727037,1), (58174200,8534918254259,0), (60045300,10670105308259,0), (61576200,8595576977384,0), 
  (62426700,12113782918634,0), (63136715,8205320007037,1), (64176215,11912241975787,0), (65148300,3755010872009,0), (66187800,6498133128884,0), (66339000,11482932198134,0), 
  (68229000,3732095354384,0), (69090215,11602208502037,1), (70129715,1296965428912,0), (70791215,12572748072037,1), (70980215,1782235213912,1), (72292500,8086043703134,1), 
  (72492215,13543287642037,0), (76083215,4693853923912,0), (76204800,7455192982634,1), (76933715,5179123708912,0), (77055300,10973398923884,1), (77244300,10198315239509,0), 
  (77784215,5664393493912,1), (79096500,8207361149384,1), (79296215,3413280880162,1), (79436700,12417076534259,0), (80997215,4383820450162,0), (83349000,11786225813759,1), 
  (84199500,1292266713134,1), (84388500,517183028759,1), (84588215,9546551773912,0), (85438715,10031821558912,0), (86950715,7780708945162,0), (87601500,1352925436259,1), 
  (88651715,8751248515162,1), (92364300,4240280657009,0), (93214800,7758486598259,0), (94605215,12148137010162,0), (95455715,12633406795162,0), (95936400,13411879593509,1), 
  (96306215,13118676580162,1), (98317800,843392162009,0), (99357300,3586514418884,0), (99848700,12781028873009,0), (100699200,2287069772384,1), (101409215,2018130248287,0), 
  (101889900,10014991098509,1), (102259715,2503400033287,0), (103110215,2988669818287,1), (103960715,3473939603287,0), (105310800,189625923884,0), (105462000,5174424993134,1), 
  (106501500,7917547250009,1), (106652700,12902346319259,0), (106992900,3099896662259,0), (108213215,5900288528287,0), (109914215,6870828098287,1), (110224800,8061780213884,1), 
  (110754000,11496411914384,1), (111264300,10804902470759,0), (111615215,7841367668287,1), (111755700,5987251883009,0), (113626800,8122438937009,0), (116718215,10752986378287,0), 
  (119269715,12208795733287,0), (119580300,4725550442009,0), (120120215,12694065518287,1), (120771000,12453471768134,0), (122661000,4702634924384,1), (123152400,13897149378509,1), 
  (123711215,3844631800162,0), (124372715,1108249401412,1), (124561715,4329901585162,1), (125874000,5538377331884,1), (126073715,2078788971412,0), (126573300,4071784203884,0), 
  (129105900,10500260883509,1), (130515215,7726790080162,1), (132877715,5960947251412,0), (133018200,9869410163009,1), (133728215,6446217036412,0), (133868700,13387616104259,0), 
  (134578715,6931486821412,0), (135739800,1510638116384,1), (135909900,10621578329759,0), (137781000,12756765383759,1), (139671000,5005928540009,1), (140532215,10328375316412,1), 
  (141012900,3706483893509,1), (142233215,11298914886412,1), (143583300,4375077819509,0), (143934215,12269454456412,1), (144414900,3767142616634,1), (148186715,683638339537,0), 
  (148686300,11472148425134,1), (149037215,1168908124537,1), (149226215,4390560308287,1), (149517900,10864213222259,1), (149887715,1654177909537,0), (150076715,4875830093287,1), 
  (150738215,2139447694537,0), (151899300,12307890832634,1), (152938800,1038848047634,0), (154329215,7302179018287,1), (155830500,1791016214384,1), (156030215,8272718588287,1), 
  (157731215,9243258158287,1), (158392715,6506875759537,0), (159243215,6992145544537,0), (160093715,7477415329537,1), (164146500,9723829227509,0), (164656800,9032319783884,0), 
  (166897715,11359573609537,0), (167038200,10475997394259,0), (170440200,10536656117384,1), (171290700,42697016759,0), (171990000,12588268930634,1), (172000715,259027277662,0), 
  (173701715,1229566847662,0), (176053500,2930052237509,0), (177093000,5673174494384,1), (178094700,164014463009,0), (178434900,4373729847884,0), (180505715,5111725127662,0), 
  (180694715,8333377311412,0), (180816300,5817407458259,0), (181356215,5596994912662,1), (181855800,8560529715134,1), (182687400,7952594512259,1), (183907715,7052804267662,0), 
  (185068800,9396272122634,0), (187450200,10839949733009,0), (187790400,1037500076009,0), (188149500,9373356605009,1), (188160215,9479153192662,1), (190050215,13671344946412,1), 
  (193252500,2458262168759,0), (194103000,5976468110009,0), (194594400,1158817522259,1), (195153215,2570798614537,0), (195814715,13846581257662,0), (196465500,3294004576259,1)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (14012165041875, 1325795204128, [
  (1900715,12522940991804,1), (3091415,6238697276054,0), (6153215,2089640614304,0), (6993000,867484851628,0), (7003715,5607846555554,1), (7192715,4832762871179,1), 
  (7514015,4916337111929,1), (8364515,8434543053179,0), (10084415,5584931037929,1), (10206000,13154246213503,1), (10405715,5668505278679,1), (11245500,9299047366003,1), 
  (12757500,12608317705378,0), (14458500,7573643686003,1), (15168515,8555860499429,1), (15309000,12062389197253,0), (19250915,3023784950429,0), (20271515,1640766063179,0), 
  (20412000,10970532181003,0), (21262500,1447112650378,0), (22963500,10424603672878,0), (23673515,1701424786304,1), (24524015,5219630727554,1), (25884815,8046327225179,0), 
  (27094415,5888224653554,0), (28066500,9332746656628,0), (28266215,9490004835554,0), (29305715,12233127092429,0), (32197415,12985295259179,1), (33169500,8240889640378,0), 
  (33558215,1799826714929,1), (35059500,8874436304128,0), (35410415,13821037666679,1), (36449915,2551994881679,0), (38461500,12817253307253,0), (40824000,6603104116003,0), 
  (41534015,5522924343179,0), (42714000,7236650779753,1), (43575215,2756886568679,1), (44226000,10545921119128,1), (45465215,9018214766804,1), (45927000,5511247099753,1), 
  (48167915,10545466617929,0), (48678215,9853957174304,0), (51030000,4419390083503,1), (51880500,8908135594753,1), (52920000,5052936747253,0), (53581500,3873461575378,0), 
  (56133000,3327533067253,0), (56983500,7816278578503,1), (60585215,3060180184304,1), (61946015,5886876681929,0), (62086500,6724421562253,0), (62475215,9321508382429,1), 
  (62796515,9405082623179,1), (63787500,1689747542878,1), (64327415,7330554292304,0), (64638000,6178493054128,0), (65366915,10073676549179,1), (67189500,5632564546003,1), 
  (68229000,1777365698503,1), (68579915,10909418956679,1), (68750015,6008194128179,0), (68890500,597890526628,1), (69741000,5086636037878,1), (71442000,51962018503,1), 
  (73853015,13105264733804,0), (78634715,6106596056804,1), (79947000,2902922005378,1), (81837000,3536468669128,1), (82498500,2356993497253,1), (84739415,7694506631054,1), 
  (85050000,1811064989128,1), (86950715,27244028054,1), (87601500,1265136481003,1), (90692915,4297618136054,1), (92704500,173279464753,0), (94794215,2891683731179,0), 
  (95115515,2975257971929,0), (95966015,6493463913179,0), (97326815,9320160410804,1), (97807500,13093587490378,1), (98857715,7245632079929,1), (99697500,13727134154128,0), 
  (99897215,9988754336804,1), (100359000,12547658982253,0), (100548000,4203714623503,0), (101749415,7997800246679,1), (102599915,11516006187929,0), (102910500,12001730474128,1), 
  (103280315,5923271915804,0), (103761000,2478310943503,1), (105462000,11455801966003,1), (106312500,1932382435378,1), (106852415,1082705810429,0), (107891915,3825828067304,0), 
  (108383315,13020342521429,0), (110565000,10363944949753,0), (110953715,13688936447429,0), (112455000,10997491613503,1), (113967000,294596911003,1), (114695915,3947145513554,0), 
  (116056715,6773842011179,1), (116907215,10292047952429,0), (117558000,9905634597253,0), (117908915,4782887921054,0), (118219500,8726159425378,1), (118759415,8301093862304,0), 
  (119070000,13214904936628,1), (119269715,7609584418679,1), (119798915,11044216119179,1), (120120215,11127790359929,1), (121621500,12668976428503,0), (123322500,7634302409128,0), 
  (124542815,9805430195804,0), (128425500,6542445392878,1), (129135515,3581845203179,0), (130315500,7175992056628,1), (130496315,6408541700804,1), (130977000,5996516884753,1), 
  (131166000,11664737567878,1), (131705915,4250439129179,0), (132027215,4334013369929,1), (132537515,3642503926304,1), (133388015,7160709867554,1), (136269000,10572880551628,1), 
  (136930500,9393405379753,1), (137130215,11431083975554,0), (137300315,6529859147054,1), (138820500,10026952043503,0), (139482000,8847476871628,0), (140021915,12183252142304,1), 
  (140192015,7282027313804,0), (140332500,13336222382878,0), (141183000,3812802852253,0), (142033500,8301548363503,1), (142403315,13626929752679,0), (142422215,3740905854929,1), 
  (145124915,5268157706054,0), (145805315,13687588475804,0), (146164415,8011279962929,1), (148176000,3354492499753,0), (149037215,4637306985554,1), (149547515,3945797541929,1), 
  (150908315,6772494039554,0), (151578000,7297309502878,1), (153478715,7441087965554,0), (154329215,10959293906804,1), (154791000,5571905822878,1), (156181415,8968339816679,0), 
  (156681000,6205452486628,0), (157031915,12486545757929,0), (157220915,11711462073554,1), (157342500,5025977314753,1), (158193000,9514722826003,1), (160933500,624849959128,1), 
  (161784000,5113595470378,0), (162445500,3934120298503,0), (165196715,1422394659929,0), (166557515,4249091157554,1), (169438500,3475809946003,0), (170100000,2296334774128,0), 
  (170299715,8519465265554,1), (170488715,7744381581179,1), (170950500,6785080285378,1), (171660515,11346161763179,1), (172340915,5753427491054,0), (172651500,1750406266003,0), 
  (173191415,9271633432304,0), (174541500,2383952929753,1), (175203000,1204477757878,0), (176053500,5693223269128,1), (178294415,2356538996054,0), (179333915,5099661252929,0), 
  (179825315,282010665179,1), (181156500,4601366252878,0), (183046500,5234912916628,0), (183708000,4055437744753,1), (184077815,3860875329554,0), (185287415,1702772757929,1), 
  (185608715,1786346998679,1), (186259500,3509509236628,1), (187299000,13666475431003,0), (187498715,8047675196804,0), (187820015,8131249437554,1), (187960500,12487000259128,1), 
  (188149500,4143055900378,1), (188811000,2963580728503,0), (189180815,10957945935179,0), (190201415,9574927047929,1), (191240915,12318049304804,1), (191362500,2417652220378,0), 
  (191562215,12401623545554,1), (193603415,9635585771054,0), (193914000,1871723712253,1), (195804000,2505270376003,1), (195984815,11079263381429,0), (196465500,1325795204128,0)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (25221897075375, 25003578219943, [
  (97655,23162506211324,0), (1628555,24254363227574,0), (3061800,15613607880193,1), (4656335,14643595135649,1), (10716300,17360579106193,1), (11086115,24273774018974,0), 
  (13778100,7970608766443,0), (16597355,18115700447324,1), (16907940,23593869494518,0), (17549915,20476537951349,1), (20611715,22660251983849,0), (23061155,14318464379699,1), 
  (23643900,2935934747068,0), (24592055,15410321395949,0), (26637660,18976527490243,1), (28474740,13342545286393,1), (29699460,9586557150493,0), (30005640,8647560116518,0), 
  (31536540,3952574946643,0), (33743435,10166981369024,0), (34049615,15429732187349,1), (34904520,18845504648293,0), (35920715,8356925070974,0), (36192875,1825193764874,0), 
  (38642315,18705303236099,0), (41091755,10363515631949,1), (44153555,12547229664449,1), (44396100,14958493670443,1), (44493755,4382565531824,1), (45684455,13639086680699,0), 
  (48988800,873538160818,1), (49052435,21085551531524,1), (52118640,16496798888893,0), (54563675,14927477959874,1), (56094575,16019334976124,0), (57625475,17111191992374,1), 
  (60074915,8769404388224,1), (61848360,11879456884618,0), (61916400,11670790877068,0), (63685440,6245474680768,1), (64667615,12044975436974,0), (64910160,2489486544868,1), 
  (68278140,17382416246518,0), (68988155,21852277791824,1), (71101800,8722776933193,0), (72015935,12241509699899,1), (72632700,4027791763318,0), (75932640,19129387472518,0), 
  (76608635,15517080748649,1), (77463540,14434402302643,0), (80831520,4105434928918,1), (81137700,3166437894943,1), (83650775,10450864193249,0), (85487855,16805472027824,1), 
  (86440415,19166309531849,0), (87971315,20258166548099,0), (88549655,18989186060324,1), (89502215,21350023564349,1), (90692915,5384647637849,1), (91854000,20745335856568,0), 
  (91922040,20536669849018,0), (95528160,9477371448868,1), (98041235,5581181900774,0), (98045640,1756729169518,0), (101103035,7764895933274,0), (108081540,21422287206643,0), 
  (109612440,16727302036768,0), (109676075,3790536394124,0), (109982255,9053287212449,1), (112980420,6398334663043,0), (113044055,11237001244949,1), (113384255,3072337112324,1), 
  (113996615,13597838748974,0), (115187315,22854359897849,0), (117942935,19775323112024,0), (120634920,8145305889043,0), (124002900,23038235590693,1), (124066535,24142751177024,1), 
  (124070940,22829569583143,1), (128595600,8953280081068,1), (132639575,20168391637874,0), (133558115,10734747017474,1), (134787240,15186570469393,1), (139069355,4576673445824,0), 
  (140600255,5668530462074,0), (142986060,15264213634993,0), (144516960,10569228465118,1), (145499135,14206852329149,0), (146354040,4935246261268,0), (147884940,240261091393,1), 
  (147948575,5865064724999,1), (149177700,21497504023318,0), (149479475,6956921741249,1), (149722020,19828175962918,1), (150640560,17011184860993,1), (150708600,16802518853443,1), 
  (152541275,9140635773749,0), (153153635,19666137410399,0), (155845620,1048235283418,0), (156521615,1890705185849,0), (157070340,22514144222893,0), (157376520,21575147188918,1), 
  (159213600,15941164985068,0), (168467040,12784485033643,1), (176665860,12862128199243,1), (181356215,11195753313224,1), (181934555,9926772825449,1), (182887115,12287610329474,0), 
  (184077815,21544131478349,0), (188398355,6129536757824,1), (188913060,524143915618,0), (191056320,19173061753168,1), (194487935,23924379773774,1), (195649020,5088106243543,1), 
  (197855915,6148947549224,1), (199386815,7240804565474,0), (205238255,18139963936574,0), (206428955,2174588010074,1), (206671500,21728007171193,1), (206739540,21519341163643,0), 
  (207381515,4535425514099,0), (214394040,23266312389643,1), (215856900,18779993227318,0), (215954555,561065974949,0), (221130000,2608377642193,1), (221431775,7830407354249,0), 
  (222592860,23343955555243,0), (222899040,22404958521268,1), (224429940,17709973351393,1), (225752315,17637709709099,0), (227797920,7381005977668,1), (229086275,13289692435499,0), 
  (231846300,20187275603818,0), (233985155,21828014302574,0), (235516055,22919871318824,0), (237353135,4052582078024,1), (241882200,14630936565568,0), (244395275,24208262597999,0), 
  (245926175,78222538874,1), (247699620,22011889995418,1), (248715815,8793667877474,0), (251437415,19142046042599,0), (252355955,9708401422199,1), (252598500,6987937451818,1), 
  (252968315,20233903058849,1), (254741760,414958213993,1), (256272660,20941870119493,1), (257803560,16246884949618,1), (258819755,5911165354574,1), (259334460,11551899779743,1), 
  (263995200,22480175337943,0), (265526100,17785190168068,0), (270356940,2969903632018,1), (270420575,17547934798874,1), (271887840,23496815537518,0), (273482375,19731648831374,1), 
  (273788555,24994399649699,1), (277802915,4317054110849,1), (278381255,3048073623074,1), (279333815,5408911127099,1), (284441220,10219834219918,1), (284747400,9280837185943,0), 
  (284815440,9072171178393,0), (287809200,25112763921568,0), (292469940,10819142404393,0), (295531740,1429172064643,1), (295833515,362105363099,1), (299813855,18334071850574,1), 
  (300766415,20694909354599,1), (301344755,19425928866824,0), (301684955,11261264734199,1), (303730560,1506815230243,1), (304406555,21609642899324,1), (306243635,2742353658524,1), 
  (306860400,17130075958318,0), (307098540,16399744931893,0), (308391300,12435090788443,0), (309922200,7740105618568,0), (311385060,3253786456243,1), (311453100,3045120448693,1), 
  (311754875,21806177162249,0), (313285775,22898034178499,1), (314816675,23989891194749,0), (316590120,12512733954043,0), (318121020,7817748784168,1), (318797015,16739960606849,0), 
  (321858815,18923674639349,0), (323389715,20015531655599,1), (326179355,3509079918824,0), (329211540,24248983704268,1), (330674400,19762664541943,0), (332205300,15067679372068,0), 
  (335879460,3799714964368,0), (337410360,24326626869868,1), (338396940,21300969760393,1), (339247440,18692644666018,1), (340778340,13997659496143,1), (340841975,17329563395624,1), 
  (342309240,9302674326268,1), (342372875,18421420411874,1), (343533960,5546686190368,1), (343602000,5338020182818,0), (345132900,643035012943,1), (345740855,645988187324,1), 
  (346693415,3006825691349,1), (347271755,1737845203574,0), (348126660,16683627756118,0), (349415015,13355203856474,0), (349963740,11049645552268,1), (350673755,20978792178824,0), 
  (351494640,6354660382393,1), (353637900,25003578219943,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (42036495125625, 31510605002528, [
  (3061800,10656135992153,0), (5953500,16649217836903,0), (9555215,1636668348004,0), (10716300,21574706154653,1), (16669800,6713318989028,1), (17209715,14738952543004,1), 
  (18370800,32493276317153,1), (24324300,17631889151528,0), (26025300,1375351354028,1), (32518715,40943520933004,0), (39633300,39469029476528,1), (40173215,12009310002379,0), 
  (44226000,29205573523778,1), (47457900,23540048783903,1), (48988800,34131061841528,0), (51880500,40124143686278,1), (59535000,9006218723153,1), (63136715,9279667461754,1), 
  (70251300,41106815000903,0), (81137700,4323365297903,1), (85560300,20907460200278,0), (86100215,6550024921129,1), (93214800,31826030362778,0), (93754715,19652309116129,1), 
  (101039400,15897049670153,1), (101409215,32754593311129,1), (116348400,37734189995153,0), (116718215,16922666575504,1), (123832800,33463815887153,1), (124002900,6616265032028,1), 
  (124372715,30024950770504,0), (134578715,19470332946754,0), (134719200,38716861309778,1), (139681715,14193024034879,0), (142233215,32572617141754,0), (147336215,27295308229879,1), 
  (154620900,8254050556403,1), (154990715,40397592424879,0), (157542215,16740690406129,1), (157682700,29436076671653,0), (160744500,8581607661278,0), (162645215,11463381494254,1), 
  (165337200,40354646834153,0), (168399000,19500177823778,0), (170299715,24565665689254,1), (172851215,908763670504,1), (177584400,41009761043903,1), (177954215,37667949884254,1), 
  (180646200,20155292033528,1), (188160215,27113332060504,0), (188300700,31073862196028,1), (191362500,10219393185653,0), (195814715,40215616255504,0), (199017000,21137963348153,0), 
  (200917715,34938307343629,1), (211123715,24383689519879,0), (211264200,21793077557903,0), (214326000,938608547528,0), (216226715,19106380608004,0), (221980500,11857178710028,1), 
  (223881215,32208664803004,1), (226432715,8551762784254,0), (226573200,1593722757278,1), (234087215,21654046979254,1), (246844715,29479022262379,0), (250897500,29751502031903,1), 
  (255660300,34676990349653,0), (258552000,40670072194403,0), (263314800,3559065386528,1), (270969300,14477635549028,1), (273861000,20470717393778,1), (275562000,4214179596278,0), 
  (277462715,39851663916754,0), (280014215,16194761898004,0), (284577300,10534818545903,1), (285117215,10917452986129,1), (289170000,271362593153,1), (292771715,24019737181129,0), 
  (293932800,5196850910903,0), (300426215,37122021376129,0), (304479000,22108502918153,0), (308080715,8187810445504,0), (309241800,27033991235903,1), (312133500,33027073080653,0), 
  (315735215,21290094640504,0), (316896300,37952561398403,0), (323019900,38280118503278,0), (330504300,34009744395278,1), (331044215,5458167904879,1), (332205300,17753206597778,1), 
  (338158800,2891819432153,0), (338698715,18560452099879,0), (346353215,31662736294879,0), (347514300,39590346922778,1), (353467800,24728959757153,1), (354007715,2728525364254,0), 
  (361662215,15830809559254,0), (368776800,4529604956528,1), (376971215,42035377949254,1), (384255900,41555689552028,1), (384625715,13101167018629,0), (387177215,31480760125504,0), 
  (391740300,37285315444028,0), (391910400,10437764588903,1), (392280215,26203451213629,1), (394831715,2546549194879,1), (394972200,31619790704153,1), (402486215,15648833389879,0), 
  (402626700,501865741028,0), (407589215,10371524478004,0), (410281200,11420435903528,1), (415243715,23473808673004,1), (422528400,12075550113278,0), (422898215,36576092868004,1), 
  (425590200,33257576228528,0), (430552715,7641881937379,1), (433244700,2139651265403,1), (438207215,20744166132379,1), (440758715,39123759239254,1), (443961000,34240247543153,1), 
  (445491900,2794765475153,1), (448413215,10189548308629,0), (448553700,23976791590403,1), (453146400,13713335637653,0), (456067715,23291832503629,0), (456208200,34895361752903,0), 
  (461170715,18014523591754,1), (463722215,36394116698629,1), (466924500,24959462905028,1), (468455400,35550475962653,1), (468825215,31116807786754,1), (471376715,7459905768004,0), 
  (471517200,14696006952278,1), (476479715,2182596856129,0), (479031215,20562189963004,1), (479171700,25614577114778,0), (484134215,15284881051129,0), (486826200,36533147277278,1), 
  (489888000,15678678266903,1), (491788715,28387165246129,0), (494340215,4730263227379,0), (494480700,5415222314153,1), (502135200,16333792476653,0), (512851500,6397893628778,1), 
  (514752215,25657522705504,0), (524958215,15102904881754,0), (531222300,7380564943403,1), (538876800,18299135105903,1), (540267215,41307473271754,1), (543469500,8035679153153,0), 
  (545370215,36030164359879,0), (546531300,29217705268403,1), (547921715,12373262341129,1), (551124000,18954249315653,1), (553024715,7095953429254,0), (554185800,40136275430903,0), 
  (557077500,4092862150028,1), (560679215,20198237624254,1), (566433000,40791389640653,1), (568333715,33300521819254,0), (572386500,25930002475028,0), (574087500,9673464677528,0), 
  (575988215,4366310888629,1), (580041000,36848572637528,1), (584803800,41774060955278,1), (587695500,5730647674403,0), (589396500,31510605002528,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (54970801318125, 49851698820856, [
  (14658215,47699407597283,0), (29597400,25483689924856,0), (29967215,34849090406033,1), (30618000,28434503502106,0), (43885800,11824278688231,1), (45276215,21998773214783,1), 
  (45843215,37810480376033,1), (50379215,54362535029783,1), (68266800,9021534609481,0), (68380200,27673003224106,0), (80997215,28661900647283,0), (81564215,44473607808533,0), 
  (100018800,9206621482606,0), (101039400,12157435059856,0), (111615215,2961266264783,1), (112182215,18772973426033,0), (116718215,35325028079783,1), (132027215,22474710888533,0), 
  (134719200,54563481790981,0), (136760400,5494307627356,1), (142800215,48043140361658,0), (146853000,16350974785231,1), (147336215,9624393697283,0), (167748215,29137838321033,1), 
  (168399000,41998727203981,0), (170440200,47900354358481,0), (171460800,50851167935731,1), (181666800,25388502390106,0), (188727215,9492188787908,1), (193830215,41855950602908,0), 
  (207181800,44188040503231,1), (216253800,52093894083856,0), (224448215,16155316220408,1), (228984215,32707370874158,0), (229551215,48519078035408,0), (239841000,28672472338981,1), 
  (249396215,52220815497908,1), (252088200,9111433947856,0), (254129400,15013061102356,1), (264705215,39370498306658,1), (274428000,407062714606,0), (275562000,22009344906481,0), 
  (295323215,13669863924158,1), (299943000,19206600827731,1), (300426215,46033625739158,1), (308221200,6493776742231,1), (315735215,33183308547908,1), (325941215,42940030859783,1), 
  (331044215,20332991356658,0), (333736200,25293314855356,0), (334756800,28244128432606,1), (344962800,2781462886981,0), (345870000,42051609167731,0), (345983400,5732276464231,0), 
  (346920215,23294381326658,1), (356076000,16588943622106,0), (361662215,49603158292283,1), (377622000,42236696040856,1), (389869200,22675657649731,1), (391910400,28577284804231,0), 
  (402116400,3114619258606,1), (402486215,33659246221658,0), (408156215,26863913879783,0), (412209000,13971286416481,1), (412692215,43415968533533,1), (433104215,7958611839158,0), 
  (438774215,1163279497283,0), (446002200,20058000444106,0), (447022800,23008814021356,1), (448413215,50079095966033,1), (456208200,49566136216606,1), (459270000,3447775630231,0), 
  (463722215,37228778774783,1), (469392215,30433446432908,1), (472537800,41808352134481,1), (474495215,7826406929783,0), (479031215,24378461583533,0), (484785000,22247313743356,1), 
  (496918800,39005608055731,0), (499443215,43891906207283,0), (509649215,53648628519158,1), (510216215,14489534362283,0), (518464800,9682559156356,1), (525525215,1639217171033,0), 
  (530712000,45092322083356,0), (539784000,52998175663981,0), (545370215,5340954633533,0), (550473215,37704716448533,1), (565782215,24854399257283,1), (575988215,34611121569158,1), 
  (584803800,36573037723231,1), (597051000,17011999332106,1), (599092200,22913626486606,1), (600112800,25864440063856,0), (609298200,52421762259106,0), (610318800,401774518231,0), 
  (621432000,14209255253356,0), (622482215,11871877156658,0), (622566000,35811537445231,1), (627585215,44235638971658,0), (642894215,31385321780408,1), (647430215,47937376434158,1), 
  (652533215,25330336931033,0), (653100215,41142044092283,1), (656245800,23246782858231,0), (657636215,2723297427908,0), (662739215,35087059242908,0), (666451800,52754918630731,1), 
  (668493000,3685744467106,0), (677565000,11591598047731,0), (678048215,22236742051658,1), (678699000,33193880239606,0), (680626800,20444038779481,1), (680740200,39095507394106,1), 
  (683151215,54600503866658,1), (688821215,47805171524783,0), (690832800,49952174551981,0), (691966800,16583655425731,1), (698460215,41750186675408,0), (701038800,24489509006356,0), 
  (703080000,30391136160856,0), (704130215,34954854333533,0), (708666215,51506908987283,0), (709233215,12347814830408,0), (729078215,16049552292908,1), (733811400,27625409456731,0), 
  (734832000,30576223033981,1), (736873200,36477850188481,0), (739851215,41617981766033,1), (746965800,47334517346356,0), (749490215,35562996916658,0), (759696215,45319719228533,1), 
  (762388200,306586983481,1), (764799215,22712679725408,0), (780108215,9862362534158,1), (782686800,40671389913856,0), (818407800,34008262481356,0), (818521200,52659731095981,0), 
  (820562400,3590556932356,1), (828613800,8545596935731,1), (831138215,3675172775408,1), (840861000,43955359862731,0), (861756215,32945339711033,0), (864448200,20533938117856,0), 
  (865468800,23484751695106,0), (866859215,10338300207908,1), (872613000,44140446735856,0), (877065215,20095022519783,0), (884860200,24579408344731,1), (886901400,30481035499231,1), 
  (892374215,7244705328533,1), (897477215,39608467143533,1), (901189800,16821624262606,1), (923559215,52326579425408,1), (928095215,13907832761033,1), (930787200,47424416684731,1), 
  (931807800,50375230261981,0), (954177215,26625945042908,0), (957322800,14203967056981,0), (958343400,17154780634231,0), (958713215,43177999696658,0), (968436000,28011447792106,0), 
  (974022215,30327682505408,1), (979125215,7720643002283,1), (991909800,40909358750731,1), (994434215,49841127129158,1), (1000188000,28196534665231,0), (1002229200,34098161819731,1), 
  (1009743215,36990809937908,0), (1013455800,11586309851356,1), (1014846215,14383770434783,1), (1024569000,25393790586481,0), (1025703000,46996072778356,0), (1039878000,14685192927106,1), 
  (1060290000,18730663153981,1), (1071546215,1401248334158,1), (1071630000,14870279800231,0), (1076082215,17953302987908,1), (1081185215,50317064802908,1), (1084897800,53230856304481,0), 
  (1096494215,37466747611658,0), (1097145000,33669817913356,0), (1104175800,35674044339481,1), (1106217000,41575671493981,0), (1106330400,5256338790481,0), (1111803215,24616430420408,1), 
  (1119484800,24965446680106,1), (1137885215,37334542702283,0), (1140010200,47662385521606,1), (1142051400,53564012676106,1), (1142421215,53886597356033,0), (1152257400,28101347130481,1), 
  (1157730215,41036280164783,1), (1165525200,11491122316606,0), (1173039215,28185962973533,1), (1175617800,22347789474481,0), (1178142215,5578923470408,0), (1178793000,49851698820856,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (79402268570625, 69145825196164, [
  (340200,67289668268539,0), (1050215,32004643855952,1), (3402000,50584255919914,1), (4452215,73252575580952,0), (5103000,41303471281789,0), (5443200,39447314354164,1), 
  (6153215,14474272872827,1), (6804000,32022686643664,1), (7854215,35098238735327,0), (9185400,19029588150289,1), (10206000,13461117367414,0), (11256215,76346170460327,0), 
  (11907000,4180332729289,0), (12587400,468018874039,1), (12957215,17567867752202,0), (14658215,38191833614702,0), (15309000,65021032023664,1), (15989400,61308718168414,1), 
  (16669800,57596404313164,0), (17690400,52027933530289,1), (18060215,37496769077,0), (18370800,48315619675039,0), (18711000,46459462747414,0), (19761215,20661462631577,1), 
  (20071800,39034835036914,1), (21462215,41285428494077,0), (23163215,61909394356577,1), (23473800,20473265760664,0), (24864215,3131091648452,0), (25174800,11192481122539,0), 
  (26875800,1911696484414,0), (27556200,77601651199789,0), (27896400,75745494272164,0), (28576800,72033180416914,0), (29967215,65002989235952,0), (31668215,6224686527827,0), 
  (31978800,53471611140664,0), (32659200,49759297285414,0), (33369215,26848652390327,1), (33679800,44190826502539,0), (34360200,40478512647289,1), (35070215,47472618252827,0), 
  (36771215,68096584115327,0), (37762200,21916943371039,1), (38472215,9318281407202,0), (40824000,5211531022414,0), (41164200,3355374094789,0), (43575215,71190178994702,1), 
  (45276215,12411876286577,1), (45927000,56771445678664,0), (46267200,54915288751039,0), (46977215,33035842149077,0), (47628000,47490661040539,1), (48678215,53659808011577,0), 
  (49329000,38209876402414,0), (51030000,28929091764289,1), (52080215,15505471165952,1), (53781215,36129437028452,0), (54432000,10367522488039,0), (55112400,6655208632789,1), 
  (57183215,77377368753452,0), (57834000,71208221782414,1), (58884215,18599066045327,0), (60215400,58215123289039,0), (60585215,39223031907827,0), (60895800,54502809433789,0), 
  (62286215,59846997770327,1), (62596800,45222024795664,0), (63617400,39653554012789,0), (64297800,35941240157539,1), (65318400,30372769374664,1), (65688215,21692660924702,0), 
  (65998800,26660455519414,0), (67389215,42316626787202,0), (67699800,17379670881289,0), (69090215,62940592649702,1), (69400800,8098886243164,1), (70791215,4162289941577,0), 
  (71101800,78220370175664,1), (72492215,24786255804077,1), (73483200,65227271682289,1), (74193215,45410221666577,1), (74503800,59658800899414,1), (75184200,55946487044164,1), 
  (75894215,66034187529077,0), (76204800,50378016261289,1), (76885200,46665702406039,1), (78586200,37384917767914,0), (79296215,27879850683452,0), (80287200,28104133129789,1), 
  (80997215,48503816545952,0), (81988200,18823348491664,0), (82698215,69127782408452,0), (83349000,11398720781164,0), (84399215,10349479700327,1), (85390200,261779215414,1), 
  (88792200,61102478509789,0), (89502215,72221377287827,0), (90153000,53677850799289,1), (92904215,34067040442202,0), (93555000,35116281523039,0), (94605215,54691006304702,1), 
  (95256000,25835496884914,0), (95936400,22123183029664,0), (96957000,16554712246789,0), (98007215,16536669459077,0), (98658000,7273927608664,1), (99338400,3561613753414,0), 
  (99708215,37160635321577,0), (100018800,79251568468789,0), (101409215,57784601184077,0), (102060000,68114626903039,0), (103110215,78408567046577,1), (105462000,49553057626789,1), 
  (106512215,40254230200952,0), (107163000,40272272988664,0), (107843400,36559959133414,1), (108213215,60878196063452,0), (108864000,30991488350539,0), (109914215,2099893355327,1), 
  (110224800,23566860640039,0), (111615215,22723859217827,0), (111925800,14286076001914,1), (113626800,5005291363789,0), (116718215,5193488234702,1), (117028800,65845990658164,0), 
  (117709200,62133676802914,1), (118049400,60277519875289,0), (118419215,25817454097202,0), (118729800,56565206020039,0), (120120215,46441419959702,1), (121111200,43572107526664,1), 
  (121821215,67065385822202,0), (122131800,38003636743789,1), (124513200,25010538250414,1), (125223215,28911048976577,1), (126924215,49535014839077,1), (127915200,6448968974164,0), 
  (128625215,70158980701577,1), (129276000,78426609834289,1), (130326215,11380677993452,1), (130977000,69145825196164,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (79402268570625, 67730517480316, [
  (113400,53224994823691,0), (256415,75249454657313,1), (2751215,74493242575688,1), (2915015,33940414885313,0), (3792600,32547559420066,0), (4679015,12552598435313,1), 
  (5103000,50200146497191,1), (5556600,71580324441316,0), (5926415,51875626679813,1), (6060600,60046180570066,0), (6833615,22727088260813,0), (6947015,19083520958438,1), 
  (7060415,15439953656063,0), (7224215,54289394536313,0), (8194415,58406549202938,0), (8328600,8142533149441,1), (8618400,76942555565566,0), (9072000,18920464939066,1), 
  (9525600,40300642883191,1), (9555215,14683741574438,1), (10999800,10533385488316,1), (11483015,32145366004688,1), (11793600,67799264033191,0), (12730415,71468394249188,0), 
  (12894215,30915566558813,0), (14679000,69258218655316,0), (14968800,58655972500816,1), (15989400,7508537161816,1), (16926215,16058672631938,1), (17039615,12415105329563,0), 
  (17090015,54908113512188,1), (17236800,6752325080191,1), (17577000,42638025680941,0), (19101600,59358715041316,1), (19307615,18946027852688,1), (19421015,15302460550313,0), 
  (19534415,11658893247938,1), (19698215,50508334128188,0), (20412000,77011302118441,1), (21802415,18189815771063,0), (23133600,46487832641941,0), (23730215,35651440201313,0), 
  (23843615,32007872898938,1), (23927400,24351442616191,0), (25091015,71330901143438,0), (27102600,15208151083816,0), (27606600,3674007212566,0), (28917000,21326594289691,1), 
  (29988000,16667105705941,1), (30307415,62531342375438,0), (31668215,18808534746938,1), (31832015,57657975627188,0), (32256000,44165726855941,0), (32886000,69449181302191,1), 
  (33339600,11427090675691,1), (35267400,3040011224941,1), (35607600,38925711825691,0), (35977415,39157514397938,0), (36368015,70719820673438,0), (37875600,66424332975691,1), 
  (38493000,40384666447816,0), (39803400,58037253524941,1), (40677215,11666531753813,1), (41050800,57281041443316,1), (41647415,15783686420438,1), (42668015,62393849269688,0), 
  (42781415,58750281967313,1), (43172015,10910319672188,0), (43482600,37359818121316,0), (44226000,48137749910941,0), (44730000,36603606039691,1), (45389615,54350502583313,0), 
  (45956615,36132666071438,0), (46070015,32489098769063,0), (46947600,17614280434441,0), (47204015,75455694315938,1), (47287800,53499981035191,1), (47565000,70976882477191,0), 
  (48195000,16858068352816,1), (48451415,35376453989813,0), (48615215,74225894870063,0), (48842015,66938760265313,0), (49472015,2584348268438,0), (49812215,71055914931938,1), 
  (50916600,65736867446941,0), (52731000,71855310652816,0), (52760615,55725433640813,0), (52844400,57349787996191,0), (53184600,13833220026316,0), (53781215,22933327919438,1), 
  (53802000,67195822069066,1), (54008015,15646193314688,0), (54091800,56593575914566,1), (54285215,50852066892563,0), (55419215,14416393868813,1), (55566000,26826318519691,0), 
  (56070000,15292174648441,1), (56553215,57382989415688,0), (56780015,50095854810938,1), (57523415,61500144082313,0), (57771000,35916140510941,1), (57834000,54324939669691,1), 
  (58627800,32188549643941,1), (58791600,64170973742566,0), (59081400,53568727588066,1), (59421600,10052159618191,1), (59451215,78961768512563,1), (59535000,74948905532191,1), 
  (59955215,27478238915063,0), (60812015,35238960884063,0), (62256600,44425436055691,0), (62596800,908868085816,0), (63617400,29163701317441,0), (65318400,49787667179941,1), 
  (66225600,13145754497566,0), (66482015,11865132906563,1), (66759215,47071006484438,0), (67389215,62118863058188,0), (67502615,58475295755813,0), (67729415,51188161151063,0), 
  (68636615,22039622732063,1), (69821015,28096957890938,0), (70421400,32257296196816,0), (71379000,42103330269691,0), (72089015,34627880414063,1), (73647000,69601951419691,0), 
  (74100600,11579860793191,0), (74390400,977614638691,0), (74730600,36863315239441,0), (75348000,10823648711566,1), (76368600,39078481943191,1), (76625015,47689725460313,1), 
  (76998600,64361936389441,1), (77112000,49856413732816,1), (77595215,51806880126938,0), (77905800,27720023707066,0), (78502415,22658341707938,0), (79833600,19332944256316,0), 
  (82441800,3314997436441,0), (82895400,24695175380566,0), (82925015,39363754056563,0), (84172415,78686782301063,1), (84399215,71399647696313,1), (84563015,30846820005938,0), 
  (85697015,73813415552813,1), (87544800,65186895023941,1), (88481615,19633493381438,0), (88708415,12346358776688,0), (89132400,20914114972441,1), (89729015,58956521625938,0), 
  (90863015,22520848602188,1), (91203215,11590146695063,0), (91967400,55287391409941,1), (94265015,72018366672188,1), (94575600,39269444590066,0), (95193000,13229778062191,1), 
  (95285615,39226260950813,0), (95512415,31939126346063,0), (95676215,70788567226313,0), (96533015,78549289195313,1), (96957000,52262543083441,0), (98204400,51506331001816,0), 
  (101719800,78248740070191,0), (101976215,62462595822563,0), (102316415,51531893915438,0), (102480215,10979066225063,0), (103194000,48481482675316,1), (103223615,22383355496438,0), 
  (103614215,53945661771938,0), (103647600,69861660619441,0), (106709400,75223891743691,0), (106986600,13298524615066,0), (107873015,31801633240313,1), (108150215,67007506818188,0), 
  (108780215,2653094821313,1), (109007015,74768228787188,0), (109431000,44700422267191,0), (110955600,61421111627566,1), (112266000,79073698704691,1), (112346015,11597785200938,0), 
  (113223600,9517464206941,1), (113513400,78317486623066,0), (114563615,55037968112063,0), (114677015,51394400809688,0), (115038000,15635907412816,0), (115781400,26413839202441,1), 
  (116235000,47794017146566,1), (117028800,25657627120816,0), (117058415,54281756030438,1), (117595800,32532282408316,1), (118049400,53912460352441,1), (118986215,71743380460688,1), 
  (120120215,35307707436938,0), (121224600,44769168820066,0), (121254215,78274302983813,1), (121842000,18729502292191,1), (122018400,22632778794316,0), (122925600,65393134682566,1), 
  (123459215,51539532421313,1), (125450015,22864581366563,1), (125563415,19221014064188,1), (125727215,58070454944438,1), (125790215,11933879459438,1), (126831600,15704653965691,0), 
  (126924215,54900475006313,1), (127037615,51256907703938,0), (127461600,40988108411941,1), (128079000,14948441884066,1), (128222015,57314242862813,1), (129986015,35926426412813,1), 
  (130800600,63827240978191,0), (130977000,67730517480316,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (126109485376875, 27572984665162, [
  (1530900,108697960972537,1), (18370800,118306302715537,1), (26025300,19493242744912,1), (29087100,55633709982787,0), (42724715,87804617814791,1), (53581500,92538477132037,0), 
  (65688215,59962263900416,1), (70421400,102146818875037,0), (73313100,115261234814662,0), (73853015,16433564185916,0), (82668600,120599202449662,1), (110224800,67534951459912,1), 
  (110594615,72773386224416,0), (124002900,41002825965037,0), (128965415,100943297243666,0), (129986015,32447467090916,1), (146966400,122892102183787,0), (151928915,73100943329291,0), 
  (162275400,51375467619412,0), (166698000,19505374489537,0), (170299715,101270854348541,0), (174892415,45258589414916,0), (179115300,60983809362412,1), (179485115,115355809858166,0), 
  (193263215,73428500434166,1), (197855915,17416235500541,0), (216226715,45586146519791,0), (220819415,115683366963041,0), (239190215,17743792605416,1), (243413100,63276709096537,1), 
  (257561015,45913703624666,1), (280524515,18071349710291,0), (284747400,109789817988787,1), (289340100,100945776157162,0), (324550800,75177950573662,0), (326451515,88496127258416,0), 
  (342921600,39801783247162,1), (363193115,18726463920041,0), (364213715,76340119144166,0), (387177215,48497765229791,0), (402456600,27912673514662,0), (405548015,76667676249041,0), 
  (422528400,96687533793787,1), (426951000,64817440663912,1), (432083615,61308887553791,1), (433104215,118922542777916,1), (450454415,89478798573041,1), (451475015,20982968420291,1), 
  (451615500,124748259111412,0), (456038100,92878165981537,0), (473417915,61636444658666,1), (474438515,119250099882791,1), (474579000,80528049953287,0), (479001600,48657956823412,1), 
  (495841500,58266298566412,1), (496381415,33794090744291,1), (503666100,108588775270912,1), (505197000,63604266201412,0), (514752215,61964001763541,0), (520506000,118197117013912,1), 
  (537715715,34121647849166,1), (542308415,104218868292416,1), (543469500,73976907855787,1), (549593100,20148356954662,1), (574087500,57053124103912,0), (579050015,34449204954041,1), 
  (584803800,120490016748037,0), (613890900,22441256688787,1), (624977015,104873982502166,0), (638755115,62946673078166,1), (639775715,120560328302291,1), (642978000,50501982006412,0), 
  (647940515,77031628587791,1), (665941500,6281772848287,1), (670364100,100521165095287,1), (682781400,15890114591287,0), (685702715,64875620473541,1), (687204000,110129506838287,0), 
  (695028600,34342498165912,1), (702513000,38612872273912,0), (707645615,105529096711916,1), (726016415,7589522354291,1), (748979915,105856653816791,0), (750000515,37360823664041,0), 
  (756094500,103578364740787,1), (763919100,27791356068412,0), (771943415,78014299902416,1), (772964015,9518469749666,1), (794906915,50171945988041,0), (805253400,74304464960662,1), 
  (808145100,87418880900287,0), (817870415,22329592073666,1), (831108600,43198671742162,0), (832809600,21240213970912,0), (847948500,52807013485162,1), (854612015,78669414112166,0), 
  (859204715,22657149178541,0), (874143900,67753322863162,1), (877035600,80867738802787,0), (882168215,120924280641041,1), (886391100,86205706437787,0), (900539015,22984706283416,1), 
  (905131715,93081926726666,0), (923502515,121251837745916,1), (924663600,96578348092162,0), (938301215,10828698169166,1), (943034400,61202180765662,1), (950688900,88498606171912,0), 
  (955281600,79654564340287,0), (961264715,109095829631666,0), (965997900,16981971607537,1), (967528800,98106947914912,1), (982837800,26590313350537,0), (1005801300,108479589569287,1), 
  (1006171115,121906951955666,0), (1029134615,94064598041291,1), (1030155215,25568767888541,0), (1034888400,10430829510037,1), (1051728300,20039171253037,1), (1065876215,24294934702916,1), 
  (1070468915,94392155146166,1), (1093062600,66552280145287,1), (1093432415,66549801231791,1), (1094453015,124163456455916,0), (1108201500,98119079659537,0), (1111433400,31176112818787,1), 
  (1116395915,38707447317416,1), (1128273300,40784454561787,1), (1176101015,67204915441541,1), (1180693715,11192650507916,1), (1186447500,96905905197037,0), (1199064515,39362561527166,1), 
  (1206179100,119628662879662,1), (1222028015,11520207612791,1), (1238498100,80746421356537,1), (1245982500,85016795464537,0), (1255197515,55376464432166,1), (1255338000,90354763099537,1), 
  (1259790215,125473684875416,0), (1268946000,40796586306412,1), (1275069600,113077520782162,1), (1282753715,97631330961041,1), (1299564000,23872802554537,1), (1300103915,68187586756166,1), 
  (1301124515,125801241980291,0), (1324088015,97958888065916,1), (1327660115,110442453285041,0), (1331883000,111100046408287,0), (1348722900,120708388151287,1), (1350623615,82600099370666,0), 
  (1366923600,62306169526537,1), (1373587115,54757745456291,1), (1386995400,4971544428787,1), (1388526300,86096520736162,1), (1391418000,99210936675787,0), (1391957915,82927656475541,1), 
  (1399242600,23423928003412,1), (1400773500,104548904310787,0), (1411489800,41876311578037,0), (1416082500,33032269746412,0), (1417613400,114157246053787,0), (1420505100,1162176616537,0), 
  (1451663015,111425124599666,0), (1456255715,55412859666041,1), (1460308500,92659794578287,0), (1468133100,16872785905912,1), (1469664000,97997762213287,0), (1479219215,27570505751666,0), 
  (1486503900,107606103956287,1), (1497590015,55740416770916,1), (1498751100,126058487530912,0), (1512359100,76500310737787,0), (1520553515,27898062856541,1), (1538554500,91446620115787,1), 
  (1543517015,55708942166,0), (1558315715,15742054742291,0), (1575665915,112407795914291,1), (1576686515,43911965761541,0), (1578357900,56834752700662,1), (1599650015,16069611847166,0), 
  (1604242715,86166832290416,0), (1630408500,40675268860162,0), (1636532100,112956203335912,0), (1645577015,86494389395291,0), (1649149115,98977954614416,1), (1651671000,18413517473287,0), 
  (1659495600,68735994177787,1), (1661026500,23751485108287,0), (1662927215,57050645190416,0), (1672112615,71135600700041,0), (1674634500,100302793692037,1), (1685890715,29208291276041,0), 
  (1703721600,2254033632787,0), (1705422600,106405061238412,1), (1708854215,1365937361666,0), (1717669800,124857444813037,0), (1720561500,11862375375787,1), (1728386100,62184852080287,0), 
  (1750188515,1693494466541,0), (1768189500,27572984665162,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (126109485376875, 87125690949229, [
  (14147915,8954508127622,0), (17860500,93494856877354,0), (38642315,111916624759997,1), (40824000,101683784499229,0), (44765915,106129782573872,1), (45927000,103503546192979,1), 
  (63787500,109872712121104,1), (68890500,111692473814854,0), (76914815,44221489752497,0), (110224800,50766852308104,0), (114817500,1960843681729,1), (137781000,10149771303604,1), 
  (153459815,34940705114372,0), (174522600,124139643800104,1), (178605000,24707864853604,0), (191732315,93355055483747,1), (199386815,54594131406872,0), (201568500,32896792475479,0), 
  (205510415,48807289220747,0), (224532000,41085720097354,0), (229635000,42905481791104,0), (237659315,113008481776247,0), (243413100,22596941288854,0), (247495500,49274647719229,1), 
  (268277315,84074270845622,1), (282055415,39526504582622,0), (289709915,765580505747,0), (293422500,65652502962979,1), (298525500,67472264656729,0), (314204315,103727697138122,0), 
  (335267100,55352651776354,1), (344822315,74793486207497,1), (345502715,32114008616747,1), (350945915,69006644021372,1), (352476815,36032562130622,0), (358230600,63541579398229,1), 
  (367416000,92039047522354,0), (372008700,43233038895979,1), (384625715,100233754686122,1), (398403815,55685988423122,1), (404157600,79919434641979,1), (417935700,59610894139729,0), 
  (422047715,22833223978622,1), (422898215,32538619678622,0), (430552715,119887180978622,0), (435796200,65980060067854,0), (436306500,116605830387979,1), (436676315,114100338792497,1), 
  (442799915,108313496606372,1), (452665715,120008498424872,0), (463862700,75988749383479,1), (474948815,46405203784997,1), (486826200,84177677005354,1), (499443215,23257835040497,0), 
  (504686700,90546842933479,1), (513221315,104819554154372,0), (529210715,110727713786747,1), (530741615,77753631895997,0), (532753200,100555532249104,0), (537715715,81672185409872,0), 
  (539246615,48698103519122,1), (545370215,42911261332997,0), (550613700,106924698177229,1), (564902100,11132442618229,0), (567483215,43032578779247,1), (577519115,107112453888497,0), 
  (595889915,89751927330122,0), (596540700,123302553420979,1), (597420815,56777845439372,1), (601643700,125122315114729,0), (613410215,62686005071747,1), (615421800,104813774612479,1), 
  (615791615,39417318880997,0), (619504200,5381995665979,1), (624607200,7201757359729,0), (638385300,113002702234354,1), (645559115,777712250372,1), (647570700,15390684981604,0), 
  (651682715,121100355441122,1), (652533215,4696265764247,0), (661348800,121191629856229,1), (666311315,86257984878122,1), (673965815,47497060801247,1), (684312300,3271072101229,0), 
  (689955215,53405220433622,1), (690805715,63110616133622,1), (692336615,30136534242872,0), (698460215,24349692056747,0), (706114715,111698253356747,1), (707275800,11459999723104,0), 
  (728227715,111819570802997,0), (735201815,115738124316872,1), (753202800,27837854966854,0), (757285200,54515561397229,1), (776166300,36026782588729,0), (776536115,108204310904747,1), 
  (804772715,102538786164872,1), (806303615,69564704274122,1), (813277715,73483257787997,1), (822093300,52404637832479,1), (845056800,60593565454354,0), (845426615,11574964966622,0), 
  (850699715,122192212457372,0), (853081115,98923526266622,0), (883699115,69989315335997,1), (888972215,54497077449872,0), (890983800,76971420698104,0), (895946315,58415630963747,1), 
  (905131715,112790110372997,1), (913466615,31349708705372,1), (913947300,85160348319979,0), (921971615,2294180328497,1), (928095215,122616823519247,0), (936910800,93349275941854,0), 
  (941503500,44543267315479,1), (960244115,60708530697872,0), (965517215,45216292811747,0), (967048115,12242210920997,0), (967898615,21947606620997,0), (973171715,6455368734872,1), 
  (974022215,16160764434872,1), (981676715,103509325734872,0), (997666115,109417485367247,1), (1012294715,74575114804247,1), (1013825615,41601032913497,1), (1028254500,75479216109229,0), 
  (1042062215,35935508173622,0), (1042912715,45640903873622,1), (1051218000,83668143731104,1), (1056690815,1093137610622,0), (1070099100,65179364922604,0), (1074211115,100136700729122,0), 
  (1082716115,71081172352247,0), (1096494215,26533406089247,1), (1097145000,100045998974854,1), (1102248000,101865760668604,1), (1112483615,32441565721622,0), (1116026100,81557220166354,0), 
  (1120988615,3386037344747,1), (1125211500,110054688290479,0), (1128643115,90734598644747,0), (1134766715,84947756458622,1), (1138989600,89746147788229,0), (1143072000,116423854218604,1), 
  (1158410615,52094992014122,1), (1159261115,61800387714122,1), (1171138500,323058157354,0), (1188999000,6692224085479,1), (1194102000,8511985779229,0), (1205188115,81453814006622,0), 
  (1207880100,114312930653854,0), (1211962500,14881151707354,0), (1239518700,100373556079729,0), (1243460615,13758678999122,0), (1262992500,33078768644854,0), (1267585200,110382245395354,1), 
  (1279351715,95441715559247,1), (1285956000,41267696266729,1), (1289387615,33412105291622,0), (1299734100,20959155764479,1), (1322697600,29148083386354,1), (1331372700,7019781190354,0), 
  (1336475700,8839542884104,1), (1342118615,4599211807247,0), (1346030915,74465929102622,0), (1354336200,15208708812229,0), (1359439200,17028470505979,1), (1365932615,24131320653497,1), 
  (1382402700,25217398127854,1), (1388045615,24252638099747,0), (1391957915,94119355395122,1), (1400263200,31586564055979,0), (1405366200,33406325749729,1), (1428329700,41595253371604,0), 
  (1442107800,21286712869354,1), (1442477615,14850536015372,0), (1460848415,123599494833872,0), (1464590615,14971853461622,0), (1480750115,73264886384747,1), (1488034800,37664568113104,0), 
  (1492117200,64342274543479,0), (1506405600,94659504361354,1), (1506775415,17143435749497,1), (1510517615,34625279754122,1), (1520183700,74350963859104,1), (1538044200,80720129787229,1), 
  (1543147200,82539891480979,1), (1556925300,62231350978729,1), (1561007700,88909057409104,1), (1566110700,90728819102854,1), (1579888800,70420278600604,0), (1589074200,98917746724729,0), 
  (1625815800,86798133844354,1), (1648779300,94987061466229,0), (1663607615,16063710477872,0), (1667519915,85930427773247,1), (1717669800,119553844331854,1), (1728755915,28062005911997,0), 
  (1730286815,121197409398122,1), (1768189500,87125690949229,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (126109485376875, 88264955153267, [
  (15309000,64790029303892,1), (19761215,34952790198181,0), (22963500,116107309067642,1), (27926015,71493605008681,0), (30618000,41315103454517,0), (38272500,92632383218267,1), 
  (45927000,17840177605142,1), (50889515,79682532630556,1), (68890500,45682531519517,1), (73853015,87871460252431,0), (78445715,13843554550681,1), (90153000,20084550360767,1), 
  (113116500,47926904275142,1), (162134915,10058450227681,0), (166698000,28819406490767,0), (207041315,84923446308556,1), (229635000,114469523543267,1), (231025415,34625233093306,0), 
  (239190215,71166047903806,0), (252598500,16202392080767,1), (252968315,101301301552306,1), (262153715,79354975525681,1), (275931815,109490229174181,0), (276952415,51003088337056,0), 
  (283216500,95362025758892,1), (290871000,20569820145767,1), (306180000,123204379673267,1), (308080715,95732830769431,1), (313834500,48412174060142,0), (322879415,67380943580806,0), 
  (331044215,103921758391306,0), (344822315,7947526662931,0), (345842915,75569871202681,1), (359761500,104096881888892,0), (367416000,29304676275767,1), (375070500,80621956039517,1), 
  (390379500,57147030190142,0), (398034000,108464309953892,0), (399934715,2379055880056,0), (404527415,54460635555181,1), (422898215,10567983501931,0), (436676315,40703237150431,1), 
  (459639815,48892164772306,0), (473417915,79027418420806,0), (483623915,124703436933931,0), (496381415,87216346042681,1), (519344915,95405273664556,0), (542308415,103594201286431,0), 
  (565271915,111783128908306,1), (579050015,15808897179931,1), (589396500,4191964902017,0), (603004500,53386189356392,0), (604705500,106826524429517,1), (612360000,32034318816392,0), 
  (624977015,32186752423681,1), (627669000,8559392967017,1), (635323500,59876672730767,0), (643347815,114403585747306,0), (650632500,36401746881392,1), (657125915,18429354018931,0), 
  (658287000,87719026645142,0), (664240500,85595971335767,0), (665941500,12926821032017,1), (680089415,26618281640806,1), (681250500,115561380559517,0), (688905000,40769174946392,1), 
  (693867515,56753535289306,1), (696559500,92086454710142,1), (703052915,34807209262681,1), (704214000,17294249097017,0), (711868500,68611528860767,1), (716831015,64942462911181,1), 
  (726016415,42996136884556,0), (734832000,96453882775142,1), (754593215,44779503344431,1), (762758015,81320318154931,0), (777556715,52968430966306,0), (785721515,89509245776806,0), 
  (823483715,69346286210056,1), (854612015,114076028642431,1), (869410715,85724141453806,0), (905131715,56425978184431,1), (915337715,102101996697556,0), (932148000,116167967790767,0), 
  (938301215,110290924319431,1), (939802500,41375762177642,1), (951058715,72803833428181,0), (955111500,17900836328267,0), (956812500,71341171401392,0), (964467000,122658451165142,0), 
  (965857415,44451946239556,1), (970420500,120535395855767,0), (974022215,80992761050056,1), (979776000,99183525315767,1), (987430500,24391319702642,1), (993384000,22268264393267,0), 
  (1002739500,916393853267,0), (1010394000,52233673617017,1), (1015356515,45289036618681,0), (1018048500,103550953380767,0), (1019949215,97370616293806,1), (1024002000,101427898071392,0), 
  (1025703000,28758747767642,1), (1033357500,80076027531392,0), (1041012000,5283821918267,0), (1042912715,105559543915681,1), (1057711415,77207656727056,1), (1079284500,9651249983267,1), 
  (1079654315,17774239809181,1), (1080674915,85396584348931,1), (1109902500,88810883661392,0), (1126601915,101774439592681,1), (1134766715,12205769026306,1), (1140520500,41861031962642,1), 
  (1148544815,42341022674806,1), (1184746500,44105404718267,0), (1200055500,20630478868892,0), (1203657215,36772551891931,1), (1218455915,8420664703306,0), (1238328000,24997906933892,0), 
  (1240398815,75096733162306,0), (1245982500,76315186697642,0), (1253637000,1522981084517,0), (1261291500,52840260848267,1), (1263362315,83285660784181,1), (1264382915,24798519947056,0), 
  (1270647000,31488390308267,0), (1272547715,61339334757556,0), (1276600500,29365334998892,1), (1277140415,113420914432681,1), (1278301500,82805670072017,1), (1285956000,8013464458892,0), 
  (1287346415,32987447568931,1), (1301265000,110648023986392,0), (1309289315,99663516027931,0), (1322527500,85050042827642,1), (1323067415,3689284299556,1), (1331883000,63698172287642,1), 
  (1337836500,61575116978267,1), (1339537500,115015452051392,1), (1341438215,85906117623181,1), (1347192000,40223246438267,0), (1354846500,91540526202017,1), (1368994415,20067139543306,1), 
  (1377810000,119382880116392,1), (1391957915,28256067165181,0), (1416082500,123750308181392,0), (1423737000,48958102568267,1), (1431391500,100275382332017,1), (1437884915,44633922408931,1), 
  (1439046000,25483176718892,0), (1470033815,30876524004181,0), (1506775415,69200705274556,1), (1512388715,62795144112556,0), (1515591000,34218032848892,0), (1520553515,99335958923056,0), 
  (1529738915,77389632896431,1), (1535352215,70984071734431,0), (1543517015,107524886544931,1), (1552702415,85578560518306,1), (1558315715,79172999356306,0), (1559817000,36462405604517,1), 
  (1566480515,115713814166806,1), (1575126000,12987479755142,1), (1582780500,64304759518892,1), (1589444015,123902741788681,0), (1598089500,40829833669517,0), (1612407515,5982184033681,1), 
  (1613398500,17354907820142,0), (1621053000,68672187583892,0), (1653372000,75162670958267,0), (1658334515,22360039277431,1), (1666980000,124356895412642,0), (1673133215,120117637465681,1), 
  (1676335500,103005024872642,0), (1681298015,30548966899306,0), (1696096715,2197079710681,0), (1719060215,10386007332556,0), (1727225015,46926822143056,1), (1737571500,9105321475142,0), 
  (1742023715,18574934954431,0), (1745226000,60422601238892,1), (1750188515,55115749764931,0), (1752880500,111739881002642,1), (1760535000,36947675389517,1), (1768189500,88264955153267,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (2143861251406875, 2074153209628301, [
  (30618000,422173544042051,0), (76545000,88065297069551,0), (79976615,637385500723918,0), (91854000,1405936715683301,0), (141212615,2103749473547668,1), (171830615,693070208552668,1), 
  (179285400,1262187673621676,1), (222180215,231299612891293,1), (233066615,15572929969543,1), (240521400,102089593856051,1), (248375615,1454094548878918,0), (263684615,748754916381418,0), 
  (268107215,259141966805668,0), (324920615,71257637798293,0), (329343215,1725505939629418,0), (359961215,314826674634418,1), (386156615,1537621610622043,0), (392280215,1684258007904418,1), 
  (396702815,1194645058328668,1), (514382400,1762318845787301,0), (545000400,110339180201051,1), (549792815,572832487574293,0), (590927400,1920092184635426,1), (606606215,384948158566918,1), 
  (624977015,824857350414043,0), (627669000,366488836213301,1), (636854400,1585983937662926,0), (637224215,1118130144978793,1), (652163400,759994104869801,1), (667472400,2077865523483551,1), 
  (669173400,556848041124176,1), (725646600,1940509910839301,1), (733500815,684201903231793,0), (734832000,1016143760882051,0), (745718400,714621379972301,1), (747449015,1613724044654668,1), 
  (750141000,190153928088926,1), (756264600,288530245253051,0), (762758015,908384412157168,1), (794736815,6704624648668,1), (813078000,1796760868777676,0), (837572400,46404886027301,0), 
  (854612015,964069119985918,1), (868190400,538286471847926,0), (869921015,258729487488418,1), (872982815,1403978311833043,0), (909354600,604076922949301,0), (934218815,726481033249918,1), 
  (935550000,1620425960653301,0), (1026072815,782165741078668,1), (1068938015,1808620522055293,1), (1117926815,837850448907418,0), (1126742400,880644305165426,0), (1136297615,1277759640754543,0), 
  (1142051400,54654472372301,1), (1148544815,1571032435319293,1), (1157360400,1372525890986051,1), (1166915615,2010941627166418,0), (1179162815,160353170324293,0), (1187978400,1864407476806676,0), 
  (1197533615,600262362171418,1), (1224720000,310804128384551,0), (1228151615,1333444348583293,0), (1249214400,704309397041051,0), (1264523400,2022180815654801,0), (1270647000,2120557132818926,1), 
  (1279832400,1196190982861676,1), (1293810215,166334120424418,0), (1295141400,370201150068551,1), (1312151400,167055086322926,1), (1324428215,899516106836293,1), (1331883000,960459053053301,0), 
  (1350623615,2122311042823918,1), (1353315600,232845537424301,1), (1368624600,1550716956038051,0), (1377810000,626350806080801,0), (1383933600,724727123244926,1), (1385664215,222018828253168,0), 
  (1388696400,324828425171051,0), (1399242600,2042598541858676,0), (1419314400,816710010991676,0), (1423737000,292242559108301,1), (1434623400,2134581429605426,0), (1446900215,1688382801076918,0), 
  (1451293200,1806866612050301,0), (1460478600,882500462093051,1), (1469664000,2101995563542676,0), (1471365000,580978081183301,1), (1486674000,1898849499797051,0), (1512529200,646768532284676,0), 
  (1517292000,246869834210801,0), (1526477400,1466364935660426,1), (1534331615,89819207074543,1), (1547910000,738751420031426,1), (1552332600,214283968148051,0), (1573765200,1630531703925926,0), 
  (1586382215,264297958271293,1), (1678236215,319982666100043,1), (1682658815,1974230967931168,0), (1727225015,1493073844359043,0), (1800708215,1108849360340668,0), (1819079015,1548758552187793,1), 
  (1835748815,1352418397176793,0), (1892562215,1164534068169418,1), (1896984815,674921118593668,1), (1909202400,111370378494176,0), (1913625000,1730764178017676,1), (1927602815,1408103105005543,0), 
  (1928934000,904774345224551,0), (1955129400,1921123382928551,1), (1959552000,1396655931045176,1), (1972169015,926945981433418,1), (1974861000,570666098252051,0), (1976562000,1193509867299551,0), 
  (1980984600,669042415416176,0), (1984416215,1220218775998168,0), (1990539815,1366855173280543,1), (1996293600,1986913834029926,1), (2002417200,2085290151194051,0), (2007180000,1685391453120176,1), 
  (2020788000,236557851279551,1), (2026911600,334934168443676,1), (2033405015,249448702850293,0), (2036097000,1554429269893301,0), (2042220600,1652805587057426,1), (2048344200,1751181904221551,1), 
  (2051775815,689357894697418,0), (2062292400,426917056190426,0), (2076270215,1275903483826918,0), (2083725000,1843164791968301,1), (2097702815,717200248611793,1), (2099034000,1017174959175176,1), 
  (2111310815,1519472520663043,0), (2113011815,11860616114293,1), (2114343000,191185126382051,0), (2124889200,1908955243069676,1), (2128320815,1450382235023668,1), (2129652000,1509056544995801,0), 
  (2143629815,745042602526168,1), (2155507200,256975577483426,1), (2158938815,39702970028668,1), (2160270000,2000938130816426,0), (2195310600,1968352264753676,0), (2220174815,1506066942852418,1), 
  (2304204215,778865906540668,0), (2342646815,151072385686168,0), (2365440215,101368627957543,0), (2373264815,884254372098043,1), (2391635615,1324163563945168,0), (2403882815,1617436358509918,0), 
  (2422253615,2057345550357043,1), (2434500815,206757093514918,0), (2483489615,1379848271773918,0), (2514107615,2113030258185793,1), (2518530215,1623417308610043,0), (2549148215,212738043615043,0), 
  (2579766215,945920030026918,1), (2593344600,1931229126201176,1), (2599468200,2029605443365301,0), (2610384215,1679102016438793,1), (2623962600,279249460614926,1), (2639271600,1597120879228676,1), 
  (2645395200,1695497196392801,1), (2669889600,2089002465049301,0), (2671620215,1001604737855668,0), (2673321215,1637854084713793,0), (2685198600,1263012632256176,1), (2715816600,1754894218076801,0), 
  (2726703000,1453371837167051,0), (2734557215,960356806130668,0), (2746434600,102914552490551,1), (2757321000,1945253422987676,1), (2767867200,1519162288268426,0), (2772630000,1119263590194551,1), 
  (2820287615,869405116677043,0), (2826411215,1016041513959418,1), (2841350400,555816842831051,0), (2857029215,1749223500371293,0), (2871968400,1047698428651676,0), (2876760815,554270918298043,1), 
  (2890339200,1342827380144051,0), (2902586400,1539580014472301,1), (2917895400,713590181679176,1), (2921327015,73113794725918,1), (2953305815,1315295258624293,0), (2964192215,1099568575702543,0), 
  (2968614815,609955626126793,0), (2994810215,1832750562114418,1), (3013181015,128798502554668,0), (3056046215,1155253283531293,0), (3075777815,2104161952864918,1), (3086664215,1888435269943168,1), 
  (3178518215,1944119977771918,0), (3182940815,1454507028196168,0), (3184641815,2090756375054293,0), (3209136215,533440712776918,0), (3258125015,1706531891035918,1), (3276495815,2579831476168,1), 
  (3288373200,1305704241591551,1), (3334300200,971595994619051,0), (3337731815,1468943804299918,0), (3368349815,58264539304918,1), (3417338615,1231355717563918,0), (3438401400,500132135002301,1), 
  (3441463200,1621250919287801,1), (3478574615,553858438980793,1), (3484328400,166023888029801,0), (3503069015,1140404028110293,0), (3513615215,797427475816918,0), (3514946400,657905473850426,1), 
  (3530255400,1975776892464176,1), (3536379000,2074153209628301,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (2143861251406875, 1, [
  (321858815,544872734719268,1), (327642215,566321659216268,0), (358260215,1058203245036893,0), (358600415,1563902887985393,0), (361662215,1827477171708143,1), (367785815,210764487746768,1), 
  (370507415,2112500379927893,0), (389218415,2055784473806018,0), (407589215,1493368924735643,0), (410651015,1756943208458393,0), (425960015,930953375665268,1), (434805215,1215976583885018,0), 
  (435145415,1721676226833518,0), (447052415,126412467369143,1), (450114215,389986751091893,1), (456578015,1422834961485893,0), (465423215,1707858169705643,1), (468825215,333270844970018,0), 
  (471887015,596845128692768,1), (477670415,618294053189768,1), (480732215,881868336912518,0), (481072415,1387567979861018,0), (490257815,34429579622393,0), (492979415,1936165471803518,1), 
  (496381415,561578147067893,1), (511350215,1373749922733143,0), (511690415,1879449565681643,1), (514752215,2143023849404393,1), (560679215,1808915602431893,1), (584833415,1267948977858518,1), 
  (606606215,1474807355459393,0), (612729815,2001955922904893,1), (624977015,912391806389018,0), (967558415,2056815672099143,0), (970960415,682228347363518,0), (986269415,2000099765977268,1), 
  (1001578415,1174109933184143,1), (1010763815,1964832784352393,0), (1013485415,1722707425126643,0), (1023011015,875268667836518,0), (1032196415,1665991519004768,0), (1050567215,1103575969934393,1), 
  (1053629015,1367150253657143,1), (1056690815,1630724537379893,1), (1065876215,277586137141268,1), (1068938015,541160420864018,0), (1077783215,826183629083768,1), (1093432415,505893439239143,0), 
  (1096494215,769467722961893,0), (1099556015,1033042006684643,1), (1108401215,1318065214904393,1), (1108741415,1823764857852893,1), (1111803215,2087339141575643,1), (1114865015,207052173891518,1), 
  (1120648415,228501098388518,0), (1123710215,492075382111268,1), (1124050415,997775025059768,1), (1139359415,171785192266643,0), (1145483015,698933759712143,0), (1157730215,1753230894603143,1), 
  (1163853815,136518210641768,0), (1173039215,927241061810018,1), (1176101015,1190815345532768,1), (2673321215,1446965001545018,0), (2685568415,357400885029143,1), (2691692015,884549452474643,1), 
  (2700537215,1169572660694393,1), (2703939215,1938846587365643,0), (2710062815,322133903404268,0), (2716186415,849282470849768,0), (2722310015,1376431038295268,0), (2746804415,1341164056670393,0), 
  (2749866215,1604738340393143,0), (2762113415,515174223877268,1), (2765175215,778748507600018,1), (2771298815,1305897075045518,1), (2774020415,1063771715819768,0), (2823009215,993237752570018,1), 
  (2832534815,145798995279893,1), (2835256415,2047534887461018,1), (2875400015,1691977715991518,0), (3261186815,600557442548018,0), (3263908415,358432083322268,1), (3282619415,301716177200393,0), 
  (3300990215,1883161879536893,0), (3307113815,266449195575518,1), (3319361015,1320746330466518,1), (3328546415,2111469181634768,1), (3334670015,494756497673393,0), (3340453415,516205422170393,1), 
  (3349979015,1812627916287143,0), (3358824215,2097651124506893,0), (3359164415,459489516048518,0), (3365288015,986638083494018,0), (3374133215,1271661291713768,1), (3374473415,1777360934662268,0), 
  (3383658815,424222534423643,0), (3404751215,1763542877534393,1), (3408153215,388955552798768,1), (3414276815,916104120244268,1), (3423462215,1706826971412518,0), (3426524015,1970401255135268,0), 
  (3432307415,1991850179632268,0), (3435369215,111563211948143,0), (3462925415,339870514046018,1), (3518378015,1302184761190268,1), (3536379000,1,1)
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

private lemma rowChunk_0 : checkRows orbitTable [825099, 828879, 830769, 833499, 834549, 836439, 838329, 840219, 847779, 848724, 852504, 853449, 855339, 856179, 871299, 874239, 875079, 887469, 1006539, 1007379, 1013154, 1018824, 1020714, 1024494, 1027329, 1029219, 1031004, 1033944, 1036674, 1036779, 1038669, 1041399] [
  [(0,0,0),(0,0,1),(1,0,2),(2,0,15),(3,0,54),(14,0,58),(4,0,97),(12,0,85),(16,0,103),(11,0,115),(5,0,132),(6,0,138),(7,0,112),(8,0,116),(17,0,109),(18,0,82),(9,0,121),(10,0,110),(13,0,47),(15,0,90),(19,0,166),(20,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,9),(3,35,24),(14,22,95),(4,129,82),(12,94,22),(16,105,10),(11,40,157),(5,180,121),(6,175,104),(7,150,61),(8,33,157),(17,38,159),(18,34,130),(9,119,46),(10,53,194),(13,153,8),(15,106,200),(19,177,117),(20,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,17),(3,20,41),(14,32,109),(4,38,150),(12,63,158),(16,153,62),(11,62,181),(5,169,111),(6,157,89),(7,25,141),(8,55,174),(17,175,69),(18,148,50),(9,171,117),(10,192,124),(13,133,181),(15,149,50),(19,32,203),(20,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,9),(3,66,24),(14,46,133),(4,9,125),(12,16,106),(16,140,46),(11,13,141),(5,192,141),(6,68,14),(7,135,50),(8,87,200),(17,4,120),(18,52,158),(9,30,181),(10,4,147),(13,44,101),(15,71,202),(19,41,209),(20,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,11),(3,57,11),(14,50,141),(4,10,130),(12,162,89),(16,63,168),(11,103,21),(5,138,93),(6,111,55),(7,169,91),(8,98,6),(17,6,122),(18,1,87),(9,90,40),(10,50,11),(13,78,141),(15,33,164),(19,1,170),(20,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,19),(3,39,28),(14,60,16),(4,79,44),(12,124,59),(16,114,24),(11,112,46),(5,127,84),(6,87,40),(7,48,161),(8,119,27),(17,138,27),(18,108,21),(9,149,106),(10,182,140),(13,54,119),(15,77,11),(19,85,25),(20,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,5),(3,25,47),(14,70,35),(4,145,111),(12,90,26),(16,166,73),(11,128,69),(5,117,73),(6,61,26),(7,123,43),(8,137,48),(17,42,168),(18,36,137),(9,4,169),(10,109,72),(13,31,89),(15,133,66),(19,179,127),(20,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,13),(3,8,67),(14,81,49),(4,51,26),(12,57,163),(16,19,127),(11,146,91),(5,101,64),(6,41,9),(7,198,118),(8,156,75),(17,180,83),(18,151,55),(9,60,29),(10,46,22),(13,10,66),(15,171,137),(19,38,206),(20,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,1),(3,13,4),(14,121,115),(4,155,153),(12,86,28),(16,30,134),(11,16,168),(5,37,32),(6,172,168),(7,92,19),(8,22,160),(17,51,176),(18,37,144),(9,92,91),(10,172,167),(13,118,179),(15,155,151),(19,182,134),(20,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,5),(3,5,47),(14,55,54),(4,29,28),(12,154,96),(16,53,164),(11,28,186),(5,30,27),(6,161,160),(7,27,158),(8,141,65),(17,11,134),(18,6,101),(9,124,123),(10,40,39),(13,99,171),(15,177,175),(19,2,176),(20,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,21),(3,40,16),(14,75,89),(4,3,11),(12,83,31),(16,157,69),(11,66,26),(5,206,8),(6,116,131),(7,174,114),(8,172,114),(17,53,179),(18,38,146),(9,35,47),(10,94,106),(13,52,131),(15,60,83),(19,183,139),(20,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,3),(3,32,61),(14,8,26),(4,37,47),(12,150,97),(16,182,97),(11,77,37),(5,199,3),(6,105,121),(7,113,51),(8,83,15),(17,12,142),(18,7,106),(9,66,83),(10,165,181),(13,42,115),(15,86,118),(19,4,178),(20,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,11),(3,17,11),(14,18,43),(4,102,116),(12,113,65),(16,35,147),(11,99,63),(5,182,205),(6,81,107),(7,187,132),(8,105,32),(17,151,49),(18,111,32),(9,126,148),(10,92,115),(13,20,88),(15,139,168),(19,90,36),(20,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,17),(3,10,41),(14,25,48),(4,7,25),(12,98,53),(16,172,84),(11,33,210),(5,14,42),(6,21,47),(7,18,157),(8,111,42),(17,55,184),(18,96,18),(9,132,156),(10,177,9),(13,165,35),(15,16,52),(19,7,185),(20,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,15),(3,19,54),(14,101,42),(4,59,115),(12,164,125),(16,191,110),(11,175,169),(5,110,179),(6,60,149),(7,10,163),(8,51,7),(17,20,157),(18,62,178),(9,190,63),(10,35,99),(13,175,55),(15,185,98),(19,49,8),(20,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,3),(3,64,61),(14,117,63),(4,123,36),(12,104,73),(16,159,81),(11,76,78),(5,38,126),(6,74,169),(7,130,89),(8,86,40),(17,160,67),(18,114,42),(9,103,186),(10,20,91),(13,185,62),(15,190,121),(19,96,45),(20,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,9),(3,56,24),(14,123,72),(4,33,100),(12,91,62),(16,93,16),(11,9,12),(5,78,164),(6,16,115),(7,156,122),(8,96,49),(17,68,195),(18,102,30),(9,107,192),(10,87,180),(13,136,12),(15,69,209),(19,10,191),(20,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,15),(3,19,54),(14,47,42),(4,109,56),(12,33,18),(16,126,47),(11,201,24),(5,142,66),(6,142,59),(7,44,17),(8,10,191),(17,197,130),(18,155,80),(9,110,33),(10,134,63),(13,19,103),(15,113,100),(19,47,11),(20,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,13),(3,37,67),(14,104,93),(4,142,80),(12,47,140),(16,23,190),(11,131,174),(5,44,167),(6,43,174),(7,103,5),(8,182,92),(17,14,196),(18,143,109),(9,154,70),(10,30,145),(13,139,87),(15,163,147),(19,119,100),(20,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,19),(3,30,28),(14,110,98),(4,46,146),(12,29,119),(16,151,124),(11,79,117),(5,86,209),(6,203,120),(7,137,42),(8,190,102),(17,153,118),(18,120,91),(9,159,76),(10,100,34),(13,79,33),(15,47,31),(19,31,19),(20,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,19),(3,50,28),(14,68,78),(4,57,8),(12,15,101),(16,4,175),(11,196,54),(5,200,137),(6,180,122),(7,58,172),(8,151,56),(17,156,125),(18,61,40),(9,158,94),(10,77,33),(13,51,11),(15,129,141),(19,204,195),(20,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,21),(3,3,16),(14,99,125),(4,96,62),(12,72,12),(16,160,130),(11,52,116),(5,153,120),(6,117,69),(7,79,203),(8,201,129),(17,115,89),(18,29,11),(9,130,89),(10,75,44),(13,182,143),(15,54,107),(19,26,18),(20,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,7),(3,55,34),(14,108,2),(4,1,132),(12,37,145),(16,12,185),(11,70,136),(5,140,109),(6,97,57),(7,153,77),(8,17,147),(17,23,1),(18,145,115),(9,185,155),(10,19,179),(13,160,125),(15,112,157),(19,126,102),(20,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,1),(3,23,4),(14,127,36),(4,131,112),(12,143,76),(16,118,92),(11,105,182),(5,118,92),(6,48,28),(7,108,30),(8,54,186),(17,72,40),(18,180,156),(9,100,81),(10,71,52),(13,114,73),(15,197,58),(19,74,54),(20,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,13),(3,68,67),(14,73,131),(4,74,64),(12,9,110),(16,198,173),(11,129,8),(5,91,79),(6,13,3),(7,117,46),(8,187,120),(17,163,141),(18,65,44),(9,187,175),(10,69,62),(13,75,40),(15,57,150),(19,207,198),(20,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,21),(3,51,16),(14,84,4),(4,141,134),(12,142,78),(16,43,28),(11,147,34),(5,74,68),(6,206,204),(7,190,121),(8,3,144),(17,76,48),(18,182,159),(9,41,39),(10,13,7),(13,50,18),(15,114,201),(19,75,58),(20,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,9),(3,35,24),(14,22,95),(4,81,82),(12,21,135),(16,9,184),(11,104,189),(5,112,113),(6,148,150),(7,156,95),(8,127,49),(17,166,145),(18,129,110),(9,78,79),(10,151,153),(13,187,154),(15,10,125),(19,35,22),(20,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,19),(3,12,28),(14,38,118),(4,147,154),(12,138,80),(16,179,156),(11,193,93),(5,39,48),(6,158,170),(7,71,8),(8,155,90),(17,81,52),(18,184,163),(9,188,2),(10,131,144),(13,194,164),(15,17,142),(19,77,61),(20,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,11),(3,57,11),(14,50,141),(4,114,130),(12,84,32),(16,165,142),(11,151,55),(5,59,85),(6,72,99),(7,180,120),(8,179,123),(17,126,103),(18,84,75),(9,49,69),(10,146,164),(13,121,84),(15,156,81),(19,88,68),(20,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,9),(3,56,24),(14,123,72),(4,88,100),(12,4,114),(16,57,36),(11,18,118),(5,12,36),(6,125,151),(7,85,24),(8,77,13),(17,169,150),(18,68,47),(9,75,95),(10,127,150),(13,159,135),(15,89,12),(19,210,201),(20,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,17),(3,38,41),(14,132,91),(4,152,12),(12,136,82),(16,111,89),(11,38,138),(5,207,26),(6,102,133),(7,155,102),(8,100,30),(17,84,56),(18,185,166),(9,136,164),(10,65,79),(13,138,102),(15,140,67),(19,80,63),(20,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,9),(3,15,24),(14,3,113),(4,120,151),(12,81,35),(16,95,77),(11,202,106),(5,24,58),(6,18,58),(7,65,7),(8,131,68),(17,129,106),(18,86,77),(9,193,28),(10,70,103),(13,56,30),(15,61,14),(19,89,71),(20,0,95),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [1041504, 1044339, 1050849, 1051899, 1053789, 1056624, 1057569, 1059354, 1060299, 1068804, 1085919, 1190814, 1192599, 1202049, 1202154, 1203099, 1204989, 1205829, 1211604, 1217274, 1218219, 1222944, 1225674, 1225779, 1229454, 1230399, 1232394, 1235124, 1236174, 1237119, 1238904, 1239849] [
  [(0,0,0),(0,0,1),(1,5,2),(2,6,7),(3,14,34),(14,77,45),(4,95,117),(12,1,116),(16,187,170),(11,67,170),(5,184,11),(6,63,108),(7,164,116),(8,20,168),(17,173,154),(18,70,48),(9,17,57),(10,60,88),(13,96,70),(15,207,160),(19,211,202),(20,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,19),(3,60,28),(14,20,137),(4,32,68),(12,27,155),(16,67,45),(11,102,4),(5,162,208),(6,32,82),(7,179,134),(8,158,106),(17,36,19),(18,147,125),(9,111,157),(10,58,97),(13,61,37),(15,64,35),(19,136,112),(20,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,5),(3,5,47),(14,55,54),(4,136,28),(12,77,39),(16,155,139),(11,92,10),(5,157,21),(6,129,197),(7,35,192),(8,12,171),(17,135,117),(18,88,79),(9,86,153),(10,130,6),(13,142,124),(15,97,95),(19,91,78),(20,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,7),(3,65,34),(14,59,61),(4,138,34),(12,60,24),(16,74,61),(11,162,100),(5,107,176),(6,164,19),(7,73,34),(8,23,184),(17,136,121),(18,35,19),(9,142,10),(10,188,51),(13,173,152),(15,48,51),(19,34,24),(20,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,15),(3,48,54),(14,69,80),(4,43,104),(12,25,160),(16,128,115),(11,184,113),(5,94,170),(6,147,5),(7,148,110),(8,39,2),(17,41,26),(18,149,135),(9,195,73),(10,113,197),(13,150,134),(15,103,119),(19,140,123),(20,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,5),(3,25,47),(14,13,35),(4,145,52),(12,58,26),(16,6,195),(11,5,142),(5,67,154),(6,110,198),(7,159,128),(8,175,140),(17,140,124),(18,36,22),(9,84,169),(10,109,3),(13,112,89),(15,167,195),(19,37,28),(20,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,9),(3,15,24),(14,92,113),(4,16,90),(12,123,92),(16,33,22),(11,15,154),(5,56,150),(6,98,189),(7,99,59),(8,84,38),(17,95,82),(18,3,176),(9,118,3),(10,178,67),(13,95,80),(15,191,15),(19,86,73),(20,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,19),(3,2,28),(14,30,57),(4,110,30),(12,11,146),(16,193,180),(11,165,110),(5,99,190),(6,27,134),(7,68,33),(8,198,165),(17,181,170),(18,136,119),(9,147,37),(10,121,25),(13,32,16),(15,104,145),(19,42,33),(20,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,1),(3,63,4),(14,103,136),(4,149,67),(12,71,46),(16,20,7),(11,177,121),(5,88,185),(6,11,123),(7,1,165),(8,113,74),(17,144,127),(18,92,81),(9,173,71),(10,196,78),(13,22,7),(15,126,169),(19,94,84),(20,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,15),(3,58,54),(14,79,139),(4,124,69),(12,8,149),(16,54,42),(11,64,14),(5,19,148),(6,137,50),(7,39,14),(8,95,64),(17,186,178),(18,139,126),(9,31,163),(10,187,102),(13,120,100),(15,131,4),(19,44,40),(20,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,19),(3,50,28),(14,97,78),(4,57,40),(12,109,101),(16,17,15),(11,95,81),(5,47,29),(6,196,178),(7,3,201),(8,163,159),(17,111,108),(18,9,8),(9,178,166),(10,155,133),(13,149,146),(15,62,40),(19,95,93),(20,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,1),(3,52,4),(14,10,76),(4,65,6),(12,130,55),(16,119,152),(11,94,75),(5,55,191),(6,51,188),(7,9,119),(8,91,195),(17,131,171),(18,171,16),(9,189,120),(10,56,189),(13,39,90),(15,188,73),(19,159,184),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,11),(3,36,11),(14,94,21),(4,4,108),(12,17,102),(16,80,117),(11,39,23),(5,97,22),(6,199,132),(7,180,93),(8,4,123),(17,2,33),(18,116,154),(9,19,160),(10,12,138),(13,174,29),(15,101,199),(19,114,145),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,7),(3,26,34),(14,140,102),(4,15,148),(12,13,108),(16,136,181),(11,125,130),(5,18,187),(6,91,49),(7,149,69),(8,104,16),(17,7,43),(18,117,161),(9,115,74),(10,61,31),(13,53,122),(15,130,63),(19,120,147),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,5),(3,25,47),(14,70,35),(4,145,111),(12,90,26),(16,34,73),(11,197,204),(5,177,143),(6,140,100),(7,53,175),(8,197,126),(17,42,96),(18,90,137),(9,140,102),(10,48,17),(13,94,161),(15,55,210),(19,20,46),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,9),(3,15,24),(14,3,113),(4,16,151),(12,159,92),(16,60,100),(11,3,6),(5,171,135),(6,126,93),(7,193,115),(8,112,25),(17,8,45),(18,54,93),(9,167,135),(10,107,74),(13,85,151),(15,79,29),(19,62,97),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,17),(3,1,41),(14,14,129),(4,87,63),(12,121,61),(16,113,150),(11,22,32),(5,155,131),(6,103,70),(7,64,191),(8,132,46),(17,143,183),(18,175,23),(9,22,197),(10,45,24),(13,60,132),(15,136,87),(19,163,189),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,1),(3,63,4),(14,19,136),(4,149,127),(12,103,46),(16,41,88),(11,163,171),(5,194,173),(6,45,17),(7,101,21),(8,143,57),(17,46,98),(18,162,14),(9,24,5),(10,118,96),(13,9,67),(15,5,180),(19,70,99),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,1),(3,13,4),(14,121,115),(4,155,153),(12,86,28),(16,94,134),(11,89,107),(5,108,103),(6,24,20),(7,22,152),(8,94,19),(17,51,104),(18,94,144),(9,23,20),(10,98,95),(13,180,43),(15,85,76),(19,21,48),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,3),(3,32,61),(14,8,26),(4,37,47),(12,150,97),(16,49,97),(11,137,167),(5,57,76),(6,176,190),(7,47,184),(8,152,89),(17,12,62),(18,57,106),(9,1,14),(10,93,112),(13,109,178),(15,18,42),(19,66,98),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,7),(3,26,34),(14,87,102),(4,71,86),(12,51,3),(16,76,123),(11,148,183),(5,52,72),(6,167,181),(7,183,125),(8,53,194),(17,188,17),(18,25,67),(9,25,44),(10,162,185),(13,93,169),(15,44,65),(19,115,149),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,5),(3,53,47),(14,41,74),(4,76,101),(12,49,6),(16,8,56),(11,194,35),(5,15,50),(6,113,152),(7,66,13),(8,1,153),(17,191,22),(18,26,72),(9,172,8),(10,86,125),(13,38,111),(15,162,2),(19,118,151),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,19),(3,30,28),(14,53,98),(4,46,84),(12,2,119),(16,197,40),(11,152,205),(5,43,89),(6,29,71),(7,173,124),(8,24,180),(17,15,71),(18,120,174),(9,32,76),(10,100,148),(13,162,33),(15,91,159),(19,130,155),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,17),(3,29,41),(14,124,29),(4,14,50),(12,79,34),(16,86,132),(11,19,71),(5,202,41),(6,73,124),(7,78,26),(8,135,79),(17,59,119),(18,97,150),(9,59,104),(10,82,132),(13,5,77),(15,23,92),(19,23,50),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,13),(3,68,67),(14,73,131),(4,18,64),(12,95,56),(16,99,146),(11,190,44),(5,9,69),(6,201,44),(7,127,72),(8,63,14),(17,63,123),(18,167,24),(9,151,6),(10,170,29),(13,117,188),(15,181,59),(19,79,103),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,17),(3,59,41),(14,5,67),(4,54,99),(12,166,122),(16,125,176),(11,203,56),(5,210,65),(6,187,34),(7,57,12),(8,178,133),(17,18,79),(18,122,177),(9,177,34),(10,38,85),(13,97,176),(15,208,94),(19,132,156),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,1),(3,42,4),(14,90,15),(4,91,140),(12,43,10),(16,68,121),(11,86,139),(5,149,5),(6,210,65),(7,38,195),(8,99,45),(17,193,30),(18,27,76),(9,61,131),(10,154,23),(13,128,1),(15,186,80),(19,122,153),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,15),(3,19,54),(14,101,42),(4,59,115),(12,164,125),(16,55,110),(11,45,108),(5,175,46),(6,139,209),(7,143,104),(8,130,81),(17,20,85),(18,123,178),(9,125,196),(10,161,41),(13,41,129),(15,124,25),(19,135,157),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,17),(3,10,41),(14,107,48),(4,61,118),(12,144,105),(16,174,29),(11,119,187),(5,123,201),(6,173,36),(7,185,145),(8,138,93),(17,21,88),(18,63,113),(9,176,56),(10,21,83),(13,72,155),(15,70,193),(19,72,101),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,21),(3,3,16),(14,44,125),(4,96,156),(12,40,12),(16,1,51),(11,127,198),(5,119,196),(6,162,30),(7,126,80),(8,36,202),(17,194,35),(18,29,78),(9,9,89),(10,75,160),(13,59,143),(15,105,13),(19,125,154),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,9),(3,56,24),(14,123,72),(4,33,100),(12,91,62),(16,162,16),(11,83,149),(5,145,28),(6,94,182),(7,94,52),(8,161,128),(17,68,132),(18,169,30),(9,38,129),(10,32,111),(13,196,76),(15,211,144),(19,81,105),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,13),(3,46,67),(14,56,9),(4,66,137),(12,161,128),(16,186,39),(11,96,158),(5,136,23),(6,79,177),(7,29,194),(8,69,26),(17,24,91),(18,124,181),(9,67,162),(10,84,184),(13,184,63),(15,26,166),(19,138,160),(20,0,21),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [1239954, 1242789, 1243629, 1244679, 1249299, 1249404, 1250349, 1264524, 1271979, 1278699, 1280589, 1284369, 1390104, 1391154, 1395879, 1400604, 1403439, 1404279, 1407219, 1410054, 1415724, 1416669, 1417614, 1420449, 1421394, 1424124, 1428954, 1429899, 1430844, 1433574, 1433679, 1434624] [
  [(0,0,0),(0,0,1),(1,3,2),(2,14,11),(3,45,11),(14,126,82),(4,35,105),(12,70,42),(16,79,129),(11,153,27),(5,96,183),(6,130,7),(7,136,97),(8,169,139),(17,70,133),(18,103,153),(9,93,183),(10,73,169),(13,28,107),(15,170,110),(19,27,52),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,1),(3,23,4),(14,71,36),(4,131,53),(12,100,76),(16,154,13),(11,185,65),(5,70,172),(6,96,200),(7,142,111),(8,103,62),(17,161,5),(18,180,43),(9,179,81),(10,71,175),(13,192,73),(15,32,183),(19,173,197),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,7),(3,14,34),(14,77,45),(4,39,117),(12,88,64),(16,91,145),(11,122,1),(5,116,4),(6,33,153),(7,177,144),(8,110,73),(17,74,137),(18,170,33),(9,184,88),(10,157,59),(13,140,21),(15,127,68),(19,83,108),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,9),(3,6,24),(14,83,52),(4,41,121),(12,69,45),(16,11,66),(11,209,84),(5,53,163),(6,66,183),(7,16,186),(8,122,85),(17,75,139),(18,104,157),(9,36,146),(10,16,108),(13,170,49),(15,75,36),(19,29,56),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,9),(3,35,24),(14,105,95),(4,81,13),(12,157,135),(16,44,106),(11,178,73),(5,63,189),(6,184,101),(7,200,168),(8,164,142),(17,28,97),(18,129,2),(9,161,79),(10,151,68),(13,64,154),(15,53,38),(19,142,165),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,7),(3,33,34),(14,37,24),(4,45,143),(12,67,48),(16,135,199),(11,48,134),(5,16,144),(6,12,154),(7,105,74),(8,60,28),(17,78,146),(18,105,160),(9,182,105),(10,136,57),(13,108,197),(15,194,176),(19,30,59),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,11),(3,27,11),(14,112,100),(4,83,17),(12,139,112),(16,167,27),(11,60,145),(5,6,139),(6,4,145),(7,40,15),(8,173,150),(17,29,99),(18,66,118),(9,12,139),(10,10,123),(13,92,186),(15,7,205),(19,76,104),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,5),(3,43,47),(14,114,12),(4,98,75),(12,129,118),(16,158,25),(11,191,109),(5,114,80),(6,54,22),(7,96,84),(8,5,199),(17,37,113),(18,71,128),(9,42,15),(10,195,159),(13,127,17),(15,161,3),(19,82,116),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,17),(3,49,41),(14,86,7),(4,78,73),(12,75,74),(16,75,137),(11,195,124),(5,102,95),(6,141,136),(7,87,83),(8,185,183),(17,94,164),(18,173,45),(9,51,45),(10,126,122),(13,183,82),(15,204,99),(19,92,133),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,21),(3,62,16),(14,119,65),(4,113,128),(12,120,127),(16,148,21),(11,123,74),(5,203,13),(6,109,127),(7,147,151),(8,44,50),(17,47,128),(18,74,141),(9,80,97),(10,176,1),(13,147,45),(15,102,20),(19,87,129),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,7),(3,44,34),(14,128,85),(4,22,42),(12,87,93),(16,3,70),(11,140,98),(5,188,2),(6,83,114),(7,20,31),(8,67,76),(17,182,34),(18,5,58),(9,141,165),(10,101,129),(13,126,24),(15,146,72),(19,181,208),(20,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,1),(3,13,4),(14,6,115),(4,155,23),(12,20,28),(16,108,177),(11,179,132),(5,160,198),(6,38,78),(7,166,182),(8,109,125),(17,10,92),(18,37,99),(9,52,91),(10,172,15),(13,71,179),(15,28,189),(19,143,175),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,11),(3,7,11),(14,66,122),(4,72,60),(12,23,132),(16,141,52),(11,120,72),(5,211,195),(6,52,35),(7,4,138),(8,35,170),(17,162,58),(18,12,107),(9,65,50),(10,156,141),(13,113,74),(15,34,122),(19,106,180),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,13),(3,68,67),(14,73,131),(4,74,64),(12,9,110),(16,64,173),(11,199,143),(5,156,146),(6,92,75),(7,49,178),(8,47,181),(17,163,61),(18,127,44),(9,122,112),(10,14,2),(13,145,106),(15,198,74),(19,53,131),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,11),(3,27,11),(14,28,100),(4,83,85),(12,7,112),(16,194,104),(11,43,206),(5,124,128),(6,31,37),(7,136,67),(8,196,139),(17,167,66),(18,131,46),(9,64,68),(10,135,139),(13,83,48),(15,115,6),(19,55,137),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,9),(3,56,24),(14,123,72),(4,88,100),(12,4,114),(16,122,36),(11,90,57),(5,87,106),(6,195,211),(7,16,154),(8,148,85),(17,169,73),(18,132,47),(9,11,27),(10,66,76),(13,27,195),(15,19,154),(19,57,141),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,21),(3,31,16),(14,64,27),(4,24,49),(12,30,151),(16,2,116),(11,114,88),(5,60,98),(6,163,191),(7,28,167),(8,72,11),(17,31,165),(18,17,121),(9,96,128),(10,64,81),(13,190,163),(15,93,30),(19,199,39),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,5),(3,25,47),(14,70,35),(4,93,111),(12,19,141),(16,133,48),(11,61,29),(5,105,133),(6,106,143),(7,60,2),(8,82,21),(17,172,77),(18,13,112),(9,99,134),(10,142,174),(13,137,104),(15,178,132),(19,110,187),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,15),(3,0,54),(14,88,58),(4,0,31),(12,133,85),(16,107,26),(11,150,126),(5,33,75),(6,119,165),(7,176,129),(8,115,52),(17,90,199),(18,51,168),(9,13,54),(10,120,166),(13,144,123),(15,182,148),(19,158,3),(20,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,5),(3,43,47),(14,31,12),(4,98,139),(12,165,118),(16,183,102),(11,176,159),(5,7,61),(6,84,146),(7,188,139),(8,29,189),(17,174,87),(18,134,49),(9,98,150),(10,116,173),(13,105,81),(15,46,22),(19,60,144),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,7),(3,65,34),(14,59,61),(4,138,34),(12,60,24),(16,138,61),(11,31,25),(5,174,40),(6,15,95),(7,6,160),(8,97,43),(17,136,39),(18,89,19),(9,72,144),(10,114,193),(13,36,15),(15,187,192),(19,107,186),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,11),(3,57,11),(14,135,141),(4,10,70),(12,126,89),(16,169,87),(11,42,36),(5,165,35),(6,6,85),(7,146,107),(8,203,162),(17,93,3),(18,53,172),(9,101,174),(10,186,55),(13,26,6),(15,1,9),(19,161,5),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,15),(3,48,54),(14,69,80),(4,43,104),(12,25,160),(16,196,115),(11,51,49),(5,158,31),(6,207,76),(7,81,41),(8,118,71),(17,41,177),(18,20,135),(9,133,7),(10,49,119),(13,14,193),(15,27,43),(19,200,43),(20,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,5),(3,25,47),(14,13,35),(4,145,52),(12,58,26),(16,72,195),(11,80,82),(5,134,17),(6,179,53),(7,96,56),(8,31,199),(17,140,44),(18,90,22),(9,16,102),(10,48,128),(13,177,161),(15,108,135),(19,109,188),(20,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,9),(3,15,24),(14,92,113),(4,16,90),(12,123,92),(16,98,22),(11,87,97),(5,130,10),(6,171,46),(7,32,197),(8,154,117),(17,95,9),(18,54,176),(9,43,135),(10,107,8),(13,168,151),(15,128,158),(19,162,6),(20,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,1),(3,63,4),(14,103,136),(4,149,67),(12,71,46),(16,85,7),(11,47,58),(5,152,49),(6,90,192),(7,140,106),(8,177,146),(17,144,50),(18,162,81),(9,109,5),(10,118,28),(13,86,67),(15,49,109),(19,169,13),(20,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,19),(3,21,28),(14,130,39),(4,119,55),(12,156,131),(16,109,32),(11,155,173),(5,71,186),(6,80,202),(7,133,100),(8,18,192),(17,185,102),(18,138,60),(9,77,191),(10,42,152),(13,69,57),(15,111,173),(19,64,146),(20,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,1),(3,13,4),(14,62,115),(4,155,92),(12,54,28),(16,131,59),(11,164,188),(5,62,181),(6,64,194),(7,62,37),(8,136,107),(17,147,54),(18,94,28),(9,108,20),(10,98,27),(13,58,43),(15,134,203),(19,111,190),(20,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,5),(3,5,47),(14,138,54),(4,29,122),(12,117,96),(16,161,83),(11,172,200),(5,54,178),(6,56,186),(7,202,171),(8,34,9),(17,100,13),(18,56,179),(9,138,55),(10,171,80),(13,46,34),(15,153,24),(19,164,9),(20,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,19),(3,50,28),(14,11,78),(4,2,103),(12,68,50),(16,143,71),(11,133,160),(5,83,1),(6,193,118),(7,109,82),(8,66,37),(17,148,57),(18,164,83),(9,194,127),(10,183,104),(13,172,158),(15,78,174),(19,172,15),(20,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,17),(3,49,41),(14,86,7),(4,126,73),(12,152,134),(16,37,163),(11,211,30),(5,34,166),(6,23,166),(7,11,189),(8,167,149),(17,187,105),(18,140,64),(9,18,152),(10,168,89),(13,13,3),(15,8,116),(19,65,148),(20,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,21),(3,40,16),(14,17,89),(4,3,106),(12,52,31),(16,65,192),(11,7,41),(5,25,161),(6,10,159),(7,147,131),(8,78,50),(17,149,60),(18,95,31),(9,48,180),(10,36,163),(13,4,191),(15,39,143),(19,113,192),(20,0,53),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [1435569, 1437354, 1438299, 1438404, 1443129, 1445019, 1448799, 1450689, 1453524, 1454469] [
  [(0,0,0),(0,0,1),(1,7,2),(2,20,3),(3,32,61),(14,96,26),(4,37,144),(12,115,97),(16,90,18),(11,17,53),(5,20,159),(6,1,155),(7,86,63),(8,188,166),(17,101,16),(18,57,183),(9,82,14),(10,93,37),(13,189,178),(15,56,165),(19,167,12),(20,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,13),(3,18,67),(14,34,111),(4,133,89),(12,5,153),(16,50,178),(11,166,2),(5,51,197),(6,156,86),(7,55,36),(8,108,88),(17,189,110),(18,15,133),(9,116,53),(10,47,191),(13,130,116),(15,172,82),(19,128,194),(20,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,17),(3,10,41),(14,107,48),(4,7,118),(12,66,53),(16,78,5),(11,180,11),(5,45,193),(6,144,77),(7,196,170),(8,8,193),(17,152,65),(18,165,85),(9,143,87),(10,105,54),(13,110,98),(15,196,117),(19,174,16),(20,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,15),(3,9,54),(14,40,120),(4,135,94),(12,148,137),(16,171,96),(11,50,85),(5,204,147),(6,185,128),(7,98,76),(8,121,101),(17,190,112),(18,142,69),(9,168,113),(10,90,43),(13,157,148),(15,138,45),(19,67,150),(20,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,13),(3,37,67),(14,134,93),(4,142,107),(12,147,140),(16,101,31),(11,101,135),(5,168,129),(6,135,88),(7,181,162),(8,59,41),(17,192,116),(18,143,73),(9,114,70),(10,30,190),(13,91,87),(15,41,184),(19,69,152),(20,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,21),(3,22,16),(14,1,106),(4,48,19),(12,111,99),(16,149,82),(11,111,156),(5,151,122),(6,112,67),(7,54,45),(8,80,70),(17,107,25),(18,59,4),(9,170,137),(10,158,117),(13,68,65),(15,88,37),(19,168,14),(20,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,15),(3,58,54),(14,23,139),(4,20,5),(12,44,36),(16,58,189),(11,144,208),(5,125,104),(6,62,39),(7,0,199),(8,124,116),(17,155,80),(18,98,39),(9,85,62),(10,26,5),(13,25,23),(15,179,152),(19,121,193),(20,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,1),(3,42,4),(14,33,15),(4,91,77),(12,14,10),(16,112,38),(11,161,20),(5,115,100),(6,42,25),(7,75,70),(8,145,134),(17,64,198),(18,27,152),(9,145,131),(10,154,137),(13,2,1),(15,21,206),(19,205,51),(20,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,13),(3,18,67),(14,116,111),(4,27,21),(12,41,38),(16,188,120),(11,192,59),(5,90,82),(6,8,2),(7,90,88),(8,61,58),(17,158,86),(18,100,41),(9,26,21),(10,149,143),(13,167,166),(15,96,84),(19,124,196),(20,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,17),(3,10,41),(14,51,48),(4,61,58),(12,107,105),(16,14,144),(11,207,68),(5,81,77),(6,208,205),(7,25,23),(8,176,174),(17,114,32),(18,63,10),(9,58,56),(10,21,18),(13,156,155),(15,123,120),(19,171,17),(20,0,63),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (checkRows_sound orbitTable_ok rowChunk_3)))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 :=
  A249609OrbitProof.all_rows
