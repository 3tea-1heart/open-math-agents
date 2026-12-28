import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Tactic

/- Binary long-division shared-orbit parity certificate for column 22 (169 rows, 21 orbits). -/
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
private def orb1 : Orbit := (3556553, 2777043, [
  (360,2130397,0), (720,1483751,0), (1080,837105,1), (1440,190459,0), (1800,3100366,0), (2160,2453720,1), 
  (2520,1807074,0), (2880,1160428,1), (3240,513782,1), (3600,3423689,0), (3719,2945577,0), (3960,2777043,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 3379434941, [
  (1199,2027036953,1), (7560,7045917761,0), (8759,3860278363,1), (15120,629572826,1), (16319,5693519773,0), (22680,4296055646,1), 
  (23879,7526761183,1), (30240,7962538466,0), (31439,9360002593,1), (37800,1546193531,0), (38999,1110416248,0), (45360,5212676351,0), 
  (46559,2943657658,1), (52920,8879159171,1), (54119,4776899068,1), (60480,2462814236,1), (61679,6610140478,0), (68040,6129297056,1), 
  (69239,8443381888,1), (75600,9795779876,0), (76799,193795543,1), (83160,3379434941,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 158404653331, [
  (63000,175686340831,0), (85619,36479405078,0), (119700,334954372831,1), (236819,129074686703,0), (419519,345752484578,1), (567000,313939840831,1), 
  (784919,60535514078,0), (1071000,92907057706,1), (1864800,166941806956,1), (2101619,73462216328,1), (2223900,337304682331,0), (2299500,70613680831,1), 
  (2331000,79254524581,0), (2769419,332722092203,0), (2790900,133553586706,0), (2835000,217508024581,1), (3021419,247523372828,1), (3168900,237243711706,1), 
  (3465000,31038616456,1), (3934919,253053512828,0), (4388519,171553074578,1), (4964400,11199239206,1), (5103000,121076208331,1), (5134500,129717052081,0), 
  (5531400,166734426706,0), (5661119,82621510703,0), (5701500,285252239581,1), (5856419,277075058453,0), (5887919,41871291578,0), (6039119,134466573203,0), 
  (6228119,160389104453,0), (6486419,243721401578,0), (6967800,129613361956,1), (7232400,274053706081,1), (7267619,302963026328,0), (7371000,24644392081,1), 
  (7534800,285148549456,1), (7641900,27098391706,1), (7704900,44380079206,0), (7774200,278961705331,1), (7799400,70302610456,1), (7938000,180179579581,1), 
  (8061419,339980400953,0), (8974919,345510540953,0), (9321419,273273087203,1), (9342900,134417671081,0), (9405900,151699358581,1), (9478919,175113102203,0), 
  (9576000,270217171456,0), (9594900,203544421081,1), (9639000,287498858956,1), (10237500,92388607081,0), (10917900,207173575456,1), (11484900,3422479831,1), 
  (11595719,34301912453,0), (11803619,206531210078,0), (11841419,139858459703,1), (11844000,173785355206,1), (11907000,191067042706,1), (12043019,143556740828,1), 
  (12093419,54659740328,0), (12181619,258376272578,1), (12310200,86098072831,1), (12439919,341708569703,0), (12877200,241633260331,1), (12921300,325587698206,1), 
  (13006919,60189880328,1), (13185900,110741759206,0), (13221119,41663911328,0), (13324500,220618728331,0), (13595400,223072727956,1), (13599119,93508973828,1), 
  (13752900,266276946706,1), (13891500,16867632706,0), (13954500,34149320206,0), (14147219,24969801203,0), (14355119,197199098828,0), (14733119,249044161328,1), 
  (14928419,84211425953,0), (15296400,330392007331,1), (15359400,347673694831,1), (15548400,40232474206,0), (15709619,143453050703,0), (15712200,300736631581,0), 
  (15841919,89741565953,0), (15863400,126640911706,1), (15926400,143922599206,0), (16159500,279722099581,0), (17564400,233960191081,1), (17797500,10473408331,1), 
  (17923500,45036783331,0), (17980200,204304815331,0), (17996519,241543908953,0), (18097319,63749907953,1), (18383400,99335845456,1), (18427500,183290283331,1), 
  (18723600,336371471206,0), (18830700,78321313456,1), (18928919,34094532203,0), (18931500,321543783331,0), (18960419,158177048453,1), (19117919,60017063453,1), 
  (19697519,115560407078,0), (20160000,299250406456,1), (20308619,295186266953,0), (20424600,84404467456,0), (20598419,143314797203,1), (20629919,267397313453,0), 
  (20632500,69576779581,0), (20695500,86858467081,1), (20875619,13667577578,0), (21029400,106594154206,1), (21325500,259675342081,0), (21511919,148844937203,1), 
  (21669419,50684952203,0), (22582919,56215092203,0), (22995000,358353777706,0), (23391900,36084869206,1), (23562000,154602682081,0), (23710619,43219263203,1), 
  (23933700,40992868456,1), (24000419,250634076578,0), (24050819,161737076078,1), (24084900,226183431706,0), (24183119,108025591328,1), (24498119,270991904453,0), 
  (24598919,93197903453,1), (24913919,256164216578,1), (25071419,158004231578,1), (25084019,135779981453,0), (25134419,46882980953,1), (25222619,250599513203,1), 
  (25231500,253281117706,1), (25600619,302444575703,1), (25634700,148312147831,1), (25651019,213547575203,1), (25861500,66811709581,1), (26586000,265551115831,1), 
  (26604900,198878365456,0), (26640119,85732214453,1), (26829119,111654745703,0), (26919900,285286802956,0), (26982900,302568490456,0), (27279000,96363395206,1), 
  (28536419,154202260328,0), (28586819,65305259828,0), (28769519,281983057703,1), (28778400,76524017956,1), (28948500,195041830831,1), (29080800,87618861331,1), 
  (29701919,74533680953,0), (30170700,314734798456,0), (30451619,9692789453,0), (30781800,194938140706,1), (31046400,339378484831,0), (31138319,55973148578,0), 
  (31176119,348586681328,0), (31304700,266518890331,0), (31455900,92423170456,1), (31588200,344286484081,1), (31752000,245504358331,1), (31869119,204111773828,0), 
  (32505419,339289133453,1), (32688119,196680648203,1), (33135419,305935476578,1), (33219900,217024137331,0), (33292919,207775491578,1), (33408900,268869199831,1), 
  (33516000,10819042081,1), (33576419,246659288453,1), (33702419,24416787203,0), (33723900,355277637331,1), (33786900,13273041706,0), (34156019,302202632078,0), 
  (34420619,194779662578,0), (35424900,103310633581,0), (35721000,256391821456,0), (35784000,273673508956,0), (35806619,265116130703,1), (36124200,151422851581,0), 
  (36405119,107679957578,1), (36999900,176066537956,0), (37091819,153960316703,1), (37413119,126171363203,1), (37472400,305679194206,0), (37566900,331601725456,0), 
  (37671419,209503660328,0), (38052000,177241692706,1), (38556000,315495192706,1), (38641619,294667816328,0), (38956619,98347846328,0), (39088919,44636361578,0), 
  (39186000,129025784581,1), (39246419,305762659703,1), (39523619,176115440078,1), (39677400,191965690456,0), (39973500,345046878331,0), (40005000,353687722081,0), 
  (40109519,40903517078,0), (40159919,311292799703,0), (41363219,164951469953,1), (41378400,299284969831,1), (41577419,146425500953,1), (41611500,75798187081,1), 
  (41760119,3817015703,1), (41794200,269629594081,1), (41949119,29739546953,0), (42742919,66756921578,0), (42745500,27582278956,1), (42774419,190839437828,1), 
  (42988619,172313468828,1), (43366619,224158531328,1), (43624919,307490828453,0), (43898400,271979903581,1), (44005500,13929745831,0), (44238600,149729246206,0), 
  (44500619,20407435703,1), (44780400,154637245456,1), (44843400,171918932956,1), (44910119,196335014453,0), (45139500,325000120831,1), (45199919,44463544703,0), 
  (45477119,274102608203,0), (45609419,220391123453,1), (46840500,73033117081,1), (47205900,101409647956,0), (47335619,49959121328,1), (47713619,101804183828,1), 
  (48160919,211059012203,1), (48696419,164744089703,0), (48727919,288826605953,0), (48898019,168442370828,1), (48906900,208728927331,0), (49231919,118429167203,0), 
  (49316400,321059896081,0), (49320119,322145699453,0), (49448700,213636926581,1), (49492800,297591364456,1), (49578419,46191713453,0), (49675500,132136488331,1), 
  (49851900,108667956706,1), (49868219,253606526828,1), (50076119,66549541328,1), (50365919,273964354703,0), (50418900,264203144206,1), (50454119,118394603828,0), 
  (50733900,350611581706,1), (51147119,333205979453,1), (51313500,222174080206,1), (51376500,239455767706,0), (51720419,220218306578,0), (51880500,18422984581,1), 
  (51912000,27063828331,1), (52592400,141848796706,0), (52794000,269007453331,1), (53235000,30692982706,1), (53251319,214619039828,1), (53329500,56615513956,0), 
  (53717519,110894351453,1), (53767919,21997350953,1), (53856119,225713883203,0), (54681419,27527490953,0), (54838919,288653789078,0), (54851519,266429538953,0), 
  (54901919,177532538453,1), (54990119,21962787578,1), (54999000,155293949581,0), (55118700,331843669081,0), (55162800,56511823831,0), (55185419,216416335328,0), 
  (55368119,73807850078,1), (55418519,344197132703,1), (55427400,200952167956,0), (55566000,310829137081,1), (55629000,328110824581,1), (55683119,236774163203,0), 
  (56029619,164536709453,0), (56350919,136747755953,0), (56407619,216381771953,1), (56502119,229343037578,1), (56596619,242304303203,0), (57033900,282348916081,1), 
  (57222900,334193978581,1), (57330000,76143820831,0), (57390419,279321677828,1), (57600900,78597820456,1), (57834000,214397320831,1), (58234619,227442051953,1), 
  (58303919,284851817828,1), (59204819,312606207953,1), (59396400,211839631081,0), (59437919,81100722203,1), (59472000,304434912706,0), (59721419,119984519078,1), 
  (59805900,324170599831,0), (59938200,216747630331,0), (59954519,247765316453,0), (60219119,140342346953,1), (60319919,321834629078,0), (60398100,271046692456,0), 
  (60505200,12996534706,1), (60606000,256219004581,0), (60792419,27354674078,0), (60805019,5130423953,1), (60905819,186622706078,1), (60943619,119949955703,1), 
  (61116300,252486160081,0), (61321619,171795018203,1), (61372019,82898017703,1), (61636619,334761331328,0), (61758900,141330346081,1), (61834500,233925627706,0), 
  (61866000,242566471456,1), (61983119,262523877578,1), (62307000,4252000831,0), (62455619,327330205703,0), (62550119,340291471328,0), (62770619,131010235703,1), 
  (62902919,77298750953,0), (62924400,101755281706,1), (62987400,119036969206,0), (63000000,194350563331,1), (63054119,169894032578,0), (63176400,170882031706,0), 
  (63186419,116182547828,1), (63340200,72099905956,1), (63491400,257290469206,0), (63923519,73565906453,0), (63973919,343955189078,0), (64188119,325429220078,0), 
  (64257419,23552702828,1), (64490519,151333500203,1), (64638000,284388155206,0), (65236500,89277903331,0), (65349900,48527684206,0), (65391419,179087890328,0), 
  (65422919,303170406578,0), (65488500,158404653331,0)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 137257340068, [
  (138600,162730547443,0), (217919,76822771334,0), (233100,294417006193,1), (274619,188185965584,0), (283500,173030433193,0), (422100,198503640568,0), 
  (753419,210410215709,1), (803819,269479023584,1), (1108800,341042999068,0), (1417500,316122805693,1), (2016000,311802383818,0), (2158319,15611034209,0), 
  (2170919,120199806959,0), (2242800,124849088443,0), (2375100,165495617443,1), (2501100,221315468068,0), (2551500,99928895068,0), (2737919,155972900084,1), 
  (3197819,21313991084,0), (3225600,272814896818,0), (3273419,289560344459,1), (3336419,93931641959,1), (3676619,43538241209,0), (3685500,243021267568,0), 
  (3960119,241067929334,1), (3969000,278794360693,0), (4126500,258747603193,0), (4277700,253874167318,0), (4296600,208354202443,1), (4596419,133506706334,1), 
  (4788000,102693965068,1), (4819500,26827356943,1), (4926600,128167172443,0), (5087819,260319729209,0), (5541419,73366433834,0), (5623319,34620890459,1), 
  (5887919,75267419459,0), (5953500,169919729443,0), (6171419,272797107584,1), (6190319,70393983584,1), (6848100,171025757443,0), (6990419,244627956959,1), 
  (7131600,206798850568,1), (7194600,55065634318,1), (7273919,82871361959,1), (7733819,307498736084,1), (7891319,177713262959,1), (7906500,136911706318,0), 
  (7982100,314118129943,0), (7998419,348145265084,0), (8265600,349891223068,1), (8473500,208457892568,0), (9289919,289905978209,1), (9324000,315777171943,1), 
  (9340319,348974786084,1), (9415919,257934856334,0), (9623819,187218191084,0), (9856919,325679071334,1), (10549919,329481042584,0), (11088000,19396231318,1), 
  (11494919,269340770084,0), (11598300,227502312193,0), (11614619,185075261834,1), (11655000,90942417568,1), (12045600,228055326193,0), (12064500,182535361318,1), 
  (12140100,455501818,1), (12143819,266368319834,1), (12329100,263828419318,0), (12505500,198261696943,0), (13482000,2114543818,0), (13510919,117089103209,0), 
  (13557600,179320967443,0), (13765500,37887636943,1), (13781819,210030018584,1), (13844819,14401316084,1), (13923000,17840879443,1), (13951919,184833318209,0), 
  (13998600,195047303068,1), (14077919,152862196334,1), (14149800,190173867193,0), (14282100,230820396193,0), (14537819,18203287334,1), (14613419,286449640709,0), 
  (14726819,149889746084,1), (14773500,125160158818,1), (14880600,226499974318,0), (14918400,135460044568,0), (15000300,297493146568,0), (15199319,119819609834,0), 
  (15300119,237957225584,1), (15369419,94622909459,1), (15482819,317349297959,1), (15876000,344119139443,1), (16033500,324072381943,0), (17268300,224391608443,1), 
  (17391719,353951912084,0), (17511419,269686403834,1), (17835300,295937794693,1), (17860500,235244508193,1), (18135119,57536408084,1), (18380819,300586061084,1), 
  (18613919,79760658209,0), (18755100,236350536193,0), (18897419,277290346334,0), (19101600,120390413068,1), (19278000,54823690693,0), (19357319,142631437334,0), 
  (19697519,92238036584,0), (19735319,46718071709,1), (19813500,202236485068,0), (19889100,20156625568,0), (19952100,227709692443,1), (20018819,244247759834,1), 
  (20314919,187079937584,0), (20380500,273782671318,1), (20491319,214177623584,1), (20680319,345864082334,0), (21231000,21815667568,0), (21398519,199557315959,1), 
  (21436319,154037351084,1), (21537119,272174966834,0), (21861000,300914920693,1), (22494719,316623467084,1), (22671119,343721153084,0), (22995000,84721010068,1), 
  (23102100,186060825568,0), (23562000,156267196318,1), (23748419,303904145084,1), (24031919,142147550084,0), (24567419,275734994459,1), (24850919,113978399459,1), 
  (25389000,67439322568,0), (25594319,176849178584,1), (26315100,351965025568,1), (26425919,253268800709,1), (26787600,291824753068,0), (26825400,200784823318,0), 
  (26907300,3531642193,1), (27030719,243521928959,1), (27150419,159256420709,0), (27323100,79951264318,0), (27484319,56568633584,0), (27499500,14384541943,1), 
  (27675900,308104102693,0), (27774119,306392708084,1), (27783000,50157635068,1), (28375200,61010534818,0), (28410419,198831485084,1), (28448219,153311520209,1), 
  (28740600,258816729943,0), (28901819,325644507959,0), (28917000,193250007568,0), (29742300,1976290318,0), (29985419,338121886334,0), (30004319,135718762334,0), 
  (30662100,301675314943,0), (31008600,185715191818,1), (31371419,345725828834,1), (31493700,95228276068,0), (31642319,79380461084,0), (31654919,183969233834,0), 
  (31720500,267561263818,0), (31812419,54183760709,0), (32079600,121254497443,0), (32142600,328807564318,0), (32287500,339107450068,1), (32319000,263240841943,1), 
  (32398319,246840012959,1), (32473919,155800083209,0), (32505419,57985731959,0), (32984219,80209982084,0), (32993100,76840560568,1), (33103919,355230756959,1), 
  (33670919,31717566959,0), (34045200,57899831068,1), (34064100,12379866193,0), (34174919,263119362584,1), (34328700,93672924193,1), (34855319,162332561084,1), 
  (35308919,334665548834,0), (35371919,139036846334,1), (35428619,250400040584,1), (35469000,221591975068,0), (35859600,358704883693,1), (35954100,131105059318,1), 
  (35995619,286173133709,0), (36241319,169936503584,1), (36524819,8179908584,0), (37579500,168537194443,1), (37608419,20657286959,0), (37879319,113598202334,0), 
  (37942319,277255782959,0), (38222100,58003521193,1), (38332919,285931190084,0), (38351819,83528066084,0), (38427419,351774419459,0), (38505600,93776614318,1), 
  (38540819,215214524834,1), (38587500,255809716318,0), (38694600,357149531818,1), (38814300,68856420943,0), (39013319,185144388584,1), (39114119,303282004334,1), 
  (39296819,23387793584,1), (39406500,79709320693,0), (39582900,14142598318,0), (39624419,227691903209,1), (39690000,115482413818,1), (39721500,39615805693,0), 
  (40531619,213071595584,1), (40647600,324141508693,0), (40824000,258574786318,1), (40855500,182708178193,1), (40962600,284047993693,1), (41082300,355041165943,0), 
  (41325419,335011182584,1), (41365800,31527975943,1), (41422500,254254364443,1), (41608919,173254587584,0), (41813100,32080989943,1), (41832000,345847308193,1), 
  (41907600,163767448693,0), (41949119,122861186834,0), (41958000,42380875693,1), (42427919,145085436959,0), (42569100,7713810568,1), (42783300,210393441568,0), 
  (42852600,43486903693,0), (43092000,185473248193,1), (43533000,201199583818,1), (43703100,150806183068,0), (43832819,309572538584,0), (43845419,54875028209,1), 
  (43917300,353485814068,0), (43986600,186579276193,0), (44194500,45145945693,1), (44412419,90648121334,0), (44607719,274628966459,1), (44872319,315275495459,0), 
  (44891219,112872371459,1), (45010919,28606863209,0), (45061319,87675671084,1), (45101700,15905330443,0), (45183600,177938432443,0), (45212519,264882094709,0), 
  (45250319,219362129834,0), (45360000,112371710068,0), (45634619,175743150584,1), (45817319,255135222959,0), (45952200,123224609818,1), (46308719,22661962709,1), 
  (46485119,49759648709,1), (46762319,194994950459,0), (46932419,169798250084,0), (47297819,328582394834,1), (47864819,5069204834,1), (48226500,34949750068,1), 
  (48447000,222456059443,0), (48664919,179303178209,1), (48806100,76149293068,1), (49231919,215076271334,0), (49408319,242173957334,1), (49581000,6262148818,0), 
  (49644000,213815215693,0), (50412600,159101393068,0), (50494500,321134495068,1), (50601600,63188027443,1), (50721300,134181199693,0), (50825819,151963548584,0), 
  (50964419,224581199459,0), (51298319,121893412334,1), (51588119,12431203709,1), (51770819,91823276084,1), (52665419,331900478834,1), (52715819,31683003584,1), 
  (52731000,323899565068,1), (52762500,248032956943,0), (52989300,61079661568,1), (53169419,204015991334,0), (53289119,119750483084,1), (53329500,319579143193,0), 
  (53720100,97405768693,1), (53739000,51885803818,0), (53814600,229092227443,1), (54003600,133178861818,1), (54101819,39286946084,1), (54822600,316364749318,1), 
  (54901919,213520919459,0), (55156500,230751269443,0), (55307700,225877833568,0), (55440000,266524362568,1), (55456319,144705239834,0), (55610100,216130961818,1), 
  (55673100,64397745568,1), (55802819,146606225459,1), (55824300,59524309693,1), (55893600,251904054943,0), (55956600,100170838693,0), (56212319,312164791709,0), 
  (56287919,221124861959,0), (56807100,207490118068,0), (56873819,54494831084,1), (56952000,217790003818,0), (57043919,29298130709,1), (57157319,252024519209,0), 
  (57988919,328444141334,0), (58142700,224322481693,1), (58401000,320788861318,1), (58618919,168588531959,0), (58684500,356561954443,1), (59242619,315724819334,1), 
  (60055319,235261282334,0), (60713100,141474071818,0), (61372019,26913257834,1), (61472819,145050873584,1), (61551000,279139994443,0), (61563600,248793351193,1), 
  (61579919,315482875709,1), (61705919,283511753834,0), (61756319,342580561709,1), (61989419,121755158834,1), (62036100,188653078693,1), (62146919,351255968834,1), 
  (62319600,224426171818,1), (62354819,280539303584,0), (62732819,184625937959,1), (62827319,250469167334,1), (63438419,293016681959,0), (63535500,170265363193,1), 
  (63661500,226085213818,0), (63942419,165132194459,0), (64896300,126404440318,0), (65019719,125315186459,0), (65158319,197932837334,1), (65179800,162177533443,0), 
  (65236500,25617638818,1), (65488500,137257340068,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1058696914275, 812258677574, [
  (22680,97294527674,1), (38999,940028354437,0), (45360,441027292049,0), (68040,784760056424,1), (90720,69795906524,1), (113400,413528670899,0), 
  (136080,757261435274,0), (158760,42297285374,0), (181440,386030049749,0), (197759,555047658337,1), (204120,729762814124,0), (249480,358531428599,1), 
  (272160,702264192974,1), (294840,1045996957349,1), (317520,331032807449,1), (340200,674765571824,0), (356519,170066962237,0), (362880,1018498336199,0), 
  (385560,303534186299,0), (408240,647266950674,0), (430920,990999715049,1), (453600,276035565149,0), (476280,619768329524,0), (498960,963501093899,0), 
  (515279,843783180412,0), (521640,248536943999,1), (544320,592269708374,1), (567000,936002472749,0), (589680,221038322849,1), (612360,564771087224,1), 
  (635040,908503851599,0), (657720,193539701699,0), (674039,458802484312,1), (703080,881005230449,1), (725760,166041080549,1), (748440,509773844924,0), 
  (771120,853506609299,1), (793800,138542459399,1), (816480,482275223774,0), (832799,73821788212,0), (839160,826007988149,1), (861840,111043838249,1), 
  (884520,454776602624,0), (907200,798509366999,0), (929880,83545217099,0), (952560,427277981474,0), (975240,771010745849,0), (991559,747538006387,0), 
  (997920,56046595949,0), (1020600,399779360324,0), (1043280,743512124699,0), (1065960,28547974799,1), (1088640,372280739174,1), (1111320,716013503549,0), 
  (1134000,1049353649,0), (1150319,362557310287,0), (1156680,344782118024,1), (1179360,688514882399,1), (1202040,1032247646774,0), (1224720,317283496874,1), 
  (1270080,1004749025624,0), (1292760,289784875724,0), (1309079,1036273528462,1), (1315440,633517640099,1), (1338120,977250404474,1), (1360800,262286254574,1), 
  (1383480,606019018949,1), (1428840,234787633424,1), (1451520,578520397799,0), (1467839,651292832362,0), (1474200,922253162174,0), (1519560,551021776649,1), 
  (1542240,894754541024,1), (1564920,179790391124,1), (1587600,523523155499,1), (1610280,867255919874,0), (1626599,266312136262,0), (1632960,152291769974,1), 
  (1678320,839757298724,0), (1701000,124793148824,1), (1723680,468525913199,0), (1746360,812258677574,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 918651032524, [
  (526619,56747471162,0), (1547219,79144538162,1), (1701000,993307922524,1), (3402000,1067964812524,0), (3588419,123938672162,1), (5119319,157534272662,1), 
  (5953500,102091298149,0), (6139919,179931339662,1), (6650219,191129873162,1), (6804000,139419743149,0), (8505000,214076633149,1), (8691419,235924007162,1), 
  (11242919,291916674662,0), (11753219,303115208162,1), (11907000,363390413149,0), (12263519,314313741662,0), (12757500,400718858149,0), (13608000,438047303149,0), 
  (13794419,347909342162,0), (14458500,475375748149,0), (16159500,550032638149,0), (16345919,403902009662,0), (17010000,587361083149,0), (18387119,448696143662,0), 
  (18711000,662017973149,0), (18897419,459894677162,1), (19407719,471093210662,0), (20412000,736674863149,1), (22979819,549482945162,1), (24510719,583078545662,0), 
  (26365500,997973978149,1), (26551919,627872679662,0), (27216000,1035302423149,0), (28082819,661468280162,0), (28917000,32100463774,1), (29613719,695063880662,0), 
  (29767500,69428908774,1), (30124019,706262414162,1), (30618000,106757353774,1), (31654919,739858014662,0), (32319000,181414243774,0), (34020000,256071133774,1), 
  (34206419,795850682162,1), (34716719,807049215662,1), (34870500,293399578774,1), (35721000,330728023774,0), (36571500,368056468774,0), (36757919,851843349662,1), 
  (37422000,405384913774,0), (41860919,963828684662,1), (42525000,629355583774,1), (43375500,666684028774,0), (44226000,704012473774,1), (45076500,741340918774,1), 
  (45433019,1042218419162,0), (45943319,1053416952662,0), (46777500,815997808774,0), (46963919,1075814019662,1), (49329000,927983143774,1), (49515419,53947837787,1), 
  (50179500,965311588774,1), (51030000,1002640033774,0), (51880500,1039968478774,1), (52066919,109940505287,0), (52731000,1077296923774,1), (54432000,74094964399,0), 
  (54618419,165933172787,1), (55128719,177131706287,0), (55282500,111423409399,0), (56983500,186080299399,0), (57834000,223408744399,1), (59535000,298065634399,0), 
  (59721419,277918507787,0), (60231719,289117041287,1), (62086500,410050969399,0), (62783219,345109708787,1), (62937000,447379414399,1), (63803819,367506775787,1), 
  (64824419,389903842787,1), (65334719,401102376287,1), (65488500,559364749399,1), (65845019,412300909787,0), (66339000,596693194399,0), (67189500,634021639399,1), 
  (67375919,445896510287,1), (67886219,457095043787,0), (69741000,746006974399,1), (70437719,513087711287,0), (70591500,783335419399,1), (71458319,535484778287,0), 
  (72478919,557881845287,0), (72989219,569080378787,1), (73143000,895320754399,0), (74844000,969977644399,0), (75540719,625073046287,0), (76545000,1044634534399,0), 
  (77395500,4104130024,1), (78092219,681065713787,1), (78246000,41432575024,0), (79623119,714661314287,1), (80133419,725859847787,1), (80643719,737058381287,0), 
  (80797500,153417910024,0), (81154019,748256914787,0), (81648000,190746355024,0), (81664319,759455448287,1), (82498500,228074800024,0), (83195219,793051048787,1), 
  (83349000,265403245024,1), (85050000,340060135024,0), (85236419,837845182787,0), (85900500,377388580024,1), (87601500,452045470024,0), (87787919,893837850287,0), 
  (88298219,905036383787,0), (88452000,489373915024,0), (89302500,526702360024,1), (89318819,927433450787,0), (90153000,564030805024,1), (90339419,949830517787,1), 
  (91003500,601359250024,1), (91854000,638687695024,0), (95442419,1061815852787,0), (95952719,1073014386287,0), (96106500,825329920024,1), (96957000,862658365024,1), 
  (96973319,17552603912,0), (97483619,28751137412,1), (97807500,899986810024,0), (97993919,39949670912,0), (98504219,51148204412,1), (98658000,937315255024,0), 
  (99508500,974643700024,1), (100359000,1011972145024,0), (100545419,95942338412,1), (101055719,107140871912,1), (102910500,46098630649,1), (103096919,151935005912,1), 
  (103761000,83427075649,0), (106158719,219126206912,0), (106312500,195412410649,0), (106669019,230324740412,1), (107163000,232740855649,0), (107179319,241523273912,0), 
  (108013500,270069300649,1), (108199919,263920340912,1), (108864000,307397745649,0), (113116500,494039970649,1), (113813219,387104209412,1), (113967000,531368415649,1), 
  (115668000,606025305649,1), (115854419,431898343412,1), (116364719,443096876912,1), (116518500,643353750649,1), (118219500,718010640649,1), (118405919,487891010912,0), 
  (118916219,499089544412,1), (119070000,755339085649,1), (120771000,829995975649,1), (120957419,543883678412,0), (121467719,555082211912,1), (122472000,904652865649,0), 
  (123322500,941981310649,0), (123508919,599876345912,1), (124019219,611074879412,0), (124173000,979309755649,0), (125039819,633471946412,0), (126060419,655869013412,1), 
  (126724500,13436241274,0), (127081019,678266080412,0), (127575000,50764686274,0), (128425500,88093131274,1), (130126500,162750021274,1), (131163419,767854348412,1), 
  (131673719,779052881912,1), (131827500,237406911274,0), (132694319,801449948912,0), (133714919,823847015912,1), (134225219,835045549412,0), (134379000,349392246274,1), 
  (134735519,846244082912,0), (135245819,857442616412,1), (136266419,879839683412,1), (138631500,536034471274,1), (138817919,935832350912,1), (141183000,648019806274,1), 
  (141369419,991825018412,1), (141879719,1003023551912,0), (142390019,1014222085412,1), (143734500,760005141274,0), (143920919,1047817685912,1), (144585000,797333586274,1), 
  (145435500,834662031274,1), (146286000,871990476274,0), (146472419,25951504037,1), (146982719,37150037537,1), (147136500,909318921274,1), (149534219,93142705037,0), 
  (150554819,115539772037,0), (151389000,18102296899,1), (152085719,149135372537,0), (152239500,55430741899,1), (154791000,167416076899,0), (155641500,204744521899,0), 
  (156492000,242072966899,0), (157188719,261120707537,0), (157342500,279401411899,1), (159229919,305914841537,0), (159740219,317113375037,0), (159894000,391386746899,0), 
  (160744500,428715191899,0), (161595000,466043636899,0), (162445500,503372081899,1), (163312319,395503109537,0), (164843219,429098710037,1), (165863819,451495777037,0), 
  (166698000,690014306899,1), (167394719,485091377537,1), (167548500,727342751899,0), (168415319,507488444537,1), (169249500,801999641899,0), (169435919,529885511537,0), 
  (169946219,541084045037,0), (170100000,839328086899,0), (170966819,563481112037,1), (171801000,913984976899,1), (171987419,585878179037,0), (172497719,597076712537,0), 
  (172651500,951313421899,0), (174352500,1025970311899,0), (175049219,653069380037,0), (175203000,1063298756899,0), (176904000,60096797524,1), (177090419,697863514037,1), 
  (177754500,97425242524,1), (179641919,753856181537,1), (180152219,765054715037,0), (180306000,209410577524,1), (181172819,787451782037,0), (182007000,284067467524,0), 
  (182703719,821047382537,1), (184558500,396052802524,1), (184744919,865841516537,0), (185255219,877040050037,0), (185409000,433381247524,0), (186259500,470709692524,1), 
  (187296419,921834184037,1), (187960500,545366582524,0), (189847919,977826851537,0), (190358219,989025385037,1), (190512000,657351917524,1), (192213000,732008807524,0), 
  (192399419,1033819519037,0), (192909719,1045018052537,0), (193063500,769337252524,0), (195461219,23151870662,1), (195615000,881322587524,0), (196465500,918651032524,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (3233576548125, 446712803776, [
  (1036919,1769527291613,0), (2114219,2041402799363,0), (2778300,771159204901,1), (3969000,1372147169401,1), (6139919,3057358644113,1), (6423419,3128904830363,0), 
  (11242919,1111613448488,0), (12547019,1440725905238,0), (13891500,2068944809401,1), (16345919,2399444800988,1), (18257400,2116849647151,1), (20638800,85249028026,0), 
  (21448919,453699605363,1), (23603519,997450620863,0), (24607800,1010683393651,1), (25304519,1426727738363,1), (26551919,1741530957863,1), (30407519,2714559090863,0), 
  (36514800,553409942401,1), (36644519,1054998640238,1), (37705500,1154397906901,0), (38912519,1627368130238,0), (42427919,2514540839738,1), (42938219,2643323974988,1), 
  (47530919,568795644113,1), (48421800,96136491151,0), (50592719,1341494455613,0), (52633919,1856626996613,1), (53184600,2500088349151,1), (53581500,1622558821276,1), 
  (54051419,2214357927863,0), (54375300,3101076313651,0), (55185419,2500542672863,1), (55695719,2629325808113,1), (59154419,268612732238,1), (60328800,2872439588026,1), 
  (66282300,2643802862401,1), (71442000,936648644401,1), (71838900,59119116526,1), (74220300,1261095045526,1), (75411000,1862083010026,0), (77185019,1585373629613,0), 
  (78189300,2186529411151,1), (80133419,2329453966613,0), (81607619,2701494135113,0), (83138519,3087843540863,0), (84142800,1957892685526,0), (85803419,526801143488,1), 
  (89302500,250738467526,1), (89699400,2606785487776,0), (90096300,1729255959901,0), (90226019,1642921648988,0), (92323919,2172363427238,1), (92494019,2215291138988,1), 
  (93271500,1176172833151,0), (96009419,3102463848488,1), (98107319,398329078613,0), (102700019,1557377295863,1), (103194000,1872970473151,0), (103380419,1729088142863,0), 
  (106215419,2444550005363,1), (107122619,2673497801363,1), (107163000,2798404838776,1), (107956800,1043345783026,1), (108766919,3088465681613,0), (109277219,3217248816863,1), 
  (109941300,3122851239901,1), (111132000,490262656276,1), (115741019,1614925315238,0), (121054500,1187060296276,0), (123508919,341714270363,1), (125023500,2112494661901,0), 
  (125420400,1234965134026,1), (127801800,2436941063026,0), (128992500,3037929027526,1), (136720019,442190001488,0), (137570519,656828560238,0), (142487100,2304114012901,0), 
  (142884000,1426584485026,0), (143677800,2905101977401,0), (144868500,272513393776,0), (146075519,2803214147738,1), (148910519,285099462113,0), (151688819,986252087363,1), 
  (154693919,1744641661613,0), (155584800,2447828526151,1), (160347600,1618203836026,1), (160704119,27844261988,1), (160744500,740674308151,0), (161141400,3096721328401,1), 
  (162348419,442812142238,0), (162729000,2820179765026,0), (166317419,1444458749738,1), (167491800,1990555074901,1), (168868919,2088374425988,1), (172554419,3018474847238,1), 
  (174425519,257103128363,1), (177090419,929637279113,0), (181383300,379210532401,1), (182476919,2289014817863,0), (185352300,1304644898026,0), (186049019,3190496764613,0), 
  (190301519,1030113010238,1), (191152019,1244751568988,1), (191305800,1076008172401,0), (196068600,246383482276,1), (196862400,1724900974651,0), (197259300,847371446776,0), 
  (198450000,1448359411276,1), (200434500,294288320026,0), (209166300,390097995526,0), (209863019,2733223313363,0), (213378419,386819474738,0), (215929919,1030735150988,0), 
  (217104300,2240966726776,1), (218295000,2841954691276,1), (219898919,2032381758488,1), (220749419,2247020317238,0), (222450419,2676297434738,1), (226135919,372821307863,1), 
  (227026800,2937764366776,0), (228217500,305175783151,1), (231749219,1789435795613,1), (232186500,1230610148776,0), (232583400,353080620901,1), (236155500,2156044514401,0), 
  (238933800,2480490915526,0), (243883019,1618036018988,0), (244733519,1832674577738,0), (250840800,2023217464276,1), (252031500,2624205428776,0), (253238519,745483617113,0), 
  (256640519,1604037852113,0), (261856919,2920487679113,0), (262747800,1565944013026,0), (263444519,87569773988,0), (263841419,187734434738,0), (266959919,974742483488,1), 
  (267867119,1203690279488,0), (268304400,2214836815276,1), (269511419,1618658159738,0), (270248519,1804678243988,1), (271876500,784224160651,0), (273480419,2620304767238,1), 
  (274654800,1108670561776,0), (276031919,30643895363,1), (276485519,145117793363,0), (281588519,1432949145863,0), (281799000,1481021800651,1), (285768000,2406456166276,0), 
  (288546300,2730902567401,1), (289639919,231284287238,0), (292515300,422760384901,0), (294459419,1447569453488,0), (298468800,194123659276,1), (300850200,1396099588276,0), 
  (303628500,1720545989401,0), (304025400,843016461526,1), (305613000,566474898151,0), (306406800,2044992390526,0), (310222019,2191960860863,1), (312319919,2721402639113,0), 
  (316329300,2741790030526,0), (317520000,109201446901,1), (318727019,1104769900238,1), (321092100,1912165340401,1), (322282800,2513153304901,1), (323092919,2206581168488,0), 
  (323473500,3114141269401,0), (323830019,2392601252738,0), (325458000,1960070178151,1), (328236300,2284516579276,1), (329613419,618566904113,1), (334189800,2055879853651,0), 
  (335170019,2020872154613,1), (335380500,2656867818151,0), (335396819,2078109103613,1), (338912219,2965281813113,0), (339349500,348725635651,1), (339746400,2704772655901,0), 
  (342824519,719042635238,0), (343221419,819207295988,1), (351046019,2793882036488,0), (353030519,61128792113,1), (354431700,2571945605776,1), (357606900,2018862479026,1), 
  (363803519,2779883869613,1), (365901419,75749099738,1), (369910800,684059499901,0), (370607519,1263415791488,0), (372308519,1692692908988,1), (374009519,2121970026488,1), 
  (374673600,3088011357901,1), (375070500,2210481830026,1), (375864300,455422774276,0), (377055000,1056410738776,0), (377411519,2980524261488,1), (377848800,2534928231151,0), 
  (379039500,3135916195651,1), (381210419,705666609113,1), (381817800,226786048651,1), (383648519,1320963810863,0), (386880419,2136590334113,1), (388978319,2666032112363,1), 
  (390339119,3009453806363,1), (392493719,319628273738,0), (395709300,1849018054276,1), (396900000,2450006018776,0), (399678300,2774452419901,1), (403096619,2995455639488,0), 
  (406612019,649051800863,0), (407802719,949545783113,1), (408013200,514215075151,0), (410394600,1716191004151,0), (410791500,838661476276,1), (414760500,1764095841901,1), 
  (417214919,91302618488,0), (417385019,134230330238,1), (418008719,291631939988,0), (419482919,663672108488,0), (420560219,935547616238,0), (423492300,1859905517401,0), 
  (424585919,1951503460988,0), (424683000,2460893481901,0), (424869419,2023049647238,1), (425890019,2280615917738,0), (428652000,152751299401,1), (429445800,1631268791776,0), 
  (431430300,477197700526,1), (432694019,764147839613,0), (435399300,1402632066151,0), (439894919,2581420970363,1), (440461919,2724513342863,0), (441199019,2910533427113,1), 
  (441352800,1173995340526,1), (442543500,1774983305026,1), (446512500,2700417670651,0), (446909400,1822888142776,1), (446982419,1136499078488,0), (447152519,1179426790238,1), 
  (449290800,3024864071776,1), (449987519,1894888652738,1), (451575119,2295547295738,0), (459213300,488085163651,0), (460193519,1236974809613,0), (461384219,1537468791863,0), 
  (461594700,1690061092651,0), (464373000,2014507493776,0), (464769900,1136977965901,0), (465166800,259448438026,0), (465296519,2524806162113,1), (467151300,2338953894901,0), 
  (467394419,3054247940363,0), (470796419,679225627238,1), (473064419,1251595117238,0), (474141719,1523470624988,1), (477073800,3035751534901,0), (478167419,2539426469738,0), 
  (478450919,2610972655988,1), (479471519,2868538926488,1), (483270419,593681274113,1), (484218000,174526225651,1), (484574519,922793730863,1), (486202500,2254031682526,1), 
  (486275519,1352070848363,0), (488373419,1881512626613,1), (494934300,2349841358026,0), (497502119,951723275738,0), (498579419,1223598783488,1), (500094000,642687140026,1), 
  (500490900,2998734160276,1), (503569019,2482811661488,0), (504063000,1568121505651,0), (507538019,250881720863,0), (510259619,937725108863,0), (513985500,2264919145651,1), 
  (514455419,1996608665363,1), (514965719,2125391800613,1), (517954500,3190353511276,1), (518748300,1435294455526,1), (519939000,2036282420026,1), (520975919,408594400988,1), 
  (521923500,882211328776,0), (523981019,1166983975238,1), (524661419,1338694822238,0), (525171719,1467477957488,0), (531748919,3127349478488,0), (531846000,1579008968776,0), 
  (532826219,165648438113,1), (535418100,148396314151,0), (535815000,2504443334401,1), (537929219,1453479790613,1), (538156019,1510716739613,1), (538593300,2828889735526,0), 
  (539784000,196301151901,0), (539857019,1939993857113,1), (542238419,2540981821613,0), (542562300,520747553026,1), (548515800,292110827401,0), (549706500,893098791901,1), 
  (553675500,1818533157526,1), (554072400,941003629651,0), (557263919,3099353144738,0), (557644500,2743967523151,0), (559418519,409527612113,1), (561119519,838804729613,1), 
  (567356519,2412820827113,0), (568547219,2713314809363,1), (571932900,255093452776,1), (572329800,2611140473026,0), (572459519,467075631488,1), (574727519,1039445121488,0), 
  (577959419,1855071644738,1), (578753219,2055400966238,0), (585613919,553242125363,1), (588335519,1240085513363,1), (589396500,446712803776,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 601143269974, [
  (1944119,431246694887,0), (2778300,2519514272599,1), (3458700,547639165474,1), (8691419,1297888759637,0), (10279019,1692014924762,0), (14742000,2069395439974,1), 
  (15309000,3120813307474,0), (16386300,1884930707599,0), (19788300,1726284816349,1), (20201519,113332771637,1), (20412000,2882844470599,1), (20979000,700685789974,0), 
  (22186019,3031172889137,0), (24948000,1593457766224,0), (26478900,1198709460349,1), (28293300,1329670088224,0), (29143800,2906796889474,1), (32602500,2853292784974,1), 
  (33396300,1091701251349,1), (34076700,2353402692349,1), (37665119,1215144039887,1), (37705500,2615323948099,1), (38062019,505281444137,0), (40200300,774409468849,0), 
  (44412419,2081786104637,0), (46000019,2475912269762,1), (46153800,2113567433224,1), (50122800,3006339409474,0), (51159719,2948428169387,0), (51953519,1528702977887,0), 
  (51993900,8865275974,0), (54658800,1716952705099,1), (55922519,897230116637,0), (57907019,581493686012,1), (58303919,3105207638387,0), (58684500,2714866468099,0), 
  (62272919,2473734777137,0), (63163800,1320337976974,0), (63787500,2476897631224,0), (63860519,2867860942262,1), (66241919,1842261915887,0), (68323500,1187510926849,1), 
  (75581100,1711353438349,0), (75767519,973442358512,1), (76164419,263579762762,0), (77508900,2052597639724,1), (80133419,2865683449637,0), (80740800,1578526388224,0), 
  (81081000,2209377108724,1), (81721019,26233066637,1), (84102419,2234210588387,0), (86184000,1971408271849,1), (86880719,498748966262,0), (87674519,2312600322887,1), 
  (88678800,130493792599,1), (90946800,1102588714474,0), (91643519,1681127461637,0), (98601300,2362423733224,1), (99581519,418181739137,0), (105535019,2704548995387,1), 
  (109504019,2073076134137,0), (109941300,755745246349,0), (111488519,1757339703512,1), (111982500,1307273021224,0), (115044300,517776409474,0), (117442019,810130411637,1), 
  (120884400,1646650800349,1), (123549300,121161681349,1), (124116300,1172579548849,0), (125590500,672689456224,0), (125987400,1408681963474,0), (126951300,3196092338224,1), 
  (129219300,934610711974,0), (129349019,2149288376012,1), (129745919,1439425780262,0), (132111000,3063265288099,1), (133245000,1932524474974,1), (133641900,2668516982224,1), 
  (133714919,807952919012,1), (136306800,1143027863224,1), (137497500,117428836849,0), (137781000,643137770599,0), (140559300,2561508773224,1), (141256019,254869792262,1), 
  (142884000,405168933724,0), (143847900,2192579308474,1), (144471600,115562414599,1), (144828119,333259526762,0), (144868500,851554921849,1), (147606419,1831374452762,0), 
  (153163019,1594027756637,0), (153316800,349798406974,1), (158322719,2066543656262,0), (163522800,3107437281349,0), (164203200,1135562174224,1), (165070019,2933185721012,0), 
  (165466919,2223323125262,0), (166924800,2948791390099,1), (169435919,1591850264012,0), (169986600,2159294778349,1), (170326800,2790145498849,1), (171023519,1985976429137,0), 
  (173404919,960377402762,0), (175089600,1921325941474,1), (175486500,2657318448724,0), (176183219,2458492328762,0), (177697800,290695035724,1), (180946019,407294276012,0), 
  (181723500,1288608798724,1), (182930519,91557845387,0), (183327419,2615271797762,0), (185692500,2181380774974,0), (186259500,3232798642474,1), (187223400,1786632469099,0), 
  (188244000,445608082474,0), (188884019,2377925101637,0), (189037800,1917593096974,0), (194043719,2850441001262,0), (198109800,2572396236349,1), (198733500,495379342474,0), 
  (198806519,799242948512,1), (203172419,2691484039637,1), (205156919,2375747609012,0), (212698019,1822664482262,0), (215403300,2304875713849,0), (216667019,1191191621012,0), 
  (219048419,165592594637,1), (219145500,2777080543099,0), (219429000,69212928724,0), (220506300,2066906876974,1), (223017419,2767696281512,1), (224605019,3161822446637,0), 
  (226986419,2136223420262,0), (229068000,1775433935599,0), (236908919,557541267137,0), (238893419,241804836512,1), (240877919,3159644954012,1), (241485300,2166449396974,1), 
  (241825500,2797300117474,0), (244660500,1587236358724,1), (244846919,2528172092762,1), (244944000,2112945292474,1), (248419019,2606561827262,0), (249423300,718416801349,0), 
  (250047000,1874976455599,0), (254769419,949489939637,0), (259345800,2950346741974,0), (260326019,712143243512,1), (262707419,2920120765262,1), (264448800,2712377905099,0), 
  (265485719,1184659143137,0), (270685800,1343668255099,1), (275788800,1105699418224,1), (278186519,1104091916012,0), (280567919,78492889637,1), (281628900,2234573809099,1), 
  (283346219,1576607815637,0), (284293800,709084690099,0), (286335000,1260612464974,0), (287695800,550438798849,1), (288036000,1181289519349,0), (288319500,1706998453099,1), 
  (288886500,2758416320599,1), (289963800,1522533720724,0), (292855500,417611748724,1), (294459419,1101914423387,1), (296047019,1496040588512,0), (296200800,153824070724,0), 
  (297051300,1730950871974,1), (298525500,1231060779349,0), (301206719,1968556488137,0), (302000519,548831296637,0), (304592400,2780502317224,0), (305572619,627221031137,0), 
  (305896500,1965186864349,0), (305969519,3150934983512,0), (310335419,1809599526512,1), (312319919,1493863095887,0), (315819000,963540256849,1), (319067219,2360505160637,0), 
  (319861019,940779969137,0), (323433119,1019169703637,1), (323830019,309307107887,1), (326211419,2517284629637,0), (329710500,854665625599,1), (330180419,1885811768387,1), 
  (331071300,144491959474,1), (331695000,1301051613724,1), (341901000,825113939974,1), (342468000,1876531807474,0), (344071919,2909233302137,0), (348040919,2277760440887,1), 
  (348988500,1033531091224,0), (349782300,2505516105724,0), (350632800,849066358849,1), (354091500,795562254349,0), (355582019,1724677314137,1), (359154119,1803067048637,1), 
  (359551019,1093204452887,0), (362880000,924656459974,0), (365901419,2669709113387,1), (366508800,1186577715724,0), (372648719,302774630012,0), (373482900,1184711293474,0), 
  (375070500,895104774349,1), (377014619,2195015721137,0), (379396019,1169416694762,1), (379792919,459554099012,0), (383761919,3061657785887,1), (384312600,1865333273974,1), 
  (385276500,419167100599,0), (387730919,2430184924637,1), (390112319,1404585898262,0), (393498000,2730419986849,1), (393894900,232835945974,1), (394858800,2020246320724,0), 
  (397070100,2887199455849,1), (397126800,2992341242599,1), (397256519,1561365367262,0), (397653419,851502771512,0), (399637919,535766340887,0), (401622419,220029910262,0), 
  (405405000,2175159367474,0), (408369719,1086671975012,0), (408466800,1385662755724,0), (410791500,2462899464349,0), (411755400,1016733290974,1), (416461500,42771946849,1), 
  (417498419,927715013387,1), (419482919,611978582762,1), (421070519,1006104747887,1), (422982000,2433347778724,0), (426230219,1478620647512,1), (427024019,58895456012,1), 
  (432977519,2345262712262,1), (436533300,1693622426974,1), (437343419,1003927255262,1), (438234300,1614299481349,1), (438931019,1398053420387,0), (442373400,2822496817849,1), 
  (443693819,2580431915762,0), (445038300,1297007698849,1), (448780500,1769212528099,1), (450708300,2110456729474,0), (450838019,2737211384762,1), (451234919,2027348789012,1), 
  (453219419,1711612358387,0), (453600000,1005534757474,1), (454167000,2056952624974,0), (455130900,610786451599,0), (455203919,1395875927762,0), (456791519,1790002092887,0), 
  (457795800,2318873880724,1), (458986500,1293274854349,1), (459172919,764403066512,1), (459270000,1818983788099,0), (462728700,1765479683599,0), (462745019,842792801012,0), 
  (465960600,1291408432099,1), (466357500,2027400939349,1), (466641000,2553109873099,1), (469095419,2419297461512,0), (471079919,2103561030887,1), (479811719,2654466665012,0), 
  (483310800,1129029696349,0), (484574519,603268612262,1), (486955919,2811246134012,1), (491475600,101564247724,0), (494893919,1548300411512,0), (497275319,522701385137,1), 
  (497542500,1651005785599,1), (502362000,887328014974,0), (504419519,679480854137,1), (506160900,1464674630974,1), (509392800,990603379474,0), (515532719,204787461887,0), 
  (517330800,2776147331974,1), (519598800,514665705724,1), (519898619,2097028553012,1), (520295519,1387165957262,0), (523624500,1512579468724,1), (524661419,45830500262,0), 
  (528233519,124220234762,1), (532356300,1536531887599,1), (533393219,596736134387,1), (534187019,2410587491012,0), (534227400,1772634302224,0), (535815000,1483027783099,1), 
  (538156019,1779114629762,0), (538593300,167822237599,0), (540634500,719350012474,1), (543696300,3163429948849,1), (544506419,122042742137,0), (546021000,1007090109349,0), 
  (546094019,516168907262,0), (548475419,2724146429012,0), (549536400,1058727791599,0), (550856819,1698547402637,1), (554242500,84766447474,0), (555603300,2608169329474,1), 
  (558001019,1855326871637,1), (558397919,1145464275887,1), (560382419,829727845262,1), (560763000,2475342279349,0), (562974300,108718866349,1), (566335919,3116095101512,1), 
  (569114219,1380633479387,1), (569211300,1973585764474,0), (571536000,3050822473099,0), (572499900,1604656299724,0), (573123600,2761215953974,1), (573877019,2563011974762,1), 
  (576258419,1537412948387,1), (578242919,1221676517762,1), (580227419,905940087137,0), (587768519,352856960387,1), (589396500,601143269974,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (14012165041875, 12208000281874, [
  (1001700,6179871174874,1), (1131419,939434134337,1), (2737919,11527751248712,0), (3137400,12627219457249,0), (4214700,11167366187374,1), (4344419,8103903321212,0), 
  (6709500,7786653351874,0), (6990419,1640379379337,1), (7084919,3911711567462,1), (7654500,1835358627499,1), (8505000,682842888124,1), (8596919,12228696493712,1), 
  (8691419,487863639962,1), (8977500,4713278046874,0), (10297919,11076180754337,0), (10486919,1606680088712,0), (11585700,1178896446124,1), (11812500,871558915624,0), 
  (11904419,7652332826837,0), (12757500,8932429233124,0), (14266919,8386977362462,0), (14307300,11503011121999,1), (15589919,12161297912462,0), (16688700,8275967051749,0), 
  (16818419,13664286274337,1), (17101919,6466117796837,1), (17274600,12152733445249,1), (18141419,3426441782462,0), (18235919,5697773970587,0), (18862200,10001370731749,0), 
  (18991919,9856266433712,0), (19086419,12127598621837,0), (19807200,4050076007374,1), (20997900,2436553972249,0), (21448919,12862243157462,1), (22075200,976700702374,0), 
  (22207500,5468142156874,1), (22299419,5279902766837,0), (23908500,3163110678124,0), (24472919,1471882926212,1), (24910200,11147146612999,0), (24929100,1780091790874,0), 
  (25795919,5246203476212,0), (26457419,7133363751212,0), (26630100,13487225353999,1), (28347419,10523512388087,0), (28725419,5596676098712,0), (29162700,5384567916124,0), 
  (29197919,2941171997462,0), (29767500,13906444529374,1), (30048419,9370996648712,0), (30240000,3924714646249,1), (30615419,8986824735587,1), (30618000,12753928789999,0), 
  (31465919,1404484344962,0), (32127419,3291644619962,0), (32281200,1158676871749,1), (34962419,1370785054337,0), (35456400,10868116486624,0), (35529419,986613141212,0), 
  (35718419,5529277517462,0), (36533700,9408263216749,1), (36946919,7032265879337,0), (37513919,6648093966212,0), (38364419,13077918617462,1), (38931419,12693746704337,0), 
  (39368700,5566544085499,0), (39781919,5111406313712,0), (40559400,3953022050374,0), (41010419,6614394675587,1), (41769000,6984610234999,1), (42333419,10388715225587,1), 
  (42711419,5461878936212,0), (43110900,495474832249,0), (43281000,264971684374,0), (44226000,8325842001874,0), (44317919,2038031008712,0), (44506919,6580695384962,0), 
  (45227700,2297712894874,0), (45549000,11203761421249,1), (46021500,1222031538124,1), (46585919,501343356212,0), (47042100,13851177692749,0), (48573000,11776649361874,1), 
  (50330700,9394783500499,1), (52731000,10812849649999,0), (53011919,818116688087,1), (53316900,677451001624,1), (53389919,9903445440587,0), (53543700,370113471124,0), 
  (56319419,10253918063087,0), (56508419,784417397462,1), (56983500,5050270953124,1), (57075419,400245484337,1), (57169919,2671577672462,0), (57229200,9388043642374,1), 
  (57642419,16073571212,1), (57928500,13111141270624,1), (59343419,12875722873712,0), (61141500,4086471241249,1), (61422419,6796370844962,1), (62086500,12147341558749,1), 
  (62178419,10954863308087,1), (62559000,2165611675624,0), (63784919,7531015380587,0), (65167200,12643395116749,1), (65485919,6378499641212,1), (65753100,2507996468374,1), 
  (66433500,1585983876874,1), (66714419,7881488003087,1), (67470419,12039980466212,0), (67945500,8878510368124,1), (68002200,8801675985499,1), (68134500,13293117439999,1), 
  (69155100,11910098552749,1), (69171419,10887464726837,0), (70116419,5576456524337,0), (70856100,9605067073999,0), (71404200,4191613027999,1), (71722919,2152608596837,1), 
  (72573419,8582433248087,0), (74179919,5158585320587,0), (74368919,9701249696837,1), (75030419,11588409971837,1), (75316500,12902205668749,1), (75786419,1734737393087,1), 
  (77203919,7780390131212,0), (77301000,10213002276874,0), (78094800,9137320920124,0), (78151500,9060486537499,0), (78510600,13244590461499,0), (78526919,11554710681212,1), 
  (79096500,3109191813124,0), (79755419,13057699043087,1), (80038919,5859530565587,0), (81799200,8788196269249,0), (81928919,9249679202462,1), (82779419,1667338811837,1), 
  (83613600,6329496025249,0), (84196919,7712991549962,0), (85708919,2017811434337,1), (85749300,12776844307624,0), (85862700,12623175542374,0), (85995000,3102451954999,0), 
  (87031919,5792131984337,0), (88130700,9549800237374,0), (88260419,7295120346212,0), (89299919,4255444331837,1), (89302500,3291167982499,1), (90115200,6860596845499,1), 
  (90304200,11275203917374,0), (90433919,3487100505587,1), (90528419,5758432693712,1), (91249200,5323909192999,1), (91945919,11804085431837,1), (92512919,11419913518712,1), 
  (92950200,3018877714249,1), (93363419,3837573128087,0), (93517200,2250533887999,1), (94140900,1405355679124,0), (94591919,5340561489962,0), (95218200,13957667451124,1), 
  (95442419,11770386141212,0), (95914919,9114882039962,1), (96352200,12420979798624,0), (96371100,3053924976499,0), (96957000,6930691369999,1), (97486200,10884292146124,0), 
  (97899419,764197823087,1), (97993919,3035530011212,0), (98072100,748893497749,0), (98088419,5306862199337,1), (99130500,8656095049999,0), (99603000,12686530208749,0), 
  (99789419,4154346459962,1), (100623600,11303511321499,1), (100639919,10584171111212,1), (101209500,1168112673124,1), (101490419,3001830720587,1), (102057419,2617658807462,0), 
  (102154500,9228982990624,1), (103002419,11318815646837,1), (103912200,6847117129249,0), (105140700,511650491749,0), (106309919,6742451979962,1), (106312500,8265183278749,1), 
  (106404419,9013784168087,1), (106593419,13556448544337,1), (107160419,13172276631212,1), (107254919,1431443777462,0), (107975700,10682096402374,1), (108955919,278928038087,0), 
  (110089919,13522749253712,1), (110373419,6324580776212,1), (110565000,2502604581874,1), (110810700,6840377271124,0), (111415500,1350088842499,0), (113078700,3767001966124,0), 
  (113302919,6675053398712,0), (114118200,7029093298624,1), (114723000,1538804869999,0), (115346700,693626661124,0), (115476419,2867033558087,1), (115668000,9599675187499,1), 
  (115759919,9681030122462,1), (115932600,4570393054624,0), (115948919,211529456837,0), (116991000,12477594606874,0), (117366419,6257182194962,1), (118465200,10479900658624,0), 
  (119350919,11918663019962,0), (119542500,9020047388749,1), (120015000,13050482547499,0), (120768419,3952150716212,1), (120862919,6223482904337,1), (121051919,10766147280587,0), 
  (121527000,6330843996874,1), (124453919,8461115801837,0), (124831919,3534279512462,0), (124985700,1643946656749,1), (125115419,10348276076837,1), (125304419,878775411212,0), 
  (127761419,3884752134962,1), (127950419,8427416511212,1), (129370500,372809414374,1), (131978700,10850592855499,0), (132013919,8009545307462,0), (132678000,561525441874,0), 
  (133620419,4585697379962,1), (133714919,6857029568087,1), (135226919,1161849452462,0), (135510419,7975846016837,1), (136231200,5088014158624,0), (136609200,13917228302374,0), 
  (136927919,9333713087,0), (137195100,3781829653999,1), (138156419,1512322074962,0), (138723419,1128150161837,0), (138912419,5670814538087,1), (139387500,10152343553749,1), 
  (139444200,10075509171124,0), (139576500,554785583749,0), (140597100,13183931738374,0), (141274919,6405459073712,1), (141558419,13219455638087,1), (141712200,7002133866124,0), 
  (142030919,10563951536837,0), (142298100,10878900259624,1), (143259419,12066939898712,0), (143885700,8727537546124,1), (144830700,2776242821749,1), (146377919,2947911855587,0), 
  (146472419,5219244043712,1), (146758500,163873812499,0), (147228419,9377736506837,1), (147231000,4194308971249,1), (148173419,4066728304337,0), (148932000,1889277492499,1), 
  (149536800,10411154105749,1), (149933700,9873313427374,0), (149952600,506258605249,0), (151067700,8336625774874,1), (153370919,2880513274337,0), (154091700,8909513715499,1), 
  (154788419,8926166012462,1), (154791000,12632611343749,1), (157304700,13897008727999,1), (158473919,13435131098087,0), (159572700,10823633422999,1), (159702419,925954418087,0), 
  (159891419,5468618794337,1), (159894000,5717516907499,0), (159985919,7739950982462,1), (160744500,4565001168124,1), (161557200,8134430031124,0), (161970419,13401431807462,1), 
  (162537419,13017259894337,1), (162691200,6597742378624,1), (163881900,4984220343499,0), (163954919,5050747590587,1), (164805419,11480572241837,1), (164959200,3524367073624,0), 
  (165183419,6553735952462,1), (165942000,6863292788749,0), (166792500,5710777049374,1), (168304500,13003303540624,0), (168679919,6520036661837,1), (168928200,12158125331749,0), 
  (169341419,8407196936837,0), (169514100,2022726683374,0), (169530419,12949861313087,0), (170251200,1023879709249,0), (171101700,13883529011749,0), (171609419,6870509284337,0), 
  (172651500,2441945858749,1), (173124000,6472381017499,0), (173499419,10260657921212,1), (173593919,12531990109337,1), (173596500,10502816176249,1), (174444419,4949649718712,1), 
  (175354200,8120950314874,0), (176334419,8339798355587,1), (176428919,10611130543712,1), (177562919,9842786717462,1), (178340400,13415782857874,0), (178413419,2260446326837,0), 
  (178567200,13108445327374,1), (178696919,9074442891212,0), (179830919,8306099064962,0), (180397919,7921927151837,0), (182252700,8114210456749,1), (182479500,7806872926249,0), 
  (182665919,6385239499337,0), (182857500,2623922028124,1), (183802500,10684792345624,1), (185217419,11662548411212,0), (185314500,3965153794999,0), (185560200,8302926484249,0), 
  (185595419,6735712121837,0), (186445919,13165536773087,1), (186918419,10510032671837,0), (187582500,891778489999,1), (188111700,4845379266124,0), (188905500,3769697909374,1), 
  (189812700,2540347787374,0), (190792919,5549497091837,0), (190984500,10293880574374,1), (191457000,312150691249,1), (192304919,13866482018087,1), (192493919,4396981352462,1), 
  (192969000,7604677182499,1), (193214700,11942449871749,0), (195139919,11945622452462,0), (195293700,4454467494874,1), (195879600,8331233888374,0), (196465500,12208000281874,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (14012165041875, 12427787039153, [
  (189000,11915557821653,1), (658919,10244171133439,1), (850500,10122755560403,0), (1112519,9629496072439,0), (1131419,262441250314,1), (2737919,2756188756564,1), 
  (3213000,3719890341653,0), (3682919,10817059074064,0), (5988719,3021739166689,1), (6048000,10048617121028,0), (6709500,8255814859778,0), (7840919,9853259362189,0), 
  (7843500,5182439554778,0), (8694000,2877408076028,0), (8823719,13192185077314,0), (8977500,2109064249778,0), (10206000,12791739377903,0), (10678500,11511166334153,1), 
  (10867500,10998937116653,1), (11772119,9196797180814,1), (12093419,4090680665314,0), (12225719,8582122119814,0), (12379500,6901103376653,0), (12943919,2938164925939,1), 
  (15571019,4048893544939,0), (16251419,3126880953439,1), (17196419,11187751270939,0), (17671500,6570850328528,1), (18049500,5546391893528,0), (18519419,53505648439,0), 
  (18821819,4314443955064,0), (19183500,2473016588528,1), (19561500,1448558153528,0), (20223000,13667920934153,0), (20674019,11145964150564,0), (21070919,10608123472189,0), 
  (21543419,626393589064,1), (21735000,9570087194153,0), (22620719,13178705361064,0), (23055419,7918920080314,0), (23058000,5984482671653,1), (23225519,7688416932439,1), 
  (23908500,3679451192903,0), (25704000,12825438668528,1), (26554500,10520407189778,1), (26684219,3001519592314,1), (28539000,5142000406028,0), (28822500,4373656579778,1), 
  (28952219,13940309329189,1), (30898919,1960885497814,1), (30936719,11251105937314,1), (31125719,1653547967314,0), (32070719,9714418284814,0), (33431519,7870393101814,1), 
  (33642000,5323976575403,0), (33771719,7409386806064,0), (34206419,2149601525314,0), (34338719,6641042979814,0), (36039719,4336011501064,1), (36571500,11396588746028,0), 
  (36682319,8135943511939,1), (37044000,10116015702278,0), (37173719,2799323848564,0), (38083500,7298755006028,0), (38272500,6786525788528,1), (38307719,1262636196064,1), 
  (39595500,3200921266028,0), (40915919,11740419637189,1), (40918500,13627481785403,1), (41104919,2142861667189,1), (41769000,11322450306653,0), (44131500,4919585087903,1), 
  (44336819,11775466899439,0), (44415000,4151241261653,1), (44698500,3382897435403,1), (44733719,11237626221064,1), (45832500,309522130403,1), (45962219,4902159583564,0), 
  (46037819,9470435420689,0), (46399500,12784999519778,1), (46588500,12272770302278,0), (46683000,12016655693528,1), (48100500,8174936562278,0), (48286919,1751949895939,1), 
  (48759419,5782385054689,0), (48797219,1060440452314,1), (49234500,5101561257278,0), (50085000,2796529778528,0), (50274000,2284300561028,1), (50460419,3477353575939,1), 
  (51502500,12966975689153,1), (51632219,11230886362939,1), (51975000,11686402645403,1), (53392500,7844683514153,1), (53900219,8157511057939,0), (54054000,6051881252903,1), 
  (54939719,11419602390439,0), (55093500,3234620556653,0), (55282500,2722391339153,0), (55944000,929589077903,0), (56168219,5084135752939,0), (56319419,208522385314,1), 
  (57078000,11868378814778,1), (57456000,10843920379778,0), (59286719,858244708564,0), (59629500,4953284378528,1), (60480000,2648252899778,1), (61422419,7305592990939,1), 
  (61425000,87106812278,0), (61708500,13330928027903,1), (61897500,12818698810403,1), (62272919,6153077251564,0), (62559000,11025896549153,1), (62937000,10001438114153,1), 
  (63787500,7696406635403,1), (64260000,6415833591653,0), (64543500,5647489765403,0), (65807219,6034455748564,1), (66449819,9834387759439,0), (67470419,8451368872189,1), 
  (67662000,11207872718528,0), (67945500,10439528892278,1), (68134500,9927299674778,1), (68320919,7298853132814,0), (69832919,579214582189,1), (71442000,963288368528,0), 
  (72292500,12670421931653,0), (72765000,11389848887903,0), (72800219,1228936905439,0), (73008119,10288654197064,1), (74179919,4030021942189,0), (74255519,8598297779314,1), 
  (74652419,8060457100939,1), (75124919,12090892259689,1), (75789000,3194181407903,0), (77052719,9478523250439,1), (77430719,4295572352314,0), (77490000,12596283492278,1), 
  (78340500,10291252013528,1), (79191000,7986220534778,1), (79569000,6961762099778,0), (79758000,6449532882278,0), (79852500,6193418273528,0), (80265719,453853221064,0), 
  (80797500,3632272186028,1), (82404000,13290488879153,0), (82533719,11392642957939,0), (82593000,12778259661653,1), (84007919,9394949009689,1), (84385919,4211998111564,0), 
  (84707219,13118046637939,0), (85160819,12503371576939,0), (85330919,12272868429064,1), (85652219,7166751913564,1), (85806000,4070362964153,0), (86842919,5553229878439,1), 
  (87223500,228643832903,0), (87696000,12960235831028,1), (88562819,7893308619439,1), (89110919,2479854573439,0), (89208000,8862402091028,1), (89302500,8606287482278,1), 
  (90263819,5588277140689,0), (90433919,5357773992814,1), (90625500,5020682959778,0), (90755219,251657477314,0), (91889219,12727134866689,0), (92512919,11881956657814,0), 
  (92985419,1900226774689,1), (93460500,11349409739153,1), (93649500,10837180521653,1), (94497419,9192753265939,0), (94500000,8532149042903,1), (94913219,13300022807314,1), 
  (95350500,6227117564153,0), (96201000,3922086085403,0), (97051500,1617054606653,0), (97713000,13836417387278,0), (97918319,9227800528189,1), (97993919,13796076365314,0), 
  (98126219,4275352777939,0), (100264500,6921322951028,0), (100394219,1201977472939,1), (102378719,12524939122939,0), (103021319,2312706091939,0), (103383000,12481705904153,0), 
  (103512719,10988251470439,0), (103666500,11713362077903,0), (103855500,11201132860403,1), (104703419,9374729435314,1), (105648419,3423434710939,0), (105780719,7914876165439,1), 
  (106498919,2270918971564,0), (106971419,6301354130314,0), (106974000,2749350771653,0), (107635500,956548510403,1), (108486000,12663682073528,0), (108958500,11383109029778,1), 
  (109749719,2536469381689,0), (109806419,2459634999064,1), (109809000,9078077551028,0), (110659500,6773046072278,1), (110751419,10520505316564,1), (111072719,5414388801064,1), 
  (111321000,4980243811028,1), (111510000,4468014593528,1), (111923219,4261873061689,0), (112360500,2162983114778,1), (114061500,11565085199153,0), (115479000,7723366067903,0), 
  (115778819,13049300085064,1), (116175719,12511459406689,1), (117479819,10744268606314,0), (118314000,39927805403,0), (119388719,3486789377314,1), (120031319,7286721388189,1), 
  (120201419,7056218240314,0), (120676500,7649227628528,1), (121243500,6112539976028,1), (121902419,4751186761564,1), (122377500,3039164671028,0), (123074219,12504719548564,1), 
  (126063000,7062859971653,1), (126381719,12693435576064,1), (126819000,5013943101653,1), (127669500,2708911622903,0), (127761419,1482355570939,1), (128233919,5512790729689,0), 
  (128520000,403880144153,0), (128611919,329839831564,1), (128933219,9235888357939,1), (129181500,12623242924778,0), (129370500,12111013707278,0), (130032000,10318211446028,0), 
  (130634219,6930856879189,1), (131733000,5708148488528,0), (133434000,1098085531028,0), (134036219,2320793921689,0), (135340319,553603121314,1), (135985500,8195156136653,0), 
  (136115219,8844976586689,0), (136795619,7922963995189,0), (136930500,5634010049153,1), (138288719,10570380266689,0), (139762919,8572686318439,1), (141274919,1853047767814,1), 
  (141501719,1545710237314,1), (142219919,9913918085314,0), (143542919,12791837504689,1), (143923500,693694043528,1), (143996519,12177162443689,1), (144015419,2810107621564,1), 
  (144450119,11562487382689,0), (145435500,10608025345403,0), (145624500,10095796127903,1), (146097000,8815223084153,0), (146380500,8046879257903,0), (146566919,13364725445314,0), 
  (148872719,5569405537939,0), (149593500,13351147602278,0), (150724919,12400925733439,1), (151294500,8741084644778,0), (151578000,7972740818528,1), (153846000,1825990208528,1), 
  (153940500,1569875599778,0), (153975719,12666476143564,0), (154035000,1313760991028,1), (154791000,13277009162903,1), (154977419,6638347036564,1), (155922419,687052312189,0), 
  (156149219,379714781689,1), (156602819,13777204762564,0), (157094219,8440585099189,1), (158098500,4312997856653,0), (158455019,6596559916189,1), (159135419,5674547324689,1), 
  (159362219,5367209794189,1), (160004819,9167141805064,1), (160080419,13735417642189,0), (160552919,3753687759064,0), (161705819,6862110326314,0), (161784000,8336693157278,0), 
  (162197219,1525490662939,0), (162540000,6287776287278,0), (163296000,4238859417278,1), (163390500,3982744808528,0), (163485000,3726630199778,1), (163957500,2446057156028,1), 
  (164427419,3174059960314,0), (164619000,653254894778,0), (165753000,11592044631653,0), (165939419,10466586451564,0), (166128419,869028481564,0), (166449719,9775077007939,0), 
  (167454000,6981981674153,1), (168588000,3908606369153,0), (169360319,10501633713814,1), (169568219,5549185963564,0), (169722000,835231064153,1), (171139500,11005676974778,0), 
  (171612000,9725103931028,1), (171706500,9468989322278,0), (172651500,6907843234778,1), (173124000,5627270191028,0), (173310419,478116710314,0), (173820719,13798772308564,1), 
  (175294919,11801078360314,1), (175959000,11955996970403,1), (176145419,10648562620939,1), (176655719,9957053177314,1), (176809500,9650965491653,1), (177090419,4697267896564,0), 
  (179455500,2479756446653,1), (179717519,5807996515564,0), (180117000,686954185403,1), (180306000,174724967903,0), (180400500,13930775401028,1), (180967500,12394087748528,0), 
  (181156500,11881858531028,0), (182101500,9320712443528,0), (182514719,6688221986689,1), (183988919,4690528038439,0), (186732000,10783261656653,0), (187296419,4879244065939,1), 
  (187299000,9246574004153,1), (187617719,13785292592314,0), (188921819,12018101791939,0), (189472500,3355938002903,1), (189567000,3099823394153,0), (189661500,2843708785403,1), 
  (190512000,538677306653,0), (190830719,4760622562939,0), (190984500,13270269304778,0), (194516219,13778552734189,0), (194950919,8518767453439,1), (196465500,12427787039153,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (25221897075375, 17997690816337, [
  (68040,6935966067262,0), (1002899,15350811466106,1), (1258740,2520011023762,0), (3112139,16243707870506,1), (4830840,14494042968637,0), (6718259,4752519361706,0), 
  (6820319,15372648606431,0), (9423540,11873586129637,0), (9831780,21168928861312,1), (11072819,12291185471681,0), (11923319,16719272259806,0), (12331559,8755995087956,0), 
  (13352159,14069699233706,0), (14118300,5271490704712,0), (15359339,4342466393381,0), (18438840,21676035786637,0), (18727319,1700172414056,1), (18965459,18073174959956,0), 
  (20428319,10556345990306,1), (21160440,7979296105012,1), (21262500,3997657519087,1), (21432600,14176191259462,1), (21500640,3114466510387,1), (22027259,8792390321831,0), 
  (23490119,1275561352181,0), (24154200,479451577837,0), (24426360,6676346732287,0), (24748859,22962268043831,1), (25753140,5358839266012,1), (26025300,11555734420462,0), 
  (27640559,12795866048081,0), (28304640,6705462919387,0), (28661159,18109570193831,0), (30686040,23095449907762,1), (35295059,2204852990456,0), (35959140,10745333879512,0), 
  (36979740,21372742171012,0), (40500119,14171605888556,0), (41572440,18752285332012,0), (42439259,14178884935331,1), (43119659,17721354365831,0), (44634240,190716055762,0), 
  (46283519,19060698972431,0), (46453619,19946316330056,0), (49345319,9779914334306,1), (49515419,10665531691931,1), (50587740,3332837913637,0), (53581500,21054890461837,1), 
  (53649540,9993165712762,1), (54686459,2277643458206,0), (55112400,11774105823712,0), (55180440,712381074637,0), (56473200,17536684520587,0), (56643300,2493321185587,0), 
  (56693639,17772307693256,0), (56999819,24410798352056,1), (57902040,12237538468387,0), (58174200,18434433622837,1), (58700819,8045074852931,0), (58870919,8930692210556,1), 
  (61236000,25094761421962,1), (61882380,8285016069562,0), (66577140,1682920644637,1), (68108040,17624033081887,1), (69417119,13395174232556,0), (69536880,12324887029687,1), 
  (70471739,13841622434756,0), (71016059,11631218564081,0), (71628419,24908199881681,1), (75370619,19169884674056,0), (76783140,7069415258137,0), (78432419,9889100035931,0), 
  (80491320,22141894780237,1), (82344719,5036402185931,0), (83025119,8578871616431,0), (84726119,17435045192681,0), (85084020,19521437941237,1), (85390200,7576522183462,1), 
  (85798440,16871864915137,1), (86325059,15671089524206,0), (86835359,18327941597081,0), (87329340,7591080277012,0), (87601500,13787975431462,1), (88145820,959868664987,1), 
  (88792200,9372020387962,0), (89046659,4619070170831,1), (89148719,15239199415556,0), (90323100,91235749837,0), (90849719,24095372991806,0), (91854000,16032348187087,0), 
  (91938359,19674565250456,1), (92448659,22331417323331,0), (93214800,21794926883962,0), (93384900,6751563548962,0), (94575600,2335608505462,1), (94915800,22692675986212,0), 
  (96446700,13411891348087,1), (97637400,8995936304587,0), (97705440,23156108630887,0), (98726040,8561619847012,1), (100103159,11740404265706,0), (100256940,24502732284262,0), 
  (100699200,15656264103712,1), (104355659,8658941130956,1), (104985720,24980723022487,1), (107417459,24600053568206,0), (108370019,14426372525681,0), (109492679,5138308840781,1), 
  (109798859,11776799499581,1), (113813219,17544230894306,1), (115174019,24629169755306,0), (115412159,15780275225831,1), (117232920,1178240068237,1), (117539100,14455221385837,0), 
  (117709200,24633755126212,0), (118133759,4728255872456,1), (118473959,6499490587706,0), (119478240,14469779479387,1), (120294720,7838567867362,0), (120600900,21115549184962,1), 
  (123168719,15809391412931,0), (123220440,11400448089262,1), (123679019,18466243485806,1), (124087259,10502966313956,0), (124343100,18046217794837,1), (125533800,13630262751337,1), 
  (125874000,8765433156712,0), (126536699,13167097433606,1), (127115039,6089437619381,0), (127132740,18509650439512,0), (129598499,3886312795481,0), (129854340,4812910757887,0), 
  (130058460,22071530661412,1), (131487300,16772384609212,1), (131741759,25133850331706,1), (132848100,22534963306087,0), (135467640,12819862210387,1), (135926219,6565002008681,0), 
  (136776719,10993088796806,0), (136946819,11878706154431,1), (139838519,1712304158681,0), (140196420,13297852948612,1), (144159059,14118226212206,0), (144907499,7926183755606,0), 
  (149688000,21333920588212,0), (149756040,10272195839137,1), (152443620,14717267069737,0), (152919900,12950885052337,0), (153140339,15479407959131,1), (155317619,6637792476431,0), 
  (156406259,2216984735081,1), (156746459,3988219450331,0), (157256759,6645071523206,0), (158022900,15644132359087,0), (158329080,3699216601312,1), (159263939,22139735758256,1), 
  (163636200,23651083811587,1), (163856639,20829507338756,1), (164400959,18619103468081,1), (165863819,11102274498431,1), (166918439,11548722700631,0), (167462759,9338318829956,1), 
  (167564819,19958448074681,0), (170014259,22622579194331,1), (171817319,16876984939931,1), (172345320,20176552150987,0), (172667819,21305071728056,0), (173076059,13341794556206,0), 
  (174862800,14443089641212,0), (175219319,9367435017056,0), (179471819,6285971882306,1), (181172819,15142145458556,0), (181904940,17150895041512,1), (182177100,23347790195962,1), 
  (182771759,13378189790081,0), (183282059,16035041862956,0), (184898700,9651050514337,0), (184966740,23811222840637,1), (185170860,15847945668787,0), (185493359,2326170436706,0), 
  (186241799,21356025055481,0), (187296419,21802473257681,0), (187518240,25157846494012,0), (187568579,8086322784656,1), (187976819,123045612806,1), (188555159,18267282873956,1), 
  (189049140,15877061855887,1), (190171800,22522831561462,1), (190477980,10577915803687,0), (192943739,20938693040381,1), (192961440,22986264206137,1), (196549859,9447504531581,0), 
  (197724240,5322444032137,0), (197842619,1045058204306,0), (199713719,10786849138181,0), (201244619,18757405356806,0), (202163159,13450980257831,0), (202316940,2701987193137,0), 
  (203864159,22307153834081,1), (205939379,2845409106656,0), (207011700,21321788843587,0), (207198119,24532115798306,0), (208252739,24978564000506,1), (208456859,20996925414581,1), 
  (209086920,24434794514362,0), (211858859,13487375491706,1), (213321719,5970546522056,1), (214326000,5004592322962,1), (214394040,19164764649262,0), (214580459,2435356138331,0), 
  (214920659,4206590853581,1), (215856900,20945704760212,1), (218646540,21409137404887,0), (220449600,18325247921212,1), (220533959,8210066579831,1), (221554559,13523770725581,0), 
  (221810400,24087826618087,1), (223171200,4628508239587,1), (223561739,3796537885256,1), (226233000,11288836038712,0), (227321640,10854519581137,1), (228188459,22840950597581,1), 
  (228852540,1573734943012,0), (232951259,22416339535706,0), (233223419,8700189062681,0), (234465840,9580686395512,0), (239176919,14474899504181,1), (239347019,15360516861806,0), 
  (241235820,6091596641362,1), (241354199,5633284021481,0), (242222400,9638918769712,1), (242238719,5194114866056,1), (243481140,19383136052512,0), (247579859,22913741065331,0), 
  (248005800,2602506887212,0), (248346000,22959574367962,1), (249264540,12346724170012,0), (249587039,13186508225006,1), (249604740,7481894575387,0), (253959300,5744628745087,1), 
  (255660300,6642377847337,1), (258381900,18167535241087,1), (259470540,17733218783512,1), (259912800,8886750602962,0), (261443700,24827863040212,0), (262140419,7923757406681,1), 
  (262310519,8809374764306,1), (262430280,3153288093187,1), (263365139,9255822966506,1), (264011519,17665548340556,0), (264063240,15112761944512,1), (265372319,24750487201556,0), 
  (265730220,8930424883612,0), (266614740,16459385597887,1), (269522759,11048894822081,1), (269676540,23119713397012,1), (270543359,16362598967831,0), (272550539,6635366127506,0), 
  (275918519,3993072148181,0), (276156659,20366074694081,1), (277977420,10349839004737,1), (278283600,23626820322337,0), (278878259,9314055340706,0), (280222740,23641378415887,0), 
  (280681319,3568461086306,0), (283964940,20572047025762,1), (284015279,5793423050531,1), (284423519,23052042954056,1), (284831759,15088765782206,0), (289340100,4240292411587,0), 
  (289390439,18645793306256,0), (290342999,8472112263731,1), (290598840,13984509694387,1), (290802960,6021232522537,1), (292061700,15765449805337,1), (292231800,722086470337,1), 
  (292486259,4497752724581,1), (292996559,7154604797456,1), (293098619,17774734042181,0), (293150340,15331133347762,0), (294579180,10031987295562,1), (297249059,4073141662706,1), 
  (297691319,16464505622681,1), (299410020,6528339447862,0), (300583019,6298103626931,0), (300940920,22469451885112,0), (301825440,4776515524012,1), (304903559,18704025680456,0), 
  (305651999,12511983223856,0), (306536519,12072814068431,1), (307387019,16500900856556,1), (310126320,17228538207112,1), (310432500,5283622449337,1), (310602600,15462156189712,0), 
  (311027159,142456404206,0), (312643800,11495075697337,1), (313188120,23888866006237,0), (313494300,11943950248462,0), (313902540,21239292980137,0), (314191019,1481801010806,1), 
  (316113840,2228849152762,0), (317644740,18169961590012,1), (318001259,11230870991456,1), (318427200,4458663814837,1), (320008439,1503638151131,1), (321557040,57266864887,1), 
  (322747740,20863208896762,1), (324210600,22644149007712,1), (324788940,16896128404387,0), (325741500,13363364369587,0), (326608319,15688073966681,1), (327662939,16134522168881,1), 
  (328207259,13924118298206,0), (328819619,1979202540431,0), (329670119,6407289328556,0), (331320780,14290229658937,0), (331558920,13407038650237,0), (333089820,4126254012112,1), 
  (333412319,668974120931,1), (335607300,23614688577712,0), (338685419,2901215131931,0), (339535919,7329301920056,1), (340216319,10871771350556,1), (342581400,12162321651712,0), 
  (342649440,1100596902637,0), (342751500,22340855392087,0), (344026559,20620841331206,1), (344452500,23238604494337,0), (345813300,3779286115837,1), (346033739,10893608490881,0), 
  (346237859,6911969904956,1), (346339919,17532099149681,0), (346986299,719927448356,0), (349691580,3808402302937,1), (349793640,25048660792387,1), (350916300,6472533422587,1), 
  (352175040,16216750705387,0), (353637900,17997690816337,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (42036495125625, 20869112568683, [
  (1190700,24011234426558,1), (4252500,26085762757433,1), (8505000,31302412946183,1), (8691419,37107571390579,0), (13794419,31830262478704,0), (14458500,4976527109933,0), 
  (14628600,35451469607933,0), (16345919,8173360459954,0), (21448919,2896051548079,0), (21602700,23829258257183,1), (24000419,21275644654954,1), (27216000,20626477676183,0), 
  (29103419,15998335743079,1), (29257200,7997331521558,1), (31654919,34377928849954,0), (31808700,2720022609683,1), (34870500,4794550940558,0), (36757919,29100619938079,1), 
  (37592100,29992184526683,1), (39123000,10011201129308,1), (39309419,5443717919329,0), (44412419,166409007454,0), (46963919,18546002114329,0), (49669200,7815355352183,0), 
  (52066919,13268693202454,1), (57169919,7991384290579,0), (61916400,16113468675683,0), (62086500,4551916048058,0), (62272919,2714075378704,1), (67375919,39473261592454,0), 
  (68210100,8700972709808,0), (68890500,4491257324933,1), (69927419,15816359573704,0), (75030419,10539050661829,1), (75184200,39115256484683,0), (77581919,28918643768704,0), 
  (82684919,23641334856829,0), (82838700,23283329749058,1), (85236419,42020927963704,1), (87787919,18364025944954,0), (90339419,36743619051829,1), (92534400,36858751984433,1), 
  (94745700,12668053202183,1), (95596200,38933280315308,0), (99508500,25236540633683,0), (103250700,23101353579683,1), (105648419,20911692316204,0), (105802200,17824044667808,1), 
  (107163000,9404613898058,1), (110054700,23040694856558,1), (110751419,15634383404329,0), (113302919,34013976511204,1), (114817500,35609182288058,1), (115497900,31399466903183,1), 
  (115668000,19837914275558,1), (115854419,10357074492454,0), (118405919,28736667599329,0), (118559700,33473995234058,0), (123508919,23459358687454,0), (123662700,22919377410308,0), 
  (125363700,33413336510933,1), (128611919,18182049775579,0), (128765700,12364759586558,1), (129276000,19716596829308,0), (129446100,8155044201683,1), (130126500,3945328816808,0), 
  (131163419,36561642882454,0), (133714919,12904740863704,0), (136266419,31284333970579,1), (138817919,7627431951829,1), (138971700,33292019064683,1), (141369419,26007025058704,1), 
  (143920919,2350123039954,1), (144755100,18527685856058,0), (145435500,14317970471183,1), (146286000,40583197584308,1), (146472419,20729716146829,1), (149023919,39109309253704,0), 
  (150198300,26886457902683,1), (151575419,15452407234954,0), (153090000,40522538861183,0), (159229919,28554691429954,1), (159383700,33110042895308,1), (160064100,28900327510433,1), 
  (160744500,24690612125558,0), (161595000,8919344113058,1), (163636200,38326693084058,0), (164332919,23277382518079,1), (164997000,29907262314308,1), (166884419,41656975624954,1), 
  (167548500,24629953402433,1), (171290700,22494766348433,1), (172141200,6723498335933,1), (176053500,35063253779933,0), (177090419,31102357801204,0), (179641919,7445455782454,0), 
  (182193419,25825048889329,0), (182857500,35002595056808,1), (183708000,19231327044308,1), (184558500,3460059031808,1), (184744919,2168146870579,1), (187296419,20547739977454,1), 
  (189847919,38927333084329,1), (192399419,15270431065579,0), (192553200,6541522166558,1), (194950919,33650024172454,0), (195615000,8616050497433,0), (197502419,9993122153704,1), 
  (198336600,33813684083558,1), (199867500,13832700686183,0), (200053919,28372715260579,0), (206671500,13772041963058,1), (207522000,40037269076183,1), (207708419,41474999455579,1), 
  (212811419,36197690543704,1), (213475500,13711383239933,1), (213645600,2149830612308,1), (215176500,24205342340558,1), (215516700,1082237085308,0), (217217700,11576196185933,1), 
  (220465919,7263479613079,0), (223017419,25643072719954,0), (225568919,1986170701204,0), (230671919,38745356914954,0), (230825700,11454878739683,1), (232526700,21948837840308,1), 
  (237289500,34517325271808,1), (240181200,6116911104683,1), (242052300,5049317577683,0), (245980919,22913430179329,1), (246134700,21827520394058,1), (251083919,17636121267454,1), 
  (253278900,40680251541308,1), (253449000,29118698913683,0), (253789200,5995593658433,0), (255490200,16489552759058,0), (261289919,7081503443704,0), (266392919,1804194531829,0), 
  (274711500,13165454731808,0), (276412500,23659413832433,1), (281701919,28008762921829,1), (281855700,32018185879058,0), (282366000,39370023121808,0), (284253419,4351860903079,0), 
  (289510200,16186259143433,1), (291551400,3557112988808,1), (291907919,17454145098079,1), (293762700,21402909332183,0), (294459419,35833738204954,1), (299562419,30556429293079,0), 
  (304665419,25279120381204,1), (305499600,22349185412933,1), (306860400,13929754643183,1), (307030500,2368202015558,0), (307216919,1622218362454,1), (307370700,21281591885933,0), 
  (313154100,6517258677308,0), (314871419,14724502557454,0), (317576700,172356238433,0), (319974419,9447193645579,0), (320128200,36931542452183,1), (322679700,31654233540308,1), 
  (325077419,4169884733704,1), (329823900,8470469561933,1), (329994000,38945412059933,1), (335283419,35651762035579,1), (336117600,1057973596058,1), (337834919,11994860016829,1), 
  (343091700,31472257370933,0), (345489419,25097144211829,1), (348194700,20917639547183,1), (348705000,28269476789933,1), (350746200,15640330635308,0), (353143919,38199428406829,0), 
  (356359500,12437550054308,0), (359081100,37635183640433,1), (360798419,9265217476204,0), (362653200,5025054088433,1), (363503700,31290281201558,0), (365901419,3987908564329,1), 
  (371004419,40747094778079,0), (371158200,15458354465933,0), (373555919,17090192759329,1), (373709700,10181045554058,0), (376107419,35469785866204,1), (383575500,12194915161808,0), 
  (383761919,6535574935579,1), (385616700,41602264132808,0), (386313419,24915168042454,1), (388864919,1258266023704,1), (391416419,19637859130579,1), (391570200,15276378296558,0), 
  (393967919,38017452237454,1), (396519419,14360550218704,1), (397183500,12073597715558,1), (397353600,512045087933,1), (398884500,22567556816183,0), (399070919,32740143325579,1), 
  (401622419,9083241306829,1), (404173919,27462834413704,1), (406725419,3805932394954,1), (409941000,27723548281808,1), (411828419,40565118608704,1), (414193500,32940198470558,1), 
  (414379919,16908216589954,1), (416234700,20311052315933,1), (416931419,35287809696829,0), (417085200,4539784303433,1), (419482919,11630907678079,0), (421848000,17108271734933,0), 
  (422034419,30010500784954,1), (424585919,6353598766204,1), (427137419,24733191873079,1), (427971600,21257328396683,1), (428652000,17047613011808,1), (429332400,12837897626933,0), 
  (429502500,1276344999308,0), (434791919,37835476068079,0), (437343419,14178574049329,1), (439198200,14851767234683,0), (439894919,32558167156204,0), (440048700,41116994347808,0), 
  (442446419,8901265137454,0), (443961000,27420254666183,0), (445151700,30562376524058,1), (450100919,22003549332454,1), (450765000,27359595943058,1), (452466000,37853555043683,1), 
  (452652419,40383142439329,1), (454507200,25224408889058,0), (455203919,16726240420579,0), (455357700,9453140876558,0), (457755419,35105833527454,0), (459270000,37792896320558,1), 
  (460306919,11448931508704,1), (466924500,21960969584933,1), (467961419,24551215703704,0), (469816200,35597050543433,0), (471687300,34529457016433,0), (473064419,19273906791829,0), 
  (475615919,37653499898704,1), (480718919,32376190986829,1), (481553100,36543326624183,0), (482233500,32333611239308,0), (482913900,28123895854433,1), (483270419,8719288968079,1), 
  (483424200,35475733097183,1), (485125200,3933197072183,0), (486486000,37550261428058,0), (488373419,3441980056204,0), (489037500,32272952516183,0), (489888000,16501684503683,0), 
  (490924919,21821573163079,1), (493630200,14366497449683,0), (496692000,16441025780558,1), (497542500,669757768058,1), (498579419,34923857358079,0), (503682419,29646548446204,1), 
  (506233919,5989646427454,1), (511336919,712337515579,0), (512851500,11042399422433,1), (513888419,19091930622454,0), (514042200,14184521280308,1), (517104000,16259049611183,0), 
  (521542919,32194214817454,1), (521696700,40389089670308,0), (523397700,8846553645308,1), (526645919,26916905905579,0), (527480100,25624756461683,1), (529197419,3260003886829,1), 
  (534300419,40019190100579,1), (536665500,31848341454308,1), (537005700,8725236199058,1), (540067500,10799764529933,1), (541954919,11084979169954,0), (544506419,29464572276829,1), 
  (547211700,29652495677183,0), (550273500,31727024008058,0), (550443600,20165471380433,0), (552160919,530361346204,0), (558778500,123829259933,1), (559815419,13632645541204,1), 
  (563031000,5340479448683,1), (563541300,12692316691433,1), (564918419,8355336629329,1), (572572919,21457620824329,1), (573407100,14706186299183,0), (575278200,13638592772183,0), 
  (581061600,40910754689183,1), (582778919,10903003000579,0), (589396500,20869112568683,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (54970801318125, 37407073084516, [
  (5103000,2187685227016,1), (5572919,2324597498483,1), (7273919,51425500840358,1), (12376919,33815806911608,0), (13381200,36672013788391,0), (25288200,9464243439016,1), 
  (33793200,5736064994641,1), (35607600,29860816857391,0), (37324919,2694771244733,0), (41617800,6703804931266,1), (42427919,40055878634108,0), (50932919,10706388752858,1), 
  (52066919,6793123435358,1), (52164000,43858672662016,1), (54901919,51980761459733,1), (61705919,28501169554733,0), (62839919,24587904237233,1), (66339000,19321441482016,0), 
  (71215200,22314560630266,0), (71911919,48252583015358,0), (72576000,12922723868266,1), (73612919,42382685039108,0), (81421200,6846586233391,0), (81761400,4498627042891,1), 
  (82117919,13033195157858,0), (88354919,46481037229733,1), (90622919,38654506594733,0), (96390000,13477984487641,0), (98431200,54361030662766,0), (101493000,33229397948266,1), 
  (103663919,48622756761608,1), (105931919,40796226126608,0), (106029000,38570476287016,1), (111034919,23186532197858,0), (113302919,15360001562858,1), (113740200,3673668408391,1), 
  (116575200,20754542699641,1), (120544200,11685285916516,0), (122472000,16703784276391,0), (126441000,7634527493266,0), (129178919,15545088435983,1), (131544000,27385940953891,0), 
  (132111000,41796276075766,1), (132580919,3805292483483,1), (136549919,45079665190358,1), (137667600,40093476843016,0), (142317000,26328301678891,1), (145054919,15730175309108,0), 
  (148100400,41383796758516,0), (154564200,51743373457141,0), (158079600,9157528049266,0), (164089800,40971317441266,0), (164770200,36275399060266,0), (178605000,14086127070766,0), 
  (179074919,8273818420358,1), (184177919,45634925809733,0), (184842000,7687409457016,1), (186883200,48570455632141,1), (188924400,34482700489141,1), (198919919,49733278000358,1), 
  (200053919,45820012682858,0), (205156919,28210318754108,1), (208656000,8242670076391,1), (214212600,6539870843641,0), (214326000,42404418658891,1), (238707000,2399213082016,1), 
  (239047200,51253891516,0), (244830600,15106748971141,0), (251650919,32678844690983,0), (253918919,24852314055983,1), (269325000,10966091209516,1), (270345600,3922213638016,0), 
  (270928919,21124135611608,1), (274330919,9384339659108,0), (277165919,54571977683483,0), (286237919,23265855143483,1), (287938919,17395957167233,1), (290077200,32652984543391,1), 
  (295180200,52404398004016,0), (301546919,25407574675358,1), (304948919,13667778722858,1), (310716000,18475330062016,0), (311396400,13779411681016,1), (312757200,4387574919016,1), 
  (321391919,11896232937233,0), (325360919,53170605644108,0), (326494919,49257340326608,0), (331695000,1949716390141,0), (332731919,27734381080358,1), (333298919,25777748421608,1), 
  (337267919,12081319810358,1), (340767000,12631873067641,0), (341803919,51399059858483,1), (342014400,22346289808516,0), (343504919,45529161882233,1), (346210200,30035327337766,1), 
  (350179200,20966070554641,0), (353143919,12266406683483,1), (358813919,47670881414108,0), (374689919,47855968287233,0), (383859000,8401315967641,1), (387828000,54302860502641,1), 
  (389431919,51954320477858,0), (393400919,38257891866608,1), (395101919,32387993890358,1), (398503919,20648197937858,0), (399637919,16734932620358,0), (407008919,46269509374733,0), 
  (419482919,3223590882233,1), (420049919,1266958223483,0), (427518000,18581093989516,1), (428554919,26888269660358,0), (435925919,1452045096608,0), (437724000,3113119592641,0), 
  (438064200,765160402141,1), (439894919,42726417803483,0), (442033200,46666704937141,0), (453940200,19458934587766,0), (462445200,15730756143391,0), (463806000,6338919381391,0), 
  (464259600,39855508006141,0), (471079919,45053224208483,1), (476053200,31753991159641,1), (479568600,44138947069891,1), (479584919,15703734327233,0), (480718919,11790469009733,1), 
  (480816000,53853363810766,1), (483553919,2007305715983,0), (486259200,16286016762766,1), (489888000,9564719170141,1), (490357919,33498515129108,0), (491022000,38385389413891,0), 
  (499867200,32309251779016,0), (500563919,53249928589733,1), (501130919,51293295930983,0), (508372200,28581073334641,1), (510413400,14493318191641,1), (510769919,18030540732233,0), 
  (515872919,420846803483,1), (519274919,43651852169108,0), (530145000,43224089097016,0), (534583919,45793571700983,1), (534681000,48565167435766,1), (539686919,28183877772233,1), 
  (540918000,42166449822016,1), (542392200,13668359557141,1), (543088919,16444081819733,0), (544887000,33097193038891,1), (545227200,30749233848391,0), (547624919,791020549733,1), 
  (551124000,26698475425141,1), (551593919,42065393256608,0), (556129919,26412331986608,1), (557830919,20542434010358,0), (560196000,37380632102641,1), (562366919,4889372740358,1), 
  (565201919,50077010764733,1), (570969000,36322992827641,0), (583216200,6767263287766,1), (586731600,19152219198016,0), (589015919,22869240415358,0), (590814000,45947510230141,1), 
  (592741800,50966008590016,0), (597051000,39548792616391,1), (607030200,7322523907141,1), (607257000,24080818219516,1), (607726919,13271163994733,1), (612829919,50632271384108,0), 
  (613494000,17682100605766,0), (621334919,21282781502858,0), (621772200,52166429167141,0), (624169919,11499618209108,1), (626437919,3673087574108,0), (627571919,54730623574733,0), 
  (628705919,50817358257233,0), (639478919,13641337740983,1), (642978000,52399109807641,1), (646947000,43329853024516,0), (647983919,39262649177858,0), (649555200,43652433003391,1), 
  (653184000,36931135410766,0), (654220919,17739689931608,1), (663503400,2356907511016,1), (667359000,12393904230766,0), (673482600,25101440119891,0), (679168919,41589455582858,0), 
  (680302919,37676190265358,1), (698997600,13916904786766,1), (699111000,49781452602016,1), (702982919,14381685233483,1), (708523200,3144848770891,1), (709090200,17555183892766,0), 
  (714889919,28263200717858,1), (723832200,7428287834641,1), (725095919,48014614178483,1), (735868919,10838593662233,0), (739368000,28470021210766,0), (739821600,7015808517391,0), 
  (741409200,14382266067766,1), (742105919,44286435734108,1), (748909919,20806843829108,0), (762517919,28818461337233,0), (765450000,31695820999516,1), (765919919,17078665384733,0), 
  (769419000,22626564216391,1), (772156919,50526507456608,1), (774862200,40030018486516,0), (776692919,34873446186608,0), (779527919,25090282892858,0), (783934200,50712175164016,0), 
  (785748600,19866125708641,0), (791434919,38971798377233,1), (791758800,51679915100641,0), (802207919,1795777860983,0), (802305000,33863981513266,1), (807748200,51267435783391,1), 
  (811846919,23503823980358,0), (816253200,47539257339016,0), (821356200,12319869481516,0), (823753919,37385339464733,0), (830995200,37412361280891,0), (835660919,51266854949108,0), 
  (838495919,41483691655358,1), (841897919,29743895702858,1), (848572200,44366339514016,0), (848701919,6264303797858,1), (850969919,53408574480983,1), (853804919,43625411187233,1), 
  (857206919,31885615234733,0), (858438000,31246324307641,0), (862309919,14275921305983,0), (862407000,22177067524516,1), (863881200,48649778577766,0), (868546919,47723763377858,0), 
  (869113919,45767130719108,1), (870685200,1690594767766,0), (872613000,6709093127641,1), (876582000,52610637662641,0), (882252000,31801584927016,1), (882592200,29453625736516,1), 
  (883855919,49865482909733,1), (891097200,25725447292141,0), (892911600,49850199154891,1), (896896919,4862931758483,1), (904705200,41748682308391,1), (904834919,32440875854108,1), 
  (908220600,54133638218641,0), (912303000,25958127932641,1), (914911200,26280707911516,0), (917308919,44365758679733,0), (920143919,34582595385983,1), (922849200,8142194345266,1), 
  (928519200,42303942927766,0), (928746000,4091435922016,0), (933055200,47645021266516,0), (934983000,52663519626391,0), (935452919,36724314917858,1), (937024200,38575764483391,1), 
  (943261200,32177046869641,0), (944524919,5418192377858,1), (950194919,40822667108483,0), (950632200,54598999499641,0), (955297919,23212973179733,0), (963235919,50790917275358,1), 
  (968338919,33181223346608,1), (968436000,23340470727016,0), (969570000,52161140970766,1), (971740919,21441427394108,0), (974673000,16941753113266,0), (976843919,3831733465358,0), 
  (977848200,31674668214016,0), (980245919,47062738830983,1), (984781919,31409677560983,1), (986482919,25539779584733,0), (988848000,47375323251391,0), (989415000,6814857055141,1), 
  (989884919,13799983632233,1), (993157200,35958107277766,1), (994971600,5112057822391,0), (1001791919,27681499116608,1), (1005404400,6402377737891,1), (1006894919,10071805187858,0), 
  (1015399919,35693116624733,1), (1019368919,21996688013483,1), (1024471919,4386994084733,1), (1026172919,53487897426608,0), (1030012200,38126267791516,1), (1030579200,52536602913391,0), 
  (1031275919,35878203497858,0), (1035909000,34075509368266,1), (1036378919,18268509569108,0), (1038079919,12398611592858,0), (1042146000,27676791754516,0), (1049986919,26280127077233,1), 
  (1050424200,7190318997766,0), (1051687919,20410229100983,0), (1052821919,16496963783483,0), (1056223919,4757167830983,1), (1057795200,29612271627766,1), (1061310600,41997227538016,0), 
  (1065295919,28421846609108,1), (1065960000,28232052373891,0), (1068130919,18638683315358,0), (1070398919,10812152680358,0), (1071516600,26529253141141,1), (1075599000,53324544173266,1), 
  (1076635919,44259994752233,0), (1077769919,40346729434733,1), (1083439919,20780402847233,1), (1093645919,40531816307858,1), (1096011000,22388595379516,0), (1096351200,20040636189016,0), 
  (1103284919,7269061109108,0), (1107820919,46586801157233,0), (1109521919,40716903180983,0), (1112567400,36386451184141,1), (1119160919,7454147982233,1), (1123794000,13874599215766,1), 
  (1127763000,4805342432641,0), (1128232919,31118826760358,1), (1134000000,53377426137016,1), (1134469919,9595867514108,1), (1137742200,27549875041516,0), (1139572919,46956974903483,1), 
  (1143541919,33260546292233,1), (1144108919,31303913633483,1), (1149778919,11737587045983,0), (1152484200,17422978983391,1), (1158850919,35402265824108,0), (1168473600,17010499666141,0), 
  (1169623919,53197046625983,0), (1170061200,24376957216516,1), (1170190919,51240413967233,1), (1172458919,43413883332233,0), (1177659000,8586402840766,1), (1178793000,37407073084516,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (79402268570625, 73699391494354, [
  (340200,21314518203604,1), (1036919,55184893402952,1), (1701000,49981830752479,1), (2737919,3624978746702,1), (3742200,53281665290479,0), (4422600,27914187279604,0), 
  (4438919,31467332661077,0), (5103000,2546709268729,1), (5443200,29564104548604,1), (6139919,59309686575452,0), (7840919,7749771919202,0), (8505000,34513856355604,0), 
  (8845200,61531251635479,1), (9541919,35592125833577,0), (10206000,10796295613729,0), (11242919,63434479747952,0), (12247200,14096130151729,0), (12927600,68130920711479,0), 
  (12943919,11874565091702,0), (13608000,42763442700604,0), (14644919,39716919006077,1), (15989400,73080672518479,1), (16345919,67559272920452,1), (17010000,74730589787479,1), 
  (18030600,76380507056479,0), (18046919,15999358264202,1), (19747919,43841712178577,1), (20412000,27295468303729,0), (21448919,71684066092952,1), (22113000,3577907561854,0), 
  (22453200,30595302841729,0), (23149919,20124151436702,0), (23814000,59262615390604,1), (24154200,6877742099854,0), (24850919,47966505351077,0), (25174800,8527659368854,1), 
  (25515000,35545054648729,0), (26535600,37194971917729,1), (26551919,75808859265452,1), (27216000,11827493906854,1), (27556200,38844889186729,0), (28252919,24248944609202,0), 
  (28917000,67512201735604,0), (29257200,15127328444854,1), (29953919,52091298523577,0), (31298400,18427162982854,1), (31654919,531383867327,0), (32319000,20077080251854,0), 
  (32659200,47094475531729,1), (33355919,28373737781702,1), (34360200,23376914789854,1), (35056919,56216091696077,0), (35721000,52044227338729,1), (36757919,4656177039827,1), 
  (37762200,55344061876729,1), (38458919,32498530954202,0), (38782800,56993979145729,0), (39123000,4609105854979,0), (40143600,6259023123979,0), (40159919,60340884868577,0), 
  (40824000,60293813683729,0), (42865200,63593648221729,1), (43561919,36623324126702,0), (44226000,12858692199979,1), (44566200,39876087479854,1), (45927000,68543400028729,0), 
  (46963919,12905763384827,1), (47628000,44825839286854,1), (47968200,71843234566729,0), (48664919,40748117299202,0), (49329000,21108278544979,0), (49669200,48125673824854,0), 
  (50009400,75143069104729,0), (50349600,22758195813979,0), (50365919,68590471213577,1), (52050600,78442903642729,0), (52066919,17030556557327,1), (52731000,53075425631854,1), 
  (53071200,690552341104,1), (53767919,44872910471702,1), (55468919,72715264386077,0), (56473200,32657699427979,0), (57169919,21155349729827,1), (57834000,61325011976854,1), 
  (58174200,8940138686104,1), (58870919,48997703644202,0), (59535000,37607451234979,0), (59875200,64624846514854,1), (60571919,76840057558577,0), (61236000,13889890493104,0), 
  (61576200,40907285772979,0), (62256600,15539807762104,0), (62272919,25280142902327,0), (62937000,69574598321854,1), (63973919,53122496816702,0), (64638000,45857037579979,1), 
  (65318400,20489559569104,1), (65658600,47506954848979,0), (65674919,1562582160452,0), (66679200,49156872117979,1), (67375919,29404936074827,0), (68040000,77824184666854,1), 
  (69060600,71833365229,0), (69076919,57247289989202,1), (69741000,54106623924979,1), (70081200,1721750634229,1), (70777919,5687375332952,1), (71442000,30389063183104,0), 
  (71782200,57406458462979,0), (72802800,59056375731979,0), (74163600,8321419710229,0), (74179919,61372083161702,1), (74844000,62356210269979,1), (75184200,9971336979229,1), 
  (75880919,9812168505452,1), (76885200,65656044807979,1), (77565600,40288566797104,0), (77581919,37654522419827,0), (78586200,41938484066104,0), (79282919,65496876334202,1), 
  (79947000,70605796614979,0), (80287200,18220923324229,1), (80967600,72255713883979,0), (80983919,13936961677952,1), (81648000,46888235873104,0), (81988200,73905631152979,0), 
  (82684919,41779315592327,1), (83349000,23170675131229,1), (83689200,50188070411104,0), (84385919,69621669506702,1), (85050000,78855382959979,1), (85390200,26470509669229,1), 
  (85730400,53487904949104,0), (86070600,1103031658354,1), (86086919,18061754850452,1), (86410800,28120426938229,1), (86751000,55137822218104,0), (87771600,56787739487104,0), 
  (87787919,45904108764827,0), (88452000,31420261476229,1), (88792200,58437656756104,0), (89132400,6052783465354,1), (91189919,22186548022952,0), (91854000,63387408563104,0), 
  (92194200,11002535272354,1), (92890919,50028901937327,1), (93555000,39669847821229,0), (93895200,66687243101104,1), (94591919,77871255851702,0), (95596200,42969682359229,0), 
  (96276600,17602204348354,1), (96292919,26311341195452,1), (97637400,46269516897229,1), (97993919,54153695109827,1), (98658000,47919434166229,0), (99694919,2593780453577,0), 
  (100359000,24201873424354,1), (100699200,51219268704229,0), (101039400,78236663984104,1), (102060000,484312682479,1), (103096919,58278488282327,1), (103761000,56169020511229,0), 
  (104797919,6718573626077,1), (105462000,32451459769354,1), (106498919,34560927540452,0), (107163000,8733899027479,1), (107503200,35751294307354,1), (108199919,62403281454827,0), 
  (108864000,64418606856229,0), (109884600,66068524125229,0), (109900919,10843366798577,1), (110905200,67718441394229,1), (111601919,38685720712952,1), (112266000,16983485372479,0), 
  (112606200,44000880652354,1), (113286600,18633402641479,1), (113302919,66528074627327,0), (113967000,72668193201229,0), (114307200,20283319910479,0), (115003919,14968159971077,1), 
  (116688600,50600549728354,1), (117369000,25233071717479,0), (117709200,52250466997354,1), (118405919,70652867799827,1), (119410200,28532906255479,1), (120106919,19092953143577,0), 
  (120771000,57200218804354,1), (121111200,4815345513604,0), (121807919,46935307057952,0), (123508919,74777660972327,0), (124513200,36782492600479,0), (125209919,23217746316077,1), 
  (126214200,13064931858604,1), (126554400,40082327138479,0), (126910919,51060100230452,1), (127915200,68749639687354,0), (128611919,78902454144827,1), (129616200,45032078945479,1), 
  (130312919,27342539488577,1), (130977000,73699391494354,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (126109485376875, 5235128407627, [
  (1036919,20492811981701,1), (28593119,51283179839951,0), (30447900,60822782279377,0), (35227019,7317737318951,1), (51556619,34905324596201,0), (60385500,35867783585752,1), 
  (64314119,95867341336826,0), (77225400,45476125328752,0), (78756300,34885112271127,1), (82174619,55104679396826,0), (92534400,65675480129377,0), (94065300,55084467071752,1), 
  (97297200,18713496686002,0), (100188900,12720414841252,0), (107163000,20521126635127,1), (113302919,52520617791701,0), (122472000,40720481435752,0), (127081019,67915801720826,0), 
  (128101619,22348968909326,0), (133204619,46733775605576,1), (135909900,101888737835002,0), (138631500,111084600260752,0), (143410619,95503388998076,0), (143564400,48933672546877,0), 
  (151065119,5971113665576,0), (156168119,30355920361826,1), (158873400,69133027347502,1), (164332919,44149714000451,1), (169249500,25373824485127,0), (175203000,124308201902002,1), 
  (176904000,98528244573877,0), (182193419,3387052060451,1), (183537900,10597359531877,1), (183878100,106328956367752,0), (184744919,15579455408576,1), (187296419,27771858756701,1), 
  (191192400,83751779620627,1), (196805700,86954560201627,0), (206671500,88762190150752,1), (215362919,35778810209201,0), (221130000,58796780927002,1), (221980500,108961544951377,1), 
  (225058619,107331840007451,0), (239500800,57814109612377,0), (241542000,1656263743252,0), (250573619,103146388111826,1), (253278900,88604477470627,1), (254809800,78013464413002,0), 
  (258381900,11264605486252,1), (267907500,43450123976377,0), (274047419,63985116462326,1), (281191619,123345742912451,1), (283046400,78838423047502,1), (291721500,60859177513252,1), 
  (293949119,58198274276201,0), (297010919,47607261218576,0), (299376000,7904112225127,0), (307216919,96376874611076,1), (312984000,53883424353877,0), (319617900,92062024688752,1), 
  (322525919,43421809322951,1), (328973400,13327002072502,1), (339365819,48225980194451,1), (344282400,33526356873127,1), (344452500,18337412602627,0), (350082119,74212177181201,0), 
  (357550200,109883557542877,0), (362329319,31848124950701,1), (364014000,37141616771377,0), (365901419,124583180864201,0), (373045619,57834321937451,0), (379169219,36652295822201,1), 
  (379323000,57340971572002,0), (380700119,94411531981826,1), (388354619,4879256649326,1), (388864919,108205325620451,0), (393967919,6480646939826,0), (403663619,78033676738076,1), 
  (403817400,13994248026877,1), (414193500,96344530541377,0), (419126400,34193602827502,0), (428481900,81568065588127,0), (439894919,99834421829201,1), (443790900,101767420388752,0), 
  (448570019,90844799062076,0), (449590619,45277966250576,1), (454693619,69662772946826,0), (459440100,91588886648377,0), (460306919,71264163237326,1), (462501900,70406860533127,0), 
  (471023219,97250360224076,0), (472554119,28900111006826,1), (480022200,19259425194127,1), (482233500,74022120431377,0), (494497019,58089088574576,0), (495331200,39458779994752,1), 
  (496692000,44056711207627,0), (500774400,57850504846252,1), (503682419,26316049401701,0), (510640200,59658134795377,1), (517460519,41711233330826,1), (523584119,20529207215576,0), 
  (528160500,8510699456377,0), (531748919,34323000854201,1), (540067500,80269968913252,1), (540424019,25333378087076,0), (549099119,16343755319951,0), (550953900,117053418616252,1), 
  (563031000,47514258425752,0), (564561900,36923245368127,0), (572062619,126075385453076,0), (573237000,18943999833877,0), (579870900,57122600168752,1), (582778919,25952097062951,0), 
  (592474619,97505126861201,1), (595536419,86914113803576,0), (615438119,81127271617451,1), (618499919,70536258559826,1), (621051419,82728661907951,0), (623246400,93335857874377,1), 
  (633112200,95143487823502,1), (646209900,60580147386877,1), (656075700,62387777336002,0), (659137500,41205751220752,0), (661518900,80779502187502,0), (671571119,97141174522451,1), 
  (683818319,54777122291951,1), (700658219,59581293163451,1), (701168519,36797876757701,1), (711698400,13872930580627,1), (725152619,100962674079326,1), (725306400,59852242709377,1), 
  (733981500,41872997175127,0), (735512400,31281984117502,1), (738420419,13031789037326,1), (743166900,104436404206252,1), (749970900,1316574893752,1), (756280919,98378612474201,0), 
  (761383919,122763419170451,0), (770059019,113773796403326,1), (776182619,92591770288076,1), (781795919,94193160578576,0), (782970300,81289035461752,0), (784347419,106385563926701,1), 
  (788413500,99680760313252,0), (789450419,4660885246076,1), (792512219,120179357565326,1), (793856700,118072485164752,0), (794043119,51829108348076,1), (799146119,76213915044326,1), 
  (807310919,90007708682951,1), (812227500,117089813850127,0), (826515900,102313348896877,0), (835377419,98014660135451,1), (845073119,43458204556826,1), (847624619,55650607904951,1), 
  (853237919,57251998195451,0), (861913019,48262375428326,1), (864108000,24403284915127,1), (872442900,36801927921877,1), (880947900,34011626658127,1), (887922000,41812338452002,0), 
  (893551619,22894897417451,1), (894726000,64801994516377,1), (896256900,54210981458752,1), (897787800,43619968401127,0), (902380500,11846929228252,1), (903911400,1255916170627,1), 
  (904267919,48881094404201,0), (910885500,9056627964502,0), (913453319,17108055231326,1), (934699500,26465681501377,1), (938101500,101015252222002,0), (939988919,93465255901076,0), 
  (942354000,99620101590127,1), (942540419,105657659249201,1), (947133119,26716396974326,0), (947286900,37469173876252,0), (949158000,122609757654502,1), (953767019,108860439830201,1), 
  (962595900,57668528676877,1), (965503919,89279804005451,0), (971951400,105042991437502,1), (972972000,13909325814502,1), (980626500,87063745903252,1), (985915919,60709545413576,0), 
  (987600600,94864457697127,0), (988467419,72901948761701,0), (991018919,85094352109826,0), (1008879419,44331690169826,0), (1013982419,68716496866076,0), (1016023619,103692316619951,1), 
  (1019085419,93101303562326,0), (1024852500,47332282256377,1), (1025703000,97497046280752,1), (1028934900,61126075895002,0), (1036945919,52338641622326,0), (1041692400,56940623999377,1), 
  (1045264500,116301250449502,1), (1048666500,64741335793252,1), (1051234319,44950409145701,1), (1059909419,35960786378576,0), (1071630000,31985625305752,0), (1074708119,5789137496201,0), 
  (1086939000,52184980106377,0), (1095444000,49394678842627,0), (1098846000,123944249563252,0), (1100223119,1603685600576,0), (1103098500,122549098931377,0), (1110939419,27589882587326,0), 
  (1115532119,74758105689326,0), (1120635119,99142912385576,0), (1123340400,80597526018127,0), (1132695900,1862503401877,0), (1137475019,103947083257076,1), (1139670000,9663215195752,1), 
  (1143752400,23457008834377,0), (1153618200,25264638783502,1), (1153804619,5425185157451,0), (1155659400,95216278291252,1), (1160438519,87569228013326,1), (1161272700,98419058872252,1), 
  (1166562119,66387201898076,0), (1169113619,78579605246201,0), (1183402019,71191372769576,0), (1189525619,50009346654326,0), (1192077119,62201750002451,0), (1196313300,122233673571127,0), 
  (1209411000,87670333134502,0), (1222848900,22729104156877,1), (1225756919,71810091745451,1), (1245658619,66023249559326,1), (1261121400,10172748470002,1), (1261477919,116394253242326,1), 
  (1263162600,80124387977752,0), (1263843000,19368610895752,1), (1268622119,49645394315576,1), (1268775900,83327168558752,0), (1275256019,5679951794576,1), (1283744700,7794926523502,1), 
  (1293440400,24791500743127,1), (1303832819,117012972218201,1), (1304496900,46386006175627,1), (1307404919,83638542754826,1), (1312507919,108023349451076,1), (1314362700,48193636124752,1), 
  (1322017200,121348056213502,1), (1326796319,100635116974451,0), (1328481000,48606115442002,0), (1330368419,67260687511076,0), (1331883000,123155686162627,1), (1337512619,511828584326,0), 
  (1340574419,116030300903576,0), (1344146519,82655871440201,0), (1353331919,50882832267326,1), (1355697000,14455254322627,1), (1357057800,19053185535502,1), (1364712300,92207605624252,1), 
  (1381398419,58889783719826,1), (1399258919,18127121779826,1), (1406403119,77487748229951,0), (1408257900,113231919059377,0), (1419160619,12340279593701,1), (1422222419,1749266536076,0), 
  (1424417400,57486552507502,0), (1424773919,13941669884201,0), (1426968900,81871359203752,1), (1446700500,85486619102002,1), (1449932400,49115648716252,1), (1458964019,766595221451,0), 
  (1464577319,2367985511951,0), (1469664000,52730908614502,1), (1473252419,119487848121701,0), (1475107200,71122633466002,1), (1481927519,110498225354576,1), (1489225500,71535112783252,1), 
  (1490602619,101508602587451,0), (1492627500,19975198127002,1), (1498257119,11976327254951,1), (1504534500,91734467583877,1), (1504891019,94120370110826,0), (1513566119,85130747343701,1), 
  (1515420900,2408431910002,0), (1516441500,37384251663877,0), (1528875119,32175682055576,0), (1529028900,48387744038752,0), (1536529619,68752892099951,1), (1539405000,4628541176377,1), 
  (1542142919,70354282390451,0), (1544337900,68587098839377,1), (1560003419,29591620450451,0), (1569172500,120971972130127,1), (1573781519,44986804379576,0), (1574802119,125529456944951,0), 
  (1587713400,104800356545002,0), (1588069919,37598571902951,1), (1590111119,72574391656826,0), (1597579200,106607986494127,0), (1608481919,9028313311076,1), (1610676900,72044646057502,0), 
  (1615950000,105625315179502,1), (1620542700,73852276006627,1), (1623604500,52670249891377,0), (1631445419,118759943444201,0), (1633996919,4842861415451,0), (1636038119,39818681169326,1), 
  (1648795619,100780697909951,0), (1649970000,94464110124502,1), (1656960419,114574491548576,0), (1662063419,12849812867951,0), (1666656119,60018035969951,1), (1677186000,60313249005127,1), 
  (1679923919,98196636304826,0), (1694212319,90808403828201,1), (1697274119,80217390770576,1), (1698448500,53337495845752,1), (1699979400,42746482788127,0), (1704742200,121893984721627,0), 
  (1707633900,115900902876877,1), (1707990419,106203587757326,0), (1727892119,100416745571201,1), (1729917000,17791484094502,1), (1741824000,89550753551377,1), (1743711419,24678263877326,1), 
  (1745906400,103344547190002,0), (1746076500,88155602919502,1), (1748457900,1619868509377,1), (1751009400,26004675205627,0), (1758323700,3427498458502,1), (1758510119,120616100371826,1), 
  (1768189500,5235128407627,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (126109485376875, 20318902240114, [
  (3588419,18935854280582,0), (5103000,113854653298864,1), (15495419,1951411805582,0), (17860500,95475060191989,0), (20412000,16133450344489,1), (27045900,112508029645489,0), 
  (37608419,78502720389332,0), (39479519,108261889954457,0), (51540300,31819796144614,0), (57510119,96955103963957,1), (61746300,92781812885239,0), (69076919,51630906044957,0), 
  (72972900,71563391536114,0), (80133419,89906560336832,1), (84385919,65825047256207,0), (86751000,97112845716364,0), (87787919,97003630942457,0), (91854000,64539111398239,0), 
  (92040419,72922117861832,1), (94762019,47421190660082,1), (99694919,80019188467457,0), (102416519,54518261265707,1), (107519519,101286136795082,1), (108370019,46026040028207,1), 
  (109714500,13585783973239,1), (110735100,57514831260364,1), (112266000,60353659502614,1), (127931519,36138668158832,0), (132678000,56168207606989,1), (148683719,125440440343457,0), 
  (153600300,10892536666489,0), (164332919,41864851621832,1), (178094700,56313788542489,1), (178605000,15223569497614,0), (179625600,59152616784739,0), (185595419,47566771595582,1), 
  (187790400,32256538951114,1), (199527300,96057383933989,0), (200224019,5081401918832,0), (214836300,124445666356489,1), (222166919,67462832780582,0), (224532000,100388416765114,0), 
  (225552600,18207978675364,1), (229635000,67814682446989,0), (229821419,74559903386207,0), (230145300,26724463402114,1), (233717400,117421386218614,1), (240877919,112835557678082,0), 
  (255506519,70350188001332,0), (258211800,36733152717739,1), (263161019,77447258606957,1), (268264019,124215134136332,1), (274897919,46292938409957,0), (275562000,26870044337614,0), 
  (276769019,76052107975082,0), (279490619,50551180773332,0), (279644400,76476748109239,1), (283726800,126083451880864,1), (284423519,83149178580707,1), (288676019,59067665500082,1), 
  (298525500,69452467971364,0), (306690300,42556390137739,0), (314344800,56750531348989,0), (321489000,112034891605114,0), (336984419,47809406488082,1), (340370100,105010611467239,0), 
  (341901000,107849439709489,1), (344809019,69076354815707,0), (346339919,70495768936832,0), (349555500,122043580920739,0), (349912019,115844230345082,1), (356035619,121521886829582,1), 
  (359097419,124360715071832,0), (360271800,15805893239614,0), (360968519,28010399260082,0), (367416000,71090253495739,1), (373029300,123535785509614,0), (375580800,44194175662114,0), 
  (382911419,90391830121832,0), (383235300,58388316873364,1), (385276500,20136926070739,0), (390379500,113672677129489,1), (390889800,72582458084614,1), (406045019,125852919660707,0), 
  (416251019,93279185342582,0), (418956300,82591147400239,1), (426457019,60705451024457,0), (429859019,91884034710707,0), (436306500,72728039020114,0), (436663019,28131716706332,0), 
  (436816800,31637819975239,0), (441919800,125173571033989,1), (454167000,21774711595114,0), (459780300,74220243608989,0), (463352400,38807681048614,1), (467434800,88414384820239,0), 
  (470172719,45188949649082,1), (475089300,102608526031489,0), (482233500,31783400910739,0), (487846800,84228932924614,1), (490244519,77811210945707,1), (490398300,4887323077114,0), 
  (491775419,79230625066832,0), (502645500,27597949015114,0), (504532919,6986085824957,1), (505553519,92005352156957,1), (510300000,41792090226364,0), (510656519,12663742309457,1), 
  (519841919,21180227036207,1), (525609000,70180372648864,0), (543655919,113320827463082,1), (546021000,65994920753239,0), (555206400,83027890206739,1), (560665919,16994775140582,0), 
  (561686519,102014041472582,0), (566619419,8502553903082,1), (566789519,22672431625082,0), (579547019,76537377760082,0), (584650019,123305253289457,1), (589753019,43963643441957,0), 
  (589906800,63301673446489,0), (590603519,114813032051957,1), (597561300,77495814657739,0), (610165019,104925660182582,0), (614911500,67632706277614,1), (623262719,61020876384707,0), 
  (624096900,84665675731114,0), (625627800,87504503973364,0), (630917219,68117946990332,0), (645886019,53972332757582,0), (648591300,3977442230239,0), (665277419,29915083166207,1), 
  (666298019,114934349498207,0), (667828919,116353763619332,0), (669529919,5833570085582,0), (671044500,87650084908864,1), (671401019,35592739650707,0), (680586419,44109224377457,0), 
  (692987400,86303461255489,0), (694008000,4123023165739,0), (704400419,10140339427457,0), (706255200,26833649103739,0), (712054919,17237410033082,1), (713755919,32826701876207,1), 
  (715950900,2776399512364,0), (721410419,39923772481832,0), (727534019,45601428966332,0), (729729000,28325853692614,0), (737740019,13027694648207,1), (740291519,99466375101332,1), 
  (746074919,76804276141832,1), (750497519,66892640783207,1), (750651300,109159668128989,0), (752692500,70908277326364,1), (753713100,114837324613489,1), (761043719,62658661909082,1), 
  (761724119,119338172797082,1), (763408800,90780075022114,0), (775656000,113490700960114,1), (784007219,83949873725957,1), (784841400,4414185036739,1), (791661719,91046944331582,0), 
  (806630519,76901330098832,1), (808825500,90925655957614,1), (809335800,49835436912739,0), (811733519,123669205628207,0), (813264419,125088619749332,1), (821583000,72546062850739,0), 
  (822603600,116475110137864,0), (822619919,21665496821207,1), (827042519,11753861462582,0), (830274419,28762567426832,1), (852897719,21714023799707,0), (853731900,6051970561114,0), 
  (855262800,8890798803364,0), (857814300,55658674332739,1), (865144919,33069336768707,0), (866165519,118088603100707,1), (872799419,40166407374332,1), (873123300,84046956755239,0), 
  (874500419,55755699217457,1), (878582819,17504308414832,1), (890473500,74183848375114,1), (899164919,92636202877457,0), (901036019,122395372442582,1), (906819419,99733273483082,0), 
  (914133719,78490588644707,0), (914457600,34585833919114,0), (921788219,85587659250332,0), (936400500,33239210265739,0), (942710519,62949823780082,1), (944751719,106878871067207,0), 
  (949668300,99878883490864,0), (957322800,114073024702114,1), (967375019,99830327440082,1), (969570000,10674165263239,0), (972478019,20488717592582,1), (974008919,21908131713707,0), 
  (975709919,37497423556832,1), (981817200,33384791201239,0), (984879000,39062447685739,1), (991512900,9327541609864,0), (998333219,30448879929707,1), (1003249800,73128386592739,0), 
  (1018558800,101516669015239,1), (1025889419,55998334109957,1), (1028254500,77459419423864,1), (1033867800,3795466060864,0), (1039327319,40433305756082,0), (1056321000,87468108739489,0), 
  (1061780519,19214884406957,1), (1069435019,26311955012582,0), (1074878219,101419585985957,1), (1076733000,83282656843864,0), (1082532719,108516656591582,0), (1087449300,103154454539614,0), 
  (1105496219,3698383031582,0), (1110412800,19627392796489,1), (1124547419,77410863373082,0), (1128799919,53329350292457,0), (1133222519,43417714933832,1), (1144108919,67523491503707,1), 
  (1147510919,98702075189957,0), (1148175000,5578832520739,1), (1148685300,90598098852739,0), (1152257400,55185536292364,1), (1163994300,118986381275239,0), (1174386719,67572018482207,1), 
  (1186957800,35459319532114,0), (1187654519,37837112406332,0), (1188999000,123317414106364,1), (1194612300,49653460743364,0), (1195989419,101613693899957,1), (1209767519,114388420990082,1), 
  (1217065500,7216618045114,0), (1224906419,114412684479332,0), (1232884800,120624166799614,1), (1240029000,49799041678864,1), (1243277219,5336168555957,0), (1244111400,99405745450489,0), 
  (1248193800,22902963845239,0), (1257889500,124955199630739,0), (1263502800,51291246267739,1), (1271157300,65485387478989,1), (1278811800,79679528690239,1), (1285291919,100339860714332,0), 
  (1285956000,8854403569489,1), (1297198919,83355418239332,0), (1308919500,51436827203239,0), (1314022500,18863092885114,1), (1319822219,76306874612207,0), (1331883000,94019250836989,0), 
  (1335131219,90501015823457,1), (1336986000,61445516518864,0), (1337496300,20355297473989,1), (1337852819,65000088621707,1), (1343466119,28168111940207,1), (1347702300,81317314214614,1), 
  (1348399019,60766109747582,1), (1349743500,43065923411989,1), (1358928900,60098892865489,0), (1364388419,5530276469957,1), (1377810000,53074612727614,0), (1377996419,4135125838082,0), 
  (1381398419,35313709524332,0), (1385650919,11232196443707,0), (1401283800,54566817316489,0), (1401980519,110445603986957,1), (1409635019,117542674592582,1), (1419654600,88632756223489,0), 
  (1423737000,12129974618239,1), (1424247300,97149240950239,0), (1424944019,5627330426957,1), (1427819400,61736678389864,0), (1435320119,113332959207707,1), (1446036419,123268858055582,1), 
  (1446700500,54712398251989,0), (1452313800,107157930265864,0), (1453690919,4256443284332,0), (1462195919,82202902499957,1), (1465597919,113381486186207,1), (1467112500,50526946356364,1), 
  (1469664000,97294821885739,1), (1470174300,56204602840864,1), (1473252419,120478556791832,0), (1486180019,62403895271957,0), (1490076000,93109369990114,1), (1496709900,63374463914239,1), 
  (1498240800,66213292156489,0), (1498597319,87929085962957,0), (1504210619,51097109281457,1), (1508446800,1065823520239,1), (1517478419,21362203205582,0), (1519673400,105956887547989,0), 
  (1520694000,23776449458239,1), (1526833919,44048565654332,1), (1533451500,5396856351364,0), (1534488419,51145636259957,1), (1544167800,25268654047114,0), (1549117019,8660266583207,1), 
  (1554373800,86230670787739,0), (1558966500,94747155514489,0), (1561518000,15405545666989,1), (1562028300,100424811998989,1), (1562725019,7265115951332,1), (1574632019,116390158853207,1), 
  (1580399100,8381265529114,1), (1590094800,110433501314614,0), (1606780919,20088370019957,0), (1611033419,122116342316207,0), (1612548000,67996658616364,0), (1618687919,3103927544957,0), 
  (1626342419,10200998150582,1), (1650820500,12857879295739,0), (1658475000,27052020506989,1), (1658985300,112071286838989,1), (1670722200,49762646444989,1), (1687578419,66977562995582,0), 
  (1699485419,49993120520582,0), (1702207019,24492193318832,1), (1707139919,57090191126207,0), (1714964519,78357139453832,1), (1719711000,14495664820114,1), (1722619019,85454210059457,1), 
  (1723469519,30194113292582,1), (1726191119,4693186090832,1), (1735376519,13209670817582,1), (1746433019,51485325109457,0), (1750839300,30182010620239,0), (1756809119,33081468513332,0), 
  (1768189500,20318902240114,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (126109485376875, 54233350937567, [
  (3588419,119539498473796,1), (13608000,76677078493817,0), (22979819,63017700265921,0), (24510719,15412734357421,0), (26551919,36012436730671,0), (30124019,9007173195421,1), 
  (30618000,41676995250692,1), (45943319,105600123899671,1), (46777500,115619978740067,0), (59721419,55483886853796,0), (62086500,46287058208192,0), (65334719,49078325691796,1), 
  (69741000,74675340630692,0), (70437719,100577581624921,0), (72478919,121177283998171,1), (72989219,63272466903046,0), (76545000,85897204408817,1), (77395500,103063623053192,1), 
  (85236419,60761195765671,1), (85900500,22508838743192,1), (91003500,125507350609442,0), (91854000,16564283876942,0), (95442419,37650222255046,0), (96106500,102396377098817,0), 
  (97483619,58249924628296,1), (100359000,62118984943817,1), (100545419,89149478188171,1), (107163000,73340848721942,0), (113967000,84562712500067,0), (116364719,59632943515546,0), 
  (116518500,9952483056317,1), (118916219,22327828793671,1), (119070000,61451738989442,1), (120771000,95784576278192,1), (134225219,50716111216171,1), (138631500,77950911679442,0), 
  (141369419,122815069522546,0), (149534219,79104393638671,1), (151389000,83228220591317,1), (157342500,77283665725067,1), (159894000,2673436281317,0), (184558500,122171120837567,1), 
  (185255219,61270729039921,1), (187296419,81870431413171,1), (192399419,7260201969421,0), (198166500,18505363016942,1), (199867500,52838200305692,0), (203115719,52353896740546,0), 
  (203269500,121503874883192,1), (210924000,23782671928817,0), (226079219,94936320374296,1), (233887500,108947519196317,0), (246645000,114224828108192,1), (251748000,91113854597567,0), 
  (264351719,39797541053671,1), (277109219,105490938198046,1), (277263000,101668472421317,1), (279660719,68185823476171,1), (279814500,27058242977567,0), (295123500,83834807822567,0), 
  (302624219,110768247109921,1), (310278719,124962388321171,1), (312319919,19452605317546,1), (321505319,112151265997171,1), (323190000,19779196202567,0), (343602000,53444787536942,1), 
  (345999719,107128723722421,0), (348551219,69823609000546,1), (352107000,98999488603817,0), (356359500,58722096448817,1), (363860219,98211891423046,1), (367432319,71206627887796,1), 
  (371668500,115498661293817,0), (379169219,490688468671,0), (381210419,21090390841921,0), (382725000,86443132916942,0), (386823719,14684829679921,0), (394478219,28878970891171,0), 
  (398884500,34276631029442,1), (404173919,63672814475671,0), (411642000,39553939941317,1), (413343000,73886777230067,1), (420147000,85108641008192,1), (426951000,96330504786317,1), 
  (427137419,106255238109421,0), (428652000,4553856698192,0), (429502500,21720275342567,0), (429688919,68950123387546,0), (442260000,26997584254442,0), (452652419,111532547021296,0), 
  (460120500,9163919655692,0), (463368719,30516756415546,1), (473064419,65310600000046,0), (482249819,31899775302796,0), (506047500,53384128813817,0), (516950219,3766259517421,1), 
  (518991419,24365961890671,0), (521356500,110160693658817,0), (524758500,52716882859442,0), (528176819,117064622570296,0), (535321019,63054095499796,0), (539913719,46348683151171,1), 
  (552671219,112042080295546,1), (555376500,40160527172567,0), (565582500,120048065528192,1), (570685500,96937092017567,0), (574103819,76119984460921,0), (582778919,100613976858796,1), 
  (585840719,5404045041796,1), (601303500,84380736330692,0), (605742419,17086915115671,0), (616612500,15047815798817,0), (624113219,76374751098046,1), (636360419,73863479960671,1), 
  (642127500,25602433622567,0), (644679000,77101689555692,0), (656586000,65212579823192,1), (667488719,72735227710546,0), (670040219,35430112988671,1), (671895000,121989144668192,1), 
  (674632919,18724700640046,0), (677694719,49624254199921,1), (677848500,116044589801942,1), (679735919,70223956573171,1), (685503000,18323386847567,0), (688905000,86989061425067,0), 
  (689755500,104155480069442,0), (695709000,98210925203192,1), (696065519,108912090182296,0), (703363500,489722248817,1), (705064500,34822559537567,0), (713415719,31790589601171,0), 
  (716121000,5767031160692,1), (719523000,74432705738192,1), (728214419,118083689118796,0), (733981500,114042851938817,1), (734832000,5099785206317,0), (736379219,74373013234921,0), 
  (748626419,71861742097546,0), (750141000,61876350051317,1), (750991500,79042768695692,1), (757811819,38450917400296,0), (761383919,11445653865046,1), (763749000,84320077607567,1), 
  (766486919,62944909798171,0), (774141419,77139051009421,0), (781609500,66486413008817,0), (782306219,33428375125546,1), (786388619,74627779872046,0), (812227500,53930057321942,0), 
  (832639500,87595648656317,1), (835377419,64582695322546,0), (840480419,116081951255671,0), (841144500,7040864346317,0), (842845500,41373701635067,0), (849665819,82671126558421,1), 
  (853237919,55665863023171,1), (873463500,28817345948192,0), (888772500,85593910793192,1), (888958919,37832198424421,1), (889623000,102760329437567,0), (893875500,62482937282567,0), 
  (894726000,79649355926942,1), (899829000,56538382416317,1), (902380500,108037638349442,0), (904267919,66220480846921,0), (909184500,119259502127567,0), (909370919,117719736780046,1), 
  (918556319,84308912082796,1), (920087219,36703946174296,1), (920241000,90203973750692,0), (922128419,57303648547546,1), (938101500,72370309151942,1), (943050719,79286369808046,0), 
  (945091919,99886072181296,0), (945602219,41981255086171,1), (955111500,37370225908817,1), (961065000,31425671042567,0), (963616500,82924926975692,0), (966168000,8314697531942,1), 
  (971271000,111313209398192,0), (978925500,13592006443817,0), (987446819,85946697607171,1), (991018919,58941434071921,0), (994591019,31936170536671,0), (995085000,87534989933192,1), 
  (996121919,110440690005046,1), (999337500,47257597778192,1), (1010410319,2419635864046,0), (1011244500,35368488045692,0), (1013982419,101523857705671,1), (1017198000,29423933179442,1), 
  (1024188419,78412884195046,0), (1025703000,74978634246317,0), (1036945919,17996795962546,0), (1037456219,86201464244296,0), (1041862500,22812132358817,1), (1047151919,120995307828796,1), 
  (1055470500,45255859915067,1), (1057868219,39979517223046,1), (1061950619,81178921969546,1), (1063481519,33573956061046,0), (1070115419,37468246085671,0), (1071630000,119198843404442,0), 
  (1072480500,10255776671942,0), (1079300819,4057421388421,0), (1082872919,103161643230046,0), (1083383219,45256826134921,0), (1098692219,73645108557421,1), (1103098500,123808906361942,1), 
  (1103795219,125144364490546,0), (1109408519,118738803328546,1), (1114001219,102033390979921,0), (1116042419,122633093353171,0), (1128799919,62217005120671,0), (1133716500,111252550675067,0), 
  (1148191319,5695206912796,1), (1149025500,41919630143192,0), (1149722219,84199726381171,1), (1151763419,104799428754421,1), (1164334500,98696194988192,1), (1167582719,75282894081796,1), 
  (1174726919,21272367011296,0), (1184932919,124270878877546,1), (1187298000,57751556878817,0), (1190546219,117865317715546,0), (1194952500,86139839301317,1), (1198200719,5949973549921,1), 
  (1208560500,108583566857567,1), (1211112000,33973337413817,1), (1216215000,10862363903192,1), (1223869500,39250646325692,0), (1224226019,79431950743546,0), (1225756919,31826984835046,1), 
  (1230673500,50472510103817,0), (1230859919,83326240768171,1), (1233225000,101971766036942,1), (1233411419,46021126046296,1), (1241730000,21416981726942,1), (1244127719,91114820817421,0), 
  (1244281500,72916237660067,0), (1245982500,107249074948817,1), (1257039000,78193546571942,1), (1259436719,119503103239921,0), (1259590500,3583317128192,1), (1266580919,65492576169421,1), 
  (1267091219,7587759074296,1), (1274745719,21781900285546,1), (1276600500,94692719261942,0), (1282554000,88748164395692,0), (1285956000,31304353596317,1), (1285972319,8970777961546,1), 
  (1292760000,42526217374442,1), (1294461000,76859054663192,0), (1301265000,88080918441317,0), (1302966000,122413755730067,1), (1320672719,106946747553046,1), (1322713919,1436964549421,0), 
  (1325079000,64302698976317,0), (1336135500,35247170599442,0), (1338687000,86746426532567,0), (1343636219,23419685809921,0), (1348893000,40524479511317,0), (1351290719,37613827021171,1), 
  (1358945219,51807968232421,1), (1359099000,120412017866942,0), (1374254219,80196250654921,0), (1376959500,102578353268192,1), (1386501419,77684979517546,1), (1394155919,91879120728796,0), 
  (1409464919,120267403151296,1), (1446716819,54828772644046,0), (1460308500,19354585140692,0), (1473252419,70405932742546,1), (1473762719,12501115647421,0), (1475617500,76131149985692,0), 
  (1481417219,26695256858671,0), (1483458419,47294959231921,1), (1493478000,58297485386942,1), (1516441500,17352847277567,1), (1530049500,39796574833817,1), (1531750500,74129412122567,0), 
  (1535152500,16685601323192,1), (1537704000,68184857256317,1), (1538570819,99048981802171,0), (1542807000,45073883745692,1), (1545358500,96573139678817,0), (1547059500,4796491590692,0), 
  (1552162500,107795003456942,0), (1552348919,48932744756296,1), (1554900419,11627630034421,0), (1563219000,78739475080067,0), (1565106419,114626141900671,1), (1565770500,4129245636317,0), 
  (1577863919,54210053668171,0), (1578528000,9406554548192,1), (1590111119,51698782530796,1), (1606594500,71460428305067,1), (1607445000,88626846949442,0), (1614249000,99848710727567,1), 
  (1615950000,8072062639442,1), (1622754000,19293926417567,1), (1629558000,30515790195692,0), (1631955719,95664225051796,1), (1634507219,58359110329921,1), (1637569019,89258663889796,1), 
  (1638063000,76070491262567,0), (1642315500,35793099107567,0), (1644202919,93152953914421,0), (1646568000,121625192329442,1), (1653372000,6737570730692,0), (1653388319,59742129217171,1), 
  (1657624500,92569663952567,1), (1660176000,17959434508817,1), (1668681000,63514135575692,1), (1670382000,97846972864442,0), (1692681419,14903201083171,0), (1698448500,33791361244442,1), 
  (1699299000,50957779888817,1), (1702887419,117901712949421,1), (1706459519,90896449414171,1), (1715458500,124900763378192,1), (1722278819,61379914741546,1), (1741670219,4858116533671,0), 
  (1746773219,56357372466796,1), (1748814419,76957074840046,0), (1756979219,33246398956171,0), (1767339000,37066932293192,1), (1768189500,54233350937567,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (238206805711875, 102332500621058, [
  (1625400,180382753651808,0), (5103000,114706880138558,1), (5594400,110605002483683,1), (6048000,143465854757933,1), (6102119,36741703473829,1), (6858119,64125747035704,1), 
  (7333200,77767065727058,1), (8785919,193506759546454,0), (9034200,81891858899558,0), (10486919,195569156132704,0), (10508400,69586225934933,1), (11377800,172270660412558,0), 
  (11734319,181201126581829,1), (14644919,227077992867079,0), (14666400,53201630833058,1), (15233400,213381099031808,0), (15589919,201756345891454,1), (16534919,176434698915829,0), 
  (17064119,76500126553204,1), (17539200,102515824762058,1), (18635400,221630685376808,1), (18900000,201098381584808,1), (19558919,47764067451454,1), (19769400,65576010350558,0), 
  (21033119,160714653825079,0), (21411119,55303272750079,0), (22415400,98459778142433,1), (22658519,40935243199204,1), (23171400,73825596695558,0), (23301119,4659978798829,1), 
  (24850919,1245566672704,0), (25326000,110811242142308,1), (29462519,49184829544204,1), (33355919,11557549603954,0), (33831000,131435208004808,0), (34300919,224442708340204,0), 
  (35245919,199121061364579,0), (35721000,188953157243558,0), (35775119,99186489001954,1), (36023400,131458123522433,1), (36212400,184851279588683,1), (38647919,203245854537079,1), 
  (39614400,193100865933683,1), (39668519,61559209061704,1), (40748400,37046190907433,1), (41671919,74575223072704,1), (42579119,107436075346954,1), (43561919,23931929121454,0), 
  (44415000,24763473460433,1), (47152919,213557837468329,1), (50365919,32181515466454,0), (50387400,139822287455558,1), (50841000,172683139729808,1), (52255919,219745027227079,0), 
  (52785119,119810454864454,0), (52920000,45387439322933,1), (56754119,204024982136329,0), (57132119,98613601061329,0), (58379519,84245571510454,1), (59022119,47970307110079,0), 
  (60480000,37252430566058,1), (63482519,90432761269204,1), (63558119,212274568481329,1), (68342400,209829193799933,0), (69039119,113050377165079,0), (71496119,142496817313204,0), 
  (74368919,8349377136454,0), (75389519,104869537372954,0), (77392919,117885551383954,1), (77490000,78500362291058,1), (77581919,65179860846454,1), (78300119,150746403658204,1), 
  (79417800,99055581600683,0), (80227919,41920610457079,0), (81648000,62115767189183,1), (83176319,29614977492454,1), (86086919,75491843777704,0), (86562000,21096990640433,1), 
  (86675400,148415606564933,0), (87031919,50170196802079,0), (87976919,24848549826454,1), (88506119,163120783175704,1), (89980319,37864563837454,1), (90153000,82739733051683,1), 
  (90342000,136132889117933,0), (90774119,7066108149454,1), (91378919,28973342998954,0), (92475119,9128504735704,1), (94743119,91280635421329,1), (95256000,95114112569183,0), 
  (96292919,87866223295204,0), (97993919,89928619881454,1), (98658000,103363698914183,0), (98847000,156756854980433,1), (102681119,21502884253204,1), (104063400,58243044710558,1), 
  (104760119,156360705476329,1), (107465400,66492631055558,0), (108788400,202037917807433,0), (109863119,162547895235079,1), (111110519,148179865684204,0), (111412919,159133483108954,0), 
  (111564119,164610291821329,0), (112190400,210287504152433,0), (112757400,132260166639308,0), (113113919,161195879695204,1), (113437800,181551445050683,0), (113454119,113966997870079,0), 
  (114496200,99422229882683,0), (115003919,110552585743954,0), (115857000,198004786705433,0), (115948919,85230938768329,1), (116197200,103547023055183,0), (117369000,148736423811683,0), 
  (118443719,56494879666579,0), (118540800,193925824568183,1), (119599200,111796609400183,1), (119691119,42126850115704,0), (122396400,235036263187433,0), (123001200,120046195745183,0), 
  (124227119,206431111486954,0), (124702200,124170988917683,0), (125798400,5079043820558,1), (125874000,169360389674183,1), (126063000,222753545740433,0), (126419519,166741434960454,0), 
  (128196119,52438833046954,0), (128520000,202244157466058,1), (128574119,185234257683829,0), (130464119,134590963732579,0), (132489000,132466406297933,0), (134379000,189984355536683,0), 
  (134568000,5170705891058,1), (137025000,222868123328558,1), (140670119,146965343250079,0), (142219919,143550931123954,1), (142884000,210608321399183,1), (142938119,229117473935704,1), 
  (145810919,94970033758954,0), (146475000,34044258098558,0), (146777400,214756030089308,0), (146831519,191490193995454,1), (147133919,202443811420204,1), (147911400,58701355063058,1), 
  (150724919,153862914055204,1), (150859800,34090089133808,0), (154164719,99805207977829,0), (155412119,85437178426954,1), (156416400,79325320925558,1), (157550400,161477451611183,0), 
  (158722200,206666852367683,0), (162140519,210051763271704,1), (162216119,93686764771954,1), (162820919,115593999621454,1), (164241000,50658008376683,0), (164824319,128610013632454,1), 
  (166055400,182101417473683,1), (166698000,30148620102308,1), (167643000,58907594721683,0), (167734919,174486879917704,1), (168588000,87666569341058,1), (169587119,182026085216329,0), 
  (172746000,71281974239183,1), (175014000,235586235610433,1), (175203000,50772585964808,1), (175505400,231484357955558,1), (176391119,190275671561329,1), (177940919,186861259435204,1), 
  (179150519,230675729134204,0), (180608400,5651931761183,1), (181305119,10961746145704,1), (181531919,138280362070204,0), (184744919,195110845780204,0), (188508600,141265965065933,0), 
  (188811000,83770931344808,1), (189113400,26275897623683,0), (189982800,128960332101308,0), (191041200,46831116933308,1), (191133119,128747506738204,0), (191511119,23336125663204,0), 
  (192704400,87918640034933,1), (193968119,52782565811329,1), (194950919,207485225297704,1), (195669119,54844962397579,0), (196144200,59205496450808,0), (197505000,157788053273558,1), 
  (197861519,15155285871079,0), (197937119,136997093083204,1), (198374400,22265682039308,1), (198541919,158904327932704,0), (205308119,225336413527579,1), (205648319,178107531702454,1), 
  (206010000,178412019136058,1), (209752200,92203841830808,0), (209844119,151433869186954,0), (210735000,84000086521058,1), (212112119,233585999872579,1), (214023600,203137862653433,1), 
  (214817400,141540951277433,0), (214871519,35779251733579,1), (215551919,179528293795204,0), (217026119,54272074456954,0), (218219400,149790537622433,1), (219353400,231942668308058,0), 
  (219920400,153915330794933,1), (220428119,58396867629454,1), (220465919,214368379579,1), (221659200,121077394038308,1), (227858400,14359828458683,1), (227934000,178641174312308,0), 
  (228425400,174539296657433,0), (228781919,63232041848329,1), (228992400,96511959144308,1), (229559400,18484621631183,0), (230164200,141701359900808,0), (232961400,26734207976183,1), 
  (233226000,6201904184183,1), (233582519,58465614182329,0), (233658119,180307421394454,0), (236266319,215230670254954,0), (236741400,141770106453683,0), (237497400,117135925006808,0), 
  (239652000,154121570453558,1), (240030000,22701076874183,1), (241029119,30439936126954,0), (241731000,26825870046683,1), (248626919,7891066783954,0), (249571919,220776225520204,1), 
  (252050400,178893245006183,1), (253940400,236411194244933,1), (254296919,94167990642079,1), (255074400,80356519218683,0), (256186919,43524696690829,0), (262575119,215368163360704,1), 
  (262953119,109956782285704,0), (267246000,88697767634183,0), (269060400,220141176731183,0), (271404000,72313172532308,0), (271630800,88743598669433,1), (273861000,51803784257933,0), 
  (275751000,109321733496683,1), (276636719,10090956475954,1), (276750119,73750264438204,1), (277884119,233929732636954,0), (279909000,92937138394808,0), (282177000,19034594054183,0), 
  (282668400,14932716399308,1), (284347919,51201395095204,0), (285292919,25879748119579,0), (286070400,23182302744308,0), (287393400,158727589496183,0), (291362400,88949838328058,1), 
  (291816000,121810690602308,0), (292042800,138241116739433,1), (293743800,142365909911933,0), (295671600,162921129221558,1), (295785000,52032939434183,1), (296254919,65638171198954,1), 
  (296276400,47931061779308,0), (297199919,40316524223329,0), (298204200,68486281088933,1), (298296119,20471685960079,1), (298674119,153267110596954,1), (301357919,71825360957704,0), 
  (302113919,99209404519579,0), (302302919,46503713982079,0), (303307200,80860660606433,1), (304306319,59519727993079,0), (304403400,199975521221183,0), (304479000,126050061362933,0), 
  (304668000,179443217429183,1), (304781400,68555027641808,0), (305326919,156039888229579,1), (305537400,43920846194933,1), (308183400,76804613986808,0), (308426519,149211063977329,0), 
  (312319919,111583784037079,0), (312357719,53401284787204,1), (312984000,146674027225433,0), (313605119,39033255236329,0), (315230519,157460650322329,0), (319145400,76919191574933,1), 
  (321186600,224793026809058,1), (321980400,163196115433058,0), (322714919,71252473017079,0), (323114400,7141440406808,1), (325080000,228940735499183,0), (326592000,179672372605433,1), 
  (327591119,188327852563204,1), (328822200,142732558193933,1), (331975919,108948499510204,0), (334395119,196577438908204,0), (335097000,200296338467933,0), (336155400,118167123299933,0), 
  (337078919,115135689268954,0), (337327200,163356524056433,0), (338023919,89814042293329,1), (338688000,23732275167308,1), (341047919,199350216540829,1), (342846000,7347680065433,0), 
  (344660400,138791089162433,1), (346815000,175776734609183,0), (347193000,44356241029808,0), (348040919,154894112348329,1), (348192119,160370921060704,1), (349326119,82343583547579,0), 
  (354844919,163143698693329,0), (357264119,12565832379454,1), (359213400,200548409161808,1), (359758919,222036578989579,1), (360801000,77354586409808,0), (361103400,19859552688683,0), 
  (361611119,229575784288204,1), (363160919,226161372162079,1), (363501119,178932490336954,1), (365050919,175518078210829,0), (367416000,40460603033558,1), (367718400,221172375024308,1), 
  (368641919,126937180845829,1), (368944319,137890798270579,1), (371854919,183767664555829,0), (372330000,237648632196683,1), (373744919,133124370604579,1), (375748319,146140384615579,1), 
  (376768919,4453739140204,0), (378621119,11992944438829,0), (379868519,235831720599829,1), (381024000,73458948413558,1), (381969000,102217923032933,1), (384426000,81708534758558,0), 
  (384971519,3812104646704,0), (386672519,5874501232954,0), (388357200,48893513519558,1), (389340000,40689758209808,0), (389529000,94082914276058,0), (390528119,26429720542579,0), 
  (392455919,155810733053329,0), (392931000,102332500621058,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (2143861251406875, 2000057838838406, [
  (4422600,1605521371888781,1), (11242919,661851791605678,0), (16686119,1463505344681053,0), (54432000,1596859306226531,0), (61236000,1814442146075906,1), (72478919,569043945224428,1), 
  (77922119,1370697498299803,0), (84369600,410362550156906,1), (96276600,1327097832745031,1), (101719800,1501164104624531,0), (108880319,1776370906815178,0), (113983319,2125947128184553,0), 
  (133714919,476236098843178,1), (145605600,224746857394406,0), (147306600,1887038505911906,0), (149023919,1524964762951303,1), (153090000,1536018606932156,0), (162955800,1315548411862031,0), 
  (167718600,395925774053156,1), (183708000,1443210760550906,0), (189151200,1617277032430406,0), (202435319,1753684544366428,1), (210940319,192450328575178,1), (214326000,1350402914169656,0), 
  (216043319,542026549944553,1), (218764919,2014783952185678,1), (226249319,1241178992683303,0), (231352319,1590755214052678,1), (236439000,1521581830828406,0), (254809800,1037124872718281,1), 
  (263671319,1660876697985178,0), (269778600,1515807120386906,0), (271495919,1339349070188803,0), (308917919,1759046775490678,1), (320808600,2075747793553781,1), (346663800,758701333574531,1), 
  (351426600,1982939947172531,0), (358927319,1754715742659553,0), (385462919,571106341810678,0), (394648319,2057888040838303,0), (412662600,1797324254410031,1), (430029119,1908983007311053,0), 
  (434095200,874814261380406,0), (455203919,1060925531045053,1), (464713200,782006414999156,1), (481383000,779119059778406,1), (498393000,251145533698406,1), (513037919,735066870417553,1), 
  (523924319,194512725161428,0), (537532319,1126715982146428,0), (542619000,593503367015906,1), (552501119,1723367314548553,0), (553861919,1387815389965678,0), (569851319,1196837466078928,0), 
  (570871919,409208209790053,0), (585144000,1417430803222781,0), (585160319,101704878780178,0), (598768319,1033908135765178,0), (620865000,2023775399580281,1), (630406919,199874956285678,1), 
  (666111600,790874720320031,0), (676333919,1202199697203178,0), (682101000,1838159706817781,0), (696729600,698066873938781,1), (704214000,2009338623476531,0), (707616000,1046199417697781,0), 
  (710013719,936769256552803,0), (727347600,605259027557531,0), (739254600,1521994310145656,1), (751518119,349811188106053,0), (753899519,1370491258641178,1), (759666600,30881578286906,0), 
  (765450000,1823722930714031,0), (790284600,2081934983312531,1), (799470000,767775878554031,0), (810696600,590822251453781,0), (819217919,271027638511303,0), (826686000,1638107237951531,0), 
  (857304000,1545299391570281,0), (860706000,582160185791531,1), (869227319,266696605680178,0), (879417000,1716478308229031,1), (892360919,993897641991928,1), (910035000,1623670461847781,1), 
  (919917119,1166520236261053,1), (923983200,1533749970687281,1), (940653000,1530862615466531,1), (943374600,1617895751406281,1), (952576319,1688719051899553,1), (953596919,901089795610678,0), 
  (981153119,1073712389879803,1), (989641800,953597810975156,0), (997822919,1786889129405053,1), (1018234919,1041332763475678,1), (1018899000,817273396624031,1), (1020259800,860789964593906,0), 
  (1031502719,1521458688754678,1), (1050877800,767982118212656,0), (1060759919,1810606690146928,1), (1113490919,1135171808150053,1), (1121315519,813644180353678,1), (1132185600,1760201115857531,0), 
  (1140706919,855717070713178,0), (1155999600,1449810429626906,1), (1183231919,1624990997384428,0), (1185597000,788399844416531,1), (1186617600,1357002583245656,0), (1190716319,851386037882053,0), 
  (1228138319,1271083743183928,0), (1229142600,37068768045656,0), (1235962919,949556115387553,1), (1236643319,1853710778799553,1), (1241406119,1751209668462928,1), (1257055319,1108154412870178,1), 
  (1262158319,1457730634239553,0), (1290378600,1995314326690031,0), (1312507919,1905476933114428,0), (1315893600,1203354037570031,0), (1325079000,2033056184218406,1), (1337682719,1057419456848428,1), 
  (1341408600,411393748450031,1), (1349929919,181313387009428,1), (1358434919,763940422625053,0), (1363878119,1565593975700428,0), (1370325600,800155504958156,0), (1373743919,1812669086733178,0), 
  (1377810000,2111427254495906,0), (1382232600,1716890787546281,1), (1382248919,251434870941928,1), (1387675800,1890957059425781,1), (1399939319,176982354178303,0), (1402644600,225778055687531,0), 
  (1419670919,671132576243803,0), (1439046000,1925811561733406,1), (1442448000,962672355954656,0), (1469664000,1833003715352156,1), (1473082319,899852357658928,0), (1488391319,1948581021767053,0), 
  (1496896319,387346805975803,1), (1500282000,1740195868970906,1), (1501999319,736923027345178,0), (1503684000,777056663192156,1), (1504720919,65819178179428,0), (1508106600,382520196242531,0), 
  (1516968119,1333574359747303,1), (1517308319,1785651691453303,1), (1534318319,807044511277678,0), (1554049919,1301194733343178,1), (1555734600,1905600075188156,1), (1566961200,1728646448087906,0), 
  (1583631000,1725759092867156,0), (1586352600,1812792228806906,1), (1630578600,11288810717531,0), (1632619800,1148494288375781,0), (1644867000,1540143400104656,0), (1661196600,2062342215743156,0), 
  (1661212919,66850376472553,1), (1661877000,1012169874024656,1), (1680604319,108923266832053,1), (1693855800,962878595613281,0), (1700676119,1055150820603553,1), (1715985119,2103879484711678,0), 
  (1718026319,528620972133928,0), (1720051200,1264607216181656,0), (1732654919,673194972830053,0), (1753050600,1783918676599406,0), (1763937000,2132051220358406,0), (1770400800,730858979660156,0), 
  (1783684919,2025095935116928,1), (1812261719,1410089273097178,1), (1825173000,1946435527595906,1), (1828575000,983296321817156,0), (1838457119,1918263791949178,0), (1856827919,604104687190678,1), 
  (1862254800,452435440516406,1), (1872120600,231965245446281,0), (1884724319,1228804613165803,0), (1916362919,394771433686303,0), (1917043319,1298926097098303,1), (1918063919,511296840809428,0), 
  (1933356600,46349552683781,0), (1962289919,1397096174603803,0), (1968057000,84091410212156,1), (1979299919,418488994428178,1), (1980660719,82937069845303,1), (1990170000,255270326870906,0), 
  (2020107600,1212634822208156,1), (2022165119,1639840252805428,1), (2039515319,1113310404335803,1), (2041540200,290124829178531,0), (2045622600,420674533088156,1), (2051406000,69654634108406,0), 
  (2055828600,1818979418565656,0), (2143260000,1935092346371531,1), (2160286319,811169304450178,1), (2165373000,2106271263030281,0), (2178316919,1188794119392553,0), (2192589000,832741371020906,1), 
  (2195991000,2013463416649031,1), (2205873119,1361416713661678,0), (2221522319,718361458068928,1), (2229330600,2007688706207531,1), (2241934319,2116666343546428,1), (2300788919,1003178426630053,1), 
  (2302149719,667626502047178,0), (2304174600,113377441736906,1), (2304855000,1207066351425281,0), (2315061000,461509985495906,0), (2334792600,20569595355656,0), (2352142800,1111371149823281,0), 
  (2363385719,574818655665928,1), (2364406319,1931050650783928,0), (2367111600,1590053397491906,0), (2396028600,1978815154000031,1), (2397729600,1497245551110656,0), (2410317000,1363808491980281,0), 
  (2413378800,925755457060781,0), (2418141600,6132819251906,0), (2427327000,835834965900281,1), (2439574200,1227484077629156,1), (2460682919,1237260439169428,1), (2466466319,347130072543928,1), 
  (2469187919,1819887474785053,1), (2471553000,1178192799217781,1), (2476672319,1046282515282678,0), (2481775319,1395858736652053,1), (2505232800,647331917917031,0), (2518516919,911401778541928,0), 
  (2520201600,1126014165585656,0), (2527702319,254322226162678,0), (2543011319,1303050890270803,0), (2548114319,1652627111640178,0), (2550819600,1033206319204406,0), (2563423319,557494524341428,0), 
  (2571231600,1685954838752531,1), (2571912000,635782497034031,1), (2576334600,241246030084406,1), (2583154919,1051644746406928,1), (2598463919,2100373410515053,1), (2602530000,542974650652781,0), 
  (2611035000,278987887612781,0), (2635885919,376209864410053,1), (2644390919,958836900025678,0), (2645071319,1862991563437678,1), (2659699919,2007565564133803,0), (2663085600,1407531299608781,0), 
  (2668204919,446331348342553,1), (2671250400,1668630707428031,1), (2680452119,1714086529910428,1), (2685895319,371878831578928,0), (2705626919,866029053644428,0), (2720935919,1914757717752553,0), 
  (2763444600,865120997425031,1), (2763460919,540170393016928,0), (2776728719,1020296318295928,0), (2782171919,1821949871371303,0), (2782852319,582243283376428,1), (2790676919,260715655580053,1), 
  (2794062600,772313151043781,0), (2802924119,1528470837147928,1), (2808351000,157306489024031,1), (2820274319,1001940988678303,1), (2840005919,1496091210743803,0), (2843407919,1729142024990053,1), 
  (2844088319,489435436995178,1), (2849191319,839011658364553,0), (2854958400,1111783629140531,0), (2869587000,2115552047668406,1), (2881510319,909133142297053,1), (2882530919,121503886008178,0), 
  (2947152600,308273919137531,1), (2948853600,1970565567655031,0), (2957374919,960899296611928,0), (2958039000,656406462896531,1), (2965879919,1543526332227553,0), (2966560319,303819744232678,1), 
  (2978451000,1309154982444656,1), (2986632119,1250047298004178,0), (2995120800,1306267627223906,1), (3003982319,723517449534553,1), (3004322519,1175594781240553,0), (3010089600,1784949874892531,0), 
  (3040707600,1692142028511281,0), (3053295000,1558704969380906,0), (3056356800,1120651934461406,0), (3061119600,201029296652531,0), (3066238919,1986941598271303,0), (3070305000,1030731443300906,1), 
  (3080527319,1679438267261428,1), (3084949919,1124859825218803,1), (3111129000,192367230990281,1), (3114531000,1373089276618406,1), (3141763319,1586630420880178,1), (3158076600,621758200247531,0), 
  (3160458000,1233877507046531,1), (3163179600,1320910642986281,0), (3174406200,1143957015886031,0), (3202999319,1493822574498928,1), (3206401319,1726873388745178,0), (3214209600,1880851316153156,1), 
  (3214890000,830678974434656,1), (3219312600,436142507485031,1), (3240064800,563804856173906,0), (3241441919,1125891023511928,1), (3245508000,737871128053406,0), (3248245919,1591992652004428,1), 
  (3252312000,955453967902781,0), (3265255919,613385471828803,1), (3268657919,846436286075053,0), (3270682800,470997009792656,0), (3276126000,645063281672156,1), (3281925719,1326562211354053,1), 
  (3306063600,1602427777009406,1), (3306744000,552255435290906,1), (3311182919,1615710212746303,1), (3314228400,1863527184828656,0), (3323770319,1191681474613303,0), (3328873319,1541257695982678,0), 
  (3337362000,459447588909656,1), (3363913919,940275330749428,1), (3371738519,618747702953053,0), (3374784000,584222582377781,1), (3387727919,427769779066303,1), (3391129919,660820593312553,1), 
  (3398598000,273831896147156,0), (3406422600,1060017474825656,0), (3433654919,1430094519983803,1), (3436020000,398606889615281,0), (3441139319,656489560481428,0), (3446242319,1006065781850803,0), 
  (3478545000,1222534325822156,0), (3479565600,1791137064651281,0), (3491829119,1556313191062303,0), (3497936400,1306680106541156,0), (3507478319,913257935469553,0), (3512581319,1262834156838928,0), 
  (3527890319,167701569540178,0), (3536379000,2000057838838406,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (2143861251406875, 1, [
  (325927919,1383101867685038,0), (328309319,375414895643288,1), (331030919,1367633893288163,0), (333072119,503902202966663,0), (334432919,2071942327492538,0), (337154519,920300073730538,0), 
  (374916719,2092153814037788,0), (389545319,189799202880788,0), (409276919,415837868733788,1), (436152719,1906538121275288,0), (448399919,1011870482160038,0), (466770719,1813730274894038,1), 
  (470512919,230222175971288,0), (481399319,2055236915143913,1), (516099719,234965688119663,1), (516780119,2090916376086038,0), (522903719,1643582556528413,0), (531748919,44606483208788,1), 
  (546717719,142157841738413,0), (562366919,2095659888234413,1), (579376919,1329479556442538,0), (589242719,1442498889369038,0), (607953719,2100403400382788,1), (624963719,1334223068590913,0), 
  (637210919,439555429475663,1), (640612919,1143863863680038,1), (971287319,570311373043913,0), (974008919,1562530370688788,1), (975369719,986709243807788,1), (976050119,698798680367288,1), 
  (977410919,122977553486288,0), (1005987719,893901397426538,1), (1008028919,30169707105038,0), (1012791719,158657014428413,0), (1022997719,127721065634663,1), (1032523319,384695680281413,0), 
  (1038646919,2081223112130663,0), (1071986519,836773011987413,0), (1074027719,2116902573072788,0), (1082872919,517926499753163,0), (1091377919,1206766959560663,0), (1109748719,2008626752294663,0), 
  (1144108919,332310806990663,1), (1159077719,429862165520288,0), (1159758119,141951602079788,0), (1165881719,1838479033929038,1), (1174726919,239502960609413,1), (1176087719,1807543085135288,1), 
  (1205344919,146695114228163,0), (1216231319,1971709853400788,1), (1232220719,1637395366769663,0), (1244467919,742727727654413,1), (1246849319,1878902007019538,0), (1267941719,1529119545991538,1), 
  (1280188919,634451906876288,1), (1283590919,1338760341080663,1), (1611883919,1772894822486288,1), (1614265319,765207850444538,0), (1616986919,1757426848089413,1), (1618347719,1181605721208413,0), 
  (1623110519,1310093028531788,0), (1655769719,353553491829038,1), (1665975719,322617543035288,1), (1675501319,579592157682038,0), (1681624919,132258338124413,0), (1695232919,805630823535038,0), 
  (1717005719,167937799066538,1), (1722108719,152469824669663,0), (1739458919,1386195462564413,1), (1742860919,2090503896768788,1), (1752726719,59661978288413,0), (1756468919,620015130772538,1), 
  (1767355319,301168618538288,0), (1819065719,2002439562535913,1), (1832673719,531950796539663,0), (1839477719,1940567664948413,1), (1848322919,341591591628788,0), (1859209319,22745079394538,1), 
  (1868054519,567630257481788,0), (1893909719,346335103777163,1), (1898672519,474822411100538,0), (1905816719,1739483997789038,1), (1910919719,1724016023392163,1), (1923166919,829348384276913,0), 
  (1926568919,1533656818481288,0), (2254861919,1967791299886913,1), (2263366919,512770508287538,1), (2276974919,1186142993698163,1), (2290582919,1859515479108788,1), (2293984919,419962661906288,0), 
  (2303850719,532981994832788,1), (2307592919,1093335147316913,1), (2308953719,517514020435913,0), (2357942519,1226565966788663,1), (2359983719,362834276467163,1), (2365086719,347366302070288,0), 
  (2377333919,1596559914361913,0), (2382436919,1581091939965038,0), (2414415719,912462966702788,1), (2445033719,819655120321538,0), (2462043719,53474788529663,0), (2469187919,1318136375218163,0), 
  (2475651719,726847273940288,1), (2492661719,2104528193555288,0), (2502187319,217641556795163,1), (2508310919,1914168988644413,1), (2518176719,2027188321570913,0), (2530423919,1132520682455663,1), 
  (2532805319,124833710413913,0), (2548794719,1934380475189663,1), (2553897719,1918912500792788,0), (2563423319,32025864032663,1), (2569546919,1728553295881913,0), (2900221319,1155000805245788,1), 
  (2902942919,3358551483788,1), (2904303719,1571398676009663,0), (2906344919,707666985688163,0), (2919952919,1381039471098788,0), (2934921719,1478590829628413,1), (2941725719,743346446630288,0), 
  (2950570919,1288231624717538,1), (2951931719,712410497836538,1), (2967580919,522051292925663,1), (2981188919,1195423778336288,0), (3000920519,1421462444189288,1), (3002961719,557730753867788,1), 
  (3008064719,542262779470913,1), (3011806919,1102615931955038,1), (3042424919,1009808085573788,0), (3103660919,824192392811288,1), (3112165919,1513032852618788,1), (3118629719,921743751340913,0), 
  (3145165319,412538034195788,0), (3151288919,2109065466045038,1), (3154010519,957423212283038,0), (3173401919,1327417159856288,1), (3191772719,2129276952590288,1), (3206401319,226922341433288,1), 
  (3212524919,1923449773282538,0), (3241441919,406557084095663,1), (3256410719,504108442625288,0), (3258451919,1784238003710663,0), (3263214719,1912725311034038,0), (3273420719,1881789362240288,0), 
  (3282946319,2138763976887038,1), (3302677919,220941391333163,0), (3324450719,1727109618271538,1), (3329553719,1711641643874663,1), (3346903919,801506030362538,1), (3350305919,1505814464566913,0), 
  (3360171719,1618833797493413,0), (3374800319,1860340437743288,1), (3378882719,132877057100288,0), (3394531919,2086379103596288,0), (3409500719,40069210719038,1), (3416304719,1448686079127788,0), 
  (3425149919,1993571257215038,1), (3433654919,538550465615663,0), (3455767919,1900763410833788,1), (3457128719,1324942283952788,1), (3469375919,430274644837538,0), (3472777919,1134583079041913,1), 
  (3475499519,2126802076686788,1), (3482643719,1247602411968413,1), (3494890919,352934772853163,0), (3501354719,1905506922982163,1), (3513261719,1154794565587163,0), (3530611919,244658952075038,1), 
  (3534013919,948967386279413,0), (3536379000,1,1)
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

private lemma rowChunk_0 : checkRows orbitTable [1000445, 1005065, 1005695, 1007165, 1010315, 1013255, 1019345, 1026065, 1027640, 1032995, 1034045, 1037090, 1041605, 1042865, 1047695, 1052315, 1054415, 1057145, 1059770, 1066595, 1067015, 1070795, 1071845, 1072685, 1074890, 1078670, 1080665, 1084340, 1089695, 1090745, 1192070, 1192805] [
  [(0,0,0),(0,0,1),(1,0,11),(2,0,9),(5,0,10),(14,0,154),(6,0,130),(12,0,149),(15,0,273),(11,0,59),(3,0,163),(4,0,171),(7,0,154),(8,0,166),(16,0,285),(17,0,274),(9,0,170),(10,0,180),(13,0,241),(18,0,92),(19,0,304),(20,0,140),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,9),(5,36,10),(14,31,7),(6,57,209),(12,148,5),(15,64,7),(11,34,104),(3,320,220),(4,79,316),(7,40,202),(8,150,312),(16,50,328),(17,151,103),(9,325,185),(10,28,235),(13,191,112),(18,250,5),(19,144,109),(20,0,141),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,20,19),(5,30,17),(14,37,14),(6,11,164),(12,134,285),(15,312,260),(11,308,43),(3,1,239),(4,123,37),(7,295,134),(8,52,220),(16,125,65),(17,225,168),(9,174,28),(10,148,5),(13,71,333),(18,287,50),(19,295,270),(20,0,142),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,8,13),(5,14,63),(14,49,29),(6,61,223),(12,83,241),(15,125,75),(11,287,33),(3,241,190),(4,323,270),(7,32,190),(8,38,207),(16,176,119),(17,53,324),(9,262,123),(10,296,167),(13,218,147),(18,29,138),(19,332,299),(20,0,143),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,20,19),(5,66,17),(14,69,67),(6,69,244),(12,277,144),(15,47,330),(11,3,91),(3,321,314),(4,185,180),(7,15,183),(8,195,54),(16,180,124),(17,54,327),(9,157,44),(10,182,56),(13,271,193),(18,203,305),(19,102,81),(20,0,144),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,7),(5,35,25),(14,92,107),(6,184,106),(12,176,47),(15,329,281),(11,292,55),(3,160,199),(4,269,312),(7,125,308),(8,173,29),(16,261,217),(17,36,312),(9,335,239),(10,135,31),(13,243,176),(18,7,142),(19,168,145),(20,0,145),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,6,1),(5,57,70),(14,144,186),(6,39,249),(12,281,163),(15,205,157),(11,304,76),(3,70,203),(4,206,13),(7,215,98),(8,294,178),(16,18,313),(17,7,293),(9,76,8),(10,313,248),(13,267,196),(18,330,145),(19,5,320),(20,0,146),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,14,5),(5,69,40),(14,191,63),(6,103,80),(12,63,259),(15,327,287),(11,254,50),(3,324,228),(4,186,117),(7,250,132),(8,9,219),(16,193,149),(17,57,12),(9,334,309),(10,263,241),(13,165,105),(18,15,184),(19,1,318),(20,0,147),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,20,19),(5,54,17),(14,100,189),(6,109,92),(12,162,56),(15,290,252),(11,280,80),(3,182,140),(4,294,247),(7,86,293),(8,94,295),(16,194,152),(17,59,16),(9,113,97),(10,32,15),(13,29,304),(18,104,262),(19,213,195),(20,0,148),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,14,5),(5,80,40),(14,40,156),(6,65,73),(12,139,39),(15,97,58),(11,296,121),(3,138,170),(4,304,332),(7,149,53),(8,228,133),(16,254,223),(17,115,90),(9,317,329),(10,143,156),(13,132,80),(18,53,231),(19,47,34),(20,0,149),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,7),(5,71,25),(14,48,168),(6,66,79),(12,113,9),(15,288,255),(11,95,246),(3,255,325),(4,258,310),(7,143,48),(8,179,75),(16,154,116),(17,237,198),(9,284,302),(10,103,120),(13,148,99),(18,111,285),(19,307,287),(20,0,150),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,15),(5,39,48),(14,175,101),(6,132,157),(12,156,67),(15,60,23),(11,100,260),(3,53,157),(4,227,328),(7,37,260),(8,236,148),(16,204,171),(17,60,32),(9,150,194),(10,18,51),(13,159,108),(18,269,127),(19,215,201),(20,0,151),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,17),(5,75,33),(14,103,56),(6,242,29),(12,157,80),(15,302,270),(11,73,258),(3,98,259),(4,62,253),(7,302,206),(8,287,203),(16,288,253),(17,42,3),(9,108,177),(10,89,152),(13,330,282),(18,178,33),(19,175,161),(20,0,152),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,15),(5,64,48),(14,114,70),(6,145,196),(12,126,34),(15,137,115),(11,299,151),(3,124,323),(4,142,8),(7,160,83),(8,107,10),(16,92,59),(17,162,138),(9,136,214),(10,315,39),(13,78,44),(18,237,103),(19,153,137),(20,0,153),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,11),(5,13,77),(14,155,139),(6,96,174),(12,261,181),(15,179,151),(11,85,285),(3,6,270),(4,5,289),(7,79,1),(8,113,25),(16,44,17),(17,17,320),(9,195,283),(10,265,21),(13,18,313),(18,165,34),(19,17,2),(20,0,154),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,11),(5,50,77),(14,188,192),(6,163,254),(12,120,41),(15,241,223),(11,118,331),(3,327,10),(4,82,102),(7,115,52),(8,244,183),(16,100,75),(17,167,148),(9,183,297),(10,301,76),(13,207,179),(18,64,292),(19,156,147),(20,0,155),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,15),(5,28,48),(14,1,16),(6,169,9),(12,38,280),(15,300,277),(11,37,257),(3,245,308),(4,325,46),(7,108,42),(8,144,74),(16,216,195),(17,65,48),(9,106,245),(10,223,9),(13,240,202),(18,189,72),(19,9,336),(20,0,156),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,7),(5,81,25),(14,20,50),(6,122,234),(12,256,189),(15,278,259),(11,235,139),(3,197,294),(4,277,42),(7,30,287),(8,256,192),(16,54,32),(17,22,326),(9,228,35),(10,254,57),(13,151,116),(18,317,233),(19,20,6),(20,0,157),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,6,1),(5,57,70),(14,144,186),(6,125,249),(12,17,265),(15,109,89),(11,53,291),(3,198,14),(4,331,136),(7,169,118),(8,272,221),(16,282,262),(17,125,108),(9,312,134),(10,323,149),(13,28,334),(18,134,36),(19,167,157),(20,0,158),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,10,3),(5,68,56),(14,87,171),(6,143,32),(12,244,199),(15,50,36),(11,48,311),(3,74,331),(4,209,131),(7,301,255),(8,85,37),(16,64,48),(17,28,5),(9,266,122),(10,243,102),(13,290,263),(18,158,77),(19,24,13),(20,0,159),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,17),(5,65,33),(14,91,177),(6,197,86),(12,232,185),(15,325,311),(11,237,164),(3,185,120),(4,127,55),(7,43,316),(8,130,84),(16,225,212),(17,66,55),(9,48,252),(10,87,294),(13,97,73),(18,181,108),(19,118,112),(20,0,160),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,11),(5,26,77),(14,121,19),(6,150,58),(12,116,77),(15,167,154),(11,231,170),(3,256,251),(4,31,21),(7,276,239),(8,185,149),(16,295,279),(17,130,114),(9,128,15),(10,77,307),(13,21,2),(18,35,310),(19,59,53),(20,0,161),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,8,13),(5,14,63),(14,131,29),(6,151,64),(12,76,37),(15,31,16),(11,26,300),(3,75,85),(4,317,329),(7,273,233),(8,134,97),(16,190,179),(17,254,236),(9,98,326),(10,41,270),(13,40,17),(18,94,37),(19,322,315),(20,0,162),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,20,19),(5,6,17),(14,142,42),(6,257,181),(12,42,15),(15,258,242),(11,62,2),(3,307,4),(4,148,172),(7,78,45),(8,210,182),(16,169,157),(17,328,321),(9,4,238),(10,72,314),(13,316,296),(18,146,83),(19,190,185),(20,0,163),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,2,21),(5,67,2),(14,51,173),(6,210,140),(12,131,104),(15,132,126),(11,32,313),(3,186,236),(4,298,12),(7,155,129),(8,194,167),(16,229,221),(17,70,61),(9,307,219),(10,304,215),(13,53,34),(18,251,219),(19,229,222),(20,0,164),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,15),(5,28,48),(14,78,16),(6,169,111),(12,2,280),(15,308,299),(11,21,319),(3,258,57),(4,190,319),(7,81,60),(8,254,229),(16,302,293),(17,133,121),(9,52,316),(10,299,228),(13,302,285),(18,128,80),(19,171,169),(20,0,165),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,2,21),(5,7,2),(14,196,146),(6,221,179),(12,92,69),(15,220,212),(11,233,204),(3,247,83),(4,212,36),(7,294,272),(8,56,33),(16,128,122),(17,177,170),(9,292,231),(10,256,204),(13,295,283),(18,229,202),(19,166,163),(20,0,166),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,17),(5,53,33),(14,122,83),(6,232,201),(12,125,114),(15,238,232),(11,183,159),(3,54,261),(4,229,110),(7,111,102),(8,19,5),(16,237,234),(17,73,68),(9,5,304),(10,290,247),(13,180,173),(18,79,63),(19,233,230),(20,0,167),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,10,3),(5,79,56),(14,61,52),(6,192,185),(12,98,95),(15,41,40),(11,201,196),(3,8,303),(4,237,197),(7,176,173),(8,159,155),(16,311,309),(17,136,135),(9,217,205),(10,48,40),(13,293,291),(18,32,23),(19,63,62),(20,0,168),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,14,5),(5,69,40),(14,66,63),(6,194,191),(12,55,52),(15,236,234),(11,324,323),(3,144,128),(4,184,174),(7,171,168),(8,112,111),(16,207,206),(17,259,258),(9,181,175),(10,10,8),(13,311,310),(18,85,81),(19,328,327),(20,0,169),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,11),(5,26,77),(14,121,19),(6,150,58),(12,202,77),(15,207,266),(11,157,138),(3,12,7),(4,66,59),(7,131,313),(8,120,282),(16,67,134),(17,164,234),(9,173,56),(10,121,2),(13,276,45),(18,70,10),(19,198,228),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,20,19),(5,18,17),(14,25,130),(6,47,220),(12,31,194),(15,274,4),(11,147,129),(3,296,304),(4,333,4),(7,158,24),(8,114,276),(16,95,162),(17,87,142),(9,45,268),(10,202,79),(13,185,280),(18,120,59),(19,210,249),(20,0,2),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [1193645, 1194275, 1194695, 1195535, 1207190, 1211705, 1217795, 1226090, 1229870, 1235540, 1236695, 1240055, 1250765, 1250975, 1252865, 1255595, 1260215, 1265045, 1270295, 1273340, 1279115, 1284365, 1288145, 1289195, 1391255, 1392095, 1392515, 1392725, 1393145, 1401965, 1402595, 1404065] [
  [(0,0,0),(0,0,1),(1,3,11),(2,10,3),(5,9,56),(14,30,143),(6,154,67),(12,6,170),(15,164,231),(11,188,163),(3,204,222),(4,163,181),(7,288,144),(8,190,51),(16,70,138),(17,165,238),(9,286,187),(10,236,125),(13,127,217),(18,164,106),(19,95,122),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,8,13),(5,3,63),(14,36,152),(6,99,24),(12,284,155),(15,88,147),(11,133,108),(3,216,242),(4,207,246),(7,213,84),(8,95,270),(16,142,209),(17,243,297),(9,129,29),(10,1,242),(13,10,100),(18,198,147),(19,248,281),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,14,5),(5,80,40),(14,40,156),(6,155,73),(12,272,141),(15,29,99),(11,310,290),(3,13,45),(4,126,155),(7,283,138),(8,139,313),(16,297,21),(17,279,10),(9,258,152),(10,198,90),(13,143,235),(18,224,172),(19,29,55),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,11),(5,72,77),(14,46,165),(6,3,189),(12,245,124),(15,257,314),(11,9,333),(3,238,290),(4,291,334),(7,87,268),(8,217,88),(16,270,330),(17,46,101),(9,160,65),(10,234,132),(13,94,186),(18,254,220),(19,220,255),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,9),(5,36,10),(14,31,7),(6,235,209),(12,16,201),(15,233,306),(11,137,152),(3,335,227),(4,29,274),(7,121,8),(8,27,231),(16,11,90),(17,106,176),(9,162,127),(10,96,59),(13,299,70),(18,209,195),(19,272,317),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,11),(5,72,77),(14,170,165),(6,84,78),(12,19,213),(15,148,225),(11,113,149),(3,40,21),(4,202,183),(7,73,278),(8,86,285),(16,113,192),(17,91,156),(9,118,111),(10,171,163),(13,121,228),(18,109,101),(19,217,260),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,14,5),(5,11,40),(14,12,35),(6,204,227),(12,127,26),(15,17,104),(11,126,172),(3,267,28),(4,144,234),(7,157,71),(8,211,123),(16,210,281),(17,69,143),(9,204,227),(10,3,27),(13,145,261),(18,93,110),(19,65,100),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,6,1),(5,8,70),(14,179,39),(6,15,68),(12,1,219),(15,113,192),(11,102,175),(3,68,279),(4,232,121),(7,26,263),(8,2,239),(16,31,120),(17,110,196),(9,241,313),(10,62,144),(13,225,32),(18,204,234),(19,282,330),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,17),(5,53,33),(14,3,83),(6,232,43),(12,172,114),(15,280,35),(11,93,185),(3,149,99),(4,133,92),(7,262,182),(8,64,303),(16,110,198),(17,178,271),(9,322,82),(10,55,160),(13,158,284),(18,61,112),(19,208,254),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,20,19),(5,76,17),(14,44,161),(6,33,136),(12,288,229),(15,213,297),(11,243,18),(3,254,306),(4,157,203),(7,299,226),(8,153,91),(16,38,133),(17,112,208),(9,275,66),(10,47,184),(13,50,170),(18,21,88),(19,283,335),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,20,19),(5,66,17),(14,157,67),(6,246,85),(12,112,40),(15,229,313),(11,88,202),(3,16,79),(4,10,72),(7,72,5),(8,189,131),(16,224,312),(17,76,157),(9,272,70),(10,316,108),(13,88,214),(18,84,160),(19,73,111),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,2,21),(5,31,2),(14,181,112),(6,148,6),(12,289,240),(15,123,215),(11,229,15),(3,301,93),(4,336,125),(7,238,178),(8,204,151),(16,139,228),(17,95,183),(9,236,49),(10,123,272),(13,198,11),(18,261,332),(19,227,278),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,15),(5,4,48),(14,55,45),(6,63,231),(12,248,203),(15,62,155),(11,264,86),(3,196,162),(4,15,313),(7,67,20),(8,164,126),(16,278,39),(17,235,325),(9,301,180),(10,328,212),(13,96,231),(18,166,263),(19,206,262),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,11),(5,1,77),(14,57,47),(6,224,128),(12,239,198),(15,34,128),(11,27,184),(3,97,55),(4,138,109),(7,247,204),(8,20,298),(16,200,290),(17,263,25),(9,22,237),(10,255,130),(13,163,315),(18,174,278),(19,267,321),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,20,19),(5,66,17),(14,69,67),(6,69,244),(12,173,144),(15,122,224),(11,193,13),(3,139,134),(4,266,263),(7,51,14),(8,55,13),(16,58,163),(17,116,222),(9,234,117),(10,250,137),(13,118,270),(18,274,47),(19,69,115),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,11),(5,37,77),(14,90,104),(6,28,208),(12,94,57),(15,103,202),(11,51,225),(3,88,122),(4,213,260),(7,291,258),(8,170,137),(16,238,1),(17,82,175),(9,10,253),(10,285,191),(13,39,182),(18,75,207),(19,78,123),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,11),(5,72,77),(14,129,165),(6,84,30),(12,238,213),(15,160,263),(11,79,263),(3,71,181),(4,288,68),(7,12,307),(8,305,280),(16,289,55),(17,242,4),(9,1,265),(10,318,244),(13,221,60),(18,318,129),(19,209,269),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,7),(5,23,25),(14,166,21),(6,46,12),(12,85,68),(15,203,305),(11,208,65),(3,274,145),(4,147,7),(7,237,220),(8,309,293),(16,247,14),(17,86,184),(9,50,3),(10,268,227),(13,166,331),(18,240,51),(19,79,133),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,17),(5,53,33),(14,3,83),(6,53,43),(12,204,200),(15,185,291),(11,177,56),(3,275,224),(4,265,208),(7,208,203),(8,42,35),(16,29,143),(17,301,85),(9,225,211),(10,69,50),(13,238,75),(18,193,337),(19,46,99),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,10,3),(5,21,56),(14,126,23),(6,116,115),(12,263,262),(15,286,66),(11,187,68),(3,73,72),(4,236,233),(7,105,104),(8,117,116),(16,80,197),(17,123,247),(9,90,89),(10,333,332),(13,249,86),(18,1,188),(19,296,25),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,10,3),(5,45,56),(14,65,197),(6,129,153),(12,220,233),(15,37,150),(11,47,288),(3,142,223),(4,151,256),(7,229,242),(8,278,289),(16,308,88),(17,249,30),(9,79,105),(10,288,321),(13,171,12),(18,309,171),(19,214,280),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,8,13),(5,73,63),(14,106,60),(6,141,188),(12,46,70),(15,14,131),(11,20,277),(3,143,317),(4,268,118),(7,201,218),(8,8,30),(16,91,211),(17,128,257),(9,251,310),(10,88,154),(13,242,91),(18,252,130),(19,187,244),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,7),(5,35,25),(14,140,107),(6,93,160),(12,227,257),(15,194,310),(11,14,283),(3,209,129),(4,167,84),(7,122,146),(8,70,103),(16,164,276),(17,199,317),(9,331,77),(10,82,172),(13,169,20),(18,131,325),(19,119,182),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,9),(5,24,10),(14,147,120),(6,94,168),(12,186,218),(15,57,174),(11,145,75),(3,19,262),(4,128,53),(7,116,141),(8,14,45),(16,42,177),(17,310,97),(9,299,46),(10,43,134),(13,184,41),(18,186,54),(19,51,105),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,6,1),(5,57,70),(14,98,186),(6,212,199),(12,167,62),(15,100,275),(11,297,219),(3,180,130),(4,279,224),(7,107,314),(8,15,224),(16,274,129),(17,141,323),(9,171,145),(10,229,213),(13,68,9),(18,215,28),(19,279,42),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,7),(5,47,25),(14,105,195),(6,54,48),(12,143,36),(15,316,169),(11,336,250),(3,90,48),(4,111,61),(7,224,117),(8,109,306),(16,250,109),(17,232,88),(9,75,58),(10,260,246),(13,14,286),(18,246,69),(19,158,242),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,2,21),(5,43,2),(14,109,199),(6,110,98),(12,136,25),(15,262,117),(11,191,106),(3,202,175),(4,20,321),(7,294,175),(8,147,33),(16,77,259),(17,273,118),(9,200,189),(10,111,97),(13,149,93),(18,275,97),(19,253,22),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,17),(5,41,33),(14,110,2),(6,10,1),(12,129,21),(15,235,91),(11,274,200),(3,106,76),(4,145,120),(7,156,57),(8,3,213),(16,317,182),(17,296,149),(9,259,249),(10,29,20),(13,213,161),(18,283,115),(19,316,71),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,9),(5,36,10),(14,113,7),(6,57,50),(12,118,5),(15,184,32),(11,136,45),(3,215,192),(4,60,39),(7,216,113),(8,49,262),(16,148,321),(17,9,193),(9,39,31),(10,225,220),(13,33,309),(18,303,139),(19,82,174),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,17),(5,29,33),(14,183,115),(6,134,165),(12,128,30),(15,33,226),(11,337,282),(3,80,191),(4,295,76),(7,241,147),(8,284,199),(16,86,273),(17,276,132),(9,233,271),(10,94,136),(13,287,229),(18,98,289),(19,259,31),(20,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,14,5),(5,22,40),(14,187,124),(6,75,114),(12,110,13),(15,284,138),(11,275,227),(3,91,213),(4,330,129),(7,171,85),(8,196,111),(16,159,3),(17,11,203),(9,81,120),(10,214,252),(13,162,110),(18,140,319),(19,84,180),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,2,21),(5,7,2),(14,196,146),(6,139,179),(12,48,270),(15,98,282),(11,256,216),(3,11,164),(4,194,19),(7,228,136),(8,187,96),(16,205,51),(17,161,35),(9,168,224),(10,13,66),(13,323,268),(18,222,66),(19,110,203),(20,0,34),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [1407215, 1410155, 1412045, 1422335, 1422965, 1425695, 1428320, 1433990, 1444595, 1449215, 1449425, 1451315, 1454045, 1454465, 1463495, 1466855, 1471790, 1475570, 1476305, 1482815, 1486595, 1487645, 1588970, 1589705, 1590545, 1590965, 1592435, 1602515, 1605665, 1608605, 1610495, 1614695] [
  [(0,0,0),(0,0,1),(1,2,11),(2,14,5),(5,59,40),(14,17,184),(6,147,198),(12,254,168),(15,11,211),(11,307,269),(3,81,277),(4,65,276),(7,209,128),(8,17,258),(16,208,60),(17,163,38),(9,67,135),(10,240,310),(13,38,325),(18,43,243),(19,218,329),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,15),(5,28,48),(14,38,16),(6,252,56),(12,152,82),(15,298,158),(11,261,238),(3,237,174),(4,139,63),(7,11,246),(8,310,233),(16,294,160),(17,147,8),(9,248,330),(10,206,281),(13,8,303),(18,208,68),(19,285,52),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,6,1),(5,8,70),(14,53,39),(6,97,178),(12,100,22),(15,54,250),(11,98,70),(3,284,229),(4,267,217),(7,126,56),(8,22,267),(16,168,19),(17,18,214),(9,114,218),(10,201,293),(13,306,257),(18,298,190),(19,87,184),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,10,3),(5,68,56),(14,133,171),(6,229,82),(12,54,4),(15,48,248),(11,281,289),(3,66,183),(4,28,150),(7,193,139),(8,259,198),(16,155,10),(17,105,306),(9,59,221),(10,221,25),(13,59,25),(18,177,76),(19,297,67),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,8,13),(5,62,63),(14,141,180),(6,180,36),(12,35,282),(15,295,163),(11,226,234),(3,82,205),(4,67,196),(7,130,82),(8,160,110),(16,218,85),(17,171,51),(9,246,63),(10,325,147),(13,253,220),(18,213,121),(19,116,212),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,14,5),(5,34,40),(14,160,10),(6,133,5),(12,252,193),(15,272,144),(11,90,110),(3,23,200),(4,17,191),(7,63,7),(8,271,222),(16,61,265),(17,126,1),(9,20,199),(10,17,203),(13,164,135),(18,2,265),(19,127,221),(20,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,2,21),(5,7,2),(14,71,146),(6,139,22),(12,12,270),(15,105,304),(11,240,268),(3,24,230),(4,71,305),(7,196,152),(8,291,247),(16,287,167),(17,250,111),(9,104,294),(10,91,280),(13,47,15),(18,159,74),(19,274,48),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,6,1),(5,32,70),(14,116,11),(6,202,108),(12,135,101),(15,27,237),(11,63,112),(3,148,132),(4,104,90),(7,235,191),(8,65,26),(16,227,106),(17,173,58),(9,62,280),(10,80,306),(13,245,222),(18,123,57),(19,15,114),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,20,19),(5,6,17),(14,94,42),(6,173,123),(12,234,212),(15,145,28),(11,54,141),(3,96,234),(4,225,45),(7,279,261),(8,249,230),(16,82,298),(17,134,23),(9,93,38),(10,330,269),(13,102,98),(18,335,307),(19,134,238),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,20,19),(5,42,17),(14,132,99),(6,233,206),(12,87,73),(15,214,102),(11,82,180),(3,86,310),(4,299,188),(7,3,311),(8,73,61),(16,131,8),(17,289,174),(9,85,53),(10,19,326),(13,312,307),(18,247,235),(19,271,54),(20,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,15),(5,39,48),(14,136,101),(6,132,100),(12,79,67),(15,187,72),(11,179,267),(3,300,201),(4,88,315),(7,185,177),(8,257,241),(16,33,256),(17,316,201),(9,142,110),(10,287,253),(13,52,48),(18,256,242),(19,334,101),(20,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,6,1),(5,20,70),(14,150,127),(6,238,218),(12,14,8),(15,269,156),(11,5,109),(3,15,271),(4,198,134),(7,310,305),(8,277,273),(16,241,130),(17,180,71),(9,17,333),(10,282,259),(13,6,4),(18,24,6),(19,128,232),(20,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,15),(5,74,48),(14,169,163),(6,193,187),(12,224,221),(15,251,135),(11,212,315),(3,287,260),(4,153,132),(7,227,223),(8,82,79),(16,89,310),(17,137,37),(9,133,124),(10,319,312),(13,237,234),(18,175,173),(19,136,243),(20,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,7),(5,71,25),(14,172,168),(6,245,241),(12,208,205),(15,198,86),(11,57,168),(3,87,69),(4,69,57),(7,298,296),(8,125,124),(16,243,137),(17,181,74),(9,260,255),(10,170,166),(13,58,56),(18,199,197),(19,235,23),(20,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,11),(5,61,77),(14,33,75),(6,211,247),(12,215,231),(15,15,245),(11,22,160),(3,161,289),(4,94,226),(7,179,188),(8,226,237),(16,99,318),(17,140,44),(9,178,223),(10,303,6),(13,54,62),(18,328,14),(19,140,251),(20,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,8,13),(5,27,63),(14,59,118),(6,113,167),(12,117,132),(15,247,140),(11,166,312),(3,121,309),(4,81,273),(7,39,66),(8,240,264),(16,6,239),(17,158,64),(9,131,207),(10,107,179),(13,160,172),(18,185,218),(19,303,85),(20,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,7),(5,60,25),(14,198,77),(6,23,88),(12,105,130),(15,110,2),(11,335,162),(3,273,212),(4,165,114),(7,47,77),(8,16,50),(16,258,166),(17,188,92),(9,220,306),(10,23,118),(13,129,144),(18,99,153),(19,32,141),(20,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,6,1),(5,20,70),(14,24,127),(6,238,60),(12,274,8),(15,276,182),(11,326,167),(3,27,29),(4,74,78),(7,281,315),(8,81,122),(16,323,233),(17,266,152),(9,296,72),(10,16,133),(13,63,74),(18,300,17),(19,291,77),(20,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,9),(5,12,10),(14,134,32),(6,137,225),(12,109,138),(15,13,254),(11,317,158),(3,326,5),(4,9,23),(7,309,27),(8,71,118),(16,13,251),(17,159,72),(9,176,287),(10,93,216),(13,305,324),(18,333,62),(19,310,91),(20,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,17),(5,29,33),(14,183,115),(6,45,165),(12,182,235),(15,168,78),(11,173,35),(3,18,141),(4,201,326),(7,145,187),(8,242,286),(16,267,185),(17,192,96),(9,33,192),(10,122,273),(13,119,152),(18,3,89),(19,246,40),(20,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,11),(5,72,77),(14,8,165),(6,3,138),(12,64,124),(15,6,253),(11,169,38),(3,100,263),(4,116,301),(7,70,119),(8,299,41),(16,2,246),(17,268,160),(9,112,289),(10,117,292),(13,57,76),(18,223,299),(19,183,306),(20,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,8,13),(5,62,63),(14,15,180),(6,4,146),(12,28,90),(15,209,118),(11,293,171),(3,221,101),(4,64,271),(7,68,114),(8,248,302),(16,231,141),(17,47,278),(9,84,263),(10,71,258),(13,66,95),(18,271,18),(19,106,223),(20,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,20,19),(5,18,17),(14,64,130),(6,219,13),(12,175,111),(15,173,142),(11,134,314),(3,104,299),(4,284,149),(7,21,254),(8,261,177),(16,104,69),(17,286,269),(9,80,141),(10,186,249),(13,43,157),(18,253,291),(19,331,148),(20,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,14,5),(5,11,40),(14,176,35),(6,119,177),(12,7,226),(15,246,221),(11,119,305),(3,63,264),(4,216,101),(7,50,286),(8,250,171),(16,127,97),(17,205,169),(9,290,23),(10,257,327),(13,279,69),(18,296,327),(19,10,162),(20,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,11),(5,1,77),(14,182,47),(6,224,26),(12,278,198),(15,133,114),(11,154,7),(3,293,194),(4,48,280),(7,164,93),(8,12,255),(16,107,73),(17,287,270),(9,201,273),(10,295,26),(13,215,16),(18,334,46),(19,207,39),(20,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,10,3),(5,79,56),(14,185,52),(6,18,74),(12,267,183),(15,84,55),(11,1,199),(3,89,330),(4,302,193),(7,229,148),(8,58,289),(16,255,230),(17,2,304),(9,318,61),(10,142,224),(13,37,153),(18,27,65),(19,326,138),(20,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,20,19),(5,66,17),(14,194,67),(6,69,142),(12,216,144),(15,228,201),(11,316,181),(3,9,257),(4,160,97),(7,290,205),(8,43,279),(16,307,275),(17,154,129),(9,69,155),(10,291,35),(13,183,314),(18,107,156),(19,21,170),(20,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,10,3),(5,45,56),(14,65,197),(6,41,153),(12,184,137),(15,243,227),(11,71,303),(3,214,316),(4,135,240),(7,167,112),(8,101,34),(16,40,22),(17,230,209),(9,288,92),(10,44,199),(13,192,3),(18,301,39),(19,176,337),(20,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,9),(5,12,10),(14,88,32),(6,49,175),(12,93,33),(15,165,149),(11,132,31),(3,282,105),(4,1,152),(7,153,103),(8,253,197),(16,46,28),(17,231,213),(9,196,12),(10,264,92),(13,236,55),(18,141,225),(19,286,108),(20,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,20,19),(5,66,17),(14,111,67),(6,159,34),(12,287,242),(15,121,106),(11,77,330),(3,135,328),(4,89,281),(7,271,212),(8,227,180),(16,145,126),(17,210,189),(9,27,216),(10,233,61),(13,211,31),(18,290,44),(19,18,173),(20,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,14,5),(5,46,40),(14,128,93),(6,7,152),(12,228,180),(15,206,190),(11,242,165),(3,169,64),(4,200,98),(7,75,23),(8,260,208),(16,4,319),(17,79,63),(9,242,87),(10,226,70),(13,178,327),(18,56,154),(19,151,308),(20,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,8,13),(5,3,63),(14,162,152),(6,17,183),(12,99,51),(15,322,309),(11,94,19),(3,36,336),(4,24,320),(7,49,10),(8,39,315),(16,235,222),(17,186,172),(9,102,319),(10,60,279),(13,232,61),(18,279,48),(19,186,16),(20,0,66),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [1621415, 1622990, 1628345, 1629395, 1632440, 1633595, 1636955, 1652915, 1657115, 1659215, 1661945, 1665305, 1668035, 1676015, 1677485, 1679690, 1681265, 1685045, 1686095, 1787420, 1790045, 1794245, 1798445, 1799495, 1802540, 1803695, 1804115, 1819235, 1819865, 1821440, 1825220, 1826795] [
  [(0,0,0),(0,0,1),(1,7,11),(2,16,17),(5,16,33),(14,9,27),(6,77,14),(12,169,147),(15,120,111),(11,39,327),(3,283,30),(4,3,83),(7,80,54),(8,72,44),(16,62,49),(17,239,226),(9,24,276),(10,14,266),(13,133,292),(18,294,82),(19,181,12),(20,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,9),(5,0,10),(14,119,154),(6,81,27),(12,273,253),(15,81,71),(11,64,24),(3,155,246),(4,112,205),(7,222,197),(8,152,132),(16,63,52),(17,241,228),(9,143,68),(10,128,46),(13,332,142),(18,45,179),(19,72,226),(20,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,17),(5,29,33),(14,58,115),(6,45,8),(12,251,235),(15,216,210),(11,83,60),(3,109,285),(4,119,307),(7,300,282),(8,281,269),(16,140,132),(17,298,295),(9,7,300),(10,237,190),(13,101,260),(18,322,143),(19,219,60),(20,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,20,19),(5,18,17),(14,64,130),(6,47,13),(12,210,194),(15,80,76),(11,218,194),(3,225,114),(4,70,275),(7,295,277),(8,232,220),(16,25,15),(17,87,80),(9,315,268),(10,202,153),(13,114,280),(18,49,201),(19,155,323),(20,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,14,5),(5,69,40),(14,191,63),(6,103,80),(12,266,259),(15,181,177),(11,221,206),(3,22,266),(4,41,303),(7,174,165),(8,292,283),(16,74,68),(17,245,240),(9,191,156),(10,116,86),(13,123,294),(18,216,25),(19,74,231),(20,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,14,5),(5,59,40),(14,96,184),(6,52,40),(12,81,72),(15,200,197),(11,58,44),(3,110,44),(4,230,159),(7,270,266),(8,11,4),(16,249,248),(17,194,191),(9,186,161),(10,33,12),(13,181,13),(18,270,91),(19,192,33),(20,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,7),(5,23,25),(14,123,21),(6,217,216),(12,269,268),(15,96,95),(11,205,203),(3,65,60),(4,218,211),(7,125,123),(8,31,29),(16,174,173),(17,218,217),(9,139,138),(10,189,185),(13,300,122),(18,117,281),(19,30,188),(20,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,11),(5,26,77),(14,41,19),(6,150,215),(12,44,77),(15,8,19),(11,213,255),(3,286,211),(4,6,272),(7,231,265),(8,32,60),(16,94,108),(17,253,262),(9,41,126),(10,205,283),(13,258,106),(18,284,167),(19,300,139),(20,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,20,19),(5,66,17),(14,69,67),(6,159,244),(12,206,242),(15,130,141),(11,49,116),(3,159,153),(4,158,156),(7,207,245),(8,138,176),(16,316,325),(17,34,43),(9,250,19),(10,34,151),(13,328,174),(18,176,58),(19,8,179),(20,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,6,1),(5,44,70),(14,85,95),(6,166,256),(12,142,174),(15,196,208),(11,309,40),(3,95,125),(4,73,108),(7,195,240),(8,24,63),(16,102,115),(17,256,267),(9,184,303),(10,300,78),(13,23,200),(18,282,182),(19,193,38),(20,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,15),(5,15,48),(14,108,135),(6,117,222),(12,49,102),(15,170,189),(11,174,247),(3,42,116),(4,26,103),(7,124,162),(8,145,186),(16,277,296),(17,204,220),(9,295,91),(10,331,131),(13,254,109),(18,90,321),(19,194,44),(20,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,17),(5,65,33),(14,138,177),(6,21,144),(12,243,286),(15,67,85),(11,318,67),(3,3,136),(4,14,146),(7,302,34),(8,156,203),(16,202,215),(17,227,252),(9,261,78),(10,139,297),(13,51,223),(18,267,187),(19,36,200),(20,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,9),(5,36,10),(14,159,7),(6,235,104),(12,153,201),(15,44,63),(11,189,272),(3,269,123),(4,308,140),(7,214,275),(8,268,1),(16,35,56),(17,179,202),(9,34,215),(10,178,4),(13,281,139),(18,73,324),(19,43,205),(20,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,11),(5,37,77),(14,13,104),(6,200,102),(12,188,260),(15,3,26),(11,16,143),(3,218,195),(4,33,335),(7,115,181),(8,119,183),(16,329,24),(17,39,56),(9,323,209),(10,7,231),(13,259,125),(18,170,100),(19,14,189),(20,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,14,5),(5,22,40),(14,22,124),(6,255,170),(12,146,211),(15,143,171),(11,334,128),(3,150,146),(4,244,239),(7,166,243),(8,104,174),(16,43,72),(17,182,212),(9,74,298),(10,161,42),(13,83,289),(18,239,192),(19,45,211),(20,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,7),(5,81,25),(14,145,50),(6,207,131),(12,225,290),(15,24,52),(11,301,101),(3,25,62),(4,43,75),(7,257,16),(8,83,154),(16,121,147),(17,260,275),(9,36,270),(10,38,277),(13,146,27),(18,16,306),(19,88,266),(20,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,2,21),(5,67,2),(14,51,173),(6,210,140),(12,24,104),(15,319,10),(11,325,135),(3,219,281),(4,137,199),(7,94,161),(8,158,234),(16,123,150),(17,261,277),(9,154,64),(10,155,53),(13,7,204),(18,105,60),(19,313,159),(20,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,15),(5,28,48),(14,78,16),(6,169,111),(12,195,280),(15,159,193),(11,320,140),(3,302,102),(4,52,170),(7,9,95),(8,214,296),(16,196,219),(17,318,19),(9,240,169),(10,146,68),(13,256,134),(18,302,273),(19,241,93),(20,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,17),(5,16,33),(14,84,27),(6,172,120),(12,165,250),(15,22,56),(11,114,259),(3,113,231),(4,337,141),(7,4,91),(8,165,246),(16,81,111),(17,98,124),(9,213,137),(10,106,37),(13,275,154),(18,22,323),(19,172,26),(20,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,6,1),(5,57,70),(14,144,186),(6,125,249),(12,17,265),(15,323,89),(11,276,69),(3,312,127),(4,222,30),(7,281,217),(8,175,122),(16,282,36),(17,24,108),(9,208,21),(10,219,30),(13,239,209),(18,4,258),(19,56,263),(20,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,17),(5,29,33),(14,58,115),(6,134,8),(12,86,30),(15,152,244),(11,103,232),(3,313,165),(4,278,130),(7,110,61),(8,193,146),(16,183,266),(17,127,224),(9,285,121),(10,284,124),(13,111,90),(18,161,67),(19,196,83),(20,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,10,3),(5,68,56),(14,87,171),(6,143,32),(12,244,199),(15,268,36),(11,270,89),(3,177,107),(4,100,18),(7,89,44),(8,288,251),(16,64,172),(17,251,5),(9,149,13),(10,126,324),(13,177,156),(18,38,304),(19,236,117),(20,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,11),(5,26,77),(14,121,19),(6,150,58),(12,116,77),(15,59,154),(11,125,279),(3,49,43),(4,259,255),(7,70,31),(8,77,41),(16,295,53),(17,29,114),(9,18,244),(10,311,200),(13,230,212),(18,257,212),(19,277,165),(20,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,8,13),(5,14,63),(14,131,29),(6,151,64),(12,76,37),(15,256,16),(11,244,72),(3,178,187),(4,210,220),(7,68,25),(8,18,302),(16,190,280),(17,131,236),(9,324,222),(10,267,164),(13,248,226),(18,311,260),(19,199,90),(20,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,2,21),(5,67,2),(14,51,173),(6,210,140),(12,131,104),(15,21,126),(11,251,92),(3,291,26),(4,177,250),(7,267,234),(8,92,59),(16,229,324),(17,283,61),(9,198,99),(10,196,95),(13,262,244),(18,149,95),(19,121,11),(20,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,2,21),(5,55,2),(14,164,81),(6,162,91),(12,236,207),(15,42,139),(11,96,265),(3,51,131),(4,32,115),(7,38,13),(8,129,99),(16,76,186),(17,255,15),(9,197,101),(10,114,24),(13,319,308),(18,210,168),(19,240,126),(20,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,8,13),(5,51,63),(14,167,86),(6,213,149),(12,222,191),(15,317,92),(11,273,124),(3,166,243),(4,283,34),(7,101,76),(8,169,143),(16,232,327),(17,284,62),(9,311,229),(10,302,222),(13,117,104),(18,230,191),(19,19,225),(20,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,11),(5,61,77),(14,73,75),(6,37,38),(12,27,29),(15,12,127),(11,248,144),(3,154,156),(4,251,252),(7,87,88),(8,87,88),(16,188,291),(17,229,6),(9,305,308),(10,274,275),(13,137,138),(18,12,13),(19,86,312),(20,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,2,21),(5,55,2),(14,79,81),(6,248,250),(12,10,11),(15,267,46),(11,198,81),(3,168,179),(4,285,300),(7,19,22),(8,300,301),(16,244,20),(17,292,77),(9,146,153),(10,45,49),(13,19,22),(18,52,55),(19,237,131),(20,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,8,13),(5,38,63),(14,193,4),(6,251,2),(12,119,122),(15,230,5),(11,223,117),(3,34,78),(4,49,93),(7,163,170),(8,62,66),(16,245,23),(17,294,78),(9,267,281),(10,165,181),(13,199,201),(18,144,148),(19,132,28),(20,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,7),(5,81,25),(14,20,50),(6,207,234),(12,283,290),(15,73,188),(11,217,123),(3,117,208),(4,290,56),(7,92,100),(8,128,136),(16,314,103),(17,40,145),(9,14,47),(10,157,194),(13,120,128),(18,329,8),(19,66,290),(20,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,2,21),(5,67,2),(14,137,173),(6,210,243),(12,91,104),(15,30,146),(11,236,150),(3,315,115),(4,54,178),(7,236,253),(8,200,212),(16,315,105),(17,41,146),(9,130,182),(10,262,309),(13,321,329),(18,78,102),(19,288,178),(20,0,98),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_4 : checkRows orbitTable [1836665, 1846115, 1851365, 1853570, 1855565, 1860815, 1863755, 1865645, 1868690, 1872470, 1873205, 1878140, 1879715, 1882655, 1884545, 1986605, 1987445, 1987865, 1988495, 1992695, 1997315, 1999415, 2002145, 2002565, 2007395, 2011595, 2017685, 2018315, 2019890, 2021045, 2030495, 2049395] [
  [(0,0,0),(0,0,1),(1,0,11),(2,0,9),(5,49,10),(14,5,89),(6,25,95),(12,61,97),(15,82,204),(11,239,186),(3,295,248),(4,245,189),(7,252,284),(8,69,108),(16,158,269),(17,81,200),(9,293,55),(10,98,207),(13,255,277),(18,272,313),(19,61,289),(20,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,14,5),(5,34,40),(14,72,10),(6,42,161),(12,50,108),(15,183,307),(11,52,28),(3,172,276),(4,166,287),(7,198,251),(8,218,266),(16,165,286),(17,84,211),(9,332,140),(10,81,238),(13,67,87),(18,96,180),(19,64,293),(20,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,15),(5,64,48),(14,114,70),(6,51,196),(12,179,237),(15,161,294),(11,29,12),(3,173,35),(4,286,143),(7,172,230),(8,265,316),(16,272,71),(17,300,102),(9,165,6),(10,232,63),(13,136,168),(18,41,135),(19,35,257),(20,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,17),(5,41,33),(14,28,2),(6,10,156),(12,264,21),(15,45,176),(11,329,322),(3,52,278),(4,95,324),(7,262,6),(8,243,303),(16,5,146),(17,49,166),(9,125,321),(10,110,305),(13,197,227),(18,163,248),(19,75,309),(20,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,6,1),(5,20,70),(14,150,127),(6,59,218),(12,43,115),(15,283,87),(11,209,210),(3,38,298),(4,106,40),(7,151,211),(8,48,121),(16,175,305),(17,89,219),(9,30,235),(10,64,271),(13,194,224),(18,259,26),(19,68,298),(20,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,11),(5,50,77),(14,188,192),(6,71,254),(12,171,246),(15,265,74),(11,178,197),(3,39,56),(4,215,243),(7,127,192),(8,98,172),(16,284,87),(17,303,109),(9,210,94),(10,218,105),(13,278,320),(18,211,315),(19,37,265),(20,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,2,21),(5,19,2),(14,6,26),(6,186,118),(12,84,151),(15,222,18),(11,142,161),(3,206,272),(4,297,25),(7,238,2),(8,67,151),(16,37,189),(17,280,94),(9,42,291),(10,176,73),(13,247,297),(18,20,152),(19,92,333),(20,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,7),(5,81,25),(14,20,50),(6,31,234),(12,20,103),(15,303,116),(11,298,332),(3,240,20),(4,77,175),(7,41,120),(8,105,184),(16,242,45),(17,150,290),(9,256,179),(10,173,85),(13,205,251),(18,133,249),(19,216,129),(20,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,15),(5,52,48),(14,148,190),(6,89,44),(12,71,150),(15,79,219),(11,302,6),(3,41,184),(4,51,192),(7,244,18),(8,168,252),(16,292,101),(17,308,113),(9,119,60),(10,83,22),(13,216,265),(18,286,86),(19,149,50),(20,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,9),(5,12,10),(14,174,32),(6,49,19),(12,249,33),(15,249,61),(11,294,11),(3,119,337),(4,292,164),(7,159,259),(8,223,314),(16,27,181),(17,52,187),(9,212,164),(10,75,36),(13,141,190),(18,155,295),(19,80,324),(20,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,17),(5,5,33),(14,74,149),(6,205,182),(12,74,160),(15,318,129),(11,284,4),(3,84,297),(4,228,122),(7,186,289),(8,215,307),(16,47,203),(17,282,100),(9,83,43),(10,158,119),(13,64,103),(18,194,331),(19,96,3),(20,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,11),(5,37,77),(14,13,104),(6,112,102),(12,60,158),(15,178,321),(11,122,192),(3,226,207),(4,314,293),(7,189,306),(8,308,102),(16,301,117),(17,313,119),(9,159,147),(10,67,58),(13,36,81),(18,119,280),(19,152,58),(20,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,10,3),(5,21,56),(14,126,23),(6,116,115),(12,159,262),(15,136,285),(11,146,222),(3,112,111),(4,87,85),(7,36,133),(8,68,181),(16,304,118),(17,314,122),(9,278,277),(10,188,187),(13,210,272),(18,205,30),(19,41,276),(20,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,8,13),(5,73,63),(14,151,60),(6,226,239),(12,65,166),(15,93,239),(11,105,190),(3,268,332),(4,154,204),(7,140,256),(8,46,157),(16,57,213),(17,288,107),(9,115,132),(10,140,159),(13,188,246),(18,9,200),(19,98,7),(20,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,2,21),(5,55,2),(14,164,81),(6,70,91),(12,3,121),(15,175,324),(11,262,17),(3,322,67),(4,282,22),(7,264,65),(8,76,191),(16,260,79),(17,155,309),(9,328,16),(10,138,169),(13,155,206),(18,125,297),(19,224,143),(20,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,8,13),(5,3,63),(14,117,152),(6,190,127),(12,279,258),(15,218,101),(11,84,156),(3,152,232),(4,96,187),(7,249,219),(8,78,53),(16,161,30),(17,322,206),(9,206,116),(10,320,239),(13,46,187),(18,151,276),(19,130,70),(20,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,20,19),(5,76,17),(14,125,161),(6,33,236),(12,255,229),(15,112,320),(11,127,195),(3,58,167),(4,264,35),(7,59,35),(8,163,141),(16,136,7),(17,83,291),(9,100,26),(10,11,276),(13,318,131),(18,196,314),(19,4,273),(20,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,11),(5,72,77),(14,129,165),(6,84,30),(12,238,213),(15,53,263),(11,306,41),(3,176,288),(4,173,296),(7,115,97),(8,202,183),(16,289,178),(17,117,4),(9,226,148),(10,210,129),(13,115,273),(18,221,336),(19,104,49),(20,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,2,21),(5,67,2),(14,137,173),(6,35,243),(12,217,190),(15,301,186),(11,245,321),(3,188,319),(4,214,2),(7,55,28),(8,115,90),(16,16,236),(17,190,75),(9,71,2),(10,317,245),(13,335,150),(18,241,42),(19,261,197),(20,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,7),(5,23,25),(14,166,21),(6,46,12),(12,85,68),(15,94,305),(11,97,182),(3,59,244),(4,38,238),(7,30,17),(8,205,192),(16,247,135),(17,299,184),(9,274,230),(10,162,112),(13,65,208),(18,137,277),(19,301,239),(20,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,18,7),(5,60,25),(14,198,77),(6,107,88),(12,230,223),(15,153,43),(11,130,224),(3,46,318),(4,113,47),(7,74,69),(8,28,23),(16,299,191),(17,120,14),(9,264,247),(10,195,174),(13,252,85),(18,40,206),(19,107,57),(20,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,11),(5,37,77),(14,13,104),(6,112,102),(12,161,158),(15,217,107),(11,42,153),(3,311,280),(4,16,327),(7,64,58),(8,238,235),(16,78,300),(17,20,244),(9,202,193),(10,109,101),(13,288,113),(18,157,308),(19,294,234),(20,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,10,3),(5,9,56),(14,30,143),(6,62,67),(12,75,78),(15,195,83),(11,241,25),(3,249,265),(4,309,322),(7,301,303),(8,36,37),(16,252,151),(17,302,195),(9,314,320),(10,145,150),(13,189,35),(18,293,136),(19,305,245),(20,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,17),(5,5,33),(14,34,149),(6,121,124),(12,58,59),(15,134,25),(11,99,215),(3,47,77),(4,221,254),(7,43,46),(8,80,84),(16,83,306),(17,21,248),(9,96,103),(10,329,334),(13,5,167),(18,312,162),(19,76,27),(20,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,8,13),(5,38,63),(14,68,4),(6,72,101),(12,197,209),(15,172,70),(11,220,10),(3,250,32),(4,86,182),(7,273,285),(8,89,97),(16,34,264),(17,197,93),(9,144,188),(10,286,322),(13,266,107),(18,236,87),(19,268,204),(20,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,2,21),(5,78,2),(14,102,54),(6,83,135),(12,66,88),(15,292,191),(11,61,207),(3,133,292),(4,248,80),(7,248,269),(8,188,201),(16,263,170),(17,307,207),(9,11,73),(10,127,193),(13,1,175),(18,132,316),(19,311,252),(20,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,15),(5,15,48),(14,153,135),(6,203,16),(12,164,187),(15,166,68),(11,66,230),(3,33,305),(4,176,124),(7,29,62),(8,311,21),(16,26,257),(17,281,185),(9,88,190),(10,308,54),(13,24,195),(18,116,320),(19,150,97),(20,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,10,3),(5,9,56),(14,158,143),(6,154,228),(12,145,170),(15,90,315),(11,8,176),(3,50,2),(4,223,169),(7,280,312),(8,216,245),(16,96,320),(17,31,264),(9,269,32),(10,74,183),(13,219,77),(18,150,19),(19,302,250),(20,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,17),(5,75,33),(14,62,56),(6,158,237),(12,247,276),(15,49,279),(11,36,211),(3,233,217),(4,318,306),(7,111,142),(8,290,5),(16,98,322),(17,33,265),(9,57,158),(10,197,298),(13,84,264),(18,232,118),(19,191,146),(20,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,17),(5,65,33),(14,178,177),(6,105,195),(12,53,96),(15,65,296),(11,214,46),(3,333,329),(4,168,162),(7,194,232),(8,7,47),(16,271,184),(17,311,215),(9,54,163),(10,115,230),(13,130,326),(18,288,183),(19,314,256),(20,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,8,13),(5,51,63),(14,43,86),(6,126,253),(12,45,106),(15,162,77),(11,30,228),(3,189,17),(4,107,262),(7,150,200),(8,162,209),(16,283,199),(17,315,223),(9,86,257),(10,99,261),(13,269,126),(18,124,31),(19,319,264),(20,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,14,5),(5,22,40),(14,187,124),(6,171,114),(12,32,123),(15,39,289),(11,328,252),(3,252,61),(4,311,105),(7,63,137),(8,142,222),(16,303,220),(17,319,246),(9,167,95),(10,65,335),(13,203,89),(18,114,71),(19,325,275),(20,0,130),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_5 : checkRows orbitTable [2052020, 2054015, 2062205, 2064095, 2064935, 2070920, 2076590, 2081105, 2082995] [
  [(0,0,0),(0,0,1),(1,5,11),(2,2,21),(5,78,2),(14,102,54),(6,176,135),(12,107,177),(15,199,119),(11,148,74),(3,253,108),(4,27,195),(7,196,297),(8,161,247),(16,201,114),(17,99,27),(9,254,203),(10,141,84),(13,82,301),(18,245,227),(19,135,94),(20,0,131),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,14,5),(5,59,40),(14,17,184),(6,230,198),(12,178,271),(15,108,20),(11,23,295),(3,235,126),(4,44,257),(7,99,184),(8,275,57),(16,9,268),(17,144,67),(9,151,107),(10,100,52),(13,79,298),(18,11,326),(19,125,89),(20,0,132),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,10,3),(5,58,56),(14,76,80),(6,87,90),(12,214,18),(15,38,293),(11,286,249),(3,92,103),(4,235,249),(7,180,292),(8,297,93),(16,226,156),(17,13,272),(9,166,172),(10,209,211),(13,124,26),(18,122,126),(19,154,113),(20,0,133),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,4,11),(5,37,77),(14,90,104),(6,200,208),(12,154,260),(15,124,51),(11,120,87),(3,137,171),(4,11,58),(7,304,96),(8,6,127),(16,93,12),(17,216,139),(9,37,51),(10,208,217),(13,92,322),(18,226,228),(19,284,247),(20,0,134),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,17),(5,29,33),(14,97,115),(6,45,55),(12,133,235),(15,9,271),(11,155,131),(3,37,94),(4,179,241),(7,106,210),(8,100,206),(16,66,326),(17,298,233),(9,279,300),(10,237,251),(13,49,260),(18,255,268),(19,164,120),(20,0,135),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,8,13),(5,51,63),(14,43,86),(6,213,253),(12,89,191),(15,69,1),(11,115,107),(3,334,151),(4,231,50),(7,109,225),(8,140,263),(16,214,144),(17,104,45),(9,327,40),(10,113,168),(13,30,250),(18,238,264),(19,142,103),(20,0,136),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,12,15),(5,74,48),(14,82,163),(6,20,76),(12,192,23),(15,328,261),(11,266,278),(3,118,31),(4,261,161),(7,135,274),(8,225,40),(16,153,84),(17,50,305),(9,282,25),(10,104,192),(13,233,140),(18,214,244),(19,202,177),(20,0,137),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,16,17),(5,29,33),(14,18,115),(6,134,214),(12,196,30),(15,240,180),(11,253,271),(3,158,147),(4,99,91),(7,90,221),(8,274,106),(16,240,187),(17,26,285),(9,243,9),(10,177,278),(13,72,317),(18,113,169),(19,160,124),(20,0,138),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,10,3),(5,9,56),(14,30,143),(6,240,67),(12,140,275),(15,326,264),(11,78,111),(3,193,210),(4,219,242),(7,199,33),(8,304,135),(16,112,41),(17,221,153),(9,109,232),(10,175,289),(13,42,274),(18,217,266),(19,292,258),(20,0,139),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (forall_append (checkRows_sound orbitTable_ok rowChunk_4) (checkRows_sound orbitTable_ok rowChunk_5)))))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 :=
  A249609OrbitProof.all_rows
