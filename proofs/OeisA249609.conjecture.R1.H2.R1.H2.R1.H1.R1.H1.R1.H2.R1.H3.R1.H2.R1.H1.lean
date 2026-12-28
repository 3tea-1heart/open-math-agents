import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Tactic

/- Binary long-division shared-orbit parity certificate for column 22 (128 rows, 21 orbits). -/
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
private def orb1 : Orbit := (3556553, 513782, [
  (360,3423689,1), (479,2945577,1), (720,2777043,1), (1080,2130397,1), (1440,1483751,1), (1800,837105,0), 
  (2160,190459,1), (2520,3100366,1), (2880,2453720,0), (3240,1807074,1), (3600,1160428,0), (3960,513782,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 7962538466, [
  (1199,9360002593,1), (7560,1546193531,0), (8759,1110416248,0), (15120,5212676351,0), (16319,2943657658,1), (22680,8879159171,1), 
  (23879,4776899068,1), (30240,2462814236,1), (31439,6610140478,0), (37800,6129297056,1), (38999,8443381888,1), (45360,9795779876,0), 
  (46559,193795543,1), (52920,3379434941,1), (54119,2027036953,0), (60480,7045917761,1), (61679,3860278363,0), (68040,629572826,0), 
  (69239,5693519773,1), (75600,4296055646,0), (76799,7526761183,0), (83160,7962538466,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 280390324831, [
  (299819,238629064328,0), (863100,349482511456,0), (866819,316396658078,0), (1036919,196012422953,1), (1134000,232174416706,0), (1190700,32156165581,1), 
  (1701000,28423321081,1), (1900019,170677469078,0), (2097900,65440695706,1), (2891700,139475444956,0), (3021419,108912717953,0), (3131100,253050695206,0), 
  (3458700,295010632456,0), (3588419,186680311703,0), (3698100,49299599581,0), (3884519,83577764078,0), (4265100,204834787081,1), (5159700,43043628706,0), 
  (5302019,277996748453,0), (5402819,219964841828,0), (5443200,120811222456,0), (5799719,58830387578,0), (5869019,355764342203,1), (6010200,276346409956,0), 
  (6533100,108402970831,0), (6804000,350381159206,1), (6820319,55097543078,1), (7784219,331016965703,0), (7853519,268664637203,1), (7954319,210632730578,1), 
  (8124419,90248495453,1), (8234100,215722250206,0), (8278200,179914593706,0), (8804819,327284121203,0), (8845200,335449781206,0), (9371819,45765431828,1), 
  (9938819,123533025578,0), (9979200,287233873081,0), (10035900,87215621956,1), (10959419,119800181078,1), (11526419,197567774828,1), (11680200,35266869331,1), 
  (12093419,275335368578,0), (12486600,304377307081,1), (12814200,346337244331,1), (13053600,100626211456,0), (13057319,191968508078,1), (13324500,342604399831,0), 
  (13381200,142586148706,0), (13510919,110468069828,0), (13737719,69717850703,0), (13907819,308619898703,1), (14187600,52410303331,0), (15495419,23368364828,1), 
  (15649200,46154332456,0), (15892319,221520193703,0), (15989400,283189958206,0), (16075019,318435897203,0), (16216200,201689519956,0), (16289219,60385739453,1), 
  (16556400,79438862581,1), (16856219,138153333203,1), (16925519,75801004703,1), (17196419,256671146078,0), (17423219,215920926953,1), (17479919,295554942953,1), 
  (17860500,149740767331,1), (17876819,134420488703,0), (17990219,293688520703,0), (18059519,231336192203,1), (18257400,186758141956,1), (18723600,218832953956,1), 
  (18767700,183025297456,0), (18994500,101524859206,1), (19180919,169571441078,1), (19958400,294077421331,1), (19974719,206588815703,1), (20991600,122401137706,1), 
  (21092400,245861513206,0), (21165419,82471736078,1), (21558600,277936325206,1), (21602700,242128668706,0), (21659400,42110417581,0), (21829500,160628230456,0), 
  (22028519,57136782203,1), (22125600,74185229581,0), (22169700,38377573081,0), (22226400,197645605081,0), (22809719,236140501328,0), (22979819,115756266203,0), 
  (23149919,354658314203,0), (23162519,212671969703,1), (23446019,251555766578,1), (23546819,193523859953,0), (23870700,145696852456,1), (23943719,32389405703,1), 
  (24013019,329323360328,1), (24113819,271291453703,0), (24393600,337039696456,1), (24664500,219731601706,0), (25004700,97480944331,1), (25231500,15980506081,1), 
  (25531319,106424154953,1), (25911900,130765474456,0), (25928219,304575983828,0), (25997519,242223655328,0), (26138700,49265036206,1), (26705700,204800223706,1), 
  (27512100,114624378331,1), (27839700,156584315581,1), (27982019,155123950328,1), (28079100,270159565831,1), (28179900,34333658206,0), (28746900,189868845706,0), 
  (29116019,310659137828,0), (29540700,263903594956,1), (29683019,29140448453,1), (29780100,18192562081,0), (29880900,141652937581,0), (29897219,130376573828,1), 
  (29966519,68024245328,1), (30107700,60152499331,0), (30618000,56419654831,0), (30804419,326661980453,0), (30914100,329262937081,1), (31014900,93437029456,1), 
  (31185000,211954842331,1), (31484819,204411323078,1), (31667519,301327026578,1), (32048100,281047028956,0), (32148900,45221121331,1), (32618819,660227453,1), 
  (33226200,197023464331,1), (33639419,356213666078,1), (34206419,74694976703,1), (34603319,272846805578,0), (34883100,340150400206,1), (34927200,304342743706,0), 
  (34983900,104324492581,0), (35069519,49360022828,1), (35170319,350614399328,1), (35340419,230230164203,1), (35550900,259859680081,0), (35567219,189479945078,1), 
  (36017100,291934492081,0), (36020819,107979506828,0), (36061200,256126835581,0), (36117900,56108584456,1), (36757919,65362865453,0), (36855000,330161584831,0), 
  (37195200,207910927456,1), (37324919,143130459203,1), (37551719,102380240078,1), (37621019,40027911578,0), (37721819,341282288078,1), (38572319,98647395578,1), 
  (38742419,337549443578,0), (39135600,69519173956,1), (39309419,56030754203,1), (39463200,111479111206,0), (39605519,312214489703,1), (39706319,254182583078,0), 
  (39803400,348514736956,1), (40103219,93048128828,1), (40597200,63263203081,0), (40670219,170815722578,1), (40726919,250449738578,0), (40739519,108463394078,1), 
  (40836600,176838453331,0), (41164200,218798390581,1), (41504400,96547733206,1), (41690819,167082878078,1), (41860919,46698642953,1), (41970600,128622545206,0), 
  (42157019,302882378453,1), (43278419,241117627328,1), (43375500,322384825456,1), (43845419,318885221078,1), (43999200,277901761831,1), (44509500,274168917331,1), 
  (44809319,235518360578,1), (44906400,311186291956,1), (45092819,274402157453,1), (45262919,154017922328,1), (45416700,307453447456,0), (45473400,107435196331,1), 
  (45643500,225953009206,0), (46056719,191035296953,1), (46550700,259237539331,0), (46693019,206450562203,1), (46793819,148418655578,1), (47117700,55486443706,0), 
  (47190719,346570484453,0), (47247419,66918217328,1), (47741400,11003380081,0), (48774600,198613379581,1), (48778319,61318950578,0), (48875400,322073755081,1), 
  (48948419,300220998578,1), (49798919,57586106078,0), (49811519,274886044703,1), (50759100,24413969581,1), (50762819,333505528703,0), (50932919,213121293578,1), 
  (51086700,66373906831,1), (51653700,221909094331,1), (51993900,99658436956,0), (52560900,255193624456,1), (52577219,7503775703,1), (53144219,85271369453,0), 
  (53314319,324173417453,1), (53694900,206977716331,0), (53921700,125477278081,0), (54161100,239052528331,0), (54432000,121744433581,1), (54728100,35301432706,1), 
  (54731819,159306118703,0), (54901919,38921883578,0), (54999000,277279621081,0), (55862100,346371807706,1), (55865819,314841306203,1), (55962900,110545900081,0), 
  (56716319,72206413703,0), (57749519,285773507828,0), (58316519,4254818453,1), (58741200,10381239331,1), (58797900,169649271331,0), (59097719,183258537578,1), 
  (59267819,62874302453,0), (59364900,325184458831,1), (59535000,84415988581,0), (59664719,261026131328,1), (59834819,140641896203,0), (59931900,121433363206,1), 
  (60401819,218409489953,1), (60669000,36200080456,1), (61236000,191735267956,1), (61632900,228752642581,1), (61819319,53542191203,0), (62370000,143519359831,0), 
  (62386319,131309784953,0), (62766900,180536734456,0), (62839919,49809346703,0), (62953319,209077378703,1), (63406919,127576940453,1), (63419519,344876879078,0), 
  (63504000,95303451706,0), (63617400,54553232581,1), (64270019,102241986578,0), (64370819,44210079953,0), (64411200,128587981831,0), (64540919,283112127953,1), 
  (64751400,6337324456,1), (64978200,284123169331,1), (65334719,320129502578,1), (65488500,280390324831,0)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 338197281193, [
  (186419,55543253459,0), (567000,50457184318,1), (810119,202679540834,1), (850500,86230277443,0), (1093619,40922945834,1), (1213319,196181626334,0), 
  (1263719,15726245459,1), (1877400,247744928818,1), (1887419,162862532834,1), (2160900,283518021943,1), (2170919,1105937834,0), (2681219,284802119834,1), 
  (2727900,355064208193,0), (3061800,149688633943,1), (3197819,141744310709,0), (3304919,72652124084,0), (3402000,48901832443,1), (3588419,270181812209,0), 
  (3628800,221234820193,1), (3912300,257007913318,1), (4212119,58031816459,0), (4995900,281962670068,0), (5005919,179971403459,1), (5289419,18214808459,0), 
  (5896800,148133282068,0), (6129900,65768759443,1), (6180300,183906375193,0), (6196619,3594500834,1), (6407100,356239362943,0), (6413400,101541852568,1), 
  (6599819,356382869459,1), (6696900,137314945693,0), (7314300,326998747693,0), (7541100,140045452318,1), (7614119,272670375209,0), (7733819,68642772584,0), 
  (7784219,247473674834,1), (7824600,175818545443,1), (7830900,280407318193,0), (8391600,247364731693,0), (8958600,318910917943,0), (9485219,354792954209,1), 
  (9525600,31170821068,1), (10902719,264582545459,0), (10943100,210036286693,1), (11016119,128022650834,1), (11226600,245809379818,1), (11510100,281582472943,1), 
  (11866619,2039148959,0), (13227419,159751829084,1), (13737719,84161727959,1), (14134619,145131521459,1), (14254319,300390201959,1), (14928419,267071108459,0), 
  (15201900,132648890068,1), (15309000,114226611193,0), (15438719,191481007334,0), (15552119,54921112709,0), (15592500,149999704318,0), (15722219,29724412334,0), 
  (15819300,322332692068,0), (16052400,239968169443,0), (16102800,358105785193,1), (16619400,311514355693,1), (16629419,15104104709,0), (17089319,119969384459,0), 
  (17236800,141911874568,0), (17520300,177684967693,0), (18046919,284179979084,1), (18087300,249231153943,0), (18427500,148444352443,1), (18937800,356550433318,1), 
  (18954119,269559671459,0), (19180919,355726165334,1), (19448100,205370231068,0), (19504800,68810336443,0), (19731600,241143324193,0), (19747919,32212975334,0), 
  (19788300,104583429568,1), (20021400,22218906943,0), (20088119,341105857709,1), (20298600,312689510443,0), (20541719,154152562334,1), (20922300,247675802068,0), 
  (21165419,301288849709,0), (21205800,283448895193,1), (21432600,96495599818,1), (21448919,139532254709,1), (21789119,89138853959,1), (22582919,211078440959,0), 
  (22850100,275361065443,0), (23133600,311134158568,1), (23417100,346907251693,1), (23773619,34701538334,1), (24267600,94940247943,1), (24834600,166486434193,0), 
  (25077719,81051024209,0), (25594319,297279498209,0), (26728319,9539401334,1), (26892119,51810408959,1), (27216000,179551389943,0), (27499500,215324483068,1), 
  (28763219,133932987959,1), (28809900,53325944443,0), (28819919,245296182209,1), (29103419,83539587209,1), (29386919,281069275334,1), (29710800,278782839568,0), 
  (29727119,230675874584,1), (29767500,142222944943,0), (29943900,196418316943,0), (30010619,68919279584,0), (30130319,224177960084,0), (30227400,232191410068,1), 
  (30334500,213769131193,0), (30510900,267964503193,0), (30561300,26815835818,1), (30618000,249542224318,0), (31128300,98362022068,1), (31185000,321088410568,1), 
  (31547819,133967551334,1), (31598219,312798453584,0), (31644900,51770592568,1), (31695300,169908208318,0), (31711619,176238558959,0), (31752000,33348313693,1), 
  (32495400,159089871943,0), (32505419,298178145959,0), (32829300,313000580818,0), (32965319,43757142584,0), (33396300,25260483943,1), (33582719,258361137959,1), 
  (33679800,61033577068,0), (34190100,269139657943,1), (34473600,304912751068,1), (34830119,193347429584,1), (34949819,348606110084,1), (35097300,239899042693,0), 
  (35324100,52945747318,1), (35340419,117757328459,1), (35907419,153530421584,0), (36174600,160265026693,1), (36367319,258395701334,0), (36417719,77940320459,0), 
  (36741600,231811212943,1), (37025100,267584306068,1), (37308600,303357399193,1), (37665119,12926612084,1), (38068319,6428697584,0), (38402219,23503004834,0), 
  (38458919,134866199084,0), (38742419,332395887209,1), (39025919,170639292209,1), (39406500,280649261818,0), (39649619,317775579584,1), (40052819,311277665084,1), 
  (40443419,80428883459,1), (40726919,277958571584,1), (41577419,151975069709,0), (41674500,207547723693,0), (42134400,297516188818,1), (42241500,279093909943,0), 
  (42417900,333289281943,1), (42468300,92140614568,1), (42484619,137354762084,1), (43268400,81322278193,1), (43561919,97537754084,1), (43659000,98673092443,0), 
  (43835400,152868464443,0), (43845419,295067442209,1), (43902119,47144353334,0), (44355719,219477341084,0), (44402400,224414650693,0), (44588819,238176126959,0), 
  (45076500,277538558068,1), (45303300,90585262693,0), (45360000,313311651193,1), (45586800,126358355818,1), (45603119,154463632709,0), (45819900,43993833193,1), 
  (45886619,351993320834,0), (46006319,147965718209,1), (46097100,334464436693,1), (46386900,115540019443,1), (46437300,233677635193,0), (46947600,82497432943,1), 
  (47287800,340996914568,0), (47571300,17483724568,1), (47990819,93528402584,1), (48381419,221965904084,0), (48421800,124803003943,0), (48648600,297135991693,0), 
  (48891719,146375802959,1), (48932100,332909084818,1), (49288619,207345596459,0), (49798919,131755495334,0), (50066100,116715174193,1), (50633100,188261360443,0), 
  (50706119,117135187709,1), (50825819,272393868209,1), (51783419,77318179709,0), (52123619,26924778959,0), (52577219,199257766709,0), (52810319,217956552584,0), 
  (53200919,346394054084,1), (53541119,296000653334,1), (53757900,327067874443,0), (53824619,134244058334,1), (53944319,289502738834,0), (54227819,127746143834,0), 
  (54278219,306577046084,0), (54334919,58653957209,0), (54432000,20905498693,0), (54901919,94427050334,1), (54999000,92451684943,1), (55225800,264784672693,1), 
  (55242119,44033649584,0), (55458900,182420150068,1), (55525619,241563337709,0), (55566000,163997871193,0), (55645319,37535735084,1), (55742400,218193243193,0), 
  (55928819,235065423209,0), (56309400,289739429443,0), (56319419,4216641584,1), (56643300,84363855193,1), (56659619,313109523959,0), (56926800,120136948318,0), 
  (57113219,126156228584,0), (57226619,348882617084,1), (57396719,323685916709,1), (57736919,273292515959,1), (57777300,227456227693,1), (58004100,40502932318,0), 
  (58344300,299002413943,1), (58530719,35945819834,1), (58571100,112049118568,1), (58644119,258672208334,0), (58763819,54644605709,0), (58911300,11262317068,1), 
  (59154419,183082107209,0), (59194800,47035410193,1), (59437919,21325512209,0), (59761800,118581596443,1), (59988600,290914584193,0), (60181319,323720480084,1), 
  (60612300,225900875818,0), (60748319,207290084,1), (60798719,179038192334,1), (60855419,290401386584,1), (60895800,261673968943,0), (61479119,78251390834,0), 
  (61882319,71753476334,0), (63957600,73165321693,0), (65000819,88862346959,0), (65488500,338197281193,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1058696914275, 894754541024, [
  (22680,179790391124,0), (68040,867255919874,1), (84359,266312136262,1), (90720,152291769974,0), (136080,839757298724,1), (158760,124793148824,0), 
  (181440,468525913199,1), (204120,812258677574,0), (226800,97294527674,1), (243119,940028354437,0), (249480,441027292049,0), (317520,413528670899,0), 
  (340200,757261435274,0), (362880,42297285374,0), (385560,386030049749,0), (401879,555047658337,1), (408240,729762814124,0), (430920,14798664224,1), 
  (453600,358531428599,1), (476280,702264192974,1), (498960,1045996957349,1), (521640,331032807449,1), (544320,674765571824,0), (560639,170066962237,0), 
  (567000,1018498336199,0), (589680,303534186299,0), (612360,647266950674,0), (635040,990999715049,1), (657720,276035565149,0), (703080,963501093899,0), 
  (719399,843783180412,0), (725760,248536943999,1), (748440,592269708374,1), (771120,936002472749,0), (793800,221038322849,1), (816480,564771087224,1), 
  (861840,193539701699,0), (878159,458802484312,1), (907200,881005230449,1), (929880,166041080549,1), (952560,509773844924,0), (975240,853506609299,1), 
  (997920,138542459399,1), (1020600,482275223774,0), (1036919,73821788212,0), (1043280,826007988149,1), (1065960,111043838249,1), (1088640,454776602624,0), 
  (1111320,798509366999,0), (1156680,427277981474,0), (1179360,771010745849,0), (1195679,747538006387,0), (1224720,399779360324,0), (1247400,743512124699,0), 
  (1270080,28547974799,1), (1292760,372280739174,1), (1315440,716013503549,0), (1338120,1049353649,0), (1354439,362557310287,0), (1360800,344782118024,1), 
  (1383480,688514882399,1), (1428840,317283496874,1), (1451520,661016261249,0), (1496880,289784875724,0), (1513199,1036273528462,1), (1519560,633517640099,1), 
  (1542240,977250404474,1), (1564920,262286254574,1), (1587600,606019018949,1), (1610280,949751783324,0), (1632960,234787633424,1), (1655640,578520397799,0), 
  (1671959,651292832362,0), (1678320,922253162174,0), (1746360,894754541024,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 75650316274, [
  (3021419,49281782162,0), (4042019,71678849162,0), (4252500,262292541274,0), (5062619,94075916162,1), (5103000,299620986274,0), (6593519,127671516662,0), 
  (7654500,411606321274,0), (8634719,172465650662,1), (9145019,183664184162,0), (10206000,523591656274,0), (11696519,239656851662,0), (11907000,598248546274,1), 
  (13227419,273252452162,0), (13737719,284450985662,0), (15268619,318046586162,1), (15309000,747562326274,0), (15778919,329245119662,0), (16289219,340443653162,1), 
  (16799519,351642186662,0), (17820119,374039253662,0), (17860500,859547661274,1), (18330419,385237787162,1), (18840719,396436320662,1), (20371619,430031921162,0), 
  (20412000,971532996274,0), (20881919,441230454662,1), (22963500,5659481899,1), (23433419,497223122162,1), (24454019,519620189162,1), (25474619,542017256162,0), 
  (25515000,117644816899,1), (26495219,564414323162,0), (28066500,229630151899,1), (28536419,609208457162,1), (29557019,631605524162,0), (29767500,304287041899,0), 
  (30618000,341615486899,0), (31598219,676399658162,1), (33169500,453600821899,0), (35680619,765987926162,0), (35721000,565586156899,0), (36190919,777186459662,1), 
  (36701219,788384993162,1), (38272500,677571491899,1), (38742419,833179127162,1), (39973500,752228381899,0), (40783619,877973261162,0), (40824000,789556826899,1), 
  (41293919,889171794662,0), (42314519,911568861662,1), (42525000,864213716899,1), (43335119,933965928662,0), (44355719,956362995662,1), (44866019,967561529162,0), 
  (45927000,1013527496899,0), (47417519,1023554196662,1), (47628000,10325537524,0), (48478500,47653982524,1), (48948419,1057149797162,1), (50989619,24085081787,1), 
  (51030000,159639317524,1), (51499919,35283615287,1), (52520519,57680682287,0), (53581500,271624652524,1), (54561719,102474816287,1), (56092619,136070416787,0), 
  (56133000,383609987524,1), (56602919,147268950287,0), (57834000,458266877524,0), (58644119,192063084287,1), (58684500,495595322524,0), (59664719,214460151287,0), 
  (60175019,225658684787,1), (61236000,607580657524,1), (62726519,281651352287,0), (63747119,304048419287,1), (63787500,719565992524,0), (66339000,831551327524,0), 
  (68850119,416033754287,0), (68890500,943536662524,1), (69360419,427232287787,0), (69870719,438430821287,1), (70381019,449629354787,1), (71401619,472026421787,1), 
  (71442000,1055521997524,1), (73993500,89648483149,0), (74463419,539217622787,0), (75694500,164305373149,0), (79056119,640004424287,1), (79096500,313619153149,1), 
  (80076719,662401491287,0), (80587019,673600024787,1), (81607619,695997091787,0), (83138519,729592692287,1), (83349000,500261378149,1), (84199500,537589823149,1), 
  (86710619,807982426787,0), (86751000,649575158149,0), (87220919,819180960287,1), (87731219,830379493787,1), (89262119,863975094287,1), (89302500,761560493149,1), 
  (91003500,836217383149,0), (95385719,998357496287,0), (95896019,1009556029787,1), (96106500,1060188053149,0), (96916619,1031953096787,0), (96957000,19657648774,0), 
  (99468119,10086914912,0), (101209500,206299873774,1), (102060000,243628318774,0), (104611500,355613653774,0), (105081419,133270783412,1), (105591719,144469316912,1), 
  (106312500,430270543774,1), (107122619,178064917412,0), (107163000,467598988774,1), (109674119,234057584912,1), (109714500,579584323774,1), (112225619,290050252412,0), 
  (113246219,312447319412,1), (113967000,766226548774,0), (114817500,803554993774,0), (116518500,878211883774,0), (118859519,435631187912,0), (119070000,990197218774,0), 
  (122941919,525219455912,0), (123962519,547616522912,1), (125023500,173637484399,1), (126003719,592410656912,0), (127534619,626006257412,0), (127575000,285622819399,1), 
  (128044919,637204790912,1), (129276000,360279709399,1), (132678000,509593489399,1), (135229500,621578824399,1), (140332500,845549494399,1), (140802419,917168128412,1), 
  (141823019,939565195412,1), (142843619,961962262412,0), (142884000,957534829399,0), (145435500,1069520164399,0), (145905419,1029153463412,1), (147136500,66318205024,0), 
  (147946619,1073947597412,1), (147987000,103646650024,1), (148456919,7287281537,1), (149477519,29684348537,1), (149688000,178303540024,1), (150498119,52081415537,1), 
  (153090000,327617320024,0), (154580519,141669683537,0), (155641500,439602655024,1), (156621719,186463817537,1), (157132019,197662351037,0), (158193000,551587990024,0), 
  (159683519,253655018537,1), (159894000,626244880024,1), (160704119,276052085537,1), (160744500,663573325024,1), (161724719,298449152537,1), (163255619,332044753037,0), 
  (163296000,775558660024,1), (164997000,850215550024,1), (165847500,887543995024,0), (167338019,421633021037,1), (168399000,999529330024,0), (168868919,455228621537,1), 
  (170100000,1074186220024,1), (170910119,500022755537,0), (172441019,533618356037,1), (172651500,108312705649,0), (173502000,145641150649,0), (174482219,578412490037,1), 
  (175203000,220298040649,1), (176053500,257626485649,1), (177754500,332283375649,0), (178605000,369611820649,0), (179074919,679199291537,0), (179585219,690397825037,0), 
  (181116119,723993425537,1), (181626419,735191959037,1), (182647019,757589026037,0), (182857500,556254045649,0), (183667619,779986093037,1), (184177919,791184626537,0), 
  (185198519,813581693537,1), (186219119,835978760537,1), (186259500,705567825649,1), (187750019,869574361037,1), (188770619,891971428037,0), (188811000,817553160649,0), 
  (190512000,892210050649,1), (192342719,970361162537,0), (193914000,1041523830649,1), (194383919,1015155296537,1), (195404519,1037552363537,0), (196425119,1059949430537,0), 
  (196465500,75650316274,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (3233576548125, 386468841151, [
  (10716300,2561783973526,0), (13737719,1531454764613,0), (14288400,1131171318901,0), (15082200,2609688811276,0), (16289219,2175370440863,0), (17860500,2934135212401,0), 
  (18954119,2847904591613,1), (24057119,902159395988,1), (26608619,1546075072238,1), (28576800,1875873796651,1), (29046719,2161372273988,1), (29557019,2290155409238,0), 
  (31711619,2833906424738,1), (32148900,445261142026,1), (46437300,1189963619776,1), (47417519,330412046738,1), (47927819,459195181988,0), (50009400,2992927513276,0), 
  (53581500,1562314858651,1), (65788319,1733028367613,0), (67869900,2307017336401,0), (71442000,876404681776,1), (80190119,2133998080988,0), (82158300,3051719814151,1), 
  (82628219,2749295282738,0), (85730400,1621107159526,0), (86524200,3099624651901,1), (89302500,190494504901,0), (95499119,2763915590363,1), (98050619,174254718488,0), 
  (100999019,918335055488,0), (101509319,1047118190738,0), (103590900,935196982651,1), (104384700,2413714475026,0), (106612319,2334949543238,1), (107163000,2738160876151,0), 
  (108653519,2850082084238,0), (113756519,904336888613,1), (117879300,1679899460401,0), (121451400,249286805776,0), (121921319,2964867052613,1), (122245200,1727804298151,0), 
  (124472819,375206180738,1), (131220119,2078005413488,1), (135739800,993989283526,0), (136209719,103641743363,1), (138874619,776175894113,0), (139311900,2796953177026,0), 
  (140105700,1041894121276,1), (144374519,2164171907363,1), (151518719,733559252738,1), (152029019,862342387988,0), (153600300,308079106651,0), (154070219,1377474928988,0), 
  (156621719,2021390605238,1), (157172400,2111043000151,1), (157966200,355983944401,1), (160193819,2922872551988,1), (160744500,680430345526,0), (162235019,204428544863,1), 
  (164786519,848344221113,0), (169889519,2136175573613,0), (171460800,2855745477901,1), (175502819,319213513238,0), (175826700,2903650315651,1), (178054319,963129189488,0), 
  (192456119,1364098902863,1), (192893400,739222646401,1), (193687200,2217740138776,0), (196465500,2542186539901,0), (207181800,1483925124151,0), (208162019,2094181072988,0), 
  (210203219,2609313613988,0), (210753900,53312469526,1), (211547700,1531829961901,0), (212868119,48271216613,0), (217857719,1307484094613,1), (218368019,1436267229863,0), 
  (223471019,2724098582363,1), (225042300,798014947276,0), (226532819,263220845738,1), (229408200,845919785026,1), (231635819,1551052198238,0), (239290319,249222678863,1), 
  (242902800,112104770401,0), (246474900,1915068663901,1), (247268700,160009608151,1), (256243619,1294108068488,0), (258681719,1909405270238,0), (258795119,1938023744738,1), 
  (260763300,2659771141651,0), (261233219,2553320946488,1), (261743519,2682104081738,0), (263784719,3197236622738,1), (265129200,2707675979401,1), (267907500,3032122380526,1), 
  (269398019,1380274562363,1), (271949519,2024190238613,0), (274104119,2567941254113,1), (278623800,1973860964776,1), (279604019,722360719238,1), (280114319,851143854488,1), 
  (282195900,543248310151,1), (284707019,2010192071738,1), (285768000,2346212203651,0), (292871819,837145687613,1), (296484300,1287950787901,0), (297974819,2124977040113,1), 
  (300056400,3090914681401,1), (300526319,2768892716363,1), (300850200,1335855625651,0), (303628500,1660302026776,0), (312263219,2497328278988,0), (314344800,602040611026,0), 
  (317916900,2405004504526,1), (320031119,1224117234113,1), (321489000,974391849901,1), (328082519,22452375488,0), (330237119,566203390988,1), (330634019,666368051738,1), 
  (333185519,1310283727988,0), (333695819,1439066863238,0), (335777400,1719094327651,0), (336247319,2082982539488,0), (338288519,2598115080488,0), (340840019,8454208613,0), 
  (348494519,1940201237363,0), (353637900,1033184150776,1), (354431700,2511701643151,1), (367926300,1777886628526,1), (371498400,347273973901,1), (373612619,1812040242863,1), 
  (375070500,2150237867401,1), (378602219,3071253120863,1), (378715619,3099871595363,0), (381267119,510210723488,0), (381664019,610375384238,1), (383818619,1154126399738,1), 
  (390152700,1139881289401,1), (391359719,3057254953988,1), (392931000,1464327690526,0), (394421519,596377217363,1), (399524519,1884208569863,0), (402586319,2656907381363,0), 
  (403647300,406066274776,0), (404627519,3172039922363,1), (405137819,67246509488,1), (407219400,2209030168276,0), (407689319,711162185738,1), (410240819,1355077861988,0), 
  (410791500,778417513651,0), (417895319,53248342613,0), (425079900,1523119991401,0), (428652000,92507336776,0), (432183719,425599581488,1), (434848619,1098133732238,1), 
  (437400119,1742049408488,1), (439368300,2267822469151,1), (442389719,3001262286488,1), (444941219,411601414613,1), (445451519,540384549863,1), (446512500,2640173708026,1), 
  (450554519,1828215902363,0), (453106019,2472131578613,0), (455657519,3116047254863,1), (456167819,11253841988,1), (457228800,1581912292276,0), (458719319,655169518238,1), 
  (460800900,151299637651,0), (461594700,1629817130026,0), (463312019,1814217735488,0), (463822319,1943000870738,1), (464373000,1954263531151,1), (471476819,641171351363,1), 
  (475089300,896002115401,0), (476579819,1929002703863,0), (478661400,2698966008901,1), (479131319,2572918380113,0), (479455200,943906953151,0), (485765219,1013522590238,1), 
  (488430119,1686056740988,0), (490981619,2329972417238,0), (492949800,210091938526,0), (495971219,355608747113,1), (496521900,2013055832026,1), (497315700,257996776276,0), 
  (498522719,999524423363,1), (499033019,1128307558613,1), (501187619,1672058574113,1), (501584519,1772223234863,0), (506290619,2959889926613,1), (508842119,370229054738,0), 
  (511280219,985526256488,1), (511790519,1114309391738,1), (513945119,1658060407238,0), (514382400,1327145655151,0), (515176200,2805663147526,0), (522506819,585178683863,0), 
  (528670800,2071848132901,0), (530161319,2516925712613,1), (532242900,641235478276,1), (532712819,3160841388863,1), (533036700,2119752970651,1), (535264319,571180516988,1), 
  (535815000,2444199371776,0), (546531300,1385937956026,0), (547114619,328234554113,1), (550103400,3188901849526,1), (553675500,1758289194901,1), (557717519,3004061919863,1), 
  (562820519,1058316724238,1), (564391800,700027779151,0), (568757700,747932616901,0), (570475019,2990063752988,1), (573026519,400402881113,1), (578639819,1817017368863,1), 
  (580681019,2332149909863,1), (585824400,1817081495776,1), (586294319,515187849488,1), (589396500,386468841151,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 1365961631974, [
  (2227619,717224059637,1), (6593519,2609465150762,0), (9185400,2231048344849,0), (10716300,1836300038974,1), (13737719,2766244619762,1), (15819300,1598331202099,0), 
  (17309819,2844634354262,0), (20088119,1109172732137,0), (24454019,3001413823262,0), (26422200,1858386035599,1), (31525200,1620417198724,1), (31598219,3158193292262,0), 
  (33679800,2382228547099,1), (35170319,3006478637,1), (38272500,1197983629474,1), (42314519,159785947637,1), (46437300,170518180849,0), (47457900,2063070342349,1), 
  (48988800,1668322036474,0), (51030000,2219849811349,0), (52560900,1825101505474,0), (53030819,394955151137,1), (55809119,1893070077137,1), (57040200,430573014349,0), 
  (60175019,551734620137,1), (62143200,192604177474,1), (67319219,708514089137,1), (70891319,786903823637,0), (71952300,2214250544599,1), (76545000,1030005626974,0), 
  (78035519,943683292637,0), (82555200,2474305378099,1), (85179719,1100462761637,0), (88281900,159319647349,0), (88751819,1178852496137,0), (91530119,2676967422137,1), 
  (95896019,1335631965137,0), (103040219,1492411434137,0), (103590900,2678989684849,0), (106612319,1570801168637,0), (107163000,2835769153849,1), (108693900,2441020847974,1), 
  (109390619,3068916094637,0), (110224800,2046272542099,0), (113756519,1727580637637,1), (118276200,808523519974,0), (120900719,1884360106637,1), (122982300,3068138723974,0), 
  (127251119,227288219012,1), (131617019,2119529310137,0), (134208900,1251176663599,1), (135739800,856428357724,1), (136136700,1592420864974,1), (139311900,1013207826724,1), 
  (142333319,2354698513637,1), (144414900,775238989849,0), (145111619,619236891512,0), (145435500,2667791151349,1), (152069400,2035074008599,1), (157172400,1797105171724,0), 
  (158703300,1402356865849,0), (162972119,1011185564012,1), (167338019,2903426655137,1), (169306200,1662411699349,1), (171460800,2424223047724,0), (174482219,3060206124137,1), 
  (178054319,3138595858637,0), (180832619,1403134236512,0), (181156500,1002009293224,1), (182687400,607260987349,1), (185198519,61798779512,0), (187166700,2446309044349,0), 
  (187790400,369292150474,1), (190341900,1867096006099,0), (199017000,1785906638224,0), (200547900,1391158332349,1), (205027200,3230206389349,0), (208202400,2650993351099,1), 
  (209733300,2256245045224,0), (210203219,610526921012,1), (213305400,2413024514224,1), (213775319,688916655512,0), (220919519,845696124512,1), (224532000,596062453849,0), 
  (227593800,3040142390224,0), (230542200,2040362204974,0), (231635819,1080865328012,0), (232186500,1855897472599,1), (232696800,2802173553349,0), (234414119,2578980254012,1), 
  (238780019,1237644797012,0), (243923400,985211492974,1), (249496319,1472814000512,0), (251577900,2245046511724,1), (256640519,1629593469512,1), (263784719,1786372938512,0), 
  (265866300,2872164387724,0), (267356819,1864762673012,0), (267907500,190115614474,1), (270135119,129301050887,0), (274501019,2021542142012,0), (281645219,2178321611012,0), 
  (292361519,2413490814512,0), (296484300,1444351366474,0), (299505719,2570270283512,1), (301587300,1206382529599,0), (303077819,2648660018012,1), (304535700,206602344349,1), 
  (305856119,913198395887,1), (307710900,2860965854224,0), (310222019,2805439487012,1), (312190200,1466437363099,0), (312813900,2622997017349,1), (317916900,2385028180474,0), 
  (318937500,1044003793849,1), (319447800,1990279874599,1), (323716619,1305147068387,0), (324947700,2488303544974,1), (328082519,3197388159512,0), (330674400,173317814224,0), 
  (331695000,2065869975724,0), (335226719,120591080387,1), (338798819,198980814887,1), (347911200,3034232053099,0), (352617300,2060270708974,0), (356189400,2217050177974,1), 
  (356659319,590929487387,1), (359437619,2089044413387,1), (361292400,1979081341099,0), (370477800,2844168053974,1), (370947719,904488425387,1), (372519000,162119280724,1), 
  (374519819,982878159887,1), (377298119,2480993085887,0), (378529200,1606419031849,0), (381664019,1139657628887,0), (385276500,1183985462599,0), (386183700,2866254050599,1), 
  (386807400,789237156724,0), (388808219,1296437097887,1), (392380319,1374826832387,1), (392931000,2443820481349,0), (395158619,2872941758387,1), (395992800,1654323869599,0), 
  (398034000,2205851644474,1), (399524519,1531606301387,1), (404044200,416574847474,0), (406198800,1178386195849,1), (406668719,1688385770387,0), (408750300,2676190051474,1), 
  (410240819,1766775504887,1), (412322400,2832969520474,1), (413019119,31313882762,0), (421904700,1200472192474,0), (424529219,2080334442887,0), (426610800,226510848349,1), 
  (430182900,383290317349,0), (431713800,3222118559599,1), (437837400,1643125336099,0), (439765200,1984369537474,1), (442389719,2472283115387,1), (444471300,1010408193349,0), 
  (448043400,1167187662349,0), (449064000,3059739823849,1), (450594900,2664991517974,0), (452522700,3006235719349,1), (453106019,2707452318887,1), (455697900,2427022681099,0), 
  (457228800,2032274375224,1), (462331800,1794305538349,1), (465280200,794525353099,0), (466600619,1207159900262,0), (466924500,610060620724,1), (468455400,215312314849,1), 
  (470966519,3099400991387,1), (475089300,2816171720224,1), (478110719,22603912262,1), (479682000,1631926802599,1), (481212900,1237178496724,1), (481682819,100993646762,0), 
  (484461119,1599108572762,1), (487846800,604461353974,1), (488827019,257773115762,0), (490795200,2838257716849,0), (491418900,761240822974,1), (493970400,2259044678599,0), 
  (495501300,1864296372724,0), (499543319,492942319262,1), (502321619,1991057245262,1), (506687519,649721788262,0), (508655700,388578513724,0), (511830900,3042942023599,1), 
  (513361800,2648193717724,0), (513831719,806501257262,1), (524548019,1041670460762,1), (529067700,2670279714349,0), (529691400,593262820474,0), (535264319,1276839664262,0), 
  (537345900,1853097839224,1), (538042619,2774954590262,1), (538876800,1458349533349,0), (539273700,2194342040599,0), (542408519,1433619133262,0), (546021000,1771908471349,1), 
  (549552719,1590398602262,0), (552031200,3216208222474,0), (553124819,1668788336762,0), (553675500,3031743490099,0), (555206400,2636995184224,1), (556737300,2242246878349,1), 
  (558778500,2793774653224,0), (560269019,1825567805762,1), (564788700,1004497856224,1), (567963900,425284817974,1), (570985319,2060737009262,0), (572443200,2264332874974,1), 
  (578129519,2217516478262,0), (582252300,1052402693974,1), (588845819,2452685681762,1), (589396500,1365961631974,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (14012165041875, 527376827374, [
  (980219,7656826065587,1), (1190700,12926019834124,0), (3572100,9698975763874,1), (5103000,7624447432999,1), (5232719,11781619238087,0), (5421719,2312118572462,1), 
  (5953500,6471931693624,1), (6652800,10195029321874,0), (6933719,10629103498712,0), (8505000,3014384475499,1), (8823719,7087093712,0), (10206000,709352996749,1), 
  (10905300,4432450624999,1), (11226600,13338499151374,0), (11396700,13107996003499,1), (12887219,13601380931837,1), (13737719,6019040541212,0), (13778100,9880951933249,0), 
  (16329600,6423404715124,1), (17860500,4348876384249,1), (18840719,2561493323087,0), (19691219,8991317974337,0), (20541719,1408977583712,0), (20582100,660826018249,0), 
  (21392219,7838802234962,0), (23133600,11215443841999,1), (23303700,10984940694124,1), (24154200,9832424954749,1), (24664500,9140915511124,0), (25363800,12864013139374,0), 
  (25644719,11963595407462,1), (25685100,7757896623874,0), (27915300,9406465921249,1), (28236600,4300349405749,0), (28385219,7771403653712,1), (30747719,8506048189337,1), 
  (31598219,923707798712,1), (32489100,12549935750749,0), (34149719,6201016710587,1), (34870500,9322891680499,0), (35040600,9092388532624,0), (36061200,7709369645374,0), 
  (36890219,2008824956837,1), (39252719,2743469492462,1), (39822300,7283410611874,1), (40143600,2177294096374,1), (40953719,1590953753087,1), (41164200,794275209124,0), 
  (41804219,8020778404337,0), (42373800,3825863393749,0), (42525000,12962415067999,1), (43224300,2673347654374,0), (44226000,10657383589249,1), (45775800,13227965478124,1), 
  (46056719,12145571576837,0), (47757719,10993055837462,0), (48608219,3410715446837,0), (48818700,4433798596624,0), (49458719,9840540098087,0), (50309219,2258199707462,0), 
  (52579800,4007839563124,0), (53071200,12683384941624,0), (54561719,6382992879962,0), (54602100,10608856610749,0), (55412219,12812817531212,0), (57963719,4077961401212,0), 
  (58004100,5998793653249,0), (58814219,10507786052462,1), (59535000,3924265322374,1), (59664719,2925445661837,0), (60234300,7647362950624,1), (60515219,9355270313087,0), 
  (60725700,2310743287249,0), (62405219,12745418949962,0), (63107100,13095864258874,1), (63277200,12865361110999,1), (63917219,7050238834337,0), (64767719,13480063485587,0), 
  (65618219,5897723094962,1), (65807219,10440387471212,1), (65828700,9407813892874,0), (67319219,4745207355587,1), (69589800,8981854859374,1), (69870719,10022516267462,1), 
  (70931700,2492719456624,1), (72462600,418191125749,0), (72632700,187687977874,1), (73272719,7717484788712,0), (74692800,2066760423124,1), (75014100,10972808949499,0), 
  (76013219,3525293034962,0), (76545000,8898280618624,0), (78375719,4259937570587,0), (79266600,5210230252624,1), (79795800,9163831028749,1), (80265719,7650086207462,0), 
  (81777719,1954906091837,1), (81818100,1752683034499,1), (82628219,8384730743087,1), (84518219,11774879379962,0), (87450300,12803354416249,1), (87731219,4927183524962,0), 
  (88581719,11357008176212,1), (90471719,734991771212,1), (90493200,4009187534749,0), (92024100,1934659203874,1), (92834219,1469636306837,1), (93684719,7899460958087,1), 
  (94254300,3583228501249,1), (94405500,12719780175499,1), (94575600,12489277027624,1), (94724219,4859784943712,1), (94745700,12258773879749,1), (96236219,13176769869962,0), 
  (96805800,125681283124,1), (97127100,9031729809499,1), (97937219,12024254130587,0), (98828100,6726698330749,0), (99357300,10680299106874,0), (99827219,1402237725587,1), 
  (102189719,2136882261212,0), (102230100,2116635373249,1), (102400200,1886132225374,1), (103040219,8566706912462,0), (104951700,12440750049124,0), (105591719,13844015824337,1), 
  (105780719,4374515158712,0), (106442219,6261675433712,0), (106652700,10135718570374,0), (108993719,11538984345587,1), (110694719,10386468606212,0), (111545219,2804128215587,1), 
  (111755700,3220624134124,0), (112114800,7404728058124,0), (112606200,2068108394749,0), (113246219,1651612476212,1), (113815800,5099696579374,0), (113967000,224083211749,1), 
  (115668000,11931216774874,0), (115797719,6928921388087,1), (116858700,10317694739749,1), (118389600,8243166408874,0), (119199719,4623889909337,1), (119388719,9166554285587,0), 
  (123452219,8748683081837,0), (123641219,13291347458087,0), (124021800,5281672748749,0), (124343100,175556233249,1), (126003719,13826951837,1), (126044100,11882689796374,0), 
  (129124800,12378743354374,1), (129594719,2251459849337,0), (130256219,4138620124337,1), (130825800,10073711875624,0), (130977000,5198098507999,0), (131317200,4737092212249,1), 
  (132807719,9415929036212,0), (133377300,6616164657499,1), (134719200,127029254749,1), (135229500,13447684852999,1), (135359219,681072906212,0), (135928800,3158617439374,1), 
  (136209719,7110897557462,1), (136250100,12064665965749,0), (136420200,11834162817874,1), (137060219,13540722208712,0), (137270700,10681647078499,1), (138099719,10501046194337,1), 
  (138801600,8607118747624,0), (139611719,4805866078712,1), (140462219,11235690729962,1), (141353100,5149571529499,0), (142884000,3075043198624,1), (143864219,8930659251212,1), 
  (143904600,1692024311374,0), (144053219,13473323627462,1), (144714719,1348318860587,0), (145565219,7778143511837,1), (147266219,6625627772462,1), (147455219,11168292148712,1), 
  (147987000,10172113804249,1), (148116719,13055452423712,1), (148305719,3585951758087,0), (149177700,8558591769124,0), (150668219,4320596293712,1), (152558219,7710744930587,1), 
  (152938800,8132632735624,0), (153090000,3257019367999,0), (153408719,128404539962,1), (153789300,6980116996249,0), (154280700,1643497332874,1), (154920719,8445389466212,0), 
  (155771219,863049075587,0), (155811600,13581134043874,1), (161724719,3835326508712,1), (161913719,8377990884962,1), (162615600,4361008128874,0), (163466100,3208492389499,1), 
  (163636200,2977989241624,0), (166166219,12502784057462,0), (167548500,11688581882374,0), (167867219,11350268318087,0), (169379219,5655088202462,1), (170270100,8000531516374,1), 
  (171080219,4502572463087,0), (171120600,6848015776999,0), (171269219,9045236839337,1), (172781219,3350056723712,1), (173842200,3159965410999,1), (174482219,2197540984337,0), 
  (175373100,1085437080124,1), (176393700,13714583234749,1), (177033719,7474849896212,1), (177603300,2734006377499,0), (177754500,11870558051749,1), (177924600,11640054903874,0), 
  (178094700,11409551755999,1), (178945200,10257036016624,1), (179585219,12752158808087,0), (180435719,5169818417462,1), (180476100,8182507685749,0), (180624719,9712482793712,1), 
  (182706300,9831076983124,0), (183197700,4494457319749,0), (183837719,2864786938712,0), (185538719,1712271199337,0), (185727719,6254935575587,1), (185749200,1036910101624,0), 
  (187110000,13205049960499,0), (187239719,559755459962,0), (188940719,13419404762462,1), (189831600,9516999594499,1), (190852200,8133980707249,0), (191681219,9227213008712,1), 
  (192342719,11114373283712,1), (192383100,6059452376374,0), (193193219,3532032893087,1), (194043719,9961857544337,1), (194894219,2379517153712,1), (194934600,2601905158249,0), 
  (195463800,6555505934374,1), (196465500,527376827374,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (14012165041875, 6083333924153, [
  (850500,3778302445403,0), (1701000,1473270966653,0), (2359919,6323820324064,1), (2551500,13180404529778,1), (4252500,8570341572278,1), (4382219,12924837371689,1), 
  (5103000,6265310093528,0), (5292000,5753080876028,0), (5743019,11080812188689,0), (5953500,3960278614778,1), (7614119,8545277562064,1), (7654500,13362380699153,1), 
  (10165619,5087730343939,0), (10846019,4165717752439,0), (13737719,247164238564,0), (14266919,4200765014689,1), (14418119,13337316688939,1), (14647500,8422064693528,0), 
  (15498000,6117033214778,0), (16818419,743217796564,1), (16969619,9879769470814,0), (17668919,13602867099064,1), (18711000,11421301559153,1), (18840719,7344234844189,0), 
  (19691219,6191719104814,0), (20201519,5500209661189,0), (20220419,10145319880939,1), (21262500,4506207122903,0), (22242719,2734171886689,0), (23814000,11603277728528,1), 
  (23943719,429140407939,1), (27024419,925193965939,0), (27175619,10061745640189,1), (29727119,6604198422064,1), (29767500,9480222419153,0), (30407519,5682185830564,1), 
  (30618000,7175190940403,1), (31468500,4870159461653,0), (31598219,4068663795439,1), (32278619,3146651203939,1), (32959019,2224638612439,1), (33169500,260096504153,1), 
  (33979619,841619725189,1), (34660019,13931772175564,0), (34678919,4564717353439,1), (35510519,12779256436189,0), (35721000,7357167109778,0), (37381619,10243721809564,1), 
  (37422000,2747104152278,1), (38272500,442072673528,0), (38402219,8860702922314,0), (39123000,12149206236653,0), (39312000,11636977019153,0), (39763019,7016677739314,0), 
  (39973500,9844174757903,0), (41013000,7026914061653,0), (41674500,5234111800403,1), (42314519,3559130521189,1), (43375500,624048842903,0), (44034419,5899209262189,1), 
  (45076500,10026150927278,0), (45927000,7721119448528,1), (46966500,4903858752278,0), (47417519,10656201126814,1), (47628000,3111056491028,0), (48608219,9042679091689,1), 
  (49137419,12996279867814,1), (53541119,2358087803314,1), (53581500,988001181653,1), (54221519,1436075211814,0), (54240419,6081185431564,1), (55282500,10390103266028,0), 
  (55471500,9877874048528,0), (56133000,8085071787278,0), (56262719,12682202479189,0), (57963719,10377171000439,1), (59494619,8302642669564,0), (61195619,5997611190814,0), 
  (61236000,8267047956653,1), (61894919,9720708819064,1), (62086500,5962016477903,1), (64427519,1618051381189,1), (64827000,12546857866028,0), (66339000,8449024126028,1), 
  (67189500,6143992647278,0), (68698919,500582904064,0), (68890500,1533929689778,0), (71250419,11055200727814,0), (71401619,6179587360189,0), (72292500,6325968816653,0), 
  (73143000,4020937337903,0), (73272719,3644052733564,0), (73801919,7597653509689,0), (73953119,2722040142064,1), (74844000,13423039422278,0), (76334519,13507161113689,0), 
  (76504619,13276657965814,0), (77185019,12354645374314,1), (79056119,9819110747689,0), (79096500,1897882028528,0), (80797500,11299984112903,0), (81648000,8994952634153,1), 
  (82687500,6177691937903,0), (84199500,2079858197903,1), (86559419,4322082460939,0), (86751000,9176928803528,0), (88260419,2017050982189,1), (89092019,10231590064939,0), 
  (89302500,2261834367278,1), (89491500,1749605149778,1), (90282719,8618068029814,0), (90963119,7696055438314,0), (92704500,7053873494153,0), (92893500,6541644276653,1), 
  (94195019,3316495628689,1), (97767119,12488094565189,0), (97807500,7235849663528,0), (98466419,2199027151564,0), (98617619,11335578825814,0), (98658000,4930818184778,1), 
  (98847000,4418588967278,1), (99508500,2625786706028,1), (101209500,12027888790403,0), (101849519,6956019016189,1), (103569419,9296097757189,0), (105270419,6991066278439,1), 
  (105421619,2115452910814,1), (105462000,502731396653,0), (106102019,1193440319314,0), (106272119,962937171439,0), (106312500,12209864959778,1), (107163000,9904833481028,1), 
  (107352000,9392604263528,0), (107821919,3533519060314,0), (108143219,12439567586689,0), (108864000,5294770523528,1), (110373419,75971842189,1), (110524619,9212523516439,1), 
  (111415500,12391841129153,1), (113076119,5754976298314,1), (113116500,7781778171653,0), (113756519,4832963706814,0), (114817500,3171715214153,0), (115627619,2297429080189,1), 
  (116308019,1375416488689,0), (116518500,12573817298528,0), (116707500,12061588081028,0), (118408500,7451525123528,1), (118859519,11930034312439,1), (122472000,10450761989153,0), 
  (123962519,5014939876189,1), (124362000,5328469814153,0), (124983119,3631920988939,1), (125023500,3535667552903,0), (125663519,2709908397439,1), (125874000,1230636074153,1), 
  (126724500,12937769637278,0), (127383419,5049987138439,1), (127534619,174373770814,0), (127704719,13956035664814,0), (128233919,3897471399064,0), (129405719,11651004186064,1), 
  (130086119,10728991594564,1), (130126500,3717643722278,1), (130977000,1412612243528,0), (133528500,8509682849153,1), (135189119,3813897158314,1), (138631500,8691659018528,1), 
  (140332500,4081596061028,0), (141372000,1264335364778,1), (142033500,13483698145403,0), (142843619,7453420545814,1), (142884000,11178666666653,0), (143073000,10666437449153,0), 
  (143524019,6531407954314,0), (143734500,8873635187903,1), (144714719,4917885919189,0), (145395119,3995873327689,0), (147136500,13665674314778,0), (147776519,768829257439,1), 
  (147946619,538326109564,0), (147987000,11360642836028,0), (148837500,9055611357278,0), (148967219,13167472264189,1), (152047919,13663525822189,1), (152199119,8787912454564,1), 
  (152239500,13847650484153,0), (152428500,13335421266653,0), (154750619,5330365236439,1), (155431019,4408352644939,0), (156621719,2794830609814,0), (157150919,6748431385939,1), 
  (157302119,1872818018314,0), (157342500,17461611653,0), (157982519,950805426814,1), (158193000,11724595174778,0), (158382000,11212365957278,1), (159043500,9419563696028,0), 
  (159232500,8907334478528,1), (159683519,12657938989939,0), (159853619,12427435842064,0), (161724719,9891901215439,0), (164106119,6664857145189,1), (164146500,9601539865403,1), 
  (164786519,5742844553689,1), (164997000,7296508386653,0), (165637019,4590328814314,1), (166036500,4479247690403,0), (166657619,3207309927064,1), (166827719,2976806779189,0), 
  (167737500,13881349774778,0), (168399000,12088547513528,1), (169889519,12839915159314,1), (169908419,3472860337189,1), (171760619,10304380532689,1), (174352500,9965492204153,1), 
  (175203000,7660460725403,1), (175392000,7148231507903,1), (176053500,5355429246653,0), (176242500,4843200029153,1), (177562919,7112383724689,1), (177943500,233137071653,1), 
  (178794000,11940270634778,1), (179455500,10147468373528,0), (181156500,5537405416028,0), (181286219,11408369293564,1), (181815419,1349805027814,1), (182857500,927342458528,1), 
  (183708000,12634476021653,0), (184348019,7259312631814,0), (186219119,4723778005189,1), (186259500,5719381585403,0), (187750019,2649249674314,0), (189451019,344218195564,1), 
  (189621119,113715047689,1), (190301519,13203867498064,1), (191492219,11590345462939,1), (194103000,12486199142903,1), (194724119,7210785653314,1), (194953500,10181167664153,1), 
  (196273919,9781367542189,1), (196465500,6083333924153,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (25221897075375, 22614224037637, [
  (1462860,24395164148587,1), (3939959,15015166531481,1), (4246139,21653657190281,1), (4286520,6716785881037,0), (4592700,19993767198637,1), (8573040,16041244799812,0), 
  (8838839,20343428770781,1), (11594459,4424153473856,0), (13165740,13420787960812,0), (13737719,449793934706,1), (19248959,19055037491606,0), (21364560,4632552154462,0), 
  (22310759,9774252853481,1), (24726179,17305639916681,0), (25719120,2895286324162,0), (27209639,15102515092781,0), (28474740,21500529881062,0), (28780920,9555614123287,0), 
  (29965259,24405136871231,0), (30005640,12219745242937,1), (30271439,5821730454656,1), (32108519,20430777332081,0), (33611760,6051966275587,1), (34864139,4511502035156,0), 
  (35170319,11149992693956,1), (36741600,1650569325637,0), (37619759,13814123813606,0), (39497220,20255812882537,0), (39763019,9839764274456,0), (40035179,21345510876806,0), 
  (40681559,4533339175481,1), (40987739,11171829834281,0), (41334300,24252009562012,0), (42518639,19142386052906,0), (42865200,14971224923887,0), (45580439,9861601414781,1), 
  (48376440,1737917886937,1), (49907340,17679030324187,0), (50751479,1473713181056,0), (51397859,9883438555106,1), (52928759,17853994773731,0), (59052359,24514322572856,1), 
  (60623640,3157332008062,1), (60889439,13901472374906,1), (60929820,16434313325662,0), (61236000,4489397567887,0), (61467779,6823812560681,0), (63951239,4620687736781,0), 
  (63991620,23094641124787,0), (68543939,3310459317281,0), (68822460,19590993277087,0), (71605739,19251571754531,1), (73483200,5908811689012,1), (74361359,3332296457606,0), 
  (74667539,9970787116406,1), (75014100,21849924126262,0), (79566419,15299049355706,1), (80831520,21893598406912,1), (81369479,9553455101306,1), (82056240,24557729526562,1), 
  (83587140,15276944888437,0), (85077659,8682395837231,0), (87220919,4708036298081,1), (89976539,14010658076531,1), (92085779,14903554480931,1), (93038339,4729873438406,1), 
  (97365240,7415574371437,0), (97937219,10058135677706,1), (99202320,11411771050912,1), (100733220,2130986412787,0), (101957940,4795117532437,0), (102223739,2109416599406,0), 
  (103488840,20736229969687,0), (104033160,7908123203212,0), (104979359,11412038377856,1), (105564060,23849235640462,1), (107094960,14568451002337,0), (109918620,22111969810162,0), 
  (113286600,16827381851512,0), (113518379,381856164806,1), (115695659,16762137757481,1), (116042220,10210728333037,1), (117266940,12874859452687,1), (117573120,929943694912,1), 
  (118757459,7481353119356,1), (120328740,19535187251812,1), (122403960,22648192922587,0), (123656339,12809615358656,1), (125533800,18246795972637,1), (125765579,13702511763056,0), 
  (126718139,3528830720531,1), (128555219,18137877597956,0), (128595600,24907123771762,0), (128827379,4421727124931,0), (131617019,8857092959831,0), (134106840,11673816734812,1), 
  (136209719,7546864540331,0), (137128259,2240439441356,0), (139243860,21447150204712,1), (142305660,2885580928462,0), (143836560,18826693365712,1), (143864219,22177748558081,1), 
  (144136379,8461598085056,1), (145129320,10429099736287,0), (145435500,23706081053887,1), (147198179,24402710522306,0), (148191120,17089427535412,0), (149681639,22199585698406,1), 
  (156083760,20246107486837,1), (157029959,4970081981981,1), (157070340,23793429615187,0), (160091759,20911194419231,1), (165031020,15888384817537,0), (166561920,6607600179412,1), 
  (167786640,9271731299062,1), (168052439,16958672020406,0), (168092820,22548712616662,0), (168358619,23597162679206,0), (169317540,25212843736312,1), (170808059,1039396723481,1), 
  (171154620,3987143340412,1), (173223479,8570783786681,1), (173910240,22592386897312,1), (174454560,9764280130837,1), (175706939,6367658962781,0), (175985460,483495492712,1), 
  (176013119,13006149621581,1), (177584400,5362883180887,1), (177816179,7260555367181,0), (184932720,21347669898787,1), (185470679,21891439384931,1), (186423239,11717758342406,1), 
  (186463620,12066885260662,1), (187994520,2786100622537,0), (190750140,21391344179437,1), (191015939,10407529922906,1), (192825360,24504349850212,0), (193125179,11300426327306,1), 
  (193771559,19710151701356,0), (197418060,21883893011212,0), (197486100,10822168262137,0), (199248779,17960754126431,1), (200241720,4205514743662,0), (201426059,9119138643731,0), 
  (201732239,15757629302531,1), (201772620,20146627180912,1), (203303520,10865842542787,1), (206631119,21085891541831,1), (208134360,7362194695087,0), (209120940,10909516823437,1), 
  (211495979,6059512649306,0), (212448539,21107728682156,1), (213979439,3856387825406,1), (215204159,5188453385231,0), (217081620,3004472025787,0), (218918700,7000668705262,0), 
  (220103039,10516715624531,0), (220143420,9664799824912,0), (221368140,12328930944562,1), (222212279,11409612028931,1), (222858659,19819337402981,0), (226505160,22102264414462,1), 
  (227491740,427689467437,1), (227757539,25147599642281,0), (228063719,6564193225706,1), (230513159,9228324345356,1), (232628760,10201022937337,1), (232656419,5253964806206,0), 
  (233921520,1803429307912,0), (235412039,14556586584656,1), (235452420,17744541745162,1), (235758600,5799625987387,1), (237521279,15449482989056,1), (238208040,11127888226687,0), 
  (238473839,5275801946531,0), (238514220,24404869544287,1), (240004739,13246358165156,0), (245175779,4858469931431,0), (246128339,19906685964281,0), (246406860,2339652420337,1), 
  (247965419,9293835766331,1), (250721039,18596457544781,1), (250999560,24941092656712,1), (251067600,13879367907637,0), (252292320,16543499027287,0), (252830279,19489353949181,0), 
  (253476659,2677182247856,1), (258109740,16587173307937,1), (258681719,14643935145956,1), (259640640,7306388669812,1), (261437339,23946556924406,1), (262702440,13966716468937,1), 
  (263546579,24839453328806,0), (264777660,17079722139712,0), (266376600,21959109827887,0), (267254759,23968394064731,1), (267839460,23740049938837,1), (268785659,6717053207981,0), 
  (273724920,12721999470412,0), (274262879,4967655633056,1), (274949640,15386130590062,1), (276440159,21347937225731,0), (276480540,6105345951937,1), (276746339,2764530809156,0), 
  (280114319,122236829831,0), (281073240,3484889112937,0), (283148460,6597894783712,0), (284979179,10317755012681,1), (286278300,2196497833762,0), (287156459,1476139529981,1), 
  (289033920,20801741390662,0), (289571879,9007526593181,1), (290218259,17417251967231,1), (292055339,6804401769281,0), (292095720,2240172114412,0), (295117139,22745514206531,1), 
  (296382240,11564631033187,0), (297913140,2283846395062,0), (299988360,5396852065837,0), (300934559,22767351346856,0), (303077819,18792991807706,0), (305873820,19600698672787,1), 
  (306180000,7655782915012,0), (307942679,3766612915181,0), (308935620,1039129396537,1), (310426139,1563488091281,0), (310466520,16980241833787,0), (313222140,10363588315312,0), 
  (315297360,13476593986087,0), (316243559,1585325231606,0), (318080639,16194372109031,0), (318427200,9075197036137,1), (321142439,6913587470906,0), (321420960,1575352508962,1), 
  (321448619,13552078129706,0), (321489000,15735524835262,1), (321720779,25057824732056,1), (322951860,17516464946212,0), (324204239,22854699908156,1), (324244620,9118871316787,0), 
  (326081700,13115067996262,1), (326959859,6935424611231,1), (327306420,15779199115912,0), (328531140,18443330235562,0), (328837320,6498414477787,1), (329375279,14466811674431,1), 
  (333967979,13156583254931,0), (336757619,17591949089831,1), (342268859,10975295571356,0), (342615420,23858941036162,1), (344412119,7000936032206,0), (345677220,5297371759912,1), 
  (351494640,5341046040562,1), (352985159,16325394950981,1), (353569860,8454051711337,0), (353637900,22614224037637,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (42036495125625, 15316817445308, [
  (4592700,39446857504433,1), (4762800,27885304876808,0), (6083219,31890921201829,0), (12417300,12053378141183,1), (13737719,2956710271204,1), (13778100,3633947371433,1), 
  (21392219,16058994466204,0), (29046719,29161278661204,1), (29087100,14006589025808,0), (36701219,227067730579,0), (38272500,20230174018433,0), (42865200,2323718951933,1), 
  (44355719,13329351925579,0), (49458719,8052043013704,1), (52010219,26431636120579,0), (58344300,1134807978683,1), (59664719,39533920315579,1), (59705100,34751872334558,0), 
  (61236000,14770888937183,0), (64767719,34256611403704,1), (65998800,27339376368683,1), (67319219,10599709384954,0), (67359600,18919945598933,1), (73653300,11507449633058,0), 
  (74973719,23701993579954,0), (75014100,3088018863308,1), (81137700,7237075525058,0), (82628219,36804277774954,1), (82668600,29292587253308,0), (88962300,21880091287433,1), 
  (90323100,13460660517683,0), (95385719,2592757932454,1), (97937219,20972351039329,0), (118349219,41899610517454,1), (119410200,12150432098183,0), (119580300,588879470558,1), 
  (120900719,18242708498704,0), (126003719,12965399586829,1), (127064700,38355000488183,1), (128555219,31344992693704,1), (128595600,18374017090808,0), (130126500,40429528819058,0), 
  (134719200,22523073752558,0), (134889300,10961521124933,0), (142543800,37166089514933,0), (148967219,10235757046204,1), (156621719,23338041241204,1), (157852800,5502236043683,0), 
  (159173219,41717634348079,1), (165507300,31706804433683,0), (166827719,12783423417454,0), (166868100,23287373663933,0), (172991700,27436430325683,1), (173161800,15874877698058,1), 
  (174482219,25885707612454,0), (182136719,38987991807454,0), (187239719,33710682895579,1), (188300700,37809071980058,1), (189791219,10053780876829,0), (189831600,17828088582683,0), 
  (195955200,21977145244433,0), (197486100,1996161847058,1), (202548719,17878756159954,0), (203609700,6145218508808,1), (206671500,8219746839683,1), (212795100,12368803501433,0), 
  (214326000,34424315229683,1), (219088800,4956307535558,0), (220409219,20426422531204,0), (220449600,38573371891433,1), (226573200,685933427558,1), (228063719,33528706726204,0), 
  (235718219,4594495795579,1), (235758600,6909518420183,1), (237289500,28965030148433,1), (240821219,41353682009329,0), (243372719,17696779990579,0), (243413100,33114086810183,1), 
  (249536700,37263143471933,1), (251027219,30799064185579,0), (257191200,21431216736308,0), (258681719,1864853254954,1), (260253000,23505745067183,0), (263784719,38624039468704,1), 
  (266336219,14967137449954,0), (266376600,27654801728933,0), (267907500,7673818331558,1), (272670300,20242305763058,1), (273990719,28069421644954,0), (274031100,11822874993308,0), 
  (280324800,4410379027433,0), (281645219,41171705839954,1), (289299719,12237494909329,0), (294402719,6960185997454,0), (295463700,26344573309433,0), (295633800,14783020681808,1), 
  (296954219,25339779104329,0), (296994600,6363589912058,0), (303118200,10512646573808,1), (304649100,32568158302058,1), (309711719,33164754387454,1), (310772700,36717214963808,0), 
  (312263219,9507852368704,1), (313834500,38791743294683,0), (317366219,4230543456829,1), (319917719,22610136563704,0), (321489000,22959816559058,1), (326251800,35528303990558,0), 
  (329143500,7127889823433,0), (335226719,6778209828079,1), (335267100,11276946485183,0), (342881219,19880494023079,0), (349215300,30069018909308,0), (350535719,32982778218079,0), 
  (356699700,25798644801308,1), (358190219,4048567287454,1), (358230600,5817661403933,0), (359761500,27873173132183,0), (364354200,9966718065683,0), (365844719,17150851482454,1), 
  (370947719,11873542570579,0), (373499219,30253135677454,1), (373539600,16190303058308,0), (381194100,358376322683,1), (382725000,22413888050933,1), (387317700,4507432984433,1), 
  (387487800,34982375482433,1), (388808219,14421208941829,0), (396462719,27523493136829,1), (396503100,10731017977058,1), (402626700,14880074638808,0), (402796800,3318522011183,1), 
  (404117219,40625777331829,1), (404157600,36935586367058,1), (410281200,41084643028808,1), (411771719,11691566401204,1), (411812100,21103659631433,1), (416874719,6414257489329,1), 
  (417935700,25252716293183,1), (420997500,27327244624058,1), (424529219,19516541684329,1), (427080719,37896134791204,0), (427121100,31476301285808,0), (432183719,32618825879329,0), 
  (433414800,24063805319933,1), (434735219,8961923860579,0), (434775600,15644374550183,1), (436306500,37699886278433,1), (441069300,8231878584308,1), (442389719,22064208055579,0), 
  (447492719,16786899143704,1), (448553700,3961504476308,0), (455147219,29889183338704,0), (457698719,6232281319954,1), (463862700,14334146130683,0), (464032800,2772593503058,0), 
  (465353219,19334565514954,1), (465393600,36389657858933,0), (470456219,14057256603079,0), (471687300,28977161893058,0), (473007719,32436849709954,0), (474579000,576747725933,0), 
  (480662219,3502638779329,1), (480702600,4725804387683,0), (494480700,35079429439433,0), (494650800,23517876811808,1), (495971219,29707207169329,0), (501074219,24429898257454,0), 
  (503625719,772996238704,1), (505197000,21322031034683,0), (509789700,3415575968183,0), (511280219,13875280433704,0), (516383219,8597971521829,1), (518975100,9639160960808,1), 
  (524037719,21700255716829,1), (525098700,13788217622558,0), (525268800,2226664994933,1), (531692219,34802539911829,1), (534243719,11145637893079,0), (535815000,30819217808,1), 
  (540577800,12599306649308,0), (541898219,24247922088079,1), (549552719,37350206283079,0), (549593100,30384444269558,1), (557247600,14552517533933,0), (558778500,36608029262183,0), 
  (563371200,18701574195683,0), (564861719,21518279547454,0), (571025700,2869647460058,0), (572516219,34620563742454,0), (572556600,24925159188308,0), (574087500,4944175790933,0), 
  (577619219,29343254830579,0), (578680200,29074215850058,0), (580170719,5686352811829,1), (581742000,31148744180933,1), (585273719,409043899954,0), (587865600,35297800842683,0), 
  (589396500,15316817445308,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (54970801318125, 4687239380266, [
  (5103000,24438652840891,1), (7144200,10350897697891,1), (11226600,37146188730016,1), (13737719,43299305744108,0), (21432600,21678214333141,1), (25515000,48473505365266,0), 
  (26308800,24671333481391,0), (31638600,6210239936266,1), (35721000,33005530968391,0), (36514800,9203359084516,1), (40386719,6308372100983,0), (44355719,47582744807858,1), 
  (45489719,43669479490358,0), (45927000,17537556571516,1), (52050600,30245092460641,0), (54561719,12363356950358,0), (55695719,8450091632858,0), (59664719,49724464339733,1), 
  (62029800,52989625069516,1), (72235800,37521650672641,1), (74973719,51866183871608,0), (80076719,34256489942858,0), (91854000,30387873762766,1), (100488719,18788515545983,0), 
  (108183600,27627435255016,0), (110694719,38539929006608,0), (112266000,54422726287141,1), (114307200,40334971144141,0), (118389600,12159460858141,0), (120900719,3320541149108,1), 
  (122034719,54378077149733,0), (127137719,36768383220983,0), (131106719,23071954609733,1), (132678000,23486777493391,1), (134719200,9399022350391,1), (136209719,5462260680983,0), 
  (138574800,19436019070141,0), (141312719,42823368070358,0), (146415719,25213674141608,0), (148780800,3968044673266,0), (160234200,53185288335391,1), (169192800,28002897197641,1), 
  (171930719,47106807134108,0), (180646200,22249339541641,0), (182136719,11887419276608,0), (192342719,31638832737233,1), (197445719,14029138808483,0), (198579719,10115873490983,1), 
  (199017000,5401145890891,1), (203682719,47476980880358,0), (204913800,1350387467641,1), (212754719,16170858340358,1), (217857719,53531965729733,1), (220449600,22392120843766,1), 
  (224532000,49187411875891,1), (226573200,35099656732891,0), (243372719,20454297404108,0), (245737800,49420092516391,1), (253578719,40205710864733,0), (255943800,33952118119516,1), 
  (261273600,15491024574391,0), (267397200,28198560463516,1), (270021719,38434165079108,0), (271479600,23050177516,0), (280227719,3214777221608,0), (286788600,4306489241266,1), 
  (289299719,26879455999733,1), (292912200,17014025130391,0), (294402719,9269762070983,1), (296994600,43809316162516,0), (303118200,1546050733516,0), (312076800,31334460913891,1), 
  (313324200,41048877654766,0), (317406600,12873367368766,1), (321489000,39668658400891,0), (322282800,15866486517016,1), (327612600,52376194290016,1), (331257719,47001043206608,0), 
  (335226719,33304614595358,1), (341463719,11781655349108,1), (345432719,53056028055983,0), (347797800,4681951183891,0), (349045200,14396367924766,0), (350535719,35446334127233,0), 
  (357210000,13016148670891,1), (369457200,38431220449141,1), (373539600,10255710163141,0), (396462719,41871492722858,1), (401565719,24261798794108,1), (402699719,20348533476608,1), 
  (411771719,44013212254733,1), (421977719,8793824397233,1), (442389719,48296651318483,0), (446002200,4877614449766,0), (450084600,31672905481891,1), (452595719,13077263460983,1), 
  (454167000,3497395195891,1), (454960800,34666024630141,1), (456208200,44380441371016,0), (460290600,16204931085016,0), (467904719,15218982992858,0), (469038719,11305717675358,0), 
  (470269800,38949463693891,1), (473007719,52580090382233,0), (474141719,48666825064733,0), (474579000,27532247720266,0), (478110719,34970396453483,0), (480702600,40239783609391,0), 
  (483213719,17360702524733,1), (484347719,13447437207233,0), (485805600,5020395751891,1), (488316719,54721809914108,0), (491929200,17727931641016,1), (493419719,37112115985358,1), 
  (498522719,19502422056608,1), (506217600,29055248276266,1), (511093800,32048367424516,1), (522547200,26294809768516,0), (539346719,43537274580983,1), (540918000,9446616117766,1), 
  (542959200,50329662292891,1), (549552719,8317886723483,1), (550686719,4404621405983,0), (564861719,10459606255358,1), (569964719,47820713644733,0), (572556600,10969616673766,1), 
  (575067719,30211019715983,1), (576201719,26297754398483,0), (578680200,23677152562891,0), (582762600,50472443595016,1), (585273719,49962433176608,1), (599092200,47712005087266,1), 
  (608050800,22529613949516,0), (609298200,32244030690391,1), (610788719,16884764850983,0), (613380600,4068520404391,1), (615891719,54245872240358,1), (624607200,36527469754141,1), 
  (631200719,1416790454108,1), (632334719,52474326454733,1), (634813200,21059495357266,1), (636303719,38777897843483,1), (641406719,21168203914733,0), (643771800,50847905537641,1), 
  (646509719,3558509985983,0), (649101600,32386811992516,1), (652746719,37006352057858,1), (656715719,23309923446608,0), (659307600,16918837595641,1), (664183800,19911956743891,0), 
  (672024719,25451642978483,0), (679719600,40953690120016,1), (687333719,27593362510358,0), (692436719,9983668581608,1), (698673719,43431510653483,0), (702642719,29735082042233,1), 
  (707745719,12125388113483,0), (712848719,49486495502858,0), (717951719,31876801574108,0), (721564200,27008716279141,0), (733260719,34018521105983,0), (741976200,51043568803516,1), 
  (767491200,39859033470391,0), (770115719,16779000923483,0), (774084719,3082572312233,1), (775656000,38478814216516,0), (776449800,14676642332641,0), (779187719,40443679701608,0), 
  (781779600,51186350105641,0), (785424719,18920720455358,0), (785862000,23010839819641,1), (789393719,5224291844108,0), (790527719,1311026526608,1), (791985600,35718375708766,1), 
  (795630719,38672133915983,0), (796068000,7542865422766,1), (799599719,24975705304733,1), (822603600,44285253836266,1), (835320719,11649450439733,0), (841557719,45097292511608,1), 
  (850629719,13791169971608,0), (855732719,51152277360983,0), (858324600,17632744106266,1), (881247719,18074609035358,1), (884860200,54375132519766,0), (886350719,464915106608,1), 
  (899148600,10731647836891,1), (904251600,30483061297516,0), (906762719,39967742027858,0), (910375200,43190597186641,1), (920581200,27722622789766,1), (929539800,2540231652016,1), 
  (934869600,39049939425016,1), (937380719,44251181091608,0), (938514719,40337915774108,0), (947586719,9031793234108,1), (949158000,50377256060266,1), (965260800,30858523240141,0), 
  (969570000,19441307266516,1), (976714200,25104965584141,1), (980796600,51900256616266,0), (985672800,54893375764516,1), (995878800,39425401367641,0), (998616719,52818059219108,0), 
  (1001208600,20964307822516,1), (1003719719,35208365290358,0), (1006084800,23957426970766,1), (1007332200,33671843711641,0), (1009956719,13685406044108,0), (1013925719,54959778750983,1), 
  (1016290800,8489452573891,1), (1021620600,44999160346891,0), (1027744200,2735894917891,1), (1029234719,2130696964733,0), (1039440719,21882110425358,1), (1043053200,7019333981641,0), 
  (1044543719,4272416496608,1), (1047135600,33814625013766,1), (1053259200,46522160902891,1), (1062217800,21339769765141,1), (1071630000,29673967252141,0), (1072423800,5871795368266,0), 
  (1081398719,42003697632233,1), (1081836000,14205992855266,0), (1083877200,118237712266,1), (1085367719,28307269020983,0), (1086501719,24394003703483,1), (1095573719,48058682481608,1), 
  (1108144800,34190086956391,1), (1108371600,50948381268766,1), (1117557000,42524284443391,0), (1119598200,28436529300391,0), (1123680600,261019014391,0), (1136397719,17122733687858,1), 
  (1144092600,24295871538766,0), (1154298600,8827897141891,0), (1156809719,1654759290983,1), (1167015719,21406172751608,1), (1172118719,3796478822858,0), (1174710600,32862749666266,1), 
  (1177221719,41157586212233,0), (1178793000,4687239380266,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (79402268570625, 28189173491104, [
  (129719,75808859265452,0), (340200,55206568770979,0), (1360800,56856486039979,1), (1830719,24248944609202,1), (2721600,6121530018229,0), (3742200,7771447287229,1), 
  (4422600,61806237846979,0), (5103000,36438759836104,0), (5232719,531383867327,1), (5443200,63456155115979,1), (6933719,28373737781702,0), (7144200,39738594374104,0), 
  (8164800,41388511643104,0), (8505000,68405906922979,1), (8634719,56216091696077,1), (10335719,4656177039827,0), (11226600,46338263450104,1), (11566800,73355658729979,1), 
  (11907000,20970785439229,1), (12927600,22620702708229,0), (13267800,49638097988104,0), (13737719,60340884868577,1), (14628600,78305410536979,0), (16329600,54587849795104,1), 
  (16669800,2202976504354,0), (17010000,29220371784229,0), (17139719,36623324126702,1), (17350200,56237767064104,0), (18840719,64465678041077,1), (19051200,32520206322229,1), 
  (19731600,7152728311354,1), (20541719,12905763384827,0), (22242719,40748117299202,1), (23133600,39119875398229,1), (23473800,66137270678104,0), (24154200,40769792667229,0), 
  (24834600,15402314656354,1), (25644719,17030556557327,0), (27345719,44872910471702,0), (27556200,72736939754104,1), (28576800,74386857023104,1), (29046719,72715264386077,1), 
  (29257200,49019379012229,0), (30618000,77686691561104,1), (30747719,21155349729827,0), (30958200,25301818270354,1), (31638600,79336608830104,1), (32448719,48997703644202,1), 
  (33339600,55619048088229,0), (34020000,30251570077354,1), (35040600,31901487346354,1), (35380800,58918882626229,1), (35850719,25280142902327,1), (36061200,33551404615354,0), 
  (37551719,53122496816702,1), (38782800,11483761142479,0), (39252719,1562582160452,1), (40143600,40151073691354,0), (40483800,67168468971229,1), (40824000,14783595680479,0), 
  (40953719,29404936074827,1), (41164200,41800990960354,1), (42654719,57247289989202,0), (42865200,18083430218479,1), (43545600,72118220778229,1), (43885800,19733347487479,1), 
  (44355719,5687375332952,0), (45927000,23033182025479,0), (47287800,51700494574354,1), (47628000,78717889854229,0), (48988800,27982933832479,1), (49458719,9812168505452,0), 
  (50349600,56650246381354,1), (51159719,37654522419827,1), (52050600,32932685639479,0), (52860719,65496876334202,0), (54091800,36232520177479,0), (54561719,13936961677952,0), 
  (54772200,10865042166604,0), (55452600,64899832726354,1), (56133000,39532354715479,0), (56262719,41779315592327,0), (57153600,41182271984479,0), (57963719,69621669506702,0), 
  (59664719,18061754850452,0), (59875200,19114628511604,1), (61365719,45904108764827,1), (63066719,73746462679202,1), (64297800,52731692867479,0), (64767719,22186548022952,1), 
  (64978200,27364214856604,0), (66339000,56031527405479,0), (66468719,50028901937327,0), (66679200,3646654114729,0), (68040000,32313966663604,1), (69870719,26311341195452,0), 
  (70761600,10246323190729,0), (71571719,54153695109827,0), (73272719,2593780453577,1), (74503800,69230865557479,1), (75184200,43863387546604,1), (76204800,45513304815604,0), 
  (76674719,58278488282327,0), (76885200,20145826804729,0), (78246000,48813139353604,0), (78375719,6718573626077,0), (80967600,26745495880729,1), (81648000,1378017869854,0), 
  (81777719,62403281454827,1), (81988200,28395413149729,0), (82668600,3027935138854,0), (83008800,30045330418729,1), (83349000,57062725698604,1), (83478719,10843366798577,0), 
  (84369600,58712642967604,0), (85179719,38685720712952,0), (86070600,34995082225729,0), (86880719,66528074627327,1), (87091200,36644999494729,1), (88111800,38294916763729,0), 
  (88452000,65312312043604,1), (88581719,14968159971077,0), (88792200,12927438752854,1), (90282719,42810513885452,1), (91854000,17877190559854,1), (93684719,19092953143577,1), 
  (94575600,75211815657604,0), (94915800,22826942366854,0), (95256000,49844337646729,0), (95385719,46935307057952,1), (95596200,76861732926604,1), (96276600,51494254915729,0), 
  (97086719,74777660972327,1), (98787719,23217746316077,0), (100018800,31076528711854,1), (100359000,58093923991729,1), (100488719,51060100230452,0), (102400200,61393758529729,1), 
  (103890719,27342539488577,0), (104101200,37676197787854,0), (104781600,12308719776979,0), (105591719,55184893402952,1), (106482600,67993427605729,0), (106822800,15608554314979,1), 
  (107292719,3624978746702,1), (107503200,69643344874729,1), (108183600,44275866863854,0), (108523800,71293262143729,1), (108993719,31467332661077,0), (110694719,59309686575452,0), 
  (111585600,76243013950729,1), (111925800,23858140659979,0), (112266000,50875535939854,1), (112395719,7749771919202,0), (114096719,35592125833577,0), (114307200,54175370477854,0), 
  (114987600,28807892466979,0), (115797719,63434479747952,0), (117498719,11874565091702,0), (119410200,62424956822854,1), (120090600,37057478811979,0), (120900719,67559272920452,1), 
  (122601719,15999358264202,1), (122812200,14989835339104,0), (123492600,69024625898854,1), (124302719,43841712178577,1), (125874000,19939587146104,0), (126003719,71684066092952,1), 
  (126894600,21589504415104,0), (127234800,48606899694979,1), (127704719,20124151436702,0), (128595600,77274212243854,0), (128935800,24889338953104,0), (129405719,47966505351077,0), 
  (129616200,78924129512854,0), (130296600,53556651501979,0), (130636800,1171778211229,0), (130977000,28189173491104,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (126109485376875, 34517116017502, [
  (13737719,77609065676201,0), (18330419,124777288778201,1), (21902519,91402859314826,0), (27515819,93004249605326,1), (27556200,96097851734002,0), (65828700,83541496047127,0), 
  (67829519,58647148827326,1), (73442819,60248539117826,1), (84199500,82558824732502,1), (90793019,42269293583576,1), (92024100,14414815173877,1), (96406319,43870683874076,1), 
  (101039400,92167166475502,0), (113756519,25891438339826,1), (114817500,122957534333752,1), (116348400,112366521276127,1), (122472000,70002469045627,0), (122642100,54813524775127,1), 
  (130126500,17047403757502,1), (131657400,6456390699877,0), (133147919,42888012559451,1), (139311900,79610810788627,0), (142333319,11114973386576,0), (146966400,26655745500502,1), 
  (150028200,5473719385252,0), (180646200,45872428986502,1), (202038419,119863932205076,0), (211223819,88090893032201,0), (214326000,65089112472502,0), (214496100,49900168202002,0), 
  (220409219,56317853859326,0), (228574019,70111647497951,0), (234187319,71713037788451,0), (244944000,105487822073752,1), (246474900,94896809016127,0), (252768600,37343812515127,0), 
  (257150819,55335182544701,1), (270928919,70730366473826,1), (274501019,37355937010451,0), (280114319,38957327300951,0), (284747400,82340453329252,0), (295463700,8203361925877,1), 
  (297464519,20978081766701,0), (303118200,81357782014627,1), (316855919,37974655986326,0), (318427200,101557136815252,0), (333736200,121756491615877,1), (335226719,100538063017451,1), 
  (349004819,115933246946576,1), (349045200,15846361039627,1), (371968319,99555391702826,0), (375070500,88018109813752,0), (375240600,72829165543252,1), (389318519,81576146168576,1), 
  (394931819,83177536459076,1), (412282019,65198290924826,1), (414873900,64870741069252,1), (417895319,66799681215326,0), (431673419,82194865144451,1), (440858819,50421825971576,1), 
  (440899200,10933004466502,0), (450044219,18648786798701,0), (456208200,31132359267127,1), (471517200,51331714067752,1), (477600419,49439154656951,0), (479171700,124486134156502,0), 
  (518934719,95624706444326,1), (520676100,75558808083877,0), (522036900,80156739296752,1), (523527419,16683444169451,0), (532712819,111019890373451,0), (550063019,93040644839201,1), 
  (578680200,66617712295252,0), (586334700,13662647007127,0), (587825219,46491140713076,0), (592417919,93659363815076,0), (595990019,60284934351701,1), (601603319,61886324642201,1), 
  (601643700,33862001807752,1), (620014500,32879330493127,0), (624607200,1106291320252,1), (642978000,123620005627,1), (652163400,62687027036752,0), (658457100,5134030535752,0), 
  (670493819,12752758910951,0), (675126900,29931316549252,0), (682781400,103085736638002,0), (684271919,28147942840076,0), (693457319,122484389044076,0), (710807519,104505143509826,0), 
  (730198919,121501717729451,0), (731770200,16392289547752,1), (756734519,71749433022326,0), (773104500,108763393122502,0), (773274600,93574448852002,1), (776125919,88746007241951,0), 
  (780759000,55808327834377,0), (782289900,45217314776752,0), (788583600,113773803652627,0), (797598900,65416669577377,1), (799089419,72368151998201,1), (817460219,8822073652451,1), 
  (838933200,31678287775252,0), (840423719,118553703785576,1), (854242200,51877642575877,0), (863387219,102175848541826,0), (877165319,117571032470951,1), (895746600,2950316503252,0), 
  (900128819,101193177227201,0), (913906919,116588361156326,1), (920070900,100902022605502,1), (926194500,58537970375002,1), (926364600,43349026104502,0), (932277719,53042282810576,1), 
  (934019100,116503446193252,0), (940442519,66836076449201,1), (941503500,78737325175627,0), (941673600,63548380905127,0), (950688900,15191246829877,1), (959833919,83832650668826,0), 
  (976714200,87362995604002,1), (984368700,34407930315877,0), (992023200,107562350404627,1), (999677700,54607285116502,1), (1005760919,51076940181326,1), (1009333019,17702510717951,1), 
  (1014946319,19303901008451,1), (1014986700,74806639917127,0), (1024131719,113640347212451,0), (1032296519,1324655474201,0), (1033527600,58635024332002,1), (1037909819,2926045764701,1), 
  (1050197400,83432310345502,1), (1051687919,18321229693826,0), (1056491100,25879313844502,1), (1057851900,30477245057377,1), (1065506400,103631665146127,0), (1078223519,94678430363576,1), 
  (1079284500,8312547627502,0), (1083836819,96279820654076,0), (1086939000,81466967716252,0), (1088469900,70875954658627,0), (1097614919,111675004583201,0), (1103778900,91075309459252,0), 
  (1111433400,38120244171127,1), (1122149700,90092638144627,0), (1138949219,31751070993701,1), (1145113200,57336927657127,0), (1152727319,47146254922826,1), (1152767700,4381862369002,1), 
  (1160422200,77536282457752,1), (1161912719,15373215749951,0), (1163654100,41165312072002,1), (1166505419,62541438851951,0), (1175690819,30768399679076,0), (1178793000,76553611143127,0), 
  (1184876219,125104845883076,1), (1187978400,13007532797377,0), (1193041019,12789154144826,0), (1194272100,81564021673252,0), (1210941900,106361307686752,0), (1216004519,122520784277951,1), 
  (1218596400,53406242398627,1), (1221617819,124122174568451,1), (1226250900,451177110502,0), (1230803219,92349135395576,0), (1235395919,13407873120701,0), (1241559900,20650531911127,0), 
  (1244621700,125577991172752,1), (1253766719,75971280151826,1), (1261931519,89765073790451,1), (1267544819,91366464080951,1), (1267585200,92822280685252,1), (1284895019,73387218546701,1), 
  (1301435100,96850019900752,1), (1322657219,26837714420576,0), (1324398600,64094309413252,1), (1325759400,68692240626127,0), (1327249919,74005937522576,0), (1339707600,84293664213877,1), 
  (1347362100,31338598925752,0), (1348722900,35936530138627,1), (1355016600,104493019014502,1), (1359398819,25855043105951,0), (1382362319,9477187862201,1), (1396140419,24872371791326,1), 
  (1399712519,117607427704826,0), (1405325819,119208817995326,0), (1413020700,95551923225877,1), (1419103919,8494516547576,1), (1422676019,101229572461076,1), (1423907100,6225887552002,1), 
  (1428289319,102830962751576,1), (1428329700,115751278026502,1), (1431561600,79380307640752,0), (1435984200,62796212738377,0), (1442067419,118226146680701,0), (1455885900,51222528366127,0), 
  (1460438219,54680068334951,1), (1478849400,18466817878627,1), (1487994419,85470436193201,0), (1497179819,53697397020326,0), (1506365219,21924357847451,0), (1512529200,37683501364627,1), 
  (1514530019,35718151486076,0), (1535492700,4927790877127,1), (1543147200,78082210965877,0), (1552292219,115278132736826,0), (1556884919,36336870461951,0), (1560457019,2962440998576,0), 
  (1566070319,4563831289076,1), (1569172500,24144474363127,0), (1569342600,8955530092627,0), (1573765200,118480920567127,0), (1575255719,98900277493076,0), (1576827000,97298894451877,0), 
  (1579848419,19959015218201,0), (1584651600,29154884893252,1), (1589033819,114295461422201,1), (1593666900,106907236194877,1), (1599960600,49354239693877,0), (1601321400,53952170906752,0), 
  (1602811919,3581159974451,0), (1607445000,11588118676252,1), (1616630400,74151525707377,0), (1647248400,114550235308627,0), (1652311019,63560505400451,0), (1657924319,65161895690951,0), 
  (1657964700,40413143905252,1), (1667109719,33388856518076,1), (1673273700,60612498705877,1), (1711546200,48056143019002,1), (1717629419,47801369132576,0), (1721201519,14426939669201,1), 
  (1722262500,100028536992502,0), (1730087100,31884527433877,1), (1737571500,120227891793127,1), (1745226000,67272826505002,0), (1745396100,52083882234502,1), (1749778319,125759960092826,1), 
  (1763556419,15045658645076,0), (1768189500,34517116017502,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (126109485376875, 12954933252739, [
  (4552319,74531595982082,1), (6083219,75951010103207,1), (13737719,83048080708832,0), (22963500,55537356886489,0), (45927000,98119780520239,0), (55112400,115152749973739,0), 
  (58133819,124211090221457,0), (62046119,71789821696832,0), (62726519,2359847207957,0), (77355119,85983962908082,0), (91854000,57175142410864,1), (109204200,47312034030739,0), 
  (110224800,91241081317864,1), (132167700,89894457664489,1), (134678819,69072310900832,0), (136209719,70491725021957,1), (142333319,76169381506457,1), (146966400,33263473754989,1), 
  (155131200,6367395921364,1), (160744500,58812927935239,1), (162235019,94621765081082,0), (165296819,97460593323332,1), (166827719,98880007444457,1), (169929900,75845897388739,0), 
  (201058200,91532243188864,0), (215816519,18191773943582,1), (223471019,25288844549207,0), (224021700,8005181445739,1), (225042300,51934228732864,1), (226532819,28127672791457,0), 
  (230445119,101815889643707,1), (238820400,77483682913114,1), (252598500,103033137093364,0), (261783900,120066106546864,0), (269948700,93170028713239,0), (284026619,25385898506207,0), 
  (287768819,84904237636457,1), (295423319,92001308242082,0), (296954219,93420722363207,1), (299335619,39580039717457,1), (303077819,99098378847707,0), (307670519,103356621211082,1), 
  (315325019,110453691816707,0), (330674400,121703892071239,1), (339859800,12627376147864,0), (344452500,21143860874614,1), (353637900,38176830328114,0), (361252019,26926630073582,1), 
  (361802700,11280752494489,0), (376561019,41120771284832,0), (379622819,43959599527082,0), (383535119,117647816379332,0), (384215519,48217841890457,1), (385786800,97792223415364,1), 
  (399564900,123341677595614,0), (407729700,96445599761989,1), (408750300,14265161672239,1), (422528400,39814615852489,1), (430693200,12918538018864,1), (431713800,56847585305989,1), 
  (442389719,102155578493207,0), (448513319,107833234977707,1), (453656700,55500961652614,0), (457698719,116349719704457,1), (459270000,107946493666489,1), (460080119,62509037058707,1), 
  (468455400,124979463119989,1), (491418900,41452401376864,1), (505197000,67001855557114,1), (513661619,112188531298082,0), (517403819,45597385051457,1), (529651019,56952698020457,0), 
  (540367319,66888596868332,1), (544279619,14467328343707,0), (546531300,17540732720989,1), (560309400,43090186901239,0), (591437700,58776532701364,0), (592458300,102705579988489,0), 
  (593948819,116568091107707,1), (603134219,125084575834457,1), (605515619,71243893188707,1), (614401200,101358956335114,1), (620014500,27695002972114,0), (638385300,61760941879114,1), 
  (667432019,58590483544832,1), (670493819,61429311787082,0), (675086519,65687554150457,1), (675126900,3783334316239,0), (679679219,69945796513832,1), (682741019,72784624756082,1), 
  (688905000,29332788496489,1), (698050019,86978765967332,0), (730239300,105981151037239,0), (748569719,7709946587582,1), (754693319,13387603072082,1), (763878719,21904087798832,1), 
  (766260119,94172890529957,1), (775145700,21107465640739,0), (776166300,65036512927864,0), (779187719,36098229010082,1), (780759000,73552997654614,0), (789944400,90585967108114,1), 
  (803722500,116135421288364,1), (812907900,7058905364989,1), (821072700,106272312908239,1), (823583819,77261238522707,1), (826686000,32608359545239,1), (831238319,84358309128332,1), 
  (835831019,88616551491707,1), (835871400,49641328998739,0), (850459619,46131181814957,1), (858794519,109907763308582,0), (858834900,92223752632489,1), (868020300,109256722085989,1), 
  (881798400,8696690889364,1), (890983800,25729660342864,0), (904721519,26380701565457,1), (912376019,33477772171082,0), (912926700,24383036689489,1), (913947300,68312083976614,1), 
  (920030519,40574842776707,1), (927004619,117101887871207,1), (930746819,50510741624582,0), (959874300,27367445867239,1), (964467000,35883930593989,1), (973652400,52916900047489,0), 
  (980586119,40671896733707,0), (981817200,26020822213864,1), (987430500,78466354227739,0), (995895119,54866037944957,1), (999637319,114384377075207,0), (1001168219,115803791196332,0), 
  (1004230019,118642619438582,1), (1004780700,68603245847614,1), (1011884519,125739690044207,1), (1019579400,11972261938114,0), (1028764800,29005231391614,1), (1051728300,71587655025364,0), 
  (1053218819,37954385937707,0), (1056321000,80104139752114,0), (1057811519,42212628301082,1), (1065466019,49309698906707,0), (1065506400,97137109205614,1), (1070058719,53567941270082,1), 
  (1073120519,56406769512332,1), (1073671200,70241031371989,1), (1076182319,59245597754582,1), (1096634700,112823455005739,1), (1111433400,56192471096239,1), (1125211500,81741925276489,0), 
  (1129763819,108925091993957,1), (1131294719,110344506115082,1), (1145072819,123119233205207,1), (1148175000,124324348910239,0), (1152727319,4106818433957,1), (1157320019,8365060797332,0), 
  (1157360400,15247832986864,1), (1160381819,11203889039582,1), (1161912719,12623303160707,1), (1180323900,57830256620614,0), (1188488700,30934178786989,1), (1189509300,74863226074114,1), 
  (1210221119,1365044148707,0), (1210901519,58044555036707,1), (1212472800,117445649707864,1), (1213963319,60883383278957,1), (1217875619,8462114754332,0), (1230803219,76496938611332,0), 
  (1234415700,116099026054489,1), (1235436300,33918587964739,0), (1236926819,82174595095832,1), (1241519519,86432837459207,0), (1272177900,102050465778739,0), (1287446519,2905775716082,1), 
  (1299693719,14261088685082,1), (1302075119,86529891416207,0), (1310410019,24196987532957,1), (1318064519,31294058138582,0), (1349233200,76792173469489,0), (1350253800,120721220756614,0), 
  (1359398819,69618239408957,0), (1363311119,17196970884332,0), (1370965619,24294041489957,0), (1373217300,37194159013489,0), (1374707819,83812380620207,0), (1377810000,45710643740239,0), 
  (1382362319,90909451225832,0), (1386955019,95167693589207,0), (1386995400,62743613193739,0), (1391547719,99425935952582,0), (1418123700,78429958993864,1), (1432922400,21798975084364,0), 
  (1442107800,38831944537864,0), (1445129219,22995944815082,1), (1460438219,37190086026332,0), (1471154519,47125984874207,0), (1508746619,25931827014332,0), (1509977700,122650168151989,1), 
  (1510998300,40469730062239,1), (1516401119,33028897619957,0), (1520143319,92547236750207,1), (1524736019,96805479113582,1), (1524776400,66019184242489,0), (1531710119,47223038831207,0), 
  (1532390519,103902549719207,1), (1533961800,83052153695989,0), (1539364619,54320109436832,1), (1540045019,110999620324832,0), (1543106819,113838448567082,0), (1547739900,108601607876239,1), 
  (1555904700,81705530042614,1), (1556925300,125634577329739,1), (1578868200,124287953676364,1), (1584481500,50624000313364,0), (1593626519,34569629187332,0), (1593666900,67656969766864,0), 
  (1601281019,41666699792957,1), (1602852300,84689939220364,1), (1608255119,118193744887457,1), (1608935519,48763770398582,0), (1611997319,51602598640832,0), (1613528219,53022012761957,1), 
  (1616630400,110239393400614,0), (1623564119,6278400721832,0), (1639593900,26712331657489,1), (1653372000,52261785837739,1), (1680887819,115476234091457,1), (1684800119,63054965566832,1), 
  (1685480519,119734476454832,1), (1685520900,111877178924989,0), (1692454619,70152036172457,0), (1708484400,28350117181864,1), (1717669800,45383086635364,0), (1739612700,44036462981989,1), 
  (1740633300,87965510269114,1), (1746036119,119831530411832,0), (1754371019,57498626528582,0), (1754411400,113514964449364,0), (1762025519,64595697134207,0), (1763596800,4438448525989,1), 
  (1766618219,68853939497582,1), (1768189500,12954933252739,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (126109485376875, 39048450581942, [
  (9145019,104969273179171,0), (13737719,88263860830546,0), (15778919,108863563203796,1), (22963500,124213297849442,1), (30618000,26492094895067,0), (36701219,4736799087421,1), 
  (38272500,54880377317567,0), (38742419,25336501460671,1), (47628000,117601497028817,1), (59664719,47319222721171,0), (68850119,13908398023921,1), (68890500,42324021630692,0), 
  (105591719,6374584611796,0), (123962519,65662420594171,1), (153090000,102376157524442,1), (160704119,58128607182046,0), (160744500,4654954570067,1), (170100000,67376074281317,0), 
  (174482219,8012370136171,0), (176053500,61431519415067,0), (183667619,100711030815796,0), (199486919,71194496143171,1), (200718000,54819718594442,0), (206671500,48875163728192,1), 
  (221980500,105651728573192,1), (229635000,7930525618817,1), (238780019,26355568009171,1), (245413919,30249858033796,1), (252558119,102348816340171,0), (252598500,93095372886317,1), 
  (266336219,52232579294296,0), (267907500,23762452354442,1), (275521619,18821754597046,0), (275562000,52150734776942,1), (283216500,80539017199442,0), (292572000,17150651533817,1), 
  (298525500,11206096667567,0), (337267919,74470067191921,0), (344412119,20459540121421,1), (344452500,55426305825692,0), (352107000,83814588248192,0), (353597519,113158200801046,1), 
  (358190219,96452788452421,1), (367375619,63041963755171,0), (390379500,99646514983817,1), (399524519,72213562691671,0), (406158419,76107852716296,1), (413302619,22097325645796,0), 
  (420997500,87090159296942,1), (422488019,114795986325421,1), (429121919,118690276350046,0), (436266119,64679749279546,1), (445451519,31268924582296,0), (451615500,74533803610067,1), 
  (466924500,5200883078192,1), (473007719,57145935867421,1), (476280000,67922002789442,1), (482193119,23735111170171,1), (482233500,61977447923192,1), (497542500,118754012768192,0), 
  (498012419,120328061874421,1), (505156619,66317534803921,1), (518934719,16201297758046,1), (520975919,36801000131296,1), (522207000,112142211947567,1), (528160500,106197657081317,0), 
  (551124000,65253018971942,0), (552825000,99585856260692,1), (560269019,118071557374171,1), (574047119,67955320328296,1), (583443000,87029500573817,1), (597051000,109473228130067,1), 
  (606196019,77126919264796,0), (612829919,81021209289421,1), (629370000,5140224355067,1), (633752219,103003930549921,1), (635323500,125305154865692,1), (642978000,27583951911317,0), 
  (650632500,55972234333817,0), (652123019,36182281155421,0), (658756919,40076571180046,0), (673596000,15027596224442,0), (688864619,28648467743296,0), (690606000,106136998358192,1), 
  (696559500,100192443491942,1), (702642719,104641716074296,1), (704214000,2471240537567,0), (734832000,116024370227567,0), (736533000,24247722139442,0), (743977019,80402490313546,1), 
  (757795500,75079732118192,1), (765450000,103468014540692,1), (773574419,769718595046,1), (789904019,39457852204171,0), (794496719,22752439855546,1), (796068000,90911658853817,1), 
  (803682119,115451100535171,1), (803722500,119299941276317,0), (811377000,21578738321942,0), (817460219,65334863489296,0), (826645619,31924038792046,1), (826686000,78355303166942,0), 
  (834340500,106743585589442,1), (840423719,107917287123046,0), (842464919,2407504119421,1), (849609119,74506462425796,0), (857304000,65798947480067,1), (864958500,94187229902567,0), 
  (872572619,117088886059546,1), (881758019,83678061362296,0), (895536119,33561824316421,1), (904721519,150999619171,1), (918540000,40686236106317,1), (926194500,69074518528817,1), 
  (927685019,42733423252921,0), (934318919,46627713277546,1), (935550000,5686152863192,1), (941503500,125851083373817,1), (949158000,28129880419442,1), (958513500,90851000130692,0), 
  (964467000,84906445264442,1), (973612019,1788785143546,0), (978204719,111192858171796,1), (979776000,15573524732567,1), (980245919,5683075168171,0), (987390119,77782033474546,1), 
  (1001168219,27665796428671,1), (1003209419,48265498801921,1), (1018048500,31405451468192,1), (1033317119,36837395365171,0), (1042502519,3426570667921,1), (1056321000,47237378203817,0), 
  (1065466019,46008994301671,1), (1070058719,29303581953046,1), (1079244119,122002242632671,0), (1079284500,6292740094442,1), (1096294500,97402142228192,1), (1117557000,22124666830067,1), 
  (1125171119,81057604523296,1), (1138949219,30941367477421,0), (1140520500,107289514097567,0), (1148175000,9568311143192,0), (1155829500,37956593565692,0), (1157530500,72289430854442,1), 
  (1161912719,73523791111171,0), (1163953919,94123493484421,0), (1171098119,40112966413921,0), (1172839500,2956510322567,0), (1178793000,123121440833192,1), (1186447500,25400237878817,1), 
  (1194061619,82695390047671,1), (1194102000,53788520301317,1), (1203247019,49284565350421,0), (1224720000,41232164614442,0), (1226210519,91866988984171,0), (1232374500,69620447036942,1), 
  (1247683500,287526505067,0), (1249174019,8339927241046,0), (1262992500,57064091350067,0), (1285915619,806113828921,1), (1293610500,44507735663192,0), (1295311500,78840572951942,1), 
  (1301734919,97399064533171,1), (1324698419,13872002790046,1), (1325929500,66284217265067,0), (1331883000,60339662398817,0), (1339537500,88727944821317,1), (1347192000,117116227243817,0), 
  (1347661919,56454426423796,1), (1354846500,19395024289442,0), (1356547500,53727861578192,0), (1363991519,95142560032921,1), (1386955019,11615498289796,0), (1387165500,41171505891317,0), 
  (1391547719,121019571318046,1), (1393588919,15509788314421,1), (1400733119,87608746620796,1), (1400773500,63615233447567,0), (1416552419,58092211948171,0), (1417783500,28615150204442,1), 
  (1433092500,85391715049442,1), (1439046000,79447160183192,0), (1446660119,46664108511421,1), (1454355000,10114239651317,0), (1455845519,13253283814171,1), (1462479419,17147573838796,0), 
  (1484973000,123667369341317,1), (1494328500,60279003675692,0), (1500282000,54334448809442,1), (1515591000,111111013654442,0), (1524736019,14891069338546,0), (1538514119,90884317669546,0), 
  (1540255500,104499212833817,0), (1547699519,57473492972296,1), (1554333419,61367782996921,1), (1561477619,7357255926421,1), (1561518000,29221737435692,1), (1570663019,100055916606046,0), 
  (1576827000,85998302280692,1), (1592136000,16665381748817,1), (1598219219,125932927891171,0), (1600260419,20423144887546,1), (1601491500,79386501460067,0), (1607404619,92522103193921,0), 
  (1607445000,73441946593817,0), (1616590019,59111278496671,0), (1622754000,4109026061942,0), (1623223919,63005568521296,0), (1630368119,8995041450796,1), (1638063000,60885590906942,1), 
  (1646187419,105587992155046,1), (1647418500,123606710618192,0), (1653331619,51577465084546,0), (1662727500,54273790086317,1), (1667109719,1461228038671,1), (1668681000,48329235220067,1), 
  (1678036500,111050354931317,0), (1699258619,10632826975171,0), (1699299000,35772879533192,0), (1714608000,92549444378192,0), (1722222119,53215250608921,0), (1729917000,23216523846317,0), 
  (1731407519,19804425911671,0), (1754371019,62386849545421,0), (1754581500,16604723025692,0), (1760535000,10660168159442,0), (1768149119,12270612499546,0), (1768189500,39048450581942,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (238206805711875, 65423240233058, [
  (340200,209172282294683,1), (1150319,44044115090329,1), (3099600,131167860299183,0), (8202600,143542239816683,1), (12376919,152938654844329,0), (13057319,58480891194079,0), 
  (13737719,202229933255704,0), (16707600,164166205679183,1), (17479919,159125844603079,1), (18160319,64668080952829,1), (18711000,110795965130558,0), (18878519,150234623764579,1), 
  (19180919,161188241189329,1), (20109600,172415792024183,0), (20752200,20462994652808,1), (23943719,214604312773204,0), (25212600,184790171541683,0), (29257200,41086960515308,1), 
  (30618000,139669517338058,1), (30747719,222853899118204,1), (35170319,85292046815329,0), (35888519,170858589627079,1), (37119600,213663723749183,0), (37589519,172920986213329,0), 
  (39803400,209584761611933,1), (42692519,179108175972079,0), (44906400,221959141129433,1), (47757719,5271059268829,1), (49669200,90584478585308,1), (51370200,94709271757808,1), 
  (54599519,193544952075829,0), (59664719,19707835372579,1), (59875200,115333237620308,0), (61236000,213915794443058,1), (61916400,25000267142558,1), (65107919,216872949018079,1), 
  (65788319,122415185367829,0), (66468719,27957421717579,1), (66506519,207981728179579,0), (68380200,135957203482808,0), (70891319,128602375126579,0), (71139600,57952781487308,0), 
  (73823400,53873819350058,0), (75524400,57998612522558,1), (76712519,220356107697079,1), (77014919,231309725121829,1), (78413519,222418504283329,1), (79644600,78576747349808,0), 
  (88149600,99200713212308,0), (88619519,234792883800829,0), (88921919,7539695513704,0), (90320519,236855280387079,1), (92534400,99246544247558,0), (95385719,63018163683829,0), 
  (96654600,119824679074808,1), (97297200,206078687415308,0), (98658000,66454438526183,1), (100526519,11022854192704,1), (100828919,21976471617454,0), (101039400,119870510110058,1), 
  (101509319,165725513679079,0), (105159600,140448644937308,0), (105591719,75392543201329,1), (105629519,17210043951454,0), (106860600,144573438109808,1), (107330519,19272440537704,0), 
  (109544400,140494475972558,0), (112735919,36413247721204,1), (118519319,186349479541579,0), (119410200,21494192945933,1), (121451400,169368028180058,1), (124642919,50850023824954,0), 
  (127915200,42118158808433,1), (131317200,50367745153433,0), (132678000,148950301976183,0), (134379000,153075095148683,1), (134508719,110453285167579,1), (135059400,202366373560058,0), 
  (137781000,161324681493683,0), (139179600,222944508387308,0), (139822200,70991711015933,0), (139951919,69411593101204,1), (140632319,213160635162829,0), (143051519,62582768848954,0), 
  (146966400,231239925767558,1), (148154519,68769958607704,1), (148456919,79723576032454,1), (151858919,83848369204954,0), (152069400,5407499573183,1), (154240319,229659807852829,1), 
  (154791000,202572613218683,1), (169079400,46655431298183,1), (169549319,10014571417204,0), (170229719,153763613478829,0), (170440200,145237988120933,1), (171801000,5613739231808,0), 
  (171968519,97643510815204,1), (172481400,54905017643183,1), (174900600,71358359297933,0), (175672919,112721921412454,0), (176353319,18264157762204,0), (177033719,162013199823829,1), 
  (177071519,103830700573954,0), (178945200,165861953983433,1), (180986400,75528983505683,0), (183875519,112080286918954,1), (187450200,186485919845933,1), (191910600,112606291022933,0), 
  (193363319,38888123624704,0), (194383919,135408283861204,0), (194594400,108527328885683,0), (195312600,120855877367933,1), (195782519,126517063022704,1), (195955200,207109885708433,0), 
  (197316000,67485636819308,1), (198714600,129105463712933,1), (199357200,215359472053433,0), (199486919,141595473619954,1), (200167319,47137709969704,1), (203817600,141479843230433,1), 
  (204460200,227733851570933,0), (204589919,147782663378704,1), (205821000,88109602681808,0), (205950719,197073941790079,1), (206501400,137400881093183,0), (207862200,235983437915933,0), 
  (211393919,156032249723704,0), (211604400,149775260610683,1), (212074319,61574486073454,0), (212754719,205323528135079,0), (214326000,108733568544308,0), (216496919,162219439482454,1), 
  (217177319,67761675832204,0), (219596519,155390615230204,0), (220109400,170399226473183,0), (221470200,30774977584058,0), (226573200,43149357101558,0), (228614400,191023192335683,0), 
  (229084319,82198451935954,1), (229975200,51398943446558,0), (230104919,178718612172454,1), (233377200,59648529791558,0), (234187319,88385641694704,0), (234435600,215726120335433,1), 
  (235207919,184905801931204,1), (239841000,170605466131808,1), (239970719,115067803204,0), (240310919,191092991689954,1), (240991319,96635228039704,0), (241882200,80272495654058,1), 
  (243410519,184264167437704,1), (243583200,84397288826558,0), (245413919,197280181448704,0), (246342600,6392866831058,0), (248513519,190451357196454,0), (249026400,2313904693808,0), 
  (252217919,205529767793704,0), (252898319,111072004143454,1), (255490200,113270841034058,1), (257320919,211716957552454,0), (258001319,117259193902204,0), (258892200,121520427379058,0), 
  (259021919,213779354138704,0), (259232400,27062663728808,0), (261954000,224227777374308,1), (263104319,123446383660954,0), (263352600,47640798556058,0), (263995200,133894806896558,0), 
  (266036400,43561836418808,0), (267397200,142144393241558,1), (269227919,226153733656204,1), (269908319,131695970005954,1), (271139400,55936215936308,0), (271609319,133758366592204,0), 
  (275011319,137883159764704,1), (275691719,43425396114454,1), (276242400,68310595453808,0), (277392719,45487792700704,0), (277430519,225512099162704,0), (277603200,166893152276558,1), 
  (278964000,27268903387433,1), (280794719,49612585873204,1), (281134919,2383704048079,0), (281815319,146132746109704,1), (283046400,84809768143808,1), (284234519,233761685507704,1), 
  (285465600,101263109798558,0), (286918319,152319935868454,0), (293722319,160569522213454,1), (294742919,18882876738079,0), (298015200,216390670346558,0), (299505719,72298948321954,1), 
  (300526319,168819108558454,1), (301757400,130182493041308,0), (303118200,228765049864058,0), (304948919,31257256255579,0), (310732319,181193488075954,1), (310980600,163135007386058,1), 
  (311412719,86735724425704,1), (311623200,11182210014683,0), (311752919,39506842600579,0), (312433319,183255884662204,1), (313664400,159056045248808,1), (316386000,118014353182433,1), 
  (316855919,45694032359329,1), (318767400,171430424766308,1), (319485600,183758973248558,0), (321489000,130388732699933,0), (322169400,179680011111308,1), (325571400,187929597456308,0), 
  (327272400,192054390628808,0), (328633200,52430141739683,0), (328762919,60130808463079,1), (334546319,210067040283454,1), (335226719,115609276633204,1), (336247319,212129436869704,1), 
  (339649319,216254230042204,1), (339897600,233256491318558,1), (340540200,81303693947183,1), (341350319,218316626628454,1), (345432719,127983656150704,0), (349045200,101927659809683,1), 
  (350406000,200510216632433,1), (351556319,230691006145954,1), (352107000,204635009804933,0), (352274519,78050743245829,0), (353505600,28048030986683,1), (354148200,114302039327183,0), 
  (356189400,23969068849433,1), (356907600,36297617331683,1), (357550200,122551625672183,1), (358608600,40422410504183,1), (359078519,86300329590829,0), (362653200,134926005189683,1), 
  (362782919,101378740188079,0), (364181519,92487519349579,0), (365164319,8983373124079,1), (368566319,13108166296579,1), (369117000,7676135818058,0), (369246719,156857208358204,1), 
  (370515600,69295962711683,0), (373199400,65217000574433,1), (374560200,163799557397183,1), (374689919,115815516291829,1), (376088519,106924295453329,0), (376261200,167924350569683,1), 
  (382174319,29607338986579,1), (384426000,44799274370558,1), (386127000,48924067543058,0), (386596919,130252292395579,1), (386807400,98215345954433,0), (387277319,35794528745329,0), 
  (387957719,179543570806954,0), (388978319,37856925331579,1), (389696519,123423468143329,0), (392931000,65423240233058,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (2143861251406875, 445079559358781, [
  (10675919,441037863771178,1), (13737719,222011346311428,0), (36741600,1620026894545406,1), (52180319,1997941046731303,1), (53541119,1662389122148428,0), (61236000,259463866596281,0), 
  (79606800,1918868159893031,1), (114777119,1569581275767178,1), (129956400,1385119923371531,0), (133147919,255422171008678,0), (136209719,36395653548928,1), (140842800,1733252467130531,1), 
  (151518719,1085124317657053,0), (159213600,1248795509020406,1), (160704119,428044765277803,0), (174652319,1812325353968803,0), (189831600,1155987662639156,1), (189961319,717192766670053,0), 
  (194383919,162614324627428,0), (237249119,1383965583004678,0), (240310919,1164939065544928,1), (251067600,970371969876656,1), (252428400,1013888537846531,0), (297124319,1626709661206303,0), 
  (306180000,1660862346953156,1), (316855919,2120859883271803,1), (324550800,1176405388843031,1), (335226719,806700778513303,0), (342921600,691948430732906,1), (355168800,1083597542461781,1), 
  (362782919,979323372782428,1), (373539600,599140584351656,1), (373669319,438769227526303,0), (385786800,990789696080531,0), (404157600,506332737970406,0), (416404800,897981849699281,0), 
  (419596319,1441093968443803,0), (420957119,1105542043860928,0), (459270000,1196823115046906,1), (465393600,320717045207906,0), (466884119,2107866784778428,1), (480832319,1348286122062553,1), 
  (482193119,1012734197479678,0), (485254919,793707680019928,1), (496141319,253153534763803,0), (497372400,271425766796531,1), (508258800,619558310555531,0), (528120119,2015058938397178,1), 
  (546490919,700899833638678,0), (551124000,918399575903156,0), (557247600,42293506064156,1), (558608400,85810074034031,1), (569494800,433942617793031,1), (587865600,2093346911089781,0), 
  (589356119,1922251092015928,0), (618613319,67537842001303,0), (626097719,1437794133905803,0), (630730800,248326925030531,1), (665901119,734310658335928,1), (668962919,515284140876178,1), 
  (679719600,1814923371946031,1), (684271919,1564012804984303,1), (691966800,62711232268031,1), (704214000,454360343996906,0), (725776319,977054736537553,0), (742316400,1672824247153406,1), 
  (753202800,2020956790912406,0), (783820800,1928148944531156,1), (802321319,1932975554264428,1), (845056800,1742533251768656,1), (867979919,1285589265840553,1), (909354600,1118864524086656,0), 
  (909484319,698631197393803,1), (932277719,973754901999553,0), (947586719,2022483566107678,1), (990451919,1099973573078053,1), (1028764800,1185686173481156,0), (1047265319,1561744168739428,1), 
  (1059382800,1092878327099906,0), (1097614919,2009490467614303,0), (1102248000,1391719592447531,1), (1109732400,559130090578406,1), (1112923919,914357880315553,1), (1115985719,695331362855803,1), 
  (1120618800,907262634337406,0), (1125171119,38251810476553,0), (1151236800,814454787956156,0), (1154428319,327399811868803,1), (1158850919,1916682621233053,0), (1174159919,821550033934303,0), 
  (1192530719,1651252180582678,1), (1194102000,1113296053303781,0), (1201586400,280706551434656,0), (1201716119,994172628203428,0), (1212472800,628839095193656,0), (1215534600,190786060274156,0), 
  (1230973319,1283320629595678,0), (1253766719,1558444334201428,1), (1262822400,95090858672156,1), (1285956000,834872514160031,0), (1307388600,2056223772537281,1), (1324058400,2053336417316531,1), 
  (1338006600,1963415926156031,0), (1338136319,48976272725053,0), (1347192000,649256821397531,1), (1385424119,715749089059678,0), (1396180800,71992016906156,0), (1399372319,2100029677750678,0), 
  (1408428000,463641128635031,0), (1415912400,1774912878172781,0), (1419103919,450318648409303,0), (1422165719,231292130949553,1), (1460478600,1592184540631031,1), (1460608319,2007221831369428,1), 
  (1488034800,1937429729169281,1), (1538384400,1403681492647781,1), (1549270800,1751814036406781,1), (1552332600,1313761001487281,0), (1587502919,1267027696564303,0), (1592136000,2050655301754406,1), 
  (1610506800,1566198343644281,1), (1630238400,1125257953504031,0), (1630368119,344517703534678,0), (1641124800,1473390497263031,1), (1709974919,1081412003801803,1), (1714608000,1679423916229406,1), 
  (1737531119,1254034598070928,1), (1763596800,1102159111738031,1), (1766658600,664106076818531,1), (1766788319,1543182599463178,0), (1814076119,66094164390928,0), (1837080000,1308192530704406,0), 
  (1847755919,1944524975147428,0), (1866126719,630365870388928,0), (1921239119,975611058927178,1), (1928934000,1029768991560656,0), (1936548119,2024339723035303,0), (1950366600,107258998531031,0), 
  (1977922800,452504187069281,0), (1980984600,14451152149781,1), (1982475119,882803212545928,0), (2011602600,2065504557175406,1), (2011732319,1171951213938178,0), (2027041319,76818626639428,1), 
  (2028272400,2062617201954656,1), (2059020119,1838724030272803,0), (2074199400,1923405432382781,0), (2077390919,524564925514303,0), (2092699919,1573293589622428,1), (2100394800,81272801544281,0), 
  (2103456600,1787081018031656,1), (2118895319,2081468108474428,1), (2138626919,431757079133053,1), (2176939800,1993114436998031,1), (2195310600,1508657478887906,0), (2199862919,338949232751803,1), 
  (2218233719,1168651379400178,1), (2227419119,511571827020928,1), (2233542719,73518792101428,1), (2235114000,101690527748156,1), (2238175800,1807498744235531,1), (2245789919,1341273973669303,1), 
  (2261098919,246141386370553,1), (2303964119,1467492644747803,1), (2330029800,1529075205091781,0), (2348400600,1044618246981656,1), (2349761400,1088134814951531,1), (2357586000,1874320393630031,0), 
  (2360647800,1436267358710531,1), (2365200119,1374684798366553,0), (2368261919,1155658280906803,0), (2379018600,951810400600406,0), (2388204000,1781512547248781,1), (2401941719,890227840256428,1), 
  (2409636600,859002554219156,1), (2411127119,233148287877178,1), (2421883800,1250651665948031,0), (2444806919,2111579098633678,1), (2472233400,716903429426531,1), (2478486719,1846148657983303,1), 
  (2501620319,429488442888178,1), (2502851400,624095583045281,0), (2551969919,877234741763053,1), (2567278919,1925963405871178,1), (2585649719,611804301112678,0), (2605591800,693804587660531,0), 
  (2613205919,784426895381803,1), (2624092319,243872750125678,1), (2666827800,508188894898031,0), (2670019319,1246197491043178,1), (2671380119,910645566460303,0), (2689750919,1740347713108678,0), 
  (2694384000,853434083436281,1), (2708121719,426188608350178,0), (2715816600,2074785341813531,0), (2723430719,1474917272458303,1), (2735677919,598811202619303,0), (2747795400,2025494063402156,0), 
  (2807670600,1796361802669781,1), (2809031400,1839878370639656,1), (2812222919,1554732020346178,1), (2819917800,44149662991781,1), (2830593719,240572915587678,1), (2839779119,1727354614615303,1), 
  (2870267400,1654262677877156,0), (2878092000,296587005148781,1), (2914963319,874966105518178,0), (2916324119,539414180935303,0), (2930142600,1425130417144781,1), (2931503400,1468646985114656,1), 
  (2934694919,1369116327583678,0), (2942389800,1816779528873656,1), (2976199319,782158259136928,0), (2991508319,1830886923245053,1), (2992739400,1283031292352156,0), (2995930919,1276308481202428,1), 
  (3000564000,2069216871030656,0), (3003625800,1631163836111156,1), (3021996600,1146706878001031,1), (3023357400,1190223445970906,1), (3029610719,1010878040552053,0), (3064861800,1445548143348656,0), 
  (3083232600,961091185238531,1), (3095479800,1352740296967406,1), (3103093919,41964124331803,1), (3118402919,1090692788439928,0), (3123036000,1697985485505656,1), (3144468600,775475492476031,0), 
  (3145829400,818992060445906,0), (3156715800,1167124604204906,0), (3161268119,168182795410303,0), (3198009719,1827587088707053,1), (3207195119,1170507536327803,1), (3222504119,75374949029053,1), 
  (3225565919,2000209682976178,1), (3237683400,540568521302156,1), (3266940600,404244106951031,1), (3268431119,1077699689946553,1), (3276126000,1233946253599406,1), (3297558600,311436260569781,1), 
  (3329667119,984891843565303,1), (3344976119,2033620507673428,1), (3360155400,169337135777156,1), (3371041800,517469679536156,1), (3401659800,424661833154906,0), (3442953719,1456355703182053,1), 
  (3450648600,1991258280070406,1), (3452009400,2034774848040281,0), (3466087319,39695488086928,0), (3482627400,1941967001659031,0), (3485818919,533845710152428,0), (3513245400,1849159155277781,0), 
  (3513375119,706468304421553,0), (3528684119,1755196968529678,1), (3531745919,1536170451069928,1), (3536379000,445079559358781,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (2143861251406875, 1, [
  (13737719,1281288222877163,0), (44695919,1044525094775663,1), (68850119,1543006349672288,0), (74973719,1095672530114663,0), (130086119,1357390656909788,0), (215816519,1526300937323663,0), 
  (221940119,1078967117766038,1), (252558119,986159271384788,1), (313794119,800543578622288,1), (319917719,353209759064663,0), (320257919,209254477344413,0), (442729919,1981884343226288,0), 
  (473007719,2033031778565288,0), (473347919,1889076496845038,1), (497502119,243696500334788,1), (521996519,598222473511163,1), (558738119,58080807572288,1), (564861719,1754608239421538,1), 
  (613850519,319798934367413,0), (644468519,226991087986163,1), (711828119,1737902827072913,1), (717951719,1290569007515288,1), (718291919,1146613725795038,1), (766940519,1999620953868038,1), 
  (779527919,960998033032538,1), (834300119,1366671441547913,1), (840763919,775382340270038,1), (858794519,1721197414724288,1), (895536119,1181055748785413,1), (901999919,589766647507538,1), 
  (956772119,995440056022913,1), (963235919,404150954745038,0), (987390119,902632209641663,1), (993853919,311343108363788,0), (1048626119,717016516879163,0), (1073120519,1071542490055538,0), 
  (1115985719,84067004559038,1), (1116325919,2083972974245663,1), (1207839719,1949504716822163,1), (1208179919,1805549435101913,1), (1256828519,514695411768038,0), (1262952119,67361592210413,1), 
  (1287446519,421887565386788,1), (1293570119,2118414997236038,1), (1299693719,1671081177678413,1), (1318064519,329079719005538,1), (1330651919,1434318049576913,0), (1360929719,1485465484915913,0), 
  (1409918519,50656179861788,0), (1422165719,1299849792153413,0), (1422505919,1155894510433163,0), (1453123919,1063086664051913,1), (1483741919,970278817670663,1), (1501772519,1916093892124913,0), 
  (1507896119,1468760072567288,1), (1569132119,1283144379804788,0), (1605873719,743002713865913,1), (1636831919,506239585764413,0), (1654862519,1452054660218663,0), (1685480519,1359246813837413,1), 
  (1716098519,1266438967456163,1), (1728345719,371771328340913,1), (1752840119,726297301517288,1), (1759303919,135008200239413,1), (1783458119,633489455136038,0), (1814076119,540681608754788,1), 
  (1844694119,447873762373538,1), (1850817719,539942815913,1), (1936548119,169450223229788,0), (1942671719,1865977655079038,1), (1997784119,2127695781874163,0), (2004247919,1536406680596288,0), 
  (2022278519,338360503643663,0), (2059020119,1942080089111663,1), (2065483919,1350790987833788,1), (2114132519,59936964499913,0), (2120256119,1756464396349163,0), (2181492119,1570848703586663,0), 
  (2212110119,1478040857205413,1), (2236604519,1832566830381788,1), (2248851719,937899191266538,0), (2249191919,793943909546288,0), (2273346119,1292425164442913,1), (2328458519,1554143291238038,0), 
  (2371323719,566667805741538,1), (2389694519,1368527598475538,1), (2401941719,473859959360288,0), (2450930519,1182911905713038,1), (2457054119,735578086155413,1), (2487672119,642770239774163,0), 
  (2548908119,457154547011663,1), (2573402519,811680520188038,0), (2579526119,364346700630413,1), (2604020519,718872673806788,1), (2616607919,1824111004378163,0), (2640762119,178731007867913,1), 
  (2708121719,1689642746954663,1), (2708461919,1545687465234413,1), (2757110519,254833441900538,0), (2769697919,1360071772471913,0), (2824470119,1765745180987288,0), (2830933919,1174456079709413,0), 
  (2879582519,2027463307782413,1), (2891829719,1132795668667163,0), (2916324119,1487321641843538,1), (2922787919,896032540565663,0), (2977560119,1301705949081038,1), (3002054519,1656231922257413,1), 
  (3014301719,761564283142163,0), (3032672519,1563424075876163,0), (3038796119,1116090256318538,1), (3045259919,524801155040663,0), (3069414119,1023282409937288,0), (3093908519,1377808383113663,1), 
  (3136773719,390332897617163,1), (3137113919,246377615896913,0), (3185762519,1099384843969913,1), (3191886119,652051024412288,0), (3216380519,1006576997588663,0), (3246998519,913769151207413,0), 
  (3289863719,2070154917117788,0), (3308234519,728153458444913,0), (3400088519,449729919301163,1), (3406212119,2396099743538,1), (3430706519,356922072919913,0), (3522560519,78498533776163,1), 
  (3528684119,1775025965625413,0), (3535147919,1183736864347538,0), (3536379000,1,1)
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

private lemma rowChunk_0 : checkRows orbitTable [4240, 13795, 21250, 23140, 40150, 66610, 68500, 77950, 96850, 98740, 98845, 136645, 145990, 146095, 153550, 161110, 172450, 174340, 189460, 198910, 219700, 221590, 221695, 236710, 240595, 257500, 259495, 265060, 276400, 278395, 295300, 297295] [
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,0,65),(14,0,22),(6,0,14),(12,0,5),(15,0,1),(11,0,10),(3,0,51),(4,0,51),(7,0,2),(8,0,5),(16,0,3),(17,0,2),(9,0,17),(10,0,15),(13,0,4),(18,0,7),(19,0,2),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,62,31),(14,152,38),(6,172,26),(12,88,105),(15,183,187),(11,149,186),(3,202,121),(4,207,130),(7,27,44),(8,160,181),(16,213,224),(17,120,128),(9,45,100),(10,208,16),(13,133,147),(18,116,151),(19,147,152),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,68,24),(14,111,32),(6,142,20),(12,31,49),(15,81,89),(11,104,153),(3,21,34),(4,61,74),(7,68,93),(8,185,212),(16,102,112),(17,88,97),(9,142,230),(10,225,68),(13,230,241),(18,170,216),(19,154,162),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,50,45),(14,125,53),(6,37,114),(12,186,13),(15,141,152),(11,232,29),(3,48,89),(4,154,193),(7,151,180),(8,204,12),(16,11,23),(17,5,13),(9,53,143),(10,224,76),(13,199,217),(18,248,38),(19,6,11),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,42,3),(14,65,63),(6,176,118),(12,18,59),(15,232,8),(11,78,177),(3,73,68),(4,216,212),(7,3,50),(8,163,217),(16,115,135),(17,92,111),(9,197,114),(10,204,116),(13,187,214),(18,162,254),(19,161,171),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,21,65),(14,62,168),(6,137,157),(12,43,114),(15,145,179),(11,43,202),(3,248,66),(4,234,49),(7,39,122),(8,13,93),(16,233,22),(17,190,223),(9,129,149),(10,169,200),(13,35,84),(18,210,87),(19,72,86),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,4,10),(14,73,16),(6,31,60),(12,6,73),(15,214,4),(11,169,72),(3,24,128),(4,63,159),(7,123,210),(8,34,111),(16,136,172),(17,99,130),(9,38,66),(10,168,203),(13,240,53),(18,29,174),(19,165,183),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,67,38),(14,132,118),(6,48,107),(12,198,80),(15,50,78),(11,28,214),(3,185,146),(4,14,241),(7,86,188),(8,129,9),(16,143,178),(17,102,135),(9,64,131),(10,164,231),(13,108,161),(18,150,61),(19,169,187),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,41,16),(14,83,149),(6,85,191),(12,185,92),(15,196,240),(11,4,231),(3,226,183),(4,164,105),(7,21,137),(8,114,16),(16,157,196),(17,107,147),(9,118,22),(10,141,43),(13,64,131),(18,142,90),(19,177,197),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,23,38),(14,92,166),(6,151,91),(12,148,51),(15,19,62),(11,128,102),(3,5,228),(4,2,236),(7,105,5),(8,132,38),(16,65,100),(17,15,56),(9,29,182),(10,139,51),(13,34,96),(18,223,178),(19,25,57),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,22,52),(14,3,85),(6,122,49),(12,44,153),(15,118,171),(11,162,138),(3,44,19),(4,8,246),(7,170,67),(8,202,100),(16,28,74),(17,137,179),(9,50,200),(10,110,20),(13,60,128),(18,230,186),(19,167,190),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,48,10),(14,77,139),(6,175,34),(12,24,173),(15,181,3),(11,109,178),(3,158,93),(4,55,255),(7,34,207),(8,166,109),(16,56,111),(17,144,202),(9,154,222),(10,73,126),(13,211,65),(18,218,255),(19,179,207),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,36,24),(14,50,155),(6,39,121),(12,118,77),(15,139,208),(11,195,22),(3,7,60),(4,4,57),(7,154,113),(8,211,161),(16,91,159),(17,26,86),(9,160,21),(10,87,184),(13,49,151),(18,75,130),(19,39,74),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,35,38),(14,135,72),(6,193,87),(12,16,178),(15,18,77),(11,229,59),(3,46,111),(4,10,66),(7,4,181),(8,53,8),(16,63,122),(17,148,211),(9,187,43),(10,63,158),(13,76,175),(18,80,134),(19,182,213),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,40,31),(14,97,67),(6,163,84),(12,158,122),(15,151,228),(11,185,34),(3,133,27),(4,108,16),(7,40,12),(8,73,37),(16,192,21),(17,119,183),(9,41,170),(10,81,209),(13,178,38),(18,126,202),(19,186,225),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,46,38),(14,146,142),(6,108,35),(12,189,169),(15,168,241),(11,174,41),(3,253,243),(4,237,227),(7,145,124),(8,148,123),(16,57,123),(17,216,50),(9,156,77),(10,72,230),(13,62,172),(18,185,13),(19,96,127),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,13,10),(14,47,93),(6,195,162),(12,147,133),(15,66,132),(11,155,50),(3,189,56),(4,19,151),(7,201,190),(8,56,45),(16,203,43),(17,124,192),(9,94,57),(10,61,17),(13,136,239),(18,117,237),(19,189,235),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,74,31),(14,60,109),(6,90,65),(12,104,93),(15,117,203),(11,26,181),(3,215,120),(4,101,12),(7,59,46),(8,75,66),(16,107,190),(17,34,104),(9,4,213),(10,59,24),(13,106,215),(18,204,54),(19,50,84),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,6,45),(14,156,99),(6,141,166),(12,176,183),(15,144,233),(11,6,198),(3,207,40),(4,75,171),(7,45,58),(8,17,28),(16,75,158),(17,220,69),(9,2,31),(10,35,70),(13,121,237),(18,43,190),(19,101,135),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,70,73),(14,43,29),(6,156,19),(12,171,188),(15,226,70),(11,115,75),(3,104,54),(4,29,252),(7,15,32),(8,116,133),(16,78,171),(17,222,73),(9,27,93),(10,28,96),(13,213,114),(18,169,72),(19,103,141),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,27,73),(14,176,82),(6,86,198),(12,117,163),(15,194,51),(11,222,226),(3,192,156),(4,20,250),(7,26,72),(8,120,167),(16,238,92),(17,132,227),(9,232,140),(10,4,153),(13,152,52),(18,243,193),(19,202,255),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,8,16),(14,14,98),(6,153,100),(12,75,120),(15,17,104),(11,89,97),(3,219,209),(4,102,97),(7,112,155),(8,137,194),(16,140,2),(17,41,134),(9,139,56),(10,1,162),(13,120,22),(18,57,20),(19,64,112),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,7,31),(14,100,11),(6,124,59),(12,177,20),(15,115,227),(11,124,131),(3,2,249),(4,104,99),(7,179,7),(8,206,36),(16,105,207),(17,162,28),(9,158,80),(10,218,134),(13,150,50),(18,62,24),(19,198,249),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,18,31),(14,110,88),(6,27,2),(12,152,10),(15,41,134),(11,67,110),(3,208,134),(4,77,3),(7,100,166),(8,89,151),(16,99,209),(17,4,94),(9,133,107),(10,229,205),(13,134,47),(18,156,141),(19,113,158),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,58,10),(14,52,42),(6,144,138),(12,166,32),(15,36,130),(11,99,151),(3,53,29),(4,13,253),(7,111,182),(8,191,43),(16,119,231),(17,165,38),(9,214,207),(10,197,185),(13,98,17),(18,55,52),(19,200,4),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,51,31),(14,75,137),(6,136,185),(12,98,182),(15,6,109),(11,171,7),(3,33,223),(4,67,1),(7,115,211),(8,92,183),(16,24,133),(17,138,21),(9,98,153),(10,206,21),(13,61,228),(18,231,6),(19,212,21),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,33,65),(14,170,74),(6,177,42),(12,156,38),(15,180,56),(11,74,173),(3,109,63),(4,161,121),(7,42,132),(8,171,49),(16,134,10),(17,171,51),(9,30,96),(10,170,241),(13,58,227),(18,49,84),(19,205,16),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,56,38),(14,123,45),(6,80,139),(12,131,28),(15,24,125),(11,159,11),(3,163,194),(4,183,206),(7,1,102),(8,170,55),(16,120,1),(17,12,115),(9,217,63),(10,196,44),(13,185,124),(18,25,68),(19,118,176),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,26,10),(14,20,163),(6,165,89),(12,86,190),(15,150,40),(11,143,24),(3,82,1),(4,226,140),(7,48,161),(8,76,190),(16,34,156),(17,142,33),(9,150,44),(10,182,78),(13,15,196),(18,222,37),(19,218,31),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,6,45),(14,120,99),(6,12,133),(12,145,47),(15,84,210),(11,51,193),(3,169,106),(4,62,6),(7,203,88),(8,154,57),(16,148,31),(17,174,64),(9,83,227),(10,152,60),(13,10,195),(18,48,113),(19,210,24),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,0,65),(14,141,22),(6,0,170),(12,74,5),(15,64,193),(11,113,44),(3,138,36),(4,117,23),(7,208,118),(8,60,195),(16,47,177),(17,149,44),(9,204,177),(10,165,127),(13,212,177),(18,219,69),(19,222,44),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,57,24),(14,71,130),(6,51,28),(12,132,57),(15,239,116),(11,23,212),(3,214,140),(4,218,143),(7,129,47),(8,135,62),(16,161,52),(17,180,74),(9,137,112),(10,133,107),(13,207,173),(18,42,155),(19,215,37),(20,0,32),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [304750, 306745, 323650, 331210, 344440, 344545, 372790, 372895, 387910, 389800, 397360, 399250, 401140, 406810, 410695, 420040, 435160, 438940, 439045, 448495, 457945, 463510, 465400, 484300, 495640, 505195, 510760, 520210, 529660, 533440, 541000, 542995] [
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,63,16),(14,31,124),(6,16,24),(12,70,8),(15,128,33),(11,240,182),(3,35,52),(4,68,90),(7,169,97),(8,157,91),(16,55,188),(17,152,48),(9,236,1),(10,150,159),(13,77,36),(18,81,220),(19,224,49),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,44,52),(14,128,61),(6,69,81),(12,127,63),(15,68,205),(11,137,90),(3,112,161),(4,163,209),(7,95,23),(8,26,172),(16,169,66),(17,181,81),(9,162,180),(10,121,137),(13,72,32),(18,167,47),(19,220,42),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,37,73),(14,151,154),(6,55,120),(12,60,17),(15,47,185),(11,211,204),(3,87,90),(4,228,232),(7,103,52),(8,139,95),(16,68,208),(17,154,62),(9,46,128),(10,128,215),(13,29,238),(18,74,2),(19,230,60),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,42,3),(14,28,63),(6,176,83),(12,95,59),(15,57,201),(11,201,210),(3,212,50),(4,82,179),(7,212,168),(8,6,188),(16,170,73),(17,20,158),(9,165,36),(10,120,234),(13,162,142),(18,125,59),(19,129,204),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,70,73),(14,108,29),(6,156,104),(12,11,188),(15,15,166),(11,53,92),(3,177,188),(4,213,229),(7,117,89),(8,145,122),(16,226,132),(17,67,215),(9,12,174),(10,106,31),(13,197,186),(18,146,102),(19,81,157),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,69,10),(14,25,116),(6,126,68),(12,108,84),(15,113,39),(11,87,129),(3,216,224),(4,222,239),(7,186,156),(8,213,189),(16,191,97),(17,188,105),(9,33,196),(10,83,3),(13,222,209),(18,154,106),(19,229,65),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,32,3),(14,121,159),(6,7,43),(12,196,7),(15,238,157),(11,141,251),(3,123,232),(4,56,172),(7,19,25),(8,15,27),(16,4,168),(17,72,6),(9,92,126),(10,79,111),(13,14,21),(18,19,32),(19,92,174),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,30,16),(14,35,76),(6,164,196),(12,91,101),(15,99,32),(11,180,30),(3,174,23),(4,64,182),(7,82,90),(8,77,90),(16,211,130),(17,193,125),(9,109,146),(10,53,86),(13,42,48),(18,23,39),(19,236,73),(20,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,41,16),(14,46,149),(6,85,148),(12,64,92),(15,22,186),(11,119,8),(3,113,167),(4,34,81),(7,10,35),(8,176,207),(16,199,131),(17,32,191),(9,87,185),(10,65,155),(13,28,46),(18,105,163),(19,138,233),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,23,38),(14,58,166),(6,151,47),(12,29,51),(15,79,12),(11,250,136),(3,147,217),(4,119,196),(7,86,120),(8,197,9),(16,104,42),(17,166,101),(9,240,99),(10,62,163),(13,236,18),(18,191,247),(19,244,80),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,29,45),(14,104,78),(6,98,197),(12,58,97),(15,87,27),(11,244,144),(3,9,184),(4,245,148),(7,199,17),(8,61,98),(16,212,147),(17,35,198),(9,113,9),(10,52,180),(13,132,157),(18,242,51),(19,140,238),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,11,65),(14,117,96),(6,167,97),(12,23,56),(15,148,85),(11,107,16),(3,38,229),(4,70,9),(7,56,98),(8,81,119),(16,113,53),(17,168,109),(9,24,161),(10,49,186),(13,100,127),(18,56,129),(19,245,89),(20,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,69,10),(14,129,116),(6,64,174),(12,180,22),(15,224,147),(11,236,148),(3,67,28),(4,160,122),(7,133,184),(8,99,140),(16,20,195),(17,78,19),(9,173,82),(10,47,191),(13,75,93),(18,131,215),(19,100,185),(20,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,14,73),(14,164,1),(6,111,54),(12,53,103),(15,165,96),(11,96,27),(3,171,200),(4,186,217),(7,158,216),(8,158,215),(16,218,155),(17,37,206),(9,141,70),(10,37,213),(13,225,12),(18,98,201),(19,142,241),(20,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,55,52),(14,102,133),(6,36,182),(12,68,121),(15,160,93),(11,126,65),(3,12,97),(4,111,200),(7,170,8),(8,46,100),(16,234,176),(17,203,146),(9,223,168),(10,8,192),(13,192,223),(18,14,97),(19,243,88),(20,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,43,65),(14,81,145),(6,96,82),(12,170,33),(15,112,67),(11,209,168),(3,127,62),(4,59,7),(7,70,134),(8,84,149),(16,33,222),(17,82,31),(9,229,208),(10,23,6),(13,27,69),(18,123,253),(19,105,194),(20,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,53,3),(14,175,134),(6,146,183),(12,39,116),(15,142,91),(11,188,187),(3,114,245),(4,38,165),(7,63,144),(8,29,107),(16,235,187),(17,40,224),(9,224,25),(10,7,54),(13,44,91),(18,229,110),(19,151,253),(20,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,17,45),(14,26,174),(6,123,161),(12,162,40),(15,34,230),(11,184,189),(3,180,105),(4,215,144),(7,6,92),(8,69,155),(16,46,241),(17,87,43),(9,40,97),(10,2,66),(13,224,39),(18,115,28),(19,109,203),(20,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,15,59),(14,112,90),(6,88,127),(12,54,138),(15,135,90),(11,219,224),(3,220,154),(4,224,149),(7,69,157),(8,124,1),(16,12,204),(17,212,163),(9,61,120),(10,220,32),(13,7,63),(18,120,31),(19,248,104),(20,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,4,10),(14,173,16),(6,103,168),(12,48,144),(15,221,174),(11,76,103),(3,118,175),(4,166,221),(7,34,135),(8,11,109),(16,19,219),(17,214,169),(9,89,186),(10,211,67),(13,117,170),(18,3,179),(19,250,108),(20,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,67,38),(14,66,118),(6,115,22),(12,45,151),(15,53,10),(11,194,247),(3,15,190),(4,114,36),(7,4,116),(8,108,8),(16,25,228),(17,217,176),(9,115,11),(10,199,88),(13,203,31),(18,112,66),(19,252,114),(20,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,13,10),(14,10,93),(6,195,128),(12,27,133),(15,119,88),(11,17,81),(3,57,41),(4,134,109),(7,183,81),(8,106,14),(16,13,221),(17,45,14),(9,62,219),(10,219,129),(13,99,168),(18,85,46),(19,155,15),(20,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,74,31),(14,23,109),(6,90,15),(12,184,93),(15,189,149),(11,146,216),(3,95,103),(4,233,243),(7,40,163),(8,126,37),(16,160,121),(17,184,151),(9,211,132),(10,216,138),(13,74,145),(18,168,119),(19,7,119),(20,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,48,10),(14,143,139),(6,119,116),(12,174,106),(15,92,71),(11,114,233),(3,151,136),(4,124,106),(7,201,121),(8,113,45),(16,173,145),(17,187,160),(9,26,23),(10,194,189),(13,25,115),(18,159,158),(19,12,125),(20,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,15,59),(14,44,90),(6,10,53),(12,125,69),(15,237,215),(11,105,248),(3,74,210),(4,162,44),(7,22,187),(8,20,177),(16,83,64),(17,96,76),(9,201,5),(10,179,226),(13,97,184),(18,96,124),(19,120,232),(20,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,2,24),(14,18,103),(6,184,62),(12,21,175),(15,177,159),(11,255,160),(3,17,16),(4,116,113),(7,57,9),(8,184,128),(16,59,40),(17,225,208),(9,13,91),(10,147,227),(13,220,80),(18,241,26),(19,9,130),(20,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,27,73),(14,140,82),(6,86,155),(12,1,163),(15,20,2),(11,83,2),(3,61,135),(4,135,202),(7,15,198),(8,182,133),(16,45,30),(17,55,42),(9,199,60),(10,166,26),(13,118,204),(18,209,5),(19,166,41),(20,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,12,24),(14,30,4),(6,102,6),(12,194,167),(15,86,76),(11,203,139),(3,222,157),(4,87,21),(7,206,172),(8,65,35),(16,54,41),(17,59,46),(9,228,124),(10,154,58),(13,208,79),(18,71,145),(19,172,48),(20,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,1,52),(14,91,106),(6,112,63),(12,187,172),(15,163,154),(11,60,19),(3,119,176),(4,40,89),(7,167,147),(8,162,141),(16,60,51),(17,60,53),(9,15,193),(10,146,82),(13,73,181),(18,203,36),(19,175,55),(20,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,41,16),(14,113,149),(6,85,38),(12,107,92),(15,52,48),(11,56,25),(3,187,22),(4,220,60),(7,112,94),(8,208,194),(16,103,96),(17,107,100),(9,69,22),(10,141,92),(13,9,131),(18,91,199),(19,126,246),(20,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,47,24),(14,161,57),(6,5,188),(12,143,136),(15,63,60),(11,45,36),(3,42,239),(4,72,18),(7,218,214),(8,70,63),(16,210,205),(17,199,196),(9,194,171),(10,131,112),(13,149,16),(18,140,10),(19,27,148),(20,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,28,59),(14,89,162),(6,57,45),(12,2,197),(15,236,234),(11,207,200),(3,125,85),(4,169,137),(7,139,136),(8,147,143),(16,82,81),(17,9,8),(9,119,104),(10,103,93),(13,144,13),(18,227,86),(19,23,143),(20,0,64),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [550450, 559900, 569350, 571240, 597700, 599590, 616600, 618595, 624160, 635500, 637495, 652510, 654400, 673300, 682750, 690310, 694090, 694195, 701650, 718660, 731890, 737560, 741340, 756460, 758350, 767800, 786700, 794260, 796150, 803710, 807595, 815050] [
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,34,52),(14,51,158),(6,25,40),(12,137,142),(15,124,127),(11,158,170),(3,205,3),(4,25,85),(7,185,194),(8,168,175),(16,216,220),(17,200,204),(9,216,237),(10,117,140),(13,235,125),(18,18,149),(19,30,153),(20,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,20,3),(14,107,87),(6,41,93),(12,130,150),(15,207,219),(11,15,52),(3,101,20),(4,235,152),(7,148,164),(8,54,71),(16,225,229),(17,205,213),(9,3,59),(10,109,167),(13,95,226),(18,136,41),(19,34,156),(20,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,7,31),(14,169,11),(6,61,131),(12,124,154),(15,46,55),(11,130,191),(3,251,37),(4,176,225),(7,115,142),(8,152,183),(16,230,239),(17,207,218),(9,32,121),(10,101,193),(13,193,92),(18,15,189),(19,36,163),(20,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,66,52),(14,8,33),(6,135,23),(12,83,112),(15,97,106),(11,5,63),(3,26,96),(4,17,83),(7,205,11),(8,173,205),(16,129,144),(17,113,127),(9,181,39),(10,100,202),(13,176,67),(18,79,16),(19,132,13),(20,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,46,38),(14,5,142),(6,108,79),(12,111,169),(15,26,49),(11,225,88),(3,206,94),(4,27,167),(7,18,78),(8,21,83),(16,6,27),(17,216,11),(9,106,77),(10,72,33),(13,8,172),(18,121,101),(19,47,178),(20,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,28,59),(14,19,162),(6,178,154),(12,67,128),(15,82,102),(11,93,221),(3,231,153),(4,110,37),(7,96,159),(8,41,102),(16,150,175),(17,121,140),(9,20,235),(10,69,39),(13,221,148),(18,208,192),(19,136,28),(20,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,19,16),(14,127,171),(6,132,159),(12,100,179),(15,173,202),(11,199,108),(3,254,132),(4,178,50),(7,169,31),(8,3,91),(16,18,50),(17,219,16),(9,164,203),(10,50,89),(13,205,143),(18,114,139),(19,53,184),(20,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,1,52),(14,56,106),(6,169,13),(12,160,34),(15,95,126),(11,100,14),(3,72,225),(4,22,174),(7,95,189),(8,86,172),(16,128,167),(17,18,47),(9,95,144),(10,18,71),(13,202,140),(18,207,233),(19,46,181),(20,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,25,24),(14,2,84),(6,74,125),(12,135,25),(15,182,223),(11,190,112),(3,126,91),(4,41,5),(7,53,149),(8,85,180),(16,116,153),(17,79,112),(9,42,108),(10,38,108),(13,94,26),(18,173,213),(19,195,94),(20,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,70,73),(14,80,29),(6,156,66),(12,90,188),(15,74,107),(11,176,125),(3,45,172),(4,76,190),(7,103,215),(8,209,95),(16,32,72),(17,222,29),(9,221,93),(10,28,144),(13,174,114),(18,107,184),(19,58,192),(20,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,51,31),(14,177,137),(6,3,113),(12,149,46),(15,11,54),(11,77,39),(3,130,8),(4,173,53),(7,27,138),(8,72,181),(16,146,183),(17,23,61),(9,147,35),(10,238,118),(13,167,110),(18,198,12),(19,52,188),(20,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,62,31),(14,12,38),(6,117,73),(12,119,37),(15,161,209),(11,20,13),(3,71,149),(4,139,208),(7,175,83),(8,169,82),(16,137,185),(17,85,131),(9,123,65),(10,10,190),(13,160,107),(18,35,127),(19,199,106),(20,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,44,52),(14,24,61),(6,192,145),(12,78,3),(15,231,37),(11,147,145),(3,107,203),(4,240,69),(7,33,165),(8,192,101),(16,44,90),(17,226,39),(9,34,225),(10,5,201),(13,130,81),(18,104,214),(19,63,201),(20,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,18,31),(14,147,88),(6,27,52),(12,66,10),(15,123,188),(11,117,164),(3,160,233),(4,129,205),(7,196,125),(8,174,103),(16,58,109),(17,4,52),(9,86,107),(10,229,11),(13,87,47),(18,95,252),(19,67,211),(20,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,5,59),(14,34,15),(6,44,101),(12,62,15),(15,206,28),(11,243,48),(3,49,250),(4,79,24),(7,153,101),(8,59,2),(16,67,118),(17,7,58),(9,111,178),(10,217,34),(13,183,158),(18,234,133),(19,68,216),(20,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,11,65),(14,86,96),(6,167,56),(12,99,56),(15,225,45),(11,228,54),(3,182,218),(4,192,238),(7,39,219),(8,130,93),(16,165,227),(17,91,155),(9,233,84),(10,212,64),(13,71,45),(18,27,205),(19,209,123),(20,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,51,31),(14,105,137),(6,136,32),(12,19,182),(15,94,170),(11,223,57),(3,236,65),(4,115,203),(7,209,160),(8,178,131),(16,214,39),(17,138,201),(9,51,153),(10,206,75),(13,6,228),(18,181,94),(19,160,75),(20,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,50,45),(14,21,53),(6,106,186),(12,113,76),(15,218,43),(11,1,94),(3,25,115),(4,123,210),(7,49,13),(8,24,200),(16,179,8),(17,36,93),(9,71,183),(10,174,45),(13,40,11),(18,187,103),(19,66,214),(20,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,56,38),(14,157,45),(6,80,181),(12,52,28),(15,105,184),(11,215,64),(3,108,30),(4,242,157),(7,86,60),(8,42,9),(16,76,142),(17,12,70),(9,169,63),(10,196,94),(13,146,124),(18,228,172),(19,70,226),(20,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,49,73),(14,94,55),(6,21,187),(12,81,72),(15,200,38),(11,61,213),(3,131,11),(4,43,181),(7,158,150),(8,4,215),(16,180,17),(17,98,172),(9,73,37),(10,173,142),(13,129,122),(18,138,118),(19,219,131),(20,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,0,65),(14,0,22),(6,0,14),(12,0,5),(15,156,1),(11,172,95),(3,84,144),(4,168,231),(7,70,73),(8,142,149),(16,0,80),(17,149,2),(9,155,177),(10,165,177),(13,171,177),(18,165,176),(19,168,91),(20,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,22,52),(14,40,85),(6,58,92),(12,71,82),(15,100,190),(11,37,230),(3,186,43),(4,194,58),(7,91,106),(8,210,219),(16,193,38),(17,103,185),(9,125,166),(10,156,195),(13,86,89),(18,135,157),(19,223,137),(20,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,63,16),(14,68,124),(6,16,72),(12,192,8),(15,235,75),(11,33,235),(3,237,164),(4,118,42),(7,36,51),(8,30,47),(16,5,89),(17,152,10),(9,188,1),(10,150,210),(13,23,36),(18,34,63),(19,173,98),(20,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,74,31),(14,160,109),(6,90,171),(12,61,93),(15,16,101),(11,9,249),(3,227,80),(4,91,199),(7,24,64),(8,193,7),(16,206,62),(17,108,194),(9,184,55),(10,136,9),(13,41,59),(18,128,196),(19,228,146),(20,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,55,52),(14,172,133),(6,160,76),(12,26,55),(15,73,172),(11,133,116),(3,6,141),(4,185,54),(7,109,143),(8,214,31),(16,110,202),(17,17,106),(9,90,210),(10,132,13),(13,5,30),(18,212,21),(19,77,251),(20,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,42,3),(14,65,63),(6,176,118),(12,18,59),(15,146,8),(11,252,3),(3,165,162),(4,131,128),(7,74,126),(8,94,136),(16,115,217),(17,20,111),(9,116,36),(10,120,40),(13,116,142),(18,73,161),(19,79,1),(20,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,15,59),(14,7,90),(6,10,4),(12,9,69),(15,61,164),(11,227,21),(3,213,197),(4,33,11),(7,14,79),(8,78,146),(16,126,237),(17,24,126),(9,172,163),(10,102,97),(13,70,112),(18,70,197),(19,85,10),(20,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,21,65),(14,62,168),(6,137,157),(12,43,114),(15,69,179),(11,217,31),(3,76,159),(4,142,219),(7,114,200),(8,156,22),(16,233,95),(17,114,223),(9,48,72),(10,95,115),(13,191,234),(18,111,9),(19,237,164),(20,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,4,10),(14,73,16),(6,31,60),(12,6,73),(15,122,4),(11,82,157),(3,110,211),(4,244,78),(7,201,61),(8,179,45),(16,136,9),(17,25,130),(9,198,231),(10,91,119),(13,169,206),(18,200,83),(19,87,19),(20,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,8,16),(14,119,98),(6,153,9),(12,35,120),(15,137,21),(11,71,166),(3,230,178),(4,92,35),(7,80,174),(8,44,127),(16,240,108),(17,118,1),(9,76,136),(10,84,145),(13,56,104),(18,251,148),(19,240,170),(20,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,49,73),(14,59,55),(6,95,143),(12,50,141),(15,131,14),(11,101,208),(3,78,70),(4,26,15),(7,87,191),(8,138,23),(16,14,127),(17,57,164),(9,151,234),(10,56,125),(13,20,78),(18,144,58),(19,82,18),(20,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,54,65),(14,17,48),(6,67,140),(12,191,85),(15,44,155),(11,58,179),(3,170,241),(4,133,214),(7,128,16),(8,159,50),(16,149,26),(17,30,139),(9,14,117),(10,74,172),(13,126,182),(18,195,109),(19,95,26),(20,0,96),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [835840, 835945, 850960, 854845, 871750, 873745, 888760, 892540, 900100, 902095, 919000, 926560, 930340, 936010, 937900, 939895, 947350, 954910, 968140, 968245, 983260, 985150, 992710, 1002160, 1015390, 1021060, 1049410, 1051300, 1058860, 1087210, 1089100, 1091095] [
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,11,65),(14,153,96),(6,167,130),(12,140,56),(15,9,129),(11,156,68),(3,240,77),(4,120,211),(7,141,54),(8,164,80),(16,69,194),(17,168,63),(9,215,161),(10,49,237),(13,55,127),(18,11,240),(19,193,134),(20,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,9,3),(14,69,9),(6,134,99),(12,36,159),(15,108,7),(11,197,106),(3,32,129),(4,127,223),(7,213,119),(8,10,134),(16,35,163),(17,65,186),(9,241,189),(10,19,214),(13,82,155),(18,17,245),(19,93,33),(20,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,20,3),(14,79,87),(6,41,50),(12,12,150),(15,35,167),(11,135,85),(3,234,4),(4,93,112),(7,130,66),(8,104,40),(16,29,166),(17,129,27),(9,209,220),(10,30,36),(13,68,154),(18,92,100),(19,247,191),(20,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,61,59),(14,13,39),(6,158,179),(12,30,168),(15,30,162),(11,167,122),(3,81,168),(4,30,98),(7,139,76),(8,216,143),(16,49,182),(17,68,195),(9,52,74),(10,240,22),(13,37,123),(18,8,22),(19,99,45),(20,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,53,3),(14,37,134),(6,146,30),(12,164,116),(15,5,140),(11,245,239),(3,55,98),(4,84,107),(7,148,104),(8,110,71),(16,189,87),(17,40,177),(9,175,25),(10,7,99),(13,233,91),(18,180,224),(19,107,62),(20,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,35,38),(14,135,72),(6,193,87),(12,16,178),(15,175,77),(11,140,142),(3,137,201),(4,180,248),(7,75,29),(8,196,153),(16,63,200),(17,71,211),(9,101,202),(10,222,80),(13,229,90),(18,4,50),(19,102,56),(20,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,46,38),(14,146,142),(6,108,35),(12,189,169),(15,83,241),(11,86,120),(3,79,75),(4,145,136),(7,1,202),(8,79,55),(16,57,201),(17,136,50),(9,81,239),(10,232,149),(13,219,88),(18,89,183),(19,3,208),(20,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,9,3),(14,167,9),(6,77,8),(12,109,89),(15,216,114),(11,79,127),(3,150,193),(4,71,103),(7,162,140),(8,115,96),(16,101,16),(17,182,95),(9,138,68),(10,228,160),(13,166,33),(18,249,77),(19,206,159),(20,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,13,10),(14,47,93),(6,195,162),(12,147,133),(15,229,132),(11,69,132),(3,10,155),(4,187,65),(7,48,37),(8,199,190),(16,203,117),(17,45,192),(9,18,219),(10,219,178),(13,54,168),(18,40,143),(19,115,71),(20,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,72,45),(14,144,27),(6,46,17),(12,4,193),(15,153,72),(11,234,47),(3,86,246),(4,32,189),(7,203,192),(8,64,57),(16,77,236),(17,75,3),(9,190,152),(10,188,161),(13,51,164),(18,108,236),(19,110,69),(20,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,64,65),(14,165,122),(6,33,70),(12,134,146),(15,121,58),(11,49,152),(3,59,191),(4,86,201),(7,208,217),(8,186,195),(16,223,141),(17,49,209),(9,67,103),(10,198,235),(13,3,139),(18,33,188),(19,117,76),(20,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,70,73),(14,43,29),(6,156,19),(12,171,188),(15,136,70),(11,38,161),(3,195,152),(4,197,155),(7,85,108),(8,48,67),(16,78,7),(17,141,73),(9,191,16),(10,187,14),(13,141,24),(18,78,250),(19,14,231),(20,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,35,38),(14,70,72),(6,129,194),(12,87,110),(15,29,199),(11,35,165),(3,247,255),(4,126,132),(7,28,55),(8,88,105),(16,125,61),(17,189,123),(9,7,88),(10,183,25),(13,85,210),(18,239,147),(19,217,180),(20,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,57,24),(14,101,130),(6,173,75),(12,165,195),(15,222,143),(11,150,42),(3,83,173),(4,146,230),(7,53,84),(8,144,180),(16,84,15),(17,143,80),(9,212,79),(10,176,41),(13,232,137),(18,211,132),(19,17,234),(20,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,39,45),(14,115,150),(6,71,150),(12,123,157),(15,42,211),(11,18,175),(3,116,221),(4,247,88),(7,131,171),(8,165,203),(16,232,164),(17,54,221),(9,122,238),(10,171,48),(13,201,109),(18,30,217),(19,121,83),(20,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,20,3),(14,41,87),(6,110,1),(12,181,14),(15,213,138),(11,183,80),(3,196,58),(4,80,204),(7,65,99),(8,32,68),(16,98,36),(17,84,22),(9,54,176),(10,148,27),(13,198,105),(18,99,45),(19,116,78),(20,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,27,73),(14,176,82),(6,86,198),(12,117,163),(15,103,51),(11,134,55),(3,13,235),(4,188,153),(7,103,146),(8,51,95),(16,238,174),(17,55,227),(9,148,60),(10,166,77),(13,66,204),(18,152,93),(19,124,90),(20,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,32,3),(14,54,159),(6,7,152),(12,155,7),(15,111,65),(11,123,62),(3,139,204),(4,45,100),(7,212,41),(8,125,188),(16,93,37),(17,150,90),(9,28,205),(10,157,98),(13,190,101),(18,206,171),(19,22,242),(20,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,60,73),(14,136,126),(6,189,180),(12,65,129),(15,80,31),(11,241,205),(3,100,69),(4,175,150),(7,117,193),(8,58,122),(16,154,94),(17,197,145),(9,110,102),(10,143,135),(13,231,159),(18,225,221),(19,227,196),(20,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,58,10),(14,52,42),(6,144,138),(12,166,32),(15,195,130),(11,12,246),(3,145,117),(4,184,156),(7,186,30),(8,112,189),(16,119,70),(17,89,38),(9,134,127),(10,114,105),(13,19,180),(18,232,226),(19,122,97),(20,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,69,10),(14,64,116),(6,64,105),(12,139,22),(15,98,59),(11,218,220),(3,88,252),(4,147,52),(7,107,204),(8,218,87),(16,114,71),(17,156,110),(9,105,157),(10,123,175),(13,2,179),(18,67,88),(19,29,254),(20,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,51,31),(14,75,137),(6,136,185),(12,98,182),(15,169,109),(11,84,91),(3,122,47),(4,251,170),(7,196,62),(8,18,103),(16,24,215),(17,66,21),(9,19,78),(10,122,181),(13,218,156),(18,137,175),(19,128,111),(20,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,56,38),(14,123,45),(6,80,139),(12,131,28),(15,178,125),(11,73,98),(3,238,14),(4,95,125),(7,71,176),(8,97,198),(16,120,79),(17,157,115),(9,135,226),(10,113,207),(13,113,43),(18,194,244),(19,32,5),(20,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,43,65),(14,6,145),(6,96,190),(12,126,33),(15,13,217),(11,192,242),(3,143,31),(4,47,195),(7,39,152),(8,201,93),(16,124,86),(17,159,122),(9,159,49),(10,104,233),(13,200,153),(18,60,122),(19,35,8),(20,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,71,59),(14,95,114),(6,78,18),(12,42,161),(15,212,176),(11,46,118),(3,102,166),(4,177,249),(7,173,77),(8,121,33),(16,186,152),(17,210,175),(9,10,192),(10,90,29),(13,1,194),(18,76,182),(19,239,221),(20,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,17,45),(14,131,174),(6,123,94),(12,115,40),(15,158,120),(11,163,254),(3,198,64),(4,198,73),(7,199,110),(8,187,98),(16,138,106),(17,161,133),(9,218,179),(10,85,46),(13,163,119),(18,53,160),(19,40,20),(20,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,55,52),(14,138,133),(6,160,29),(12,102,55),(15,133,110),(11,253,154),(3,148,124),(4,48,28),(7,91,43),(8,52,219),(16,162,139),(17,167,153),(9,58,130),(10,57,124),(13,216,189),(18,177,82),(19,51,38),(20,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,37,73),(14,151,154),(6,55,120),(12,60,17),(15,204,185),(11,121,32),(3,179,181),(4,138,141),(7,177,127),(8,74,25),(16,68,48),(17,77,62),(9,206,47),(10,55,130),(13,188,165),(18,1,166),(19,139,133),(20,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,42,3),(14,28,63),(6,176,83),(12,95,59),(15,220,201),(11,111,40),(3,39,142),(4,254,94),(7,63,20),(8,150,107),(16,170,151),(17,170,158),(9,85,195),(10,42,151),(13,83,57),(18,44,235),(19,54,43),(20,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,4,10),(14,36,16),(6,31,11),(12,79,73),(15,198,197),(11,206,196),(3,242,199),(4,96,46),(7,183,178),(8,19,14),(16,184,181),(17,178,173),(9,167,145),(10,12,236),(13,138,135),(18,164,153),(19,61,59),(20,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,62,31),(14,49,38),(6,117,109),(12,41,37),(15,25,23),(11,70,66),(3,18,244),(4,191,158),(7,40,38),(8,39,37),(16,88,85),(17,85,83),(9,75,65),(10,10,239),(13,111,107),(18,246,238),(19,150,149),(20,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,43,65),(14,148,145),(6,149,147),(12,96,94),(15,192,191),(11,238,237),(3,99,92),(4,39,31),(7,197,195),(8,118,117),(16,198,197),(17,117,116),(9,8,6),(10,223,221),(13,103,102),(18,65,64),(19,145,144),(20,0,128),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (checkRows_sound orbitTable_ok rowChunk_3)))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 :=
  A249609OrbitProof.all_rows
