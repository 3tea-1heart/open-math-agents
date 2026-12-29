import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private lemma forall_append {xs ys : List ℕ} {P : ℕ → Prop} (hx : ∀ j ∈ xs, P j) (hy : ∀ j ∈ ys, P j) :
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
private lemma orb0_ok : OrbitValid orb0 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb1 : Orbit := (3556553, 965506, [
  (360,1288829,0), (720,1612152,1), (1080,1935475,0), (1440,2258798,0), (1535,35670,0), (1800,2582121,0), 
  (2160,2905444,1), (2520,3228767,0), (2880,3552090,0), (3240,318860,0), (3600,642183,0), (3960,965506,0)
])
private lemma orb1_ok : OrbitValid orb1 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 2483002586, [
  (3695,1474433083,0), (7560,3399623291,1), (11255,557812378,0), (15120,4316243996,1), (18815,9724019428,1), (22680,5232864701,0), 
  (26375,8807398723,1), (30240,6149485406,0), (33935,7890778018,1), (37800,7066106111,0), (41495,6974157313,0), (45360,7982726816,1), 
  (49055,6057536608,1), (52920,8899347521,1), (56615,5140915903,1), (60480,9815968226,0), (64175,4224295198,0), (68040,649761176,1), 
  (71735,3307674493,1), (75600,1566381881,0), (79295,2391053788,1), (83160,2483002586,0)
])
private lemma orb2_ok : OrbitValid orb2 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (1058696914275, 97649494559, [
  (18815,268431913012,1), (22680,1018853303084,0), (45360,881360197334,0), (68040,743867091584,1), (90720,606373985834,0), (113400,468880880084,0), 
  (136080,331387774334,0), (158760,193894668584,1), (177575,172186738987,0), (181440,56401562834,0), (204120,977605371359,1), (226800,840112265609,1), 
  (272160,565126054109,1), (294840,427632948359,0), (317520,290139842609,0), (336335,75941564962,0), (340200,152646736859,0), (362880,15153631109,1), 
  (430920,661371228134,1), (453600,523878122384,0), (476280,386385016634,1), (495095,1038393305212,1), (498960,248891910884,1), (521640,111398805134,1), 
  (544320,1032602613659,1), (567000,895109507909,1), (589680,757616402159,0), (635040,482630190659,0), (653855,942148131187,0), (657720,345137084909,0), 
  (680400,207643979159,1), (703080,70150873409,1), (748440,853861576184,1), (771120,716368470434,0), (793800,578875364684,1), (812615,845902957162,0), 
  (816480,441382258934,0), (839160,303889153184,0), (861840,166396047434,0), (884520,28902941684,1), (907200,950106750209,0), (929880,812613644459,1), 
  (952560,675120538709,0), (971375,749657783137,0), (975240,537627432959,1), (997920,400134327209,1), (1020600,262641221459,0), (1043280,125148115709,0), 
  (1065960,1046351924234,0), (1088640,908858818484,0), (1111320,771365712734,0), (1130135,653412609112,1), (1134000,633872606984,1), (1156680,496379501234,1), 
  (1179360,358886395484,1), (1202040,221393289734,0), (1224720,83900183984,1), (1247400,1005103992509,0), (1270080,867610886759,0), (1288895,557167435087,0), 
  (1292760,730117781009,1), (1315440,592624675259,1), (1338120,455131569509,1), (1360800,317638463759,1), (1383480,180145358009,0), (1428840,963856060784,1), 
  (1447655,460922261062,0), (1474200,688869849284,1), (1542240,276390532034,1), (1564920,138897426284,1), (1587600,1404320534,0), (1606415,364677087037,0), 
  (1610280,922608129059,0), (1632960,785115023309,1), (1655640,647621917559,0), (1678320,510128811809,0), (1701000,372635706059,0), (1723680,235142600309,0), 
  (1746360,97649494559,1)
])
private lemma orb3_ok : OrbitValid orb3 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (1077858849375, 646784603074, [
  (619835,264538159232,1), (1130135,765672533357,1), (3171335,614492331107,1), (3681635,37767855857,0), (5103000,870755273074,0), (10825835,586495997357,0), 
  (11336135,9771522107,0), (12757500,128852428699,0), (13377335,936450169232,1), (16439135,709679865857,1), (17860500,352823098699,1), (18480335,558499663607,0), 
  (20412000,464808433699,1), (21031835,908453835482,0), (21542135,331729360232,1), (22963500,576793768699,1), (25515000,688779103699,0), (28686335,880457501732,1), 
  (29196635,303733026482,1), (30618000,912749773699,1), (33169500,1024735108699,0), (34299635,1003641370232,0), (35721000,58861594324,0), (36340835,852461167982,0), 
  (36851135,275736692732,1), (38272500,170846929324,0), (38892335,124556490482,1), (40824000,282832264324,1), (41954135,975645036482,0), (43375500,394817599324,0), 
  (44505635,247740358982,1), (45927000,506802934324,0), (46546835,96560156732,1), (48478500,618788269324,1), (51030000,730773604324,1), (52160135,219744025232,0), 
  (53581500,842758939324,1), (54201335,68563822982,0), (54711635,569698197107,1), (56133000,954744274324,1), (56752835,418517994857,0), (57263135,919652368982,1), 
  (58684500,1066729609324,1), (61236000,100856094949,0), (61855835,40567489232,0), (62366135,541701863357,0), (63787500,212841429949,1), (64407335,390521661107,1), 
  (64917635,891656035232,0), (66339000,324826764949,1), (66958835,740475832982,0), (68890500,436812099949,1), (70020635,513705529607,0), (71442000,548797434949,0), 
  (72061835,362525327357,1), (72572135,863659701482,0), (74613335,712479499232,1), (75123635,135755023982,1), (76545000,772768104949,0), (79096500,884753439949,0), 
  (79716335,334528993607,0), (80226635,835663367732,0), (81648000,996738774949,1), (82267835,684483165482,1), (84199500,30865260574,0), (86751000,142850595574,1), 
  (87881135,807667033982,0), (89302500,254835930574,1), (89922335,656486831732,0), (90432635,79762356482,0), (91854000,366821265574,0), (92473835,1006441003607,1), 
  (92984135,429716528357,1), (94405500,478806600574,0), (95535635,779670700232,1), (96957000,590791935574,1), (97576835,628490497982,1), (98087135,51766022732,1), 
  (99508500,702777270574,1), (100128335,978444669857,0), (102060000,814762605574,0), (104611500,926747940574,1), (105741635,23769688982,1), (107163000,1038733275574,1), 
  (107782835,950448336107,1), (108293135,373723860857,0), (109714500,72859761199,1), (112266000,184845096199,1), (115437335,922452002357,1), (115947635,345727527107,0), 
  (117369000,408815766199,1), (117988835,194547324857,0), (119920500,520801101199,0), (122472000,632786436199,0), (123602135,317731193357,1), (125023500,744771771199,1), 
  (126153635,667685365232,1), (127575000,856757106199,1), (128194835,516505162982,0), (128705135,1017639537107,1), (130126500,968742441199,1), (133297835,138554657357,0), 
  (133808135,639689031482,0), (135229500,114854261824,0), (135849335,488508829232,0), (136359635,989643203357,1), (137781000,226839596824,0), (138400835,838463001107,0), 
  (140332500,338824931824,0), (141462635,611692697732,0), (142884000,450810266824,1), (143503835,460512495482,0), (144014135,961646869607,1), (145435500,562795601824,1), 
  (146055335,810466667357,1), (146565635,233742192107,1), (147987000,674780936824,0), (150538500,786766271824,1), (151668635,933650535857,1), (153090000,898751606824,1), 
  (153709835,782470333607,1), (155641500,1010736941824,0), (156261335,54565656107,0), (158193000,44863427449,1), (159323135,905654202107,1), (160744500,156848762449,1), 
  (161364335,754473999857,1), (161874635,177749524607,0), (163296000,268834097449,1), (164426135,527703696482,1), (165847500,380819432449,0), (166977635,877657868357,0), 
  (169018835,726477666107,0), (169529135,149753190857,1), (170950500,604790102449,1), (171570335,1076431837982,0), (173502000,716775437449,1), (176053500,828760772449,1), 
  (177183635,121756857107,1), (178605000,940746107449,1), (179224835,1048435504232,0), (179735135,471711028982,1), (181156500,1052731442449,1), (181776335,320530826732,1), 
  (182286635,821665200857,0), (183708000,86857928074,1), (186259500,198843263074,1), (186879335,1020439170482,0), (187389635,443714695232,1), (188811000,310828598074,1), 
  (189430835,292534492982,0), (191362500,422813933074,0), (193914000,534799268074,1), (195044135,415718361482,0), (196465500,646784603074,1)
])
private lemma orb4_ok : OrbitValid orb4 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1077858849375, 69769084808, [
  (680400,479448768683,0), (960035,154131808969,0), (1701000,555038869808,0), (2381400,964718553683,1), (3402000,1040308654808,1), (4872335,731789495344,0), 
  (5103000,447719590433,0), (5783400,857399274308,1), (5953500,690354482933,0), (6913535,611405260219,1), (7423835,311844489094,1), (7654500,97765418558,0), 
  (8614535,1050014488969,1), (9465035,191460253969,0), (10315535,410764868344,1), (10825835,111204097219,1), (11907000,233081031683,0), (12526835,549813325969,0), 
  (12587400,642760715558,1), (14227835,988422554719,0), (14288400,50171651183,0), (14568035,429429090844,1), (15418535,648733705219,1), (16269035,868038319594,1), 
  (16839900,778076328683,1), (17010000,611031537308,1), (17690400,1020711221183,0), (17970035,228788698969,0), (18540900,185487264308,0), (19330835,148532542219,1), 
  (19561500,261077365433,1), (19671035,667397927719,1), (20241900,670757049308,1), (21092400,913391941808,1), (21262500,746347150433,0), (21372035,28148307094,0), 
  (22732835,1025750999719,1), (22793400,320802877433,1), (23814000,396392978558,1), (24494400,806072662433,1), (25284335,605805993469,1), (27216000,289073699183,1), 
  (28176035,704726372719,1), (28686335,405165601594,0), (30447900,348799211183,1), (31237835,1063079444719,1), (32088335,204525209719,1), (32148900,834068996183,0), 
  (32428535,723390595219,0), (33169500,909659097308,0), (33279035,942695209594,1), (33789335,643134438469,0), (34129535,84140974594,0), (34700400,484114824308,1), 
  (34870500,317070032933,1), (35550900,726749716808,0), (35830535,522750203344,1), (37422000,1044974710433,1), (39232535,322109811469,1), (39803400,862065329933,1), 
  (40653900,26841373058,0), (42525000,345066366683,0), (43144835,899767497844,0), (43375500,587701259183,0), (43995335,41213262844,0), (44055900,997380943058,1), 
  (44335535,560078648344,0), (45076500,1072971044183,0), (45186035,779383262719,0), (46036535,998687877094,0), (46546835,699127105969,1), (48308400,54837706808,0), 
  (48588035,578742870844,1), (49948835,498486714094,1), (51139535,158797864594,1), (52560900,190153319933,0), (53581500,265743421058,0), (54541535,1036016322094,1), 
  (55962900,82834040558,0), (57093035,616071315844,0), (58514400,810738718058,0), (58684500,643693926683,1), (61855835,335174767219,1), (62937000,779009539808,1), 
  (63556835,773783995969,1), (63897035,214790532094,0), (64407335,993088610344,1), (65488500,429055367933,1), (66108335,353838989719,0), (66168900,838735051808,1), 
  (66448535,872704375219,1), (66958835,573143604094,0), (67869900,246145987433,1), (68149535,233454754594,0), (68890500,321736088558,1), (69000035,452759368969,1), 
  (69510335,153198597844,0), (69850535,672063983344,1), (70421400,974050664933,0), (70591500,807005873558,0), (72122400,381461600558,1), (72402035,252118977094,0), 
  (75524400,274142321183,0), (76314335,829776663469,1), (76374900,516777213683,1), (77395500,592367314808,1), (78246000,835002207308,0), (78865835,409831657219,1), 
  (79096500,1077637099808,1), (79716335,629136271594,1), (79776900,409457934308,1), (80056535,70142807719,0), (80797500,485048035433,1), (81417335,1067745500344,1), 
  (84029400,544773547433,0), (84819335,867105108469,1), (85730400,1030043332433,0), (86010035,527416258969,0), (86860535,746720873344,0), (87370835,447160102219,0), 
  (87711035,966025487719,1), (88281900,680089160558,0), (88452000,513044369183,1), (89132400,922724053058,0), (89412035,326775867094,0), (91003500,163090197308,1), 
  (93324335,904433553469,1), (95085900,465450601808,1), (95936400,708085494308,0), (96216035,1003353932719,0), (96726335,703793161594,0), (96957000,783675595433,0), 
  (98658000,191086531058,1), (99277835,283848155344,0), (99618035,802713540844,0), (100128335,503152769719,1), (100359000,676356316058,0), (101829335,941761998469,1), 
  (102169535,382768534594,1), (104721035,1040682377719,0), (105231335,741121606594,0), (105571535,182128142719,1), (107163000,461717757308,0), (107843400,871397441183,0), 
  (108633335,540481214719,1), (108973535,1059346600219,1), (109483835,759785829094,0), (109544400,278808376808,1), (111245400,764078161808,0), (112095900,1006713054308,0), 
  (112946400,171489097433,1), (113967000,247079198558,0), (114076535,219456587719,1), (114586835,997754665969,1), (116518500,974983876058,0), (117478535,18816195844,0), 
  (118219500,382394811683,1), (119689835,157864653469,0), (121390835,596473882219,0), (121451400,442120323683,0), (122472000,517710424808,1), (122581535,256785032719,1), 
  (123432035,476089647094,1), (124002900,92166151808,0), (124853400,334801044308,1), (125983535,56144640844,0), (127404900,1062705721808,0), (128425500,60436973558,0), 
  (129105900,470116657433,1), (130126500,545706758558,1), (130806900,955386442433,1), (130977000,788341651058,0), (131937035,513418092094,1), (135339035,312777700219,0), 
  (135849335,13216929094,0), (139311900,148158819308,1), (139591535,331441922719,0), (140332500,223748920433,1), (140442035,550746537094,1), (141292535,770051151469,1), 
  (141863400,876063496808,1), (142033500,709018705433,1), (143564400,283474432433,1), (144354335,50545374094,1), (145204835,269849988469,1), (146115900,1011379109933,1), 
  (146395535,1008019988344,1), (146905835,708459217219,0), (147756335,927763831594,0), (147816900,418790045558,1), (147987000,251745254183,0), (148667400,661424938058,0), 
  (149517900,904059830558,1), (149797535,807379596469,1), (150538500,979649931683,1), (151158335,727123439719,1), (152239500,387060867308,1), (152349035,387434590219,1), 
  (152859335,87873819094,1), (153199535,606739204594,0), (153940500,872330652308,1), (154791000,37106695433,0), (155751035,186794198344,0), (157172400,932056164308,0), 
  (157452035,625403427094,1), (158302535,844708041469,1), (159723900,582101992433,0), (159894000,415057201058,0), (161424900,1067371777433,0), (162555035,863372263969,0), 
  (163065335,563811492844,1), (164766335,1002420721594,1), (165677400,124828541183,0), (165847500,1035642599183,0), (166527900,367463433683,1), (167548500,443053534808,1), 
  (168168335,801780329719,0), (168399000,685688427308,0), (169079400,17509261808,0), (170100000,93099362933,1), (170209535,681396094594,0), (170719835,381835323469,0), 
  (171060035,900700708969,0), (172651500,821004040433,0), (174121835,181194931594,1), (175032900,638094659933,0), (176673335,839108774719,1), (177013535,280115310844,1), 
  (177584400,288140488058,1), (178605000,363730589183,0), (178714535,718724539594,0), (179565035,938029153969,0), (180306000,849000374183,1), (180925835,857772997219,1), 
  (181836900,423456101183,0), (182116535,518084147719,1), (183477335,437827990969,0), (183537900,908725886183,0), (184388400,73501929308,0), (184558500,984315987308,1), 
  (185238900,316136821808,1), (185518535,317443755844,0), (186028835,17882984719,0), (186259500,391726922933,0), (186939900,801406606808,0), (187219535,756052984594,0), 
  (188580335,675796827844,1), (188920535,116803363969,1), (189430835,895101442219,0), (191982335,475156435969,1), (192832835,694461050344,1), (192893400,344133155558,1), 
  (193173035,135467586469,1), (193914000,419723256683,0), (195444900,1072037833058,0), (196465500,69769084808,0)
])
private lemma orb5_ok : OrbitValid orb5 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 668042512759, [
  (1470335,946165311437,1), (1871100,442205420509,1), (2551500,556057177759,0), (2721600,45590692384,1), (3572100,726834813634,1), (4702235,359175513812,0), 
  (5722835,3622075187,0), (5953500,47457114634,1), (7253735,9221341937,1), (8104235,251856234437,0), (8675100,502864143634,0), (10655735,979760911937,1), 
  (11676335,624207473312,0), (11907000,504730565884,0), (12356735,387171847562,0), (13377335,31618408937,0), (14057735,872441632562,1), (14227835,274253301437,1), 
  (14458500,392745230884,0), (15479100,563522866759,0), (16329600,166908138634,0), (19561500,168774560884,0), (19731600,736166924884,0), (21432600,1020796318009,1), 
  (22562735,65214009437,1), (23583335,787519420187,0), (24664500,1022662740259,1), (25114235,793118686937,0), (25284335,194930355812,1), (26365500,229433284009,0), 
  (26815235,200529622562,1), (27386100,400210919884,0), (29366735,928434300062,0), (31067735,335845235687,1), (31237835,815515753937,0), (31468500,5462614009,0), 
  (31638600,572854978009,1), (31918235,578480128187,1), (32489100,176240249884,1), (32768735,821115020687,0), (33339600,857484371134,1), (33789335,465561582062,1), 
  (35040600,64254914884,0), (35490335,950831367062,0), (37191335,358242302687,1), (37592100,1030128429259,0), (38041835,600877195187,0), (39293100,236898973009,1), 
  (40423235,849111354437,1), (40994100,521528366134,1), (42525000,238765395259,1), (42974735,499157182562,1), (43144835,978827700812,0), (44226000,523394788384,1), 
  (44675735,984426967562,1), (48478500,696038846509,1), (48928235,41883731312,0), (49098335,521554249562,1), (49499100,866816482384,1), (49778735,284518623812,1), 
  (50179500,980668239634,1), (50349600,470201754259,0), (50799335,1006824034562,0), (51649835,171600077687,1), (52330235,1012423301312,1), (53350835,656869862687,0), 
  (53581500,472068176509,0), (55282500,756697569634,0), (55452600,246231084259,1), (55902335,306915690812,0), (57153600,530860477384,1), (58283735,555149850062,0), 
  (58854600,815489870509,0), (59535000,929341627759,1), (60835235,205195678187,0), (61236000,136112171509,0), (61855835,927501088937,1), (63556835,334912024562,1), 
  (65087735,340511291312,1), (65488500,308756229634,0), (66509100,479533865509,0), (66788735,825781076312,1), (67189500,593385622759,0), (67359600,82919137384,1), 
  (67639235,1068415968812,0), (67809335,470227637687,1), (68040000,196770894634,1), (68210100,764163258634,0), (68489735,233192011937,0), (69510335,955497422687,0), 
  (70190735,718461796937,0), (70761600,652177923634,0), (73143000,1050659074009,0), (73993500,654044345884,0), (74163600,143577860509,0), (75014100,824821981759,1), 
  (76144235,261188345687,1), (76715100,31592525509,0), (77164835,983493756437,0), (77395500,145444282759,0), (78246000,826688404009,0), (78695735,989093023187,1), 
  (79716335,633539584562,0), (80396735,396503958812,0), (80967600,204236583634,0), (81417335,40950520187,0), (82097735,881773743812,0), (83118335,526220305187,0), 
  (84199500,206103005884,0), (84369600,773495369884,1), (84819335,1011490090187,1), (85220100,376880641759,0), (85499735,774454464437,1), (85669835,176266133312,0), 
  (86921100,661510034884,1), (87370835,661535918312,0), (88622100,946139428009,0), (89302500,1059991185259,1), (91003500,266761729009,0), (91623335,796851531437,1), 
  (92024100,437539364884,0), (92303735,559815905687,1), (92874600,40924636759,0), (94004735,1045085690687,1), (94575600,325554029884,1), (96556235,695131518812,1), 
  (96726335,96943187687,0), (96957000,724035180259,1), (97406735,937766411312,1), (98257235,102542454437,1), (99277835,824847865187,1), (99958235,587812239437,0), 
  (100808735,830447131937,1), (100978835,232258800812,1), (102060000,500064510259,1), (102230100,1067456874259,0), (102509735,237858067562,1), (103080600,670842146134,1), 
  (103530335,960163478312,1), (103761000,784693903384,0), (104210735,723127852562,1), (106932335,852844198937,1), (108864000,560723233384,1), (109034100,50256748009,0), 
  (110164235,265854401312,1), (111865235,751124186312,0), (112885835,395570747687,0), (114416735,401170014437,1), (114586835,880840532687,1), (114817500,1017996684634,1), 
  (115267235,643804906937,0), (115668000,621381956509,1), (116518500,224767228384,1), (117138335,530886360812,0), (119070000,112781893384,1), (119519735,779120520062,0), 
  (119920500,794026014634,0), (120370235,1021755412562,0), (120941100,964803650509,0), (122241335,908836866437,1), (123091835,73612909562,1), (123492600,852818315509,0), 
  (123772235,914436133187,0), (124792835,558882694562,0), (125023500,570055344634,0), (127575000,458070009634,1), (127745100,1025462373634,0), (128024735,1049751746312,0), 
  (128595600,628847645509,1), (130977000,1027328795884,1), (131827500,630714067759,0), (132277235,107208510062,0), (132678000,234099339634,1), (133297835,829513920812,0), 
  (133698600,404876975509,0), (134549100,8262247384,1), (135679235,1077748080062,1), (136930500,406743397759,1), (137781000,10128669634,0), (138230735,727793908187,0), 
  (138400835,129605577062,1), (138801600,180906305509,0), (139482000,294758062759,0), (139652100,862150426759,0), (142203600,750165091759,1), (142653335,264921190187,0), 
  (144585000,70787392759,1), (144755100,638179756759,1), (145204835,992825867687,0), (145605600,241565028634,0), (145885235,755790241937,1), (146456100,922809149884,1), 
  (147586235,163201177562,0), (148157100,129579693634,0), (148606835,885506588312,0), (149688000,924675572134,1), (150137735,891105855062,0), (150307835,292917523937,0), 
  (151559100,698838479884,1), (151838735,298516790687,0), (152239500,812690237134,1), (152409600,302223751759,0), (155240735,191197511312,0), (156091235,433832403812,0), 
  (156662100,474867809884,1), (157111835,78278965187,1), (157512600,78253081759,0), (157962335,320913857687,0), (158812835,563548750187,0), (159493235,326513124437,0), 
  (160513835,1048818535187,0), (162445500,364748897134,0), (162615600,932141261134,1), (163296000,1045993018384,1), (163466100,535526533009,0), (163745735,461828737562,1), 
  (164316600,138911804884,0), (165446735,947098522562,0), (166017600,423541198009,1), (166698000,537392955259,1), (167998235,597144350687,1), (168168335,1076814868937,0), 
  (168399000,822022348384,1), (168848735,839779243187,0), (169419600,992799984259,0), (170100000,28792892134,1), (170719835,726860697062,1), (173502000,598051678384,0), 
  (174352500,201436950259,1), (174522600,768829314259,0), (174802235,382505791937,1), (175203000,882681071509,0), (175652735,625140684437,0), (176223600,1053458707384,1), 
  (176673335,269587245812,1), (177074100,656843979259,1), (178374335,754857030812,0), (180075335,162267966437,1), (180306000,658710401509,1), (180476100,148243916134,1), 
  (181156500,262095673384,0), (183878100,717502702384,0), (186879335,1025488257062,0), (187559735,788452631312,1), (187960500,322754396509,1), (188130600,890146760509,0), 
  (189260735,195863566937,0), (190961735,681133351937,1), (191362500,892013182759,1), (191812235,923768244437,1), (192383100,1062790818634,0), (192662735,88544287562,0), 
  (193683335,810849698312,1), (194934600,950805483634,1), (196234835,460895526437,1), (196465500,668042512759,1)
])
private lemma orb6_ok : OrbitValid orb6 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (3233576548125, 1972879652311, [
  (3171335,716727243698,1), (8274335,2004558596198,1), (10716300,1208579740936,1), (10825835,2648474272448,1), (11846435,2906040542948,1), (16949435,960295347323,0), 
  (17860500,699046466686,0), (19500935,1604211023573,0), (26134835,44815233698,1), (27155435,302381504198,0), (28576800,3168323103436,0), (39912935,288383337323,1), 
  (46437300,1894489917811,1), (52670435,274385170448,0), (53581500,1384956643561,1), (56752835,1304650252448,0), (59304335,1948565928698,0), (64297800,620656732186,0), 
  (64407335,2820733073,1), (71442000,111123457936,0), (73082435,2192134032323,0), (74613335,2578483438073,1), (79716335,632738242448,0), (82158300,2580400094686,0), 
  (82267835,1276653918698,1), (87370835,2564485271198,1), (88391435,2822051541698,0), (89302500,2070866820436,0), (90942935,232390669823,0), (93494435,876306346073,1), 
  (100018800,1306566909061,1), (100128335,2550487104323,1), (101148935,2808053374823,0), (105231335,604741908698,0), (107163000,797033634811,1), (110334335,1892573261198,1), 
  (112885835,2536488937448,1), (117879300,32733723436,1), (117988835,590743741823,1), (123091835,1878575094323,1), (125023500,2756776997311,0), (126663935,2780057041073,0), 
  (129215435,190396169198,1), (131766935,834311845448,1), (135739800,1992477085936,1), (136869935,2122143197948,0), (142884000,1482943811686,1), (144524435,820313678573,0), 
  (147075935,1464229354823,0), (153600300,718643900311,0), (154730435,162399835448,0), (159833435,1450231187948,0), (160744500,209110626061,0), (163915835,2480496269948,0), 
  (171460800,2678387262811,0), (176673335,2466498103073,0), (177693935,2724064373573,0), (178605000,2168853988561,0), (180245435,134403501698,1), (181776335,520752907448,1), 
  (182796935,778319177948,0), (186879335,1808584259948,1), (189321300,1404554077186,1), (189430835,2452499936198,1), (196465500,895020802936,0), (198105935,1408236687323,0), 
  (204739835,3082417445573,1), (207181800,130720891561,1), (207291335,492756573698,0), (208311935,750322844198,1), (212394335,1780587926198,0), (214326000,2854764165436,0), 
  (225151835,1766589759323,1), (231275435,78410834198,0), (232186500,1580930979811,1), (235357835,1108675916198,1), (236378435,1366242186698,1), (241481435,2654073539198,1), 
  (242902800,816631068436,0), (243012335,3040422944948,1), (248115335,1094677749323,1), (249135935,1352244019823,1), (250047000,307097794186,0), (254238935,2640075372323,1), 
  (260763300,2776374430936,0), (261893435,1338245852948,0), (265975835,2368510934948,1), (266996435,2626077205448,0), (267907500,2266841156686,1), (271078835,422765739323,1), 
  (273630335,1066681415573,0), (276181835,1710597091823,0), (278623800,1502541245311,0), (283836335,408767572448,1), (285768000,993007971061,1), (287408435,1310249519198,0), 
  (288939335,1696598924948,0), (289959935,1954165195448,0), (296484300,228708059686,0), (297614435,652335676073,0), (301696835,1682600758073,1), (302717435,1940167028573,1), 
  (303628500,2952751333561,1), (307820435,3227998381073,0), (314344800,2188451422186,1), (315474935,1926168861698,0), (319557335,2956433943698,0), (321489000,1678918147936,1), 
  (324660335,1010688748073,0), (329763335,2298520100573,1), (332205300,914618236561,1), (333335435,3200002047323,0), (339349500,405084962311,0), (343541435,2542088204198,1), 
  (346092935,3186003880448,1), (347623835,338776738073,0), (350065800,2874361599061,0), (350175335,982692414323,0), (351195935,1240258684823,1), (355278335,2270523766823,1), 
  (356298935,2528090037323,0), (358850435,3172005713573,0), (361401935,582344841698,0), (367926300,1600528413436,0), (373138835,310780404323,0), (374159435,568346674823,0), 
  (375070500,1090995139186,1), (385786800,326695227811,1), (385896335,296782237448,1), (386916935,554348507948,0), (392931000,3050738501686,0), (394571435,2486095536698,1), 
  (397122935,3130011212948,0), (399674435,540350341073,0), (402225935,1184266017323,0), (403647300,2286438590311,0), (403756835,1570615423073,0), (404777435,1828181693573,1), 
  (414983435,1170267850448,1), (419065835,2200532932448,1), (421507800,1012605404686,1), (422637935,3102014879198,1), (426720335,898703413073,0), (434374835,2830450441823,0), 
  (436926335,240789569948,1), (439368300,2972348767186,1), (440498435,1142271516698,1), (445601435,2430102869198,1), (446512500,2462815492936,0), (457228800,1698515581561,0), 
  (458358935,2416104702323,1), (464373000,1188982307311,1), (468564935,1758190859198,1), (472647335,2788455941198,0), (475089300,424682395936,0), (475198835,198795069323,0), 
  (476219435,456361339823,0), (481322435,1744192692323,0), (482233500,3148725669811,0), (492949800,2384425758436,0), (500094000,1874892484186,0), (501734435,428365006073,1), 
  (504285935,1072280682323,1), (506837435,1716196358573,0), (510810300,1110592572811,0), (510919835,2746461440573,1), (516022835,800716244948,1), (517043435,1058282515448,1), 
  (517954500,601059298561,0), (522146435,2346113867948,0), (526228835,142802401823,1), (528670800,3070335935311,1), (529800935,1044284348573,0), (533883335,2074549430573,0), 
  (535815000,2560802661061,0), (538986335,128804234948,0), (544089335,1416635587448,0), (546531300,1796502749686,0), (553675500,1286969475436,1), (556846835,1402637420573,1), 
  (557867435,1660203691073,0), (564391800,522669564061,0), (570624935,1646205524198,1), (575727935,2934036876698,0), (582252300,2482412926561,0), (583382435,1632207357323,1), 
  (587464835,2662472439323,1), (589396500,1972879652311,0)
])
private lemma orb7_ok : OrbitValid orb7 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 1865064828664, [
  (8274335,902432883227,1), (10206000,1977050163664,0), (10716300,2629364740039,0), (11846435,2156668635227,1), (15309000,2033042831164,1), (17860500,2061039164914,1), 
  (18370800,2713353741289,1), (20412000,2089035498664,1), (22963500,2117031832414,1), (23473800,2769346408789,0), (26134835,706458546977,1), (28576800,2825339076289,0), 
  (29706935,1960694298977,1), (33169500,2229017167414,0), (33679800,2881331743789,0), (35721000,2257013501164,0), (36231300,2909328077539,0), (41334300,2965320745039,1), 
  (45927000,2368998836164,1), (47567435,1764719962727,1), (59194800,3161295081289,1), (61855835,314509874477,1), (64297800,3217287748789,1), (65427935,1568745626477,1), 
  (71952300,67700201914,0), (74503800,95696535664,0), (77055300,123692869414,1), (79716335,118535538227,0), (81648000,2760947508664,1), (83288435,1372771290227,1), 
  (89812800,263674538164,1), (92364300,291670871914,1), (100018800,375659873164,0), (101148935,1176796953977,1), (104611500,3012914512414,0), (112266000,3096903513664,0), 
  (112776300,515641541914,1), (115437335,2960163413852,1), (117879300,571634209414,0), (119009435,980822617727,1), (122472000,3208888848664,0), (125533800,655623210664,1), 
  (127575000,31304968039,0), (133297835,2764189077602,1), (136869935,784848281477,1), (143394300,851597546914,1), (145945800,879593880664,1), (148497300,907590214414,0), 
  (151158335,2568214741352,0), (153090000,311268305539,0), (154730435,588873945227,1), (158193000,367260973039,0), (165847500,451249974289,1), (166357800,1103564550664,1), 
  (169018835,2372240405102,0), (171460800,1159557218164,0), (172590935,392899608977,1), (178605000,591231643039,1), (179115300,1243546219414,1), (183708000,647224310539,1), 
  (184218300,1299538886914,0), (186879335,2176266068852,1), (188811000,703216978039,1), (189321300,1355531554414,1), (190451435,196925272727,1), (196465500,787205979289,0), 
  (196975800,1439520555664,0), (199527300,1467516889414,0), (202078800,1495513223164,0), (204739835,1980291732602,0), (208311935,950936477,0), (214326000,983180315539,0), 
  (222600335,1784317396352,0), (225042300,1747480226914,0), (226172435,3038553148352,0), (232696800,1831469228164,0), (237289500,1235147319289,0), (237799800,1887461895664,1), 
  (240460835,1588343060102,1), (242392500,1291139986789,0), (244032935,2842578812102,0), (250557300,2027443564414,1), (253108800,2055439898164,0), (255660300,2083436231914,1), 
  (261893435,2646604475852,1), (265356000,1543106990539,0), (276181835,1196394387602,0), (279753935,2450630139602,0), (283216500,1739081326789,1), (285768000,1767077660539,1), 
  (286278300,2419392236914,0), (294042335,1000420051352,0), (295974000,1879062995539,1), (297614435,2254655803352,1), (315474935,2058681467102,1), (321489000,2159026333039,1), 
  (326592000,2215019000539,0), (329763335,608471378852,0), (331695000,2271011668039,0), (332205300,2923326244414,0), (333335435,1862707130852,0), (339859800,3007315245664,0), 
  (342411300,3035311579414,0), (344452500,2410993336789,1), (347623835,412497042602,1), (350065800,3119300580664,0), (351195935,1666732794602,0), (354658500,2522978671789,0), 
  (355168800,3175293248164,1), (357210000,2550975005539,0), (357720300,3203289581914,1), (365484335,216522706352,0), (367926300,81698368789,1), (369056435,1470758458352,0), 
  (372519000,2718953008039,1), (380683800,221680037539,0), (383344835,20548370102,1), (385786800,277672705039,1), (386916935,1274784122102,1), (392931000,2942923678039,1), 
  (393441300,361661706289,1), (398034000,2998916345539,0), (401205335,3058150581977,1), (403137000,3054909013039,1), (404777435,1078809785852,0), (406198800,501643375039,1), 
  (408750300,529639708789,0), (413853300,585632376289,0), (419065835,2862176245727,1), (420997500,17306801164,1), (428652000,101295802414,1), (433755000,157288469914,0), 
  (434265300,809603046289,1), (436926335,2666201909477,1), (438858000,213281137414,0), (439368300,865595713789,1), (440498435,686861113352,0), (451615500,353262806164,0), 
  (452125800,1005577382539,0), (454786835,2470227573227,0), (456718500,409255473664,0), (457228800,1061570050039,0), (458358935,490886777102,1), (459780300,1089566383789,1), 
  (462331800,1117562717539,0), (467434800,1173555385039,1), (472647335,2274253236977,1), (476219435,294912440852,1), (479682000,661222477414,1), (487336500,745211478664,1), 
  (490507835,2078278900727,0), (494079935,98938104602,0), (497542500,857196813664,0), (500604300,1537507723789,0), (502645500,913189481164,0), (503155800,1565504057539,0), 
  (505197000,941185814914,1), (510300000,997178482414,0), (511940435,3136540316477,0), (513361800,1677489392539,1), (518464800,1733482060039,1), (521016300,1761478393789,1), 
  (526228835,1686330228227,0), (528160500,1193152818664,1), (528670800,1845467395039,0), (529800935,2940565980227,1), (544089335,1490355891977,1), (546531300,2041441731289,1), 
  (547661435,2744591643977,1), (551124000,1445119822414,1), (553675500,1473116156164,0), (554185800,2125430732539,1), (556227000,1501112489914,1), (556737300,2153427066289,1), 
  (559288800,2181423400039,0), (561949835,1294381555727,0), (563881500,1585101491164,1), (564391800,2237416067539,1), (565521935,2548617307727,0), (568984500,1641094158664,1), 
  (571536000,1669090492414,1), (572046300,2321405068789,1), (579810335,1098407219477,1), (581742000,1781075827414,1), (582252300,2433390403789,0), (583382435,2352642971477,0), 
  (586845000,1837068494914,1), (589396500,1865064828664,1)
])
private lemma orb8_ok : OrbitValid orb8 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (14012165041875, 9777354399209, [
  (340200,13987069784084,1), (2320835,11376669313162,0), (3742200,35563465334,0), (4592700,3553769406584,0), (5953500,6380465904209,0), (6573335,13803018238162,0), 
  (8274335,761392766287,1), (9975335,1731932336287,0), (10206000,9959330568584,1), (12526835,3187741691287,0), (12757500,6501783350459,0), (13377335,3673011476287,1), 
  (14227835,4158281261287,1), (15078335,4643551046287,1), (15649200,7253951517209,1), (15928835,5128820831287,0), (16159500,6562442073584,0), (16499700,10772157458459,0), 
  (17629835,6099360401287,1), (18200700,3796404299084,1), (19051200,7314610240334,0), (19330835,7069899971287,0), (20181335,7555169756287,0), (20752200,338857080959,1), 
  (22453200,7375268963459,1), (24433835,9981518681287,1), (24664500,13720171402334,1), (25004700,3917721745334,1), (26134835,10952058251287,0), (26365500,6744418242959,0), 
  (26705700,10954133627834,1), (26985335,11437328036287,0), (27835835,11922597821287,1), (28066500,13780830125459,0), (29536835,12893137391287,1), (29767500,6805076966084,1), 
  (30618000,10323282907334,1), (31237835,13863676961287,1), (33509700,11075451074084,0), (33789335,1307321274412,0), (34360200,581491973459,1), (35721000,3408188471084,0), 
  (36911700,11136109797209,1), (38041835,3733670199412,1), (39463200,7678562579084,0), (40313700,11196768520334,0), (42294335,6160019124412,1), (43995335,7130558694412,0), 
  (44566200,763468142834,0), (45696335,8101098264412,0), (45927000,3590164640459,1), (47397335,9071637834412,0), (47628000,10626576522959,0), (48247835,9556907619412,1), 
  (48478500,132617422334,0), (48818700,4342332807209,1), (49098335,10042177404412,1), (49948835,10527447189412,1), (50519700,11378744689709,1), (51649835,11497986759412,1), 
  (52500335,11983256544412,0), (53350835,12468526329412,1), (53581500,7229688027959,1), (54201335,12953796114412,1), (54432000,10747893969209,1), (54772200,945444312209,0), 
  (55902335,13924335684412,0), (56133000,3772140809834,1), (56473200,7981856194709,1), (56752835,397440427537,1), (57323700,11500062135959,1), (58174200,1006103035334,1), 
  (59304335,1853249782537,1), (59535000,3832799532959,0), (60154835,2338519567537,1), (60725700,11560720859084,1), (61855835,3309059137537,0), (62086500,375252314834,1), 
  (62706335,3794328922537,1), (64638000,10929870138584,0), (65257835,5250138277537,0), (65488500,435911037959,1), (67809335,6705947632537,0), (68659835,7191217417537,0), 
  (69230700,4706285145959,1), (69510335,7676487202537,1), (69741000,4014775702334,0), (70081200,8224491087209,0), (70931700,11742697028459,0), (71442000,11051187584834,1), 
  (72061835,9132296557537,1), (72292500,557228484209,0), (72912335,9617566342537,1), (73762835,10102836127537,1), (73993500,7593640366709,0), (74613335,10588105912537,1), 
  (76034700,4827602592209,0), (77164835,12043915267537,1), (78015335,12529185052537,0), (78586200,1370055374084,0), (79716335,13499724622537,0), (79947000,4196751871709,0), 
  (80287200,8406467256584,0), (81648000,11233163754209,0), (83118335,1428638720662,1), (85669835,2884448075662,1), (85900500,799863376709,0), (87091200,8527784702834,0), 
  (87370835,3854987645662,0), (87941700,12045990644084,1), (88221335,4340257430662,1), (89922335,5310797000662,1), (90153000,4378728041084,0), (90493200,8588443425959,1), 
  (90772835,5796066785662,1), (91854000,11415139923584,1), (92194200,1612690266584,1), (92473835,6766606355662,0), (93895200,8649102149084,0), (95025335,8222415710662,1), 
  (95256000,11475798646709,0), (95875835,8707685495662,1), (96446700,5191554930959,1), (97576835,9678225065662,1), (97807500,8018251428584,1), (99277835,10648764635662,0), 
  (99508500,1042498269209,0), (100978835,11619304205662,0), (101209500,8078910151709,1), (102679835,12589843775662,0), (103530335,13075113560662,0), (104380835,13560383345662,1), 
  (105231335,33488088787,0), (105802200,1855325159084,1), (106652700,5373531100334,1), (106932335,1004027658787,1), (107503200,8891737041584,1), (107782835,1489297443787,1), 
  (108013500,8200227597959,1), (109483835,2459837013787,1), (109714500,1224474438584,0), (110054700,5434189823459,1), (111755700,12470601705959,0), (113736335,4886185938787,0), 
  (114307200,9013054487834,1), (115668000,11839750985459,0), (117138335,6827265078787,1), (117369000,4863997826084,0), (118839335,7797804648787,0), (119689835,8283074433787,1), 
  (119920500,1406450607959,0), (120260700,5616165992834,0), (120540335,8768344218787,1), (121961700,12652577875334,0), (122241335,9738883788787,0), (122812200,2158618774709,0), 
  (123322500,1467109331084,1), (123942335,10709423358787,0), (125874000,12021727154834,0), (126493835,12165232713787,1), (127344335,12650502498787,0), (127915200,9255689380334,1), 
  (128765700,12773895321584,0), (129616200,2279936220959,0), (130746335,579416596912,0), (130977000,5106632718584,0), (131596835,1064686381912,0), (131827500,8624838659834,1), 
  (132167700,12834554044709,1), (133297835,2035225951912,1), (133528500,1649085500459,1), (133868700,5858800885334,0), (134148335,2520495736912,0), (134998835,3005765521912,1), 
  (137550335,4461574876912,1), (138400835,4946844661912,1), (139251335,5432114446912,0), (139482000,12264362047334,1), (139822200,2461912390334,0), (140952335,6402654016912,0), 
  (141802835,6887923801912,1), (143734500,1831061669834,0), (145204835,8829002941912,1), (145775700,13077188937209,1), (149457335,11255351866912,1), (150028200,2643888559709,1), 
  (151389000,5470585057334,1), (152008835,12711161221912,0), (153940500,2013037839209,0), (155410835,640075320037,1), (155981700,13259165106584,1), (157342500,2073696562334,0), 
  (157682700,6283411947209,1), (157962335,2095884675037,1), (158533200,9801617888459,0), (158812835,2581154460037,1), (159043500,9110108444834,0), (159383700,13319823829709,0), 
  (159663335,3066424245037,1), (160234200,2825864729084,1), (161935200,9862276611584,1), (162214835,4522233600037,1), (163065335,5007503385037,1), (163915835,5492773170037,0), 
  (165337200,9922935334709,0), (167317835,7433852310037,0), (167888700,6465388116584,1), (169018835,8404391880037,0), (169249500,9292084614209,1), (169869335,8889661665037,1), 
  (170719835,9374931450037,1), (170950500,2316331454834,0), (171801000,5834537396084,0), (173271335,10830740805037,1), (173502000,12870949278584,0), (173842200,3068499621584,1), 
  (174121835,11316010590037,0), (174972335,11801280375037,0), (176393700,13623117445334,1), (176673335,12771819945037,1), (177244200,3129158344709,0), (177523835,13257089730037,0), 
  (178094700,6647364285959,0), (179224835,215464258162,0), (180925835,1186003828162,0), (181156500,2498307624209,0), (183197700,13744434891584,1), (184327835,3127082968162,1), 
  (185178335,3612352753162,1), (185409000,6077172288584,1), (185749200,10286887673459,0), (186879335,4582892323162,1), (187450200,3311134514084,1), (187729835,5068162108162,0), 
  (188580335,5553431893162,0), (189661500,9656036952959,0), (190512000,13174242894209,0), (191982335,7494511033162,1), (194533835,8950320388162,1), (194764500,2740942516709,1), 
  (195104700,6950657901584,1), (195384335,9435590173162,1), (196465500,9777354399209,0)
])
private lemma orb9_ok : OrbitValid orb9 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (14012165041875, 1679370301003, [
  (619835,9143991217604,0), (850500,6168115812253,1), (1130135,8452481773979,1), (2831135,1476728614604,1), (3171335,5686443999479,1), (3402000,5622187304128,1), 
  (4252500,10110932815378,1), (5103000,587513284753,1), (6573335,5747102722604,1), (6804000,9565004307253,0), (8505000,4530330287878,0), (9124835,2289555504479,1), 
  (9635135,1598046060854,1), (10206000,13507821310378,1), (10485635,5116252002104,1), (11907000,8473147291003,1), (13037135,1658704783979,0), (14227835,9386626110104,0), 
  (14458500,7927218782878,0), (14738135,8695116666479,1), (15078335,12904832051354,1), (15309000,12415964294128,1), (16439135,1719363507104,0), (16779335,5929078891979,1), 
  (17010000,7381290274753,1), (17860500,11870035786003,1), (18711000,2346616255378,1), (18990635,12273981330854,1), (22732835,2532190396979,1), (22963500,10778178769753,0), 
  (23814000,1254759239128,1), (26365500,708830731003,1), (26985335,6111055061354,1), (28346135,8937751558979,0), (29196635,12455957500229,1), (30047135,1961998399604,1), 
  (31468500,13629138756628,0), (32598635,12516616223354,1), (33169500,8594464737253,1), (34020000,13083210248503,1), (34299635,5540863063979,0), (34639835,9750578448854,0), 
  (34870500,3559790717878,0), (35721000,8048536229128,1), (36571500,12537281740378,1), (36851135,2083315845854,0), (37191335,6293031230729,1), (39123000,11991353232253,1), 
  (39973500,2467933701628,0), (40593335,6353689953854,0), (40824000,6956679212878,1), (41674500,11445424724128,0), (42294335,13390101836354,0), (42525000,1922005193503,0), 
  (42804635,12698592392729,1), (44505635,5722839233354,0), (45356135,9241045174604,0), (47628000,830148177253,1), (48478500,5318893688503,0), (49329000,9807639199753,0), 
  (50179500,284219669128,0), (50459135,2325950738354,1), (51309635,5844156679604,0), (52160135,9362362620854,0), (52500335,13572078005729,1), (52731000,13750456202878,0), 
  (53581500,4227036672253,0), (54201335,6596324846354,0), (54432000,8715782183503,0), (54711635,5904815402729,1), (55051835,10114530787604,1), (56133000,3681108164128,1), 
  (56412635,12941227285229,0), (56752835,3138777628229,1), (58684500,3135179656003,0), (59535000,7623925167253,1), (60385500,12112670678503,0), (62366135,9544338790229,1), 
  (63787500,2043322639753,0), (64407335,6778301015729,1), (65488500,11020813662253,1), (66339000,1497394131628,0), (68319635,6147450295229,0), (68659835,10357165680104,0), 
  (69741000,5440211134753,0), (71442000,405537115378,0), (72292500,4894282626628,1), (72572135,9726314959604,0), (72912335,13936030344479,1), (73762835,3442071243854,1), 
  (73993500,13871773649128,0), (74844000,4348354118503,1), (76545000,13325845141003,1), (78015335,7020935908229,1), (78525635,6329426464604,1), (79716335,45182748854,0), 
  (79947000,3256497102253,0), (80226635,13365838347104,0), (81077135,2871879246479,1), (81927635,6390085187729,0), (82778135,9908291128979,0), (83349000,7199314105378,1), 
  (84199500,11688059616628,1), (84479135,2932537969604,1), (85050000,2164640086003,0), (85669835,10660459295729,0), (86751000,11142131108503,1), (87601500,1618711577878,1), 
  (87881135,2993196692729,1), (89922335,227158918229,1), (90153000,1072783069753,1), (90432635,13547814516479,1), (92473835,10781776741979,1), (95875835,10842435465104,1), 
  (96386135,10150926021479,1), (97807500,13447162587253,1), (98937635,6693378803354,1), (99508500,8412488567878,0), (99788135,10211584744604,1), (100638635,13729790685854,0), 
  (101209500,3377814548503,0), (103761000,2831886040378,0), (104380835,3987999751979,1), (104611500,7320631551628,0), (105741635,6814696249604,0), (106081835,11024411634479,1), 
  (106312500,2285957532253,1), (107163000,6774703043503,1), (107782835,4048658475104,0), (108013500,11263448554753,1), (108293135,3357149031479,0), (109483835,11085070357604,0), 
  (109994135,10393560913979,0), (110334335,591111256979,0), (111415500,1194100516003,0), (112266000,5682846027253,1), (113116500,10171591538503,0), (113967000,648172007878,0), 
  (115437335,7688181862604,0), (115668000,9625663030378,0), (117369000,4590989011003,1), (117648635,20919259604,0), (119070000,13568480033503,0), (119349635,7057331142104,0), 
  (120771000,8533806014128,1), (122751635,7117989865229,1), (123322500,7987877506003,0), (123602135,10636195806479,0), (124173000,12476623017253,0), (125023500,2953203486628,1), 
  (125643335,7870158031979,0), (125874000,7441948997878,1), (127344335,894404872604,0), (127575000,2407274978503,0), (128194835,4412610813854,0), (130126500,1861346470378,1), 
  (130977000,6350091981628,1), (131827500,10838837492878,0), (133297835,11509681419479,0), (134148335,1015722318854,0), (134658635,324212875229,1), (135229500,769489454128,1), 
  (135509135,3842418816479,0), (135849335,8052134201354,1), (136930500,9746980476628,0), (137210135,10878830698979,0), (137781000,223560946003,1), (138060635,384871598354,0), 
  (138631500,4712306457253,1), (139251335,8112792924479,0), (139482000,9201051968503,1), (139761635,7421283480854,0), (140332500,13689797479753,1), (141183000,4166377949128,1), 
  (141462635,445530321479,0), (141802835,4655245706354,1), (142884000,13143868971628,1), (143734500,3620449441003,1), (144014135,11000148145229,0), (144354335,1197698488229,1), 
  (145204835,4715904429479,1), (145715135,4024394985854,0), (147987000,12052011955378,0), (148837500,2528592424753,0), (149457335,8294769093854,1), (149688000,7017337936003,1), 
  (151158335,1319015934479,1), (152008835,4837221875729,0), (152519135,4145712432104,1), (153369635,7663918373354,0), (153709835,11873633758229,0), (154791000,5925480919753,0), 
  (155921135,4206371155229,1), (156492000,890806900378,0), (158193000,9868297922878,0), (158472635,748823937104,0), (159323135,4267029878354,1), (159663335,8476745263229,0), 
  (159894000,4833623903503,1), (160744500,9322369414753,1), (161364335,1500992103854,0), (161595000,13811114926003,0), (163575635,7845894542729,0), (164146500,13265186417878,0), 
  (165616835,5079856768229,0), (165847500,8230512398503,1), (166698000,12719257909753,0), (167828135,11424759207104,0), (169249500,12173329401628,1), (169529135,4449006047729,1), 
  (169869335,8658721432604,0), (171570335,1682968273229,1), (172651500,2103981362878,1), (173781635,8027870712104,0), (174352500,11081472385378,1), (174972335,1743626996354,1), 
  (175203000,1558052854753,1), (175482635,1052117552729,1), (176053500,6046798366003,1), (176333135,4570323493979,0), (176904000,10535543877253,1), (177183635,8088529435229,1), 
  (177523835,12298244820104,1), (177754500,1012124346628,1), (179224835,5322491660729,1), (179455500,9989615369128,1), (179735135,4630982217104,0), (180925835,12358903543229,1), 
  (181156500,4954941349753,1), (182007000,9443686861003,0), (183708000,4409012841628,1), (187729835,12480220989479,1), (188240135,11788711545854,1), (189090635,1294752445229,1), 
  (189430835,5504467830104,0), (189941135,4812958386479,1), (190512000,12294646847878,0), (191362500,2771227317253,0), (193914000,2225298809128,1), (195044135,11910028992104,1), 
  (195384335,2107579335104,0), (195615000,11202789831628,1), (196465500,1679370301003,0)
])
private lemma orb10_ok : OrbitValid orb10 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (25221897075375, 5640628258588, [
  (2143260,24289546096138,0), (3171335,13558655139509,1), (3674160,19594560926263,1), (6123600,12082584654463,1), (6233135,15742369172009,1), (7654500,7387599484588,1), 
  (9185400,2692614314713,1), (11438195,4321544782034,1), (12356735,20109797237009,0), (12859560,16646546982388,1), (14390460,11951561812513,1), (14499995,6505258814534,0), 
  (16030895,7597115830784,0), (16949435,23385368285759,0), (17561795,8688972847034,1), (20514060,18393518208388,0), (20623595,10872686879534,1), (22044960,13698533038513,0), 
  (25106760,4308562698763,1), (26637660,24835474604263,0), (28278095,16331971960784,1), (29087100,17323498332463,1), (30618000,12628513162588,0), (30727535,7990184356634,1), 
  (31339895,18515685993284,1), (32148900,7933527992713,1), (37353960,17192475490513,0), (38272500,14375484388588,0), (39803400,9680499218713,0), (43587095,2028645047909,1), 
  (45008460,18939446716513,1), (46648895,4212359080409,1), (48179795,5304216096659,1), (48988800,6732485274838,1), (50519700,2037500104963,0), (52160135,23276182584134,1), 
  (52662960,20686417942513,0), (55834295,10763501177909,1), (58174200,3784471330963,0), (58283735,2421713573759,1), (58786560,1906477263013,1), (59814635,3513570590009,0), 
  (60426995,14039072226659,1), (61236000,19616398066588,0), (62766900,14921412896713,0), (63488795,16222786259159,1), (65938235,7880998655009,1), (67469135,8972855671259,1), 
  (69000035,10064712687509,1), (70530935,11156569703759,0), (71143295,21682071340409,0), (71952300,11973398952838,0), (73483200,7278413782963,1), (73592735,13340283736259,1), 
  (74095560,5400419715013,0), (75014100,2583428613088,0), (77157360,21232346450638,0), (77266895,827602330034,1), (78797795,1919459346284,1), (79716335,17707711801259,1), 
  (81137700,9025385008963,1), (81247235,18799568817509,0), (81859595,4103173378784,0), (82668600,4330399839088,1), (84309035,20983282850009,1), (84811860,22979317676638,0), 
  (86342760,18284332506763,0), (86452295,7378744427534,0), (87873660,13589347336888,1), (87983195,8470601443784,0), (90432635,128813839634,1), (90935460,4199376997138,1), 
  (91854000,1382385895213,0), (91963535,1220670855884,0), (92575895,11746172492534,1), (95025335,3404384888384,1), (99618035,6679955937134,0), (100120860,1251363053263,0), 
  (101148935,7771812953384,1), (101651760,21778274958763,0), (102679835,8863669969634,0), (104101200,14266298686963,0), (106244460,7693319449138,0), (107163000,4876328347213,1), 
  (109306260,23525246184763,1), (116457935,18690383115884,0), (117879300,22455226308838,1), (120132095,6177701709659,0), (121553460,11187261901138,1), (123084360,6492276731263,0), 
  (127174235,1111485154259,1), (130236035,3295199186759,1), (131766935,4387056203009,1), (133800660,24071174692888,0), (134828735,6570770235509,0), (136250100,16559198421088,0), 
  (137781000,11864213251213,0), (138502895,19279985904659,0), (139311900,7169228081338,1), (140033795,20371842920909,0), (140952335,10938198300509,1), (141455160,596248843513,0), 
  (141564695,21463699937159,1), (145545035,14213769349259,1), (149219195,1701087943034,0), (150640560,22870131975013,1), (152171460,18175146805138,1), (152280995,3884801975534,1), 
  (153702360,13480161635263,1), (155233260,8785176465388,1), (156151800,5968185363463,0), (156873695,7160373024284,1), (159323135,24040482495509,0), (160744500,17105126929213,0), 
  (162384935,1002299452634,0), (162887760,10532147691388,1), (165949560,1142177351638,1), (167480460,21669089257138,0), (169929900,14157112985338,0), (170039435,6461584533884,0), 
  (170651795,16987086170534,0), (172182695,18078943186784,0), (173101235,8645298566384,0), (173604060,2889148577638,0), (173713595,19170800203034,0), (176163035,10829012598884,0), 
  (177584400,15904084211338,1), (178306295,22446371251784,0), (179115300,11209099041463,0), (180755735,14104583647634,1), (181368095,24630085284284,1), (184320360,20468046539263,0), 
  (184429895,1591902241409,0), (186769800,12956070267463,0), (187382160,11078076199513,1), (188300700,8261085097588,1), (189022595,4867473290159,1), (189831600,3566099927713,1), 
  (191472035,21747582761384,1), (192084395,7051187322659,1), (194533835,23931296793884,1), (197595635,893113751009,0), (198098460,3435077085763,1), (202078800,16450012719463,0), 
  (202800695,14694186436409,1), (204331595,15786043452659,0), (205752960,5182048311763,1), (205862495,16877900468909,1), (209733300,18196983945463,0), (209842835,9627969881009,0), 
  (214326000,4112028435838,0), (216578795,24520899582659,1), (218000160,18065961103513,0), (219028235,16179111978509,0), (219531060,13370975933638,0), (220449600,10553984831713,0), 
  (220559135,17270968994759,1), (221171495,2574573556034,1), (223511400,1164014491963,0), (224233295,4758287588534,1), (226682735,21638397059759,1), (227185560,15117947159638,1), 
  (228716460,10422961989763,0), (231778260,1032991650013,1), (231887795,10217572669784,0), (232696800,23437897623463,1), (234227700,18742912453588,0), (234337235,1875785065634,0), 
  (235758600,14047927283713,0), (236480495,13493143718534,1), (237399035,4059499098134,1), (238011395,14585000734784,1), (239432760,2779962876013,0), (240460835,6243213130634,0), 
  (243413100,15794898509713,1), (245556360,9221919271888,0), (245665895,20044285816034,1), (247196795,21136142832284,0), (248727695,22227999848534,1), (250149060,20358860837638,0), 
  (251679960,15663875667763,1), (253320395,281673821909,0), (255769835,17161783293134,1), (256382195,2465387854409,1), (257191200,23983826131588,0), (261893435,21529211358134,1), 
  (262396260,8020876554013,0), (263424335,22621068374384,0), (264845700,508900282213,0), (266988960,19157818119763,0), (267098495,10108386968159,0), (270050760,9767847780013,1), 
  (270160295,12292101000659,0), (271581660,5072862610138,1), (271691195,13383958016909,1), (274031100,22782783413713,1), (274140635,5042170412759,1), (274752995,15567672049409,0), 
  (277705260,11514819006013,1), (277814795,17751386081909,0), (278623800,8697827904088,0), (280876595,19935100114409,1), (283216500,19834769469838,1), (285469295,23210671163159,1), 
  (287918735,14868883559009,1), (290980535,17052597591509,0), (293014260,15008761458013,0), (294545160,10313776288138,0), (295463700,7496785186213,0), (296076060,5618791118263,0), 
  (296185595,5631773201534,1), (302199660,12060747514138,0), (302309195,9999201266534,0), (303730560,7365762344263,1), (304758635,1657413662384,1), (306180000,25075683147838,0), 
  (306901895,13274772315284,0), (307710900,20380697977963,1), (309854160,13807718740138,1), (309963695,15458486347784,0), (310772700,10990727638213,1), (311494595,16550343364034,1), 
  (312915960,4417748400388,0), (313025495,17642200380284,0), (314446860,24944660305888,1), (315474935,9300412776134,0), (315977760,20249675136013,0), (317618195,20917771429034,1), 
  (319958100,8042713694338,0), (320067635,12575983824884,0), (323129435,14759697857384,0), (323632260,21996646362013,0), (326191235,16943411889884,1), (326694060,12606676022263,0), 
  (328334495,3338873467409,1), (329143500,5094699750463,1), (330674400,399714580588,1), (331286760,23743617588013,1), (332205300,20926626486088,0), (332927195,6614444516159,1), 
  (333845735,22402696971134,0), (334458095,7706301532409,1), (335879460,9658662078388,1), (337519895,9890015564909,0), (338438435,456370944509,0), (341500235,2640084977009,0), 
  (342003060,16100618474263,1), (343533960,11405633304388,1), (343643495,14257443629909,1), (345064860,6710648134513,0), (345174395,15349300646159,0), (347514300,24420568938088,0), 
  (348126660,22542574870138,0), (349045200,19725583768213,0), (352107000,10335613428463,1), (353637900,5640628258588,1)
])
private lemma orb11_ok : OrbitValid orb11 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (42036495125625, 6376480136678, [
  (3171335,10095382862254,0), (7654500,17295050299178,0), (10825835,23197667057254,0), (12247200,7031594346428,1), (18480335,36299951252254,0), (19901700,17950164508928,1), 
  (22963500,39132190624178,1), (26134835,7365740321629,0), (33789335,20468024516629,1), (38272500,18932835823553,1), (41443835,33570308711629,1), (42865200,8669379870803,1), 
  (45927000,29851405986053,0), (49098335,4636097781004,1), (53581500,40769976148553,1), (56752835,17738381976004,1), (58174200,30506520195803,1), (61236000,9652051185428,0), 
  (64407335,30840666171004,0), (72061835,1906455240379,1), (73483200,10307165395178,0), (76545000,31489191510428,0), (79716335,15008739435379,0), (88792200,32144305720178,0), 
  (91854000,11289836709803,1), (96446700,1026380757053,1), (102679835,12279096894754,1), (110334335,25381381089754,0), (111755700,22863521082053,1), (114817500,2009052071678,1), 
  (117988835,38483665284754,0), (119410200,33782091244553,1), (125643335,9549454354129,1), (127064700,2664166281428,0), (130126500,23846192396678,0), (133297835,22651738549129,1), 
  (134719200,13582736443928,1), (140952335,35754022744129,0), (145435500,3646837596053,1), (148606835,6819811813504,1), (150028200,35419876768928,1), (153090000,14565407758553,0), 
  (156261335,19922096008504,0), (160744500,25483977921053,1), (163915835,33024380203504,1), (165337200,15220521968303,0), (171570335,4090169272879,1), (179224835,17192453467879,1), 
  (180646200,37057662293303,1), (183708000,16203193282928,1), (186879335,30294737662879,0), (188300700,5939737330178,0), (195955200,16858307492678,1), (199017000,38040333607928,1), 
  (202188335,14462810927254,0), (209842835,27565095122254,1), (217497335,40667379317254,1), (218918700,7577522854553,1), (221980500,28759548969803,1), (225151835,11733168386629,1), 
  (226573200,18496093017053,1), (232806335,24835452581629,1), (234227700,29414663179553,0), (237289500,8560194169178,1), (240460835,37937736776629,0), (252598500,30397334494178,0), 
  (255769835,22105810041004,0), (257191200,20133878541428,0), (263424335,35208094236004,1), (267907500,10197979693553,1), (271078835,6273883305379,0), (275562000,21116549856053,0), 
  (280154700,10853093903303,1), (287809200,21771664065803,1), (290871000,917195055428,1), (294042335,3544240764754,0), (295463700,32690234228303,0), (301696835,16646524959754,0), 
  (306180000,22754335380428,1), (309351335,29748809154754,1), (310772700,12490879427678,1), (317005835,814598224129,1), (321489000,2554980579803,1), (324660335,13916882419129,1), 
  (326081700,34328019752678,1), (329143500,13473550742303,0), (332314835,27019166614129,0), (333736200,3210094789553,1), (339969335,40121450809129,0), (341390700,14128664952053,0), 
  (344452500,35310691067303,0), (347623835,11187239878504,0), (355278335,24289524073504,0), (359761500,15111336266678,1), (362932835,37391808268504,0), (364354200,4847880313928,0), 
  (367416000,26029906429178,0), (370587335,8457597337879,1), (375070500,36948476591678,0), (378241835,21559881532879,0), (379663200,26685020638928,0), (385896335,34662165727879,1), 
  (387317700,37603590801428,0), (393550835,5727954797254,0), (394972200,6485665838303,0), (398034000,27667691953553,1), (401205335,18830238992254,1), (402626700,17404236000803,0), 
  (413343000,7468337152928,1), (416514335,2998312256629,0), (417935700,39241376325803,0), (424168835,16100596451629,1), (428652000,29305477477928,0), (431823335,29202880646629,1), 
  (433244700,19042021525178,1), (436306500,40224047640428,1), (439477835,268669716004,0), (440899200,29960591687678,0), (447132335,13370953911004,1), (448553700,40879161850178,1), 
  (451615500,20024692839803,1), (454786835,26473238106004,0), (462441335,39575522301004,0), (466924500,41861833164803,0), (470095835,10641311370379,0), (471517200,31598377212053,0), 
  (477750335,23743595565379,0), (485404835,36845879760379,1), (486826200,11399022411428,0), (489888000,32581048526678,0), (493059335,7911668829754,0), (494480700,22317592573928,0), 
  (502135200,33236162736428,0), (505197000,12381693726053,0), (508368335,34116237219754,0), (516022835,5182026289129,0), (520506000,34218834051053,1), (523677335,18284310484129,0), 
  (525098700,23955378098303,1), (528160500,3100909087928,1), (531331835,31386594679129,0), (538986335,2452383748504,1), (540407700,3756023297678,0), (543469500,24938049412928,0), 
  (548062200,14674593460178,1), (554295335,28656952138504,0), (555716700,25593163622678,0), (558778500,4738694612303,0), (561949835,41759236333504,1), (569604335,12825025402879,0), 
  (571025700,5393808822053,0), (577258835,25927309597879,1), (578680200,16312378984553,1), (584913335,39029593792879,0), (589396500,6376480136678,1)
])
private lemma orb12_ok : OrbitValid orb12 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (54970801318125, 46355714167156, [
  (2041200,52257341321656,1), (5103000,6138980735281,0), (7144200,12040607889781,1), (8274335,24734365593533,0), (18480335,34491087905408,0), (25515000,10184450962156,0), 
  (28686335,44247810217283,1), (35721000,39692586734656,0), (40824000,54446654620906,1), (42865200,5377480457281,0), (49098335,8790453522908,1), (54201335,41154215337908,1), 
  (56133000,43738056961531,0), (64407335,50910937649783,1), (73483200,38931086456656,1), (74613335,5696858643533,1), (79716335,38060620458533,0), (83689200,13468420911031,0), 
  (89922335,47817342770408,1), (95025335,25210303267283,0), (105231335,34967025579158,1), (109204200,32267959024156,1), (115437335,44723747891033,0), (117369000,903666324031,1), 
  (132678000,45165869982781,1), (134719200,51067497137281,0), (146055335,19023113508533,0), (147987000,34457272323406,0), (150028200,40358899477906,1), (156261335,28779835820408,0), 
  (160234200,14896233932281,0), (165337200,29650301818531,1), (180646200,18941704159156,0), (181776335,25686240941033,0), (183708000,27794144890906,1), (186879335,3079201437908,0), 
  (190852200,48449839931656,1), (191982335,35442963252908,0), (216367200,12278576726656,1), (217497335,32349368373533,1), (221470200,27032644612906,0), (222600335,9742328870408,0), 
  (236779200,16324046953531,0), (239841000,25176487685281,0), (243012335,29255773494158,0), (253218335,39012495806033,0), (255150000,14467890025906,0), (257191200,20369517180406,0), 
  (258321335,16405456302908,1), (262294200,35123585066656,1), (263424335,48769218117908,1), (267397200,49877652952906,1), (270459000,3759292366531,0), (272500200,9660919521031,1), 
  (287809200,53923123179781,0), (288939335,45675623238533,0), (290871000,7804762593406,0), (294042335,23068583735408,0), (306180000,52066966252156,1), (308221200,2997792088531,1), 
  (309351335,10218266544158,0), (314454335,42582028359158,1), (319557335,19974988856033,1), (323530200,47259995747281,1), (324660335,52338750671033,0), (326592000,1141635160906,0), 
  (329763335,29731711167908,0), (339969335,39488433479783,0), (343942200,51305465974156,1), (347004000,5187105387781,1), (349045200,11088732542281,0), (350175335,49245155791658,1), 
  (360381335,4031076785408,0), (362313000,49449309046531,0), (364354200,380134882906,0), (365484335,36394838600408,1), (369457200,15134202769156,0), (379663200,44642338541656,1), 
  (380793335,23544521409158,1), (382725000,53494779273406,0), (392931000,28032113727781,1), (396102335,10694204217908,1), (398034000,42786181614031,1), (400075200,48687808768531,0), 
  (401205335,43057966032908,1), (405178200,8471075336656,0), (406308335,20450926529783,1), (411411335,52814688344783,0), (413343000,32077583954656,1), (416514335,30207648841658,0), 
  (421617335,7600609338533,0), (426720335,39964371153533,0), (451105200,31316083676656,0), (457338335,14263736771033,1), (467544335,24020459082908,0), (469476000,29459926749031,1), 
  (471517200,35361553903531,1), (472647335,1413419579783,0), (477750335,33777181394783,0), (489888000,33505396975906,0), (502135200,13944358584781,1), (503265335,30683586515408,1), 
  (505197000,22796799316531,0), (508368335,8076547012283,0), (512341200,43452494357281,1), (513471335,40440308827283,1), (518574335,17833269324158,0), (520506000,12088201657156,1), 
  (525609000,26842269543406,0), (538986335,37346713947908,1), (544089335,14739674444783,0), (546021000,30887739770281,0), (558268200,11326701379156,1), (564501335,34253119068533,0), 
  (571536000,49687277883406,1), (578680200,15372171606031,0), (579810335,21402801877283,0), (583783200,30126239492281,1), (584913335,53766563692283,0), (591948000,53732748110281,0), 
  (597051000,13516014678406,0), (600222335,40916246501033,1), (607257000,43024150450906,0), (609298200,48925777605406,0), (610428335,50672968812908,1), (614401200,8709044173531,1), 
  (615531335,28065929309783,1), (620634335,5458889806658,0), (625737335,37822651621658,0), (629710200,52971247832281,1), (630840335,15215612118533,0), (645019200,42262650172906,1), 
  (650122200,2045916741031,0), (651252335,34729056742283,0), (653184000,10898357472781,1), (683802000,44451963472156,1), (686973335,41392184174783,0), (692076335,18785144671658,0), 
  (702282335,28541866983533,0), (716461200,28936395307906,1), (717591335,15691549792283,1), (721564200,43690463194156,1), (722694335,48055311607283,0), (726667200,3473729762281,0), 
  (727797335,25448272104158,1), (734832000,27080238380281,0), (739935000,41834306266531,1), (743106335,12597954912908,0), (750141000,16371640720906,0), (752182200,22273267875406,0), 
  (753312335,22354677224783,1), (758415335,54718439039783,1), (760347000,45879776493406,1), (768621335,9504360033533,1), (772594200,26318738102281,1), (785862000,9708513288406,0), 
  (793006200,30364208329156,0), (794136335,6410765154158,1), (799239335,38774526969158,1), (803212200,4901542783531,1), (804342335,16167487466033,0), (808315200,19655610669781,1), 
  (809445335,48531249281033,1), (811377000,28508051401531,1), (821583000,3045385855906,0), (823624200,8947013010406,1), (824754335,35680932089783,1), (828727200,23701080896656,1), 
  (829857335,13073892586658,1), (833830200,38455148782906,1), (834960335,45437654401658,1), (841995000,7090856082781,1), (844036200,12992483237281,1), (845166335,223575395408,0), 
  (850269335,32587337210408,1), (855372335,9980297707283,0), (857304000,51353059741531,1), (859345200,2283885577906,1), (860475335,42344059522283,0), (865578335,19737020019158,0), 
  (875784335,29493742331033,0), (884860200,21083423691031,1), (893025000,44689932309031,1), (901299335,26400147451658,1), (906402335,3793107948533,1), (911505335,36156869763533,0), 
  (913437000,48735402535906,0), (916608335,13549830260408,0), (921711335,45913592075408,1), (930787200,43928432031031,0), (931917335,699513069158,0), (933849000,52780872762781,1), 
  (937020335,33063274884158,0), (949158000,42072275103406,1), (951199200,47973902257906,0), (952329335,20212957692908,0), (962535335,29969680004783,1), (964467000,31363677444031,1), 
  (972741335,39726402316658,1), (982947335,49483124628533,1), (986920200,41310774825406,1), (989982000,50163215557156,0), (992023200,1094041393531,0), (1000188000,24700550011531,0), 
  (1003359335,14025767934158,0), (1005291000,39454617897781,0), (1007332200,45356245052281,1), (1012435200,5139511620406,0), (1013565335,23782490246033,0), (1020600000,28746020238406,0), 
  (1037950200,23939049733531,1), (1039080335,20688895366658,0), (1048156200,53447185506031,1), (1049286335,30445617678533,1), (1054389335,7838578175408,1), (1059492335,40202339990408,1), 
  (1061424000,36836960692156,1), (1069698335,49959062302283,1), (1073671200,17275922301031,1), (1076733000,26128363032781,0), (1078774200,32029990187281,1), (1079904335,4744983296033,1), 
  (1097145000,30173833259656,0), (1100316335,24258427919783,0), (1110522335,34015150231658,0), (1112454000,19465235600281,0), (1114495200,25366862754781,0), (1120728335,43771872543533,0), 
  (1130934335,53528594855408,0), (1132866000,23510705827156,1), (1136037335,30921555352283,1), (1143072000,53018841599656,1), (1145113200,3949667436031,0), (1146243335,40678277664158,1), 
  (1150216200,18703735322281,0), (1156449335,50434999976033,0), (1161552335,27827960472908,0), (1163484000,2093510508406,1), (1165525200,7995137662906,1), (1166655335,5220920969783,1), 
  (1171758335,37584682784783,1), (1176861335,14977643281658,0), (1178793000,46355714167156,1)
])
private lemma orb13_ok : OrbitValid orb13 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (79402268570625, 68377173262114, [
  (1470335,52530400357202,1), (3171335,73154366219702,0), (3742200,47959447058239,0), (6573335,35000029374077,1), (6804000,31254034709614,1), (7144200,29397877781989,1), 
  (8274335,55623995236577,0), (8505000,21973250071489,1), (8845200,20117093143864,1), (9975335,76247961099077,0), (10206000,12692465433364,0), (10546200,10836308505739,1), 
  (11676335,17469658390952,1), (13377335,38093624253452,0), (15078335,58717590115952,1), (15649200,62396223161989,1), (16779335,79341555978452,1), (17350200,53115438523864,0), 
  (18480335,20563253270327,0), (19051200,43834653885739,1), (20181335,41187219132827,1), (20412000,36410026175239,0), (21882335,61811184995327,1), (22113000,27129241537114,0), 
  (22453200,25273084609489,0), (23814000,17848456898989,1), (27556200,76832999265739,1), (28686335,64904779874702,0), (30387335,6126477166577,0), (32088335,26750443029077,0), 
  (32319000,50846802278989,0), (32659200,48990645351364,1), (33789335,47374408891577,0), (34020000,41566017640864,0), (34360200,39709860713239,0), (35490335,67998374754077,1), 
  (35721000,32285233002739,0), (37191335,9220072045952,0), (38892335,29844037908452,0), (39463200,11867506798864,0), (40593335,50468003770952,1), (41164200,2586722160739,1), 
  (42294335,71091969633452,0), (42525000,74564363020864,1), (42865200,72708206093239,0), (43995335,12313666925327,0), (44226000,65283578382739,1), (44566200,63427421455114,0), 
  (45696335,32937632787827,0), (46267200,54146636816989,1), (47397335,53561598650327,0), (47628000,46722009106489,1), (47968200,44865852178864,0), (49098335,74185564512827,1), 
  (50799335,15407261804702,0), (52731000,18879655192114,1), (54201335,56655193529702,0), (54432000,9598870553989,0), (54772200,7742713626364,1), (55902335,77279159392202,1), 
  (56133000,318085915864,1), (56473200,77864197558864,1), (57603335,18500856684077,0), (57834000,70439569848364,1), (58174200,68583412920739,0), (59304335,39124822546577,0), 
  (61005335,59748788409077,0), (62706335,970485700952,1), (63277200,40741059006364,1), (64638000,33316431295864,0), (66108335,42218417425952,1), (66339000,24035646657739,0), 
  (66679200,22179489730114,0), (67809335,62842383288452,0), (68040000,14754862019614,0), (68380200,12898705091989,1), (69510335,4064080580327,0), (69741000,5474077381489,0), 
  (70081200,3617920453864,1), (71211335,24688046442827,0), (72912335,45312012305327,1), (74613335,65935978167827,1), (75184200,55177835110114,1), (76314335,7157675459702,0), 
  (76545000,47753207399614,1), (76885200,45897050471989,0), (78015335,27781641322202,1), (78246000,38472422761489,0), (78586200,36616265833864,0), (79716335,48405607184702,1), 
  (79947000,29191638123364,1), (80287200,27335481195739,1), (81417335,69029573047202,0), (81648000,19910853485239,1), (81988200,18054696557614,0), (83118335,10251270339077,1), 
  (83349000,10630068847114,0), (84819335,30875236201577,1), (86520335,51499202064077,0), (87091200,69614611213864,1), (88792200,60333826575739,0), (89922335,13344865218452,0), 
  (90153000,52909198865239,0), (90493200,51053041937614,1), (91623335,33968831080952,0), (91854000,43628414227114,1), (92194200,41772257299489,1), (93324335,54592796943452,1), 
  (93555000,34347629588989,1), (93895200,32491472661364,1), (95025335,75216762805952,0), (96726335,16438460097827,0), (98427335,37062425960327,0), (98998200,4649118746989,0), 
  (100128335,57686391822827,0), (101829335,78310357685327,1), (102060000,67345974968989,1), (102400200,65489818041364,1), (103530335,19532054977202,1), (103761000,58065190330864,0), 
  (105231335,40156020839702,0), (105462000,48784405692739,1), (105802200,46928248765114,1), (106932335,60779986702202,1), (107163000,39503621054614,0), (107503200,37647464126989,0), 
  (108633335,2001683994077,1), (110334335,22625649856577,1), (110905200,19085894850739,1), (112035335,43249615719077,1), (113736335,63873581581577,1), (113967000,2380482502114,0), 
  (114307200,524325574489,0), (115437335,5095278873452,0), (115668000,72501966434614,1), (116008200,70645809506989,1), (117138335,25719244735952,0), (117369000,63221181796489,0), 
  (117709200,61365024868864,0), (118839335,46343210598452,1), (119070000,53940397158364,1), (119410200,52084240230739,0), (120540335,66967176460952,1), (123942335,28812839615327,1), 
  (124173000,26098043243989,1), (125643335,49436805477827,1), (125874000,16817258605864,1), (126214200,14961101678239,0), (127344335,70060771340327,1), (127575000,7536473967739,1), 
  (127915200,5680317040114,1), (129045335,11282468632202,0), (129276000,77657957900239,0), (129616200,75801800972614,0), (130977000,68377173262114,1)
])
private lemma orb14_ok : OrbitValid orb14 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (79402268570625, 71806108975291, [
  (336335,33658614641588,1), (1134000,6153150979666,0), (1470335,76625210188463,1), (1814400,77924552181166,0), (2381400,5396938898041,1), (3402000,33651772129666,1), 
  (3511535,11040998745713,0), (4872335,46720459687838,0), (5103000,54275737992166,0), (5439335,28502623175963,1), (5670000,61150393279666,0), (6006335,10284786664088,0), 
  (7371000,2372090571541,0), (8618400,1615878489916,1), (8841335,78000141245963,1), (9752400,15365189064916,0), (10315535,30633766315088,0), (10542335,23346631710338,1), 
  (10882535,12415929803213,1), (10886400,29114499639916,0), (13041000,71118643446541,1), (13608000,77993298734041,1), (13721400,63487776077416,1), (13944335,72844149780338,1), 
  (14288400,70362431364916,1), (15418535,25477774849463,1), (17010000,39838961888416,0), (18253535,13790860860713,1), (18824400,45957405094291,1), (19278000,67337583038416,1), 
  (20181335,31252485290963,0), (21315335,74219080837838,0), (21659400,928412961166,0), (21882335,56001244325963,0), (22222535,45070542418838,1), (22226400,7803068248666,1), 
  (22449335,37783407814088,0), (22789535,26852705906963,0), (22793400,14677723536166,1), (23923535,69819301453838,1), (24490535,51601464941963,1), (24494400,35301689398666,1), 
  (26195400,55925655261166,0), (26758535,58132387465088,0), (27325535,39914550953213,0), (28119335,14409579836588,1), (28463400,4022007840541,0), (28686335,75594011895338,0), 
  (29253335,57376175383463,0), (30731400,31520628990541,1), (31294535,71194232511338,1), (31752000,59775462222166,0), (32655335,27471424882838,0), (32886000,73524772797166,1), 
  (33789335,70438020429713,1), (34129535,59507318522588,1), (34133400,72768560715541,0), (34356335,52220183917838,1), (34587000,14746470089041,1), (34700400,240947432416,0), 
  (35263535,23071645498838,0), (35830535,4853808986963,0), (36057335,76968942952838,1), (36397535,66038241045713,1), (36968400,27739568582416,1), (37422000,49119746526541,1), 
  (37535400,34614223869916,1), (37758335,22315433417213,0), (38665535,72569163568838,1), (39232535,54351327056963,0), (39803400,62112845019916,0), (40026335,28846355940338,0), 
  (40370400,68987500307416,1), (41391000,17840064968416,0), (41500535,60882249580088,1), (43092000,38464030830916,0), (43201535,6228740044463,1), (43659000,45338686118416,0), 
  (43995335,60126037498463,0), (44339400,37707818749291,1), (44562335,41908200986588,0), (44793000,59087996693416,1), (45696335,5472527962838,1), (46036535,73944094626338,1), 
  (46040400,58331784611791,0), (46607400,65206439899291,1), (47061000,7184349272791,1), (47628000,14059004560291,1), (47737535,19290585090713,1), (48304535,1072748578838,0), 
  (50572535,7603671101963,0), (51139535,68788103160713,0), (52273535,32352430136963,0), (52277400,54550724203666,1), (53067335,6847459020338,1), (53407535,75319025683838,1), 
  (53974535,57101189171963,0), (54545400,2647076783041,1), (54999000,24027254727166,1), (55566000,30901910014666,1), (56246400,23271042645541,1), (56700000,44651220589666,1), 
  (57036335,38127140578463,0), (57380400,37020353220541,1), (57943535,8978602159463,0), (58170335,1691467554713,1), (58401000,65275186452166,1), (58514400,50769663795541,1), 
  (59077535,51945197706338,1), (61005335,69406822136588,0), (61349400,5740671662416,0), (61572335,51188985624713,1), (61916400,12615326949916,1), (62937000,40870160181541,1), 
  (63504000,47744815469041,0), (63617400,33239292812416,1), (64184400,40113948099916,0), (64407335,39502071635963,0), (64638000,61494126044041,1), (64974335,21284235124088,1), 
  (65314535,10353533216963,0), (65881535,71537965275713,0), (65885400,60737913962416,0), (66448535,53320128763838,0), (66452400,67612569249916,1), (66906000,9590478623416,0), 
  (67015535,35102292251963,0), (67473000,16465133910916,1), (69287400,22583577116791,0), (69510335,34346080170338,0), (69850535,23415378263213,1), (70308000,50838410348416,0), 
  (70417535,5197541751338,0), (70421400,36332887691791,0), (71778335,40877002693463,0), (72689400,63831508841791,0), (73143000,5809418215291,1), (73823400,77580819416791,1), 
  (74844000,26433384077791,0), (74953535,18259386797588,0), (75524400,18802516708666,1), (75747335,72156684251588,0), (76314335,53938847739713,1), (76881335,35721011227838,1), 
  (77448335,17503174715963,0), (77788535,6572472808838,1), (77792400,46301137858666,0), (78359400,53175793146166,1), (79716335,24034097239088,0), (82328400,21896111588041,0), 
  (82891535,1416481343213,0), (83458535,62600913401963,0), (84025535,44383076890088,0), (84029400,42520077450541,0), (84819335,18878105773463,1), (85050000,70774910682166,1), 
  (85386335,660269261588,0), (85730400,63144043313041,1), (86860535,32696162901338,0), (87318000,18871263261541,0), (87994535,75662758448213,1), (87998400,11240395892416,1), 
  (89019000,39495229124041,1), (89695535,21009248912588,0), (90262535,2791412400713,1), (90266400,38739017042416,1), (91967400,59362982904916,0), (92190335,20253036830963,1), 
  (92421000,1340892278416,0), (93101400,73112293479916,0), (93664535,52288930470713,0), (94231535,34071093958838,0), (94235400,7459335484291,0), (94798535,15853257446963,0), 
  (95932535,58819852993838,1), (95936400,28083301346791,1), (96390000,49463479290916,0), (96726335,33314881877213,0), (96957000,56338134578416,1), (97637400,48707267209291,0), 
  (98200535,65350775516963,1), (98658000,76962100440916,1), (98767535,47132939005088,1), (99225000,4434487157791,0), (99561335,21627967888463,0), (99901535,10697265981338,1), 
  (99905400,76205888359291,1), (100128335,3410131376588,1), (100359000,18183797732791,0), (100695335,64594563435338,1), (101602535,35446025016338,1), (101606400,17427585651166,1), 
  (102169535,17228188504463,1), (102173400,24302240938666,1), (102627000,45682418882791,1), (104097335,34689812934713,1), (104328000,66306384745291,1), (105008400,58675517376166,0), 
  (105231335,77656408481588,0), (105571535,66725706574463,1), (105575400,65550172663666,0), (106138535,48507870062588,1), (106596000,14402737324666,1), (107163000,21277392612166,1), 
  (107839535,73256629097588,1), (108410400,20521180530541,0), (108633335,47751657980963,1), (108864000,41901358474666,1), (109200335,29533821469088,0), (109544400,34270491105541,0), 
  (110107535,385283050088,0), (111132000,69399979624666,0), (111245400,54894456968041,0), (112035335,17846907480338,0), (112602335,79031339539088,1), (112833000,10621676916541,1), 
  (113509535,49882801120088,1), (114076535,31664964608213,1), (114534000,31245642779041,1), (115101000,38120298066541,1), (116235000,51869608641541,0), (116915400,44238741272416,0), 
  (117478535,1760214107588,0), (118045535,62944646166338,1), (118049400,57988051847416,0), (119070000,6840616508416,0), (119406335,19221838537838,1), (119746535,8291136630713,1), 
  (119750400,78612017709916,0), (120771000,27464582370916,0), (121107335,43970597572838,1), (121451400,19833715001791,1), (122472000,48088548233416,0), (122581535,76006491212588,0), 
  (123375335,50501520095963,0), (123715535,39570818188838,1), (123942335,32283683584088,0), (124173000,68712514095916,0), (124509335,14065847072213,1), (124740000,75587169383416,0), 
  (125076335,75250279130963,1), (125416535,64319577223838,0), (125420400,67956302014291,0), (125987400,74830957301791,0), (126441000,16808866675291,0), (126550535,27883904200088,0), 
  (127344335,2378933083463,1), (127688400,16052654593666,1), (128478335,45345528630338,1), (129385535,16196990211338,1), (129389400,36676620456166,1), (129843000,58056798400291,1), 
  (129956400,43551275743666,0), (130410000,64931453687791,0), (130519535,59163585758213,1), (130977000,71806108975291,0)
])
private lemma orb15_ok : OrbitValid orb15 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (126109485376875, 15786397803112, [
  (10825835,89916812324216,0), (15309000,70379248615612,1), (15418535,33904547390591,1), (16839900,25394739546112,1), (22963500,97675674021862,1), (24494400,52691164952362,1), 
  (32148900,79987590358612,1), (33789335,62074458409841,0), (38382035,6062193476216,1), (61236000,108048315676237,1), (61345535,104329324938716,0), (79716335,6389750581091,1), 
  (85730400,18843597448612,0), (102679835,104656882043591,1), (114817500,46904322766237,0), (116348400,1919813696737,0), (124002900,29216239102987,1), (125643335,76814528129216,0), 
  (130126500,101497173578737,1), (146966400,111105515321737,0), (153199535,119069394658091,0), (160744500,84573389826862,1), (171570335,21129820300466,1), (176053500,13056755262487,1), 
  (176163035,91227040743716,0), (183708000,40353180668737,1), (192893400,22665097005487,1), (194533835,119396951762966,1), (199126535,63384686829341,0), (240460835,63712243934216,1), 
  (245053535,7699979000591,0), (263424335,35869890019841,0), (268017035,105967110463091,0), (284747400,98003231126737,0), (290871000,44174680225612,0), (313944035,50282402634341,0), 
  (332314835,78452313653591,0), (336907535,22440048719966,1), (338328900,36859238216737,1), (344452500,109140172692487,0), (353637900,91452089029237,0), (355278335,50609959739216,0), 
  (359871035,120707180182466,1), (368946900,19935454464862,0), (375070500,92216388940612,1), (390379500,20699754376237,1), (399564900,3011670712987,1), (401205335,121034737287341,1), 
  (405688500,75292605188737,1), (405798035,65022472353716,0), (407219400,30308096119237,0), (424168835,93192383372966,0), (436306500,58368821436862,1), (443961000,85665246843112,1), 
  (445491900,40680737773612,1), (447132335,65350029458591,1), (460800900,95273588586112,1), (474688535,107604895987466,0), (476109900,23756954021737,1), (493059335,9665321629841,1), 
  (497652035,79762542073091,1), (506727900,6833170269862,0), (514382400,34129595676112,1), (516022835,107932453092341,0), (520615535,51920188158716,0), (529691400,88722446488612,1), 
  (535815000,34893895587487,1), (566542535,122344965706841,1), (567963900,99095088142987,1), (584913335,24405391349216,0), (589396500,99859388054362,0), (597051000,1046328083737,1), 
  (606236400,109467729797362,1), (607876835,122672522811716,1), (612360000,55639178896237,1), (635433035,38817903963716,1), (658287000,93308245956862,1), (658396535,10975550049341,0), 
  (659817900,48323736887362,0), (667472400,75620162293612,1), (675126900,102916587699862,1), (676767335,39145461068591,0), (681360035,109242681511841,0), (690435900,31399953135487,1), 
  (696559500,103680887611237,0), (711868500,32164253046862,1), (719523000,59460678453112,1), (722694335,109570238616716,1), (727177500,86757103859362,1), (727287035,53557973683091,1), 
  (745657835,81727884702341,0), (757795500,69833320107487,1), (766980900,52145236444237,1), (773104500,124426170919987,0), (782289900,106738087256737,1), (796177535,96140397316841,0), 
  (797598900,35221452692362,1), (803722500,107502387168112,1), (814548335,124310308336091,0), (819031500,35985752603737,1), (819141035,68298043402466,0), (820562400,117110728911112,1), 
  (851180400,100186945159237,1), (864958500,73654819664362,1), (865068035,12613335573716,1), (888031535,110880467036216,0), (906402335,12940892678591,0), (918540000,12510826754362,0), 
  (927725400,120932228467987,0), (956922035,27353405293091,1), (975292835,55523316312341,1), (979885535,125620536755591,0), (981306900,59788235557987,1), (987430500,5959684656862,0), 
  (988961400,87084660964237,0), (996615900,114381086370487,0), (998256335,27680962397966,0), (1002849035,97778182841216,1), (1011924900,42864451806112,1), (1033357500,43628751717487,0), 
  (1041012000,70925177123737,0), (1042542900,25940668054237,1), (1044183335,98105739946091,0), (1048666500,98221602529987,0), (1048776035,42093475012466,1), (1067146835,70263386031716,1), 
  (1071630000,54001393371862,1), (1071739535,14251121098091,0), (1088469900,63609735114862,0), (1096124400,90906160521112,0), (1111433400,19389525956737,1), (1117666535,84675898646216,1), 
  (1136037335,112845809665466,0), (1140520500,47450251274362,1), (1140630035,56833544731841,1), (1142051400,2465742204862,1), (1149705900,29762167611112,0), (1157360400,57058593017362,0), 
  (1159000835,85003455751091,0), (1163593535,28991190817466,1), (1172669400,111651443829862,0), (1178793000,57822892928737,1), (1201756500,13602683770612,1), (1209520535,99415968365591,1), 
  (1210941900,122024085484237,0), (1227891335,1476394007966,0), (1241559900,105100301732362,1), (1249214400,6287241761737,1), (1255338000,78568176237487,0), (1256868900,33583667167987,0), 
  (1264523400,60880092574237,1), (1272177900,88176517980487,1), (1278411035,15888906622466,1), (1279832400,115472943386737,0), (1285956000,61644392485612,0), (1296781835,44058817641716,0), 
  (1301265000,116237243298112,1), (1301374535,114156038084966,1), (1319745335,16216463727341,1), (1333413900,54328950476737,1), (1347192000,27796824981862,1), (1347301535,58471330256216,1), 
  (1364031900,37405166724862,1), (1370265035,30628976341841,1), (1371686400,64701592131112,1), (1388635835,58798887361091,0), (1393119000,65465892042487,0), (1393228535,2786622427466,1), 
  (1400773500,92762317448737,1), (1408428000,120058742854987,0), (1409958900,75074233785487,1), (1411599335,30956533446716,1), (1416082500,21245682884362,1), (1417613400,102370659191737,1), 
  (1425267900,3557599221112,1), (1439155535,73211399975591,1), (1440576900,58150450033612,0), (1457526335,101381310994841,0), (1462009500,58914749944987,0), (1463540400,13930240875487,1), 
  (1469664000,86211175351237,0), (1471194900,41226666281737,1), (1478849400,68523091687987,0), (1480489835,73538957080466,0), (1485082535,17526692146841,0), (1507936500,96583817005612,1), 
  (1515591000,123880242411862,1), (1526416835,17854249251716,1), (1549380335,116121380714216,0), (1553863500,8143398689362,1), (1553973035,60109115780591,1), (1561518000,35439824095612,0), 
  (1563048900,116564800402987,1), (1569172500,62736249501862,1), (1578357900,45048165838612,1), (1593666900,99641016651112,1), (1599900035,4424407951841,1), (1618270835,32594318971091,1), 
  (1622754000,1592256591862,1), (1622863535,102691539414341,1), (1624284900,82717232899237,0), (1639593900,11200598334862,0), (1645827035,74849185499966,1), (1661026500,11964898246237,1), 
  (1668681000,39261323652487,0), (1676335500,66557749058737,0), (1685520900,48869665395487,1), (1687161335,75176742604841,0), (1691644500,121150599871237,0), (1691754035,19164477671216,0), 
  (1710124835,47334388690466,0), (1731447900,86538732456112,1), (1739102400,113835157862362,0), (1760644535,61746901304966,1), (1768189500,15786397803112,1)
])
private lemma orb16_ok : OrbitValid orb16 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (126109485376875, 10279869822154, [
  (1640435,89328972347672,1), (18370800,67274806070404,0), (41443835,114769240826297,0), (47567435,108982398640172,0), (64297800,83652661314154,0), (70530935,118809111786422,1), 
  (78185435,80048187709547,1), (79716335,47074105818797,1), (87261300,91841588936029,1), (91854000,43035580309654,0), (101148935,89874900855797,0), (102679835,56900818965047,0), 
  (125643335,66727532111297,1), (133188300,108219444179779,1), (137781000,59413435553404,0), (147075935,109528327148297,0), (154730435,70767403071422,1), (162384935,32006478994547,1), 
  (179115300,124597299423529,0), (179224835,47620034326922,1), (183708000,75791290797154,1), (206671500,83980218419029,1), (208311935,51659905287047,0), (225042300,14865669290404,1), 
  (231275435,61486618433297,1), (238929935,22725694356422,1), (252598500,100358073662779,1), (255769835,38339249688797,0), (263424335,125687810988797,0), (293932800,39432452156029,1), 
  (298525500,116735928906529,1), (316896300,47621379777904,1), (317005835,106580313204422,0), (323129435,100793471018297,1), (339969335,116407026350672,0), (346092935,110620184164547,1), 
  (361401935,33098336010797,1), (362932835,124254120047,0), (367416000,15193226395279,1), (369056435,120446897310797,0), (385786800,72188162643529,0), (385896335,9950967266297,0), 
  (401205335,58538604489422,0), (408750300,80377090265404,0), (413343000,31571081639029,1), (424168835,68365317635672,1), (430292435,62578475449547,0), (453255935,72405188595797,1), 
  (454677300,96754945509154,0), (454786835,39431106705047,0), (459270000,47948936882779,1), (468564935,120992825818922,0), (477640800,104943873131029,0), (482233500,56137864504654,0), 
  (483873935,43470977665172,1), (500604300,113132800752904,1), (514491935,14536766734547,0), (528160500,72515719748404,0), (529800935,63124403957672,0), (546531300,3401170619779,1), 
  (552764435,72951117103922,0), (560418935,34190193027047,1), (574087500,88893574992154,1), (583382435,44016906173297,1), (584913335,11042824282547,0), (591036935,5255982096422,1), 
  (607876835,20869537428797,0), (615421800,27967953485404,0), (630840335,30696250575047,0), (638385300,36156881107279,1), (638494835,118044811875047,0), (642978000,113460357857779,1), 
  (661348800,44345808729154,0), (661458335,1762039644422,0), (665941500,121649285479654,0), (669112835,89110600944422,1), (688905000,3728727724654,0), (707275800,60723663972904,1), 
  (715039835,108764027236922,0), (734832000,20106582968404,0), (751781435,74042974120172,1), (774744935,83869687266422,0), (776166300,85290446838529,0), (780759000,36484438212154,1), 
  (790053935,6347839112672,1), (791584835,99483242598797,0), (799129800,93479374460404,1), (799239335,60722318521922,1), (803722500,44673365834029,1), (805362935,54935476335797,0), 
  (822093300,101668302082279,0), (828326435,64762189482047,0), (829857335,31788107591297,1), (845166335,80375744814422,0), (849649500,61051221077779,1), (851289935,74588902628297,1), 
  (868020300,118046157326029,1), (875784335,51441533883797,1), (883438835,12680609806922,1), (895576500,77429076321529,1), (898747835,61268247030047,1), (906402335,22507322953172,1), 
  (912525935,16720480767047,0), (913947300,8314527192904,0), (936910800,16503454814779,0), (941503500,93806931565279,1), (952329335,42160749245672,1), (958452935,36373907059547,0), 
  (959874300,24692382436654,1), (959983835,3399825168797,1), (964467000,101995859187154,1), (966107435,123722468359547,1), (982837800,32881310058529,1), (982947335,13226538315047,1), 
  (989070935,7439696128922,1), (996725435,94788257428922,1), (1010394000,118373714430904,0), (1012034435,17266409275172,0), (1028764800,49259165302279,0), (1028874335,32879964607547,1), 
  (1042652435,114441683721422,0), (1056321000,8642084297779,1), (1067146835,91294314976922,1), (1073270435,85507472790797,1), (1090110335,101121028123172,1), (1096233935,95334185937047,1), 
  (1097655300,73825948167904,1), (1097764835,62360104046297,0), (1102248000,25019939541529,0), (1111542935,17812337783297,1), (1120618800,82014875789779,1), (1126851935,66399975006422,0), 
  (1143582300,90203803411654,0), (1143691835,82013530338797,1), (1151346335,43252606261922,0), (1166655335,91840243485047,0), (1171138500,49586722407154,0), (1172778935,86053401298922,1), 
  (1189509300,106581658655404,0), (1189618835,101666956631297,1), (1195742435,95880114445172,0), (1197273335,62906032554422,1), (1203396935,57119190368297,1), (1217065500,65964577650904,0), 
  (1220236835,72732745700672,0), (1234014935,28184979437672,0), (1235436300,122959513899154,0), (1250854835,43798534770047,1), (1258399800,5038956144154,1), (1258509335,5037610693172,0), 
  (1272287435,86599329807047,1), (1273818335,53625247916297,0), (1281363300,13227883766029,0), (1285956000,90531360516529,1), (1287596435,9077481653297,1), (1304436335,24691036985672,0), 
  (1308919500,98720288138404,1), (1325868935,67491832022672,1), (1327399835,34517750131922,1), (1331883000,106909215760279,0), (1333523435,28730907945797,0), (1350253800,37794666631654,0), 
  (1364141435,125906182392047,1), (1377810000,123287071004029,1), (1411599335,112585526793797,0), (1417722935,106798684607672,0), (1419144300,62361449497279,0), (1419253835,73824602716922,0), 
  (1423737000,13555440870904,0), (1433031935,29276836453922,1), (1440686435,116625397753922,1), (1442107800,70550377119154,0), (1448340935,77864473677047,1), (1465071300,78739304741029,1), 
  (1465180835,93478029009422,0), (1472835335,54717104932547,1), (1486613435,10169338669547,1), (1492627500,38122223736529,0), (1494267935,97517899969547,1), (1533961800,103306087606654,0), 
  (1538554500,54500078980279,0), (1547849435,78410402185172,1), (1555503935,39649478108297,1), (1556925300,111495015228529,1), (1579888800,119683942850404,0), (1584481500,70877934224029,0), 
  (1593776435,98063828477672,1), (1601430935,59302904400797,0), (1607445000,79066861845904,0), (1609085435,20541980323922,0), (1625815800,9952312717279,0), (1625925335,36155535656297,1), 
  (1630408500,87255789467779,1), (1632048935,30368693470172,0), (1633579835,123504096956297,0), (1639703435,117717254770172,0), (1647357935,78956330693297,1), (1648888835,45982248802547,1), 
  (1653372000,95444717089654,1), (1671742800,26330167961029,1), (1671852335,55808961948797,0), (1687161335,104396599171922,1), (1699299000,111822572333404,1), (1708593935,21087908832047,1), 
  (1710124835,114223312318172,0), (1716248435,108436470132047,0), (1717669800,42708023204779,0), (1739211935,118263183278297,1), (1740633300,50896950826654,1), (1745226000,2090942200279,0), 
  (1756051835,7767253233797,0), (1762175435,1980411047672,0), (1763596800,59085878448529,0), (1763706335,95115814533797,1), (1768189500,10279869822154,0)
])
private lemma orb17_ok : OrbitValid orb17 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (126109485376875, 87072192832517, [
  (10825835,59984507734006,1), (22963500,114914546746892,1), (29196635,16091855680756,0), (30618000,40122341133767,1), (52160135,24280783302631,1), (53581500,67964695048142,1), 
  (56752835,76362362977756,1), (61236000,119281974811892,1), (68890500,44489769198767,1), (75123635,32469710924506,0), (79716335,84551290599631,0), (84199500,21014843349392,0), 
  (98087135,40658638546381,0), (144014135,57036493790131,1), (145435500,53224625328767,0), (153090000,104541905092517,0), (160744500,29749699479392,0), (166977635,65225421412006,0), 
  (171570335,117307001087131,1), (176053500,6274773630017,1), (212904635,81603276655756,0), (214326000,10642201695017,1), (217497335,7575370954006,0), (221980500,61959481458767,0), 
  (237289500,38484555609392,0), (244944000,89801835373142,1), (252598500,15009629760017,1), (258831635,97981131899506,0), (263424335,23953226197756,1), (267907500,117644189287517,1), 
  (286387835,32142153819631,1), (304758635,114358987143256,0), (313834500,47219411739392,1), (321489000,98536691503142,0), (332314835,48520009063381,1), (336798000,75061765653767,0), 
  (344452500,269560040642,0), (352107000,51586839804392,1), (373649135,12816284632006,0), (375070500,79429193718767,0), (378241835,64897864307131,0), (382725000,4636988105642,1), 
  (390379500,55954267869392,1), (396612635,21005212253881,0), (398034000,107271547633142,1), (405688500,32479342020017,1), (428652000,60321695934392,0), (447132335,89464647172756,0), 
  (459270000,13371844235642,1), (465503135,45571995119506,1), (482233500,41214198150017,1), (488466635,53760922741381,1), (493059335,105842502416506,0), (497542500,17739272300642,0), 
  (505197000,69056552064392,0), (512851500,120373831828142,0), (520506000,45581626215017,1), (528160500,96898905978767,0), (534393635,70138777985131,0), (538986335,122220357660256,1), 
  (543469500,73423980129392,1), (551124000,124741259893142,0), (557357135,78327705607006,0), (558778500,49949054280017,0), (561949835,4299799905256,1), (566433000,101266334043767,1), 
  (574087500,26474128430642,0), (580320635,86516633228881,0), (581742000,77791408194392,0), (589396500,2999202581267,0), (607876835,20677655149006,1), (620014500,82158836259392,1), 
  (626247635,102894488472631,0), (627669000,7366630646267,1), (642978000,110001190173767,1), (653803835,37055510392756,0), (665941500,11734058711267,0), (673596000,63051338475017,1), 
  (681250500,114368618238767,0), (688905000,39576412625642,1), (695138135,1351785961381,0), (696559500,90893692389392,0), (711868500,67418766540017,0), (718101635,9540713583256,1), 
  (719523000,118736046303767,0), (722694335,61622293258381,1), (727177500,43943840690642,1), (734832000,95261120454392,0), (741065135,17729641205131,0), (742486500,20468914841267,0), 
  (745657835,69811220880256,0), (750141000,71786194605017,1), (768621335,78000148502131,1), (786992135,34107496448881,1), (803722500,52678696820642,1), (814548335,94378003745881,0), 
  (819031500,29203770971267,1), (826686000,80521050735017,1), (834340500,5728845121892,1), (849649500,108363404649392,1), (855882635,58674279314506,0), (857304000,33571199036267,1), 
  (860475335,110755858989631,0), (864958500,84888478800017,1), (872613000,10096273186892,1), (878846135,66863206936381,0), (880267500,61413552950642,1), (883438835,118944786611506,0), 
  (887922000,112730832714392,0), (901809635,75052134558256,1), (910885500,14463701251892,0), (929365835,9213156478381,1), (941503500,93623334930017,1), (947736635,91429989802006,0), 
  (956812500,70148409080642,1), (964467000,121465688844392,1), (975292835,25591011722131,1), (987430500,23198557381892,0), (993663635,107807845045756,1), (1002739500,125833116909392,1), 
  (1016627135,115996772667631,0), (1018048500,102358191060017,1), (1021219835,41968866965881,1), (1025703000,27565985446892,0), (1033357500,78883265210642,0), (1039590635,124185700289506,1), 
  (1044183335,50157794587756,0), (1048666500,55408339361267,1), (1062554135,6265142534506,1), (1071630000,83250693275642,1), (1090110335,66535649831506,1), (1108481135,22642997778256,1), 
  (1109902500,87618121340642,1), (1117557000,12825915727517,1), (1125211500,64143195491267,0), (1136037335,82913505075256,0), (1148175000,91985549405642,0), (1163484000,68510623556267,1), 
  (1171138500,119827903320017,0), (1177371635,47209780643881,1), (1178793000,45035697706892,1), (1181964335,99291360319006,1), (1200335135,55398708265756,1), (1201756500,72878051621267,0), 
  (1209411000,124195331385017,1), (1223298635,63587635887631,0), (1224720000,100720405535642,0), (1232374500,25928199922517,1), (1250854835,123858143184631,1), (1262992500,105087833600642,1), 
  (1269225635,79965491131381,0), (1270647000,30295627987517,1), (1278301500,81612907751267,1), (1285956000,6820702138142,1), (1296781835,14126513051506,0), (1308919500,34663056052517,1), 
  (1315152635,96343346375131,0), (1324228500,11188130203142,0), (1338116135,104532273997006,1), (1339537500,113822689730642,0), (1354846500,90347763881267,1), (1361079635,112721201618881,1), 
  (1362501000,15555558268142,1), (1365672335,38693295917131,1), (1370155500,66872838031892,0), (1388635835,46882223539006,0), (1411599335,55071151160881,1), (1423737000,47765340247517,0), 
  (1429970135,11178499107631,0), (1457526335,71449006404631,0), (1462009500,52132768312517,0), (1469664000,103450048076267,1), (1484973000,79975122226892,1), (1498860635,35745281973256,0), 
  (1500282000,56500196377517,0), (1503453335,87826861648381,0), (1515591000,33025270528142,0), (1521824135,43934209595131,0), (1530900000,9550344678767,1), (1538554500,60867624442517,1), 
  (1544787635,52123137217006,0), (1572343835,112393644514006,1), (1613678135,76689920082631,1), (1618270835,2662014380881,1), (1630408500,46127554723142,0), (1636641635,84878847704506,1), 
  (1638063000,97444834486892,1), (1653372000,73969908637517,1), (1659605135,93067775326381,1), (1661026500,125287188401267,0), (1664197835,19039869624631,1), (1668681000,50494982788142,0), 
  (1683990000,27020056938767,0), (1687161335,27228797246506,0), (1691644500,78337336702517,0), (1705532135,109445630570131,1), (1710124835,35417724868381,0), (1733088335,43606652490256,1), 
  (1751459135,125823485813881,1), (1752880500,110547118681892,0), (1760535000,35754913068767,0), (1768189500,87072192832517,1)
])
private lemma orb18_ok : OrbitValid orb18 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (2143861251406875, 1055664517307201, [
  (21432600,328051001678201,1), (33789335,667859210790718,0), (42974735,1959744432417718,0), (49098335,2106380829700093,0), (58283735,1254404799920218,1), (73592735,549065167422718,0), 
  (79716335,695701564705093,1), (95025335,2134223183614468,1), (97977600,485824340526326,1), (122472000,879329609182826,1), (128595600,977705926346951,0), (137781000,53339776389701,0), 
  (165446735,604749875251468,1), (174522600,643597679374451,1), (186879335,46046640036343,0), (196064735,1337931861663343,0), (205140600,1135479265195076,1), (211373735,632592229165843,0), 
  (257300735,660434583080218,1), (272609735,2098956201989593,1), (281685600,1293252604043201,1), (296994600,467262771250076,0), (306180000,1686757872699701,0), (309351335,834913334276968,0), 
  (321489000,860768039906576,0), (324660335,129573701779468,0), (342921600,133154524277576,1), (352107000,1352649625727201,0), (355278335,862755688191343,1), (364463735,10779658411468,1), 
  (370587335,157416055693843,1), (379772735,1449301277320843,1), (419466600,290927863125701,1), (425699735,1477143631235218,0), (428652000,1510422964575326,0), (443961000,684433131782201,1), 
  (450084600,782809448946326,1), (489888000,350324884809701,0), (496011600,448701201973826,1), (526629600,940582787794451,1), (535815000,16216637837201,0), (548171735,122149074068968,0), 
  (578789735,855331060480843,1), (587865600,1924345959435701,0), (594098735,149991427983343,0), (603174600,1098356126642576,0), (609407735,1588513046892718,0), (615531335,1735149444175093,0), 
  (618483600,272366293849451,1), (627669000,1491861395299076,1), (642978000,665871562505951,0), (646149335,324470179180093,1), (673596000,1157753148326576,0), (676767335,1057652165591968,1), 
  (685952735,205676135812093,1), (692076335,352312533094468,0), (722694335,1085494519506343,1), (747188735,1672040108635843,0), (780759000,1807408072995326,0), (783930335,407997240923218,1), 
  (811377000,155428407409076,0), (817500600,253804724573201,0), (848118600,745686310393826,1), (857304000,1965181411843451,0), (878736600,1237567896214451,1), (900278735,1050227537881468,1), 
  (909354600,1729449482035076,0), (918540000,805083332077826,1), (930896735,1783409524293343,1), (937020335,1930045921575718,1), (955281600,1395341235062576,0), (961514735,372730259298343,1), 
  (967638335,519366656580718,1), (995085000,962856670925951,0), (1007441735,400572613212718,0), (1013565335,547209010495093,1), (1025703000,1454738256746576,0), (1044183335,1280390996906968,1), 
  (1056321000,1946619842567201,1), (1059492335,575051364409468,0), (1068677735,1866936586036468,1), (1086939000,294640176980951,0), (1102248000,1612511595594701,0), (1129913735,1189439307453343,1), 
  (1132866000,2104393181415326,1), (1138989600,58908247172576,0), (1151346335,630736072238218,0), (1163484000,452413515829076,1), (1175840735,1217281661367718,0), (1178793000,1770284934442826,1), 
  (1191149735,511942028870218,1), (1200225600,1042671418813826,0), (1215534600,216681586020701,0), (1227891335,1391760412564468,0), (1237076735,539784382784593,1), (1240029000,610186854677201,1), 
  (1246152600,708563171841326,0), (1258509335,2124942398976343,0), (1261461600,2026434590455076,0), (1283003735,567626736698968,1), (1328930735,595469090613343,1), (1335054335,742105487895718,1), 
  (1359548735,1328651077025218,1), (1365672335,1475287474307593,1), (1377810000,1751723365166576,1), (1383933600,1850099682330701,0), (1390166735,2061833063437093,1), (1414551600,198120016744451,0), 
  (1423737000,1417615118194076,0), (1426908335,797790195724468,0), (1442217335,92450563226968,0), (1451402735,1384335784853968,0), (1454355000,1909496704014701,0), (1460478600,2007873021178826,1), 
  (1475787600,1181883188385701,0), (1484973000,257517038428451,1), (1521714600,847774941413201,0), (1543256735,1440020492682718,0), (1552332600,1339656527233826,1), (1573874735,29341227687718,1), 
  (1582950600,1831538113054451,0), (1595307335,1614499243879468,0), (1604492735,762523214099593,0), (1638063000,573063716124701,0), (1641234335,1642341597793843,1), (1650419735,790365568013968,0), 
  (1656543335,937001965296343,0), (1665728735,85025935516468,1), (1668681000,1064945301945326,1), (1699299000,1556826887765951,1), (1702470335,964844319210718,1), (1705422600,1655203204930076,0), 
  (1714608000,730837054972826,0), (1736040600,3223539343826,1), (1745226000,1222718640793451,1), (1772891735,1579232262254593,1), (1775844000,1714600226614076,0), (1794324335,1020529027039468,0), 
  (1803509735,168552997259593,0), (1821771000,1380491979641576,0), (1864745735,1634916970083343,0), (1880054735,929577337585843,1), (1883007000,220393899875951,1), (1889130600,318770217040076,1), 
  (1895363735,224237705088343,1), (1901487335,370874102370718,0), (1913625000,712275485696576,1), (1916796335,1809395721280093,0), (1919748600,810651802860701,0), (1971908735,985262045414593,1), 
  (2002526735,1718444031826468,1), (2023959335,1159740796611343,1), (2036097000,535940577572201,0), (2051406000,1853811996185951,0), (2057529600,1952188313350076,0), (2066715000,1027822163392826,0), 
  (2069886335,1187583150525718,0), (2103456600,1618080066377576,1), (2118765600,792090233584451,1), (2124998735,363449474660218,0), (2131122335,510085871942593,1), (2140307735,1801971093569593,0), 
  (2155616735,1096631461072093,1), (2164692600,457981986611951,1), (2180001600,1775853405225701,0), (2186234735,1829813447483968,0), (2192358335,1976449844766343,1), (2201543735,1124473814986468,0), 
  (2210619600,123873739639451,0), (2235114000,517379008295951,0), (2238285335,2004292198680718,0), (2250423000,1835250426909701,1), (2253594335,1298952566183218,0), (2271855600,1107636911280701,1), 
  (2284212335,2032134552595093,1), (2293397735,1180158522815218,0), (2324015735,1913340509227093,0), (2342277000,1167033932964701,1), (2345448335,1354637274011968,1), (2357586000,341044100171576,1), 
  (2379018600,1757291835949451,1), (2391375335,1382479627926343,1), (2406684335,677139995428843,1), (2415869735,1969025217055843,0), (2424945600,1423183588976951,1), (2437302335,1410321981840718,0), 
  (2449440000,1816688857633451,1), (2455563600,1915065174797576,0), (2477105735,1291527938472718,1), (2523032735,1319370292387093,0), (2525985000,1974462196481576,1), (2532108600,2072838513645701,0), 
  (2538341735,614030659889593,0), (2547417600,1246848680852576,0), (2556603000,322482530895326,0), (2559774335,55327424674468,1), (2562726600,420858848059451,1), (2605701335,83169778588843,0), 
  (2614886735,1375055000215843,0), (2666937335,1549533751412593,0), (2669889600,1070513772728201,1), (2676122735,697557721632718,0), (2679075000,146147622770951,0), (2700507600,1562395358548826,1), 
  (2740311000,1129910794412201,1), (2746434600,1228287111576326,0), (2761743600,402297278783201,0), (2777052600,1720168697396951,0), (2783285735,47902796963968,0), (2807670600,68189031810701,1), 
  (2835336335,222381548160718,0), (2844521735,1514266769787718,1), (2847474000,1779565719080951,1), (2853597600,1877942036245076,1), (2859830735,808927137290218,1), (2868906600,1051952203451951,1), 
  (2884215600,225962370658826,0), (2914833600,717843956479451,1), (2924019000,1937339057929076,1), (2927190335,278066255989468,1), (2951684735,864611845118968,0), (2988426335,1744430228813218,0), 
  (3021996600,1367498881148201,0), (3031182000,443132731190951,0), (3049662335,1066932950230093,1), (3061800000,935014317011576,1), (3067923600,1033390634175701,1), (3083232600,207400801382576,1), 
  (3095589335,1094775304144468,0), (3104774735,242799274364593,0), (3144468600,1191163973023826,1), (3150701735,270641628278968,1), (3156825335,417278025561343,1), (3159777600,365174140230701,0), 
  (3166010735,1709163247188343,1), (3175086600,1683045558844451,0), (3211937735,1737005601102718,1), (3257864735,1764847955017093,0), (3276126000,90462914942201,0), (3306744000,582344500762826,0), 
  (3309915335,1939326706213843,0), (3319100735,1087350676433968,1), (3343485600,1172602403747576,1), (3355842335,1967169060128218,1), (3383289000,740117839610951,1), (3389412600,838494156775076,1), 
  (3417078335,1289671781545093,1), (3420030600,1330375742595701,0), (3472190735,465538105679593,1), (3478314335,612174502961968,0), (3487499735,1904059724588968,0), (3502808735,1198720092091468,0), 
  (3508932335,1345356489373843,1), (3511884600,662159248650701,1), (3521070000,1881654350100326,1), (3536379000,1055664517307201,1)
])
private lemma orb19_ok : OrbitValid orb19 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (2143861251406875, 1, [
  (64407335,259442285014868,0), (79716335,1577313703628618,1), (189941135,346681660613243,1), (202188335,1400978795504243,1), (217497335,574988962711118,0), (220559135,838563246433868,0), 
  (251177135,1330444832254493,0), (281795135,1822326418075118,0), (327722135,1488218171102618,1), (385896335,64545807614243,0), (401205335,1382417226227993,1), (431823335,1874298812048618,0), 
  (508368335,2032072150896743,1), (511430135,151785183212618,0), (523677335,1206082318103618,0), (569604335,871974071131118,1), (572666135,1135548354853868,1), (587975135,309558522060743,1), 
  (615531335,537865824158618,1), (618593135,801440107881368,0), (633902135,2119311526495118,0), (707385335,2013510581620493,1), (722694335,1187520748827368,1), (753312335,1679402334647993,0), 
  (756374135,1942976618370743,0), (786992135,290996952784493,1), (832919135,2100749957218868,1), (848228135,1274760124425743,0), (860475335,185196007909868,1), (891093335,677077593730493,0), 
  (894155135,940651877453243,1), (924773135,1432533463273868,0), (937020335,342969346757993,0), (955391135,1924415049094493,1), (998256335,1326732518399243,0), (1074801335,1484505857247368,0), 
  (1077863135,1748080140970118,0), (1105419335,1976387443067993,1), (1108481135,96100475383868,1), (1136037335,324407777481743,1), (1166655335,816289363302368,0), (1181964335,2134160781916118,0), 
  (1212582335,482181116329868,1), (1243200335,974062702150493,1), (1258509335,148072869357368,1), (1261571135,411647153080118,1), (1292189135,903528738900743,0), (1319745335,1131836040998618,0), 
  (1429970135,2045065249390118,0), (1457526335,129511300081118,0), (1475897135,1710957002417618,0), (1491206135,884967169624493,0), (1503453335,1939264304515493,1), (1534071335,287284638929243,1), 
  (1537133135,550858922651993,0), (1552442135,1868730341265743,0), (1564689335,779166224749868,1), (1583060135,216750675679493,1), (1644296135,1200513847320743,1), (1717779335,1094712902446118,1), 
  (1748397335,1586594488266743,1), (1751459135,1850168771989493,0), (1779015335,2078476074087368,1), (1794324335,1252486241294243,0), (1797386135,1516060525016993,0), (1824942335,1744367827114868,1), 
  (1828004135,2007942110837618,1), (1855560335,92388161528618,1), (1901487335,1902141165962993,0), (1904549135,21854198278868,0), (1919858135,1339725616892618,0), (1935167135,513735784099493,0), 
  (1962723335,742043086197368,1), (1993341335,1233924672017993,0), (2042330135,1163390708768243,0), (2072948135,1655272294588868,0), (2115813335,1057589763893618,0), (2118875135,1321164047616368,0), 
  (2131122335,231599931100493,0), (2134184135,495174214823243,1), (2146431335,1549471349714243,1), (2149493135,1813045633436993,0), (2180111135,161065967850743,1), (2226038135,1970818972285118,1), 
  (2241347135,1144829139491993,0), (2256656135,318839306698868,0), (2287274135,810720892519493,1), (2314830335,1039028194617368,1), (2330139335,213038361824243,1), (2394437135,1460375817188243,1), 
  (2421993335,1688683119286118,1), (2437302335,862693286492993,0), (2440364135,1126267570215743,0), (2455673135,300277737422618,0), (2516909135,1284040909063868,0), (2529156335,194476792547993,1), 
  (2532218135,458051076270743,0), (2547527135,1775922494884493,1), (2605701335,352250131396118,1), (2636319335,844131717216743,1), (2715926135,1265479339787618,1), (2758791335,667796809092368,1), 
  (2761853135,931371092815118,1), (2792471135,1423252678635743,0), (2820027335,1651559980733618,0), (2884325135,755036184690743,1), (2927190335,157353653995493,0), (2930252135,420927937718243,1), 
  (3003735335,315126992843618,0), (3006797135,578701276566368,0), (3037415135,1070582862386993,1), (3083342135,736474615414493,1), (3110898335,964781917512368,0), (3113960135,1228356201235118,1), 
  (3141516335,1456663503332993,1), (3190505135,1386129540083243,0), (3205814135,560139707290118,0), (3251741135,226031460317618,0), (3328286135,383804799165743,0), (3355842335,612112101263618,1), 
  (3358904135,875686384986368,1), (3386460335,1103993687084243,1), (3404831135,541578138013868,0), (3435449135,1033459723834493,1), (3463005335,1261767025932368,0), (3496685135,2017222895475743,0), 
  (3511994135,1191233062682618,0), (3527303135,365243229889493,1), (3536379000,1,1)
])
private lemma orb20_ok : OrbitValid orb20 := checkOrbit_sound (by decide +kernel)

private def orbitTable : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19, orb20]

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  valid_cons orb0_ok (valid_cons orb1_ok (valid_cons orb2_ok (valid_cons orb3_ok (valid_cons orb4_ok (valid_cons orb5_ok (valid_cons orb6_ok (valid_cons orb7_ok (valid_cons orb8_ok (valid_cons orb9_ok (valid_cons orb10_ok (valid_cons orb11_ok (valid_cons orb12_ok (valid_cons orb13_ok (valid_cons orb14_ok (valid_cons orb15_ok (valid_cons orb16_ok (valid_cons orb17_ok (valid_cons orb18_ok (valid_cons orb19_ok (valid_cons orb20_ok (fun _ h => nomatch h)))))))))))))))))))))

private lemma rowChunk_0 : checkRows orbitTable [24603, 58623, 62403, 68073, 77523, 86973, 119103, 156903, 175803, 181473, 190923, 223053, 232503, 257073, 275973, 285423, 289203, 294873, 308103, 332673, 342123, 364803, 374253, 383703, 389373, 398823, 449853, 455523, 474423, 540573, 553803, 563253] [
  [(0,0,0),(0,0,1),(1,0,5),(2,0,13),(3,0,52),(14,0,90),(4,0,61),(12,0,23),(16,0,12),(11,0,60),(5,0,110),(6,0,103),(7,0,23),(8,0,28),(17,0,8),(18,0,11),(9,0,101),(10,0,96),(13,0,17),(15,0,149),(19,0,7),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,3),(3,65,44),(14,35,108),(4,74,67),(12,49,98),(16,148,176),(11,155,38),(5,181,174),(6,37,28),(7,128,184),(8,121,186),(17,185,1),(18,172,189),(9,46,40),(10,206,197),(13,211,11),(15,20,131),(19,62,75),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,19),(3,26,9),(14,56,144),(4,44,51),(12,140,38),(16,49,74),(11,203,93),(5,152,158),(6,245,253),(7,75,144),(8,155,38),(17,21,42),(18,8,29),(9,189,199),(10,37,47),(13,153,197),(15,132,18),(19,10,26),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,21),(3,50,72),(14,92,39),(4,87,103),(12,46,102),(16,6,31),(11,19,177),(5,101,130),(6,167,200),(7,99,168),(8,27,94),(17,191,7),(18,173,196),(9,162,188),(10,32,62),(13,69,114),(15,47,224),(19,63,81),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,17),(3,35,22),(14,148,134),(4,96,142),(12,41,107),(16,69,101),(11,132,63),(5,4,80),(6,32,107),(7,68,151),(8,106,4),(17,200,17),(18,175,199),(9,21,94),(10,102,168),(13,168,222),(15,85,61),(19,65,84),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,13),(3,23,52),(14,42,67),(4,109,19),(12,37,110),(16,131,168),(11,248,195),(5,169,28),(6,162,15),(7,38,134),(8,15,95),(17,207,25),(18,177,3),(9,135,238),(10,173,35),(13,26,90),(15,116,152),(19,67,91),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,17),(3,25,22),(14,72,66),(4,120,115),(12,116,62),(16,19,64),(11,127,150),(5,123,114),(6,232,222),(7,95,25),(8,115,55),(17,51,94),(18,16,60),(9,113,105),(10,221,211),(13,25,107),(15,82,68),(19,23,56),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,1),(3,51,60),(14,141,119),(4,11,102),(12,99,76),(16,67,123),(11,84,186),(5,9,159),(6,220,114),(7,169,145),(8,90,70),(17,72,135),(18,22,86),(9,53,203),(10,16,153),(13,183,42),(15,220,185),(19,35,70),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,15),(3,24,36),(14,91,146),(4,34,18),(12,91,84),(16,199,52),(11,52,205),(5,84,63),(6,212,186),(7,113,107),(8,80,73),(17,80,156),(18,26,96),(9,30,6),(10,152,126),(13,136,16),(15,30,120),(19,38,80),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,17),(3,48,22),(14,126,41),(4,76,75),(12,151,150),(16,147,11),(11,118,33),(5,34,32),(6,136,133),(7,136,135),(8,126,125),(17,44,116),(18,192,52),(9,1,242),(10,145,144),(13,52,176),(15,206,75),(19,93,139),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,13),(3,33,52),(14,25,137),(4,88,110),(12,147,154),(16,4,76),(11,234,172),(5,190,228),(6,2,34),(7,105,114),(8,31,40),(17,49,124),(18,193,59),(9,110,147),(10,224,15),(13,150,38),(15,244,164),(19,97,141),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,17),(3,35,22),(14,52,134),(4,96,45),(12,70,107),(16,98,188),(11,114,126),(5,143,65),(6,67,243),(7,159,9),(8,131,176),(17,111,202),(18,34,127),(9,90,7),(10,26,187),(13,149,58),(15,204,79),(19,51,104),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,13),(3,23,52),(14,109,67),(4,109,85),(12,66,110),(16,161,37),(11,229,9),(5,58,6),(6,196,154),(7,131,180),(8,36,87),(17,117,214),(18,36,131),(9,197,160),(10,92,53),(13,13,163),(15,240,168),(19,53,110),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,7),(3,19,16),(14,95,152),(4,16,53),(12,120,27),(16,34,132),(11,20,108),(5,76,135),(6,112,172),(7,93,170),(8,76,148),(17,83,190),(18,2,101),(9,143,196),(10,231,41),(13,124,51),(15,225,56),(19,114,176),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,21),(3,71,72),(14,45,21),(4,37,128),(12,111,36),(16,165,61),(11,250,128),(5,148,36),(6,105,247),(7,31,138),(8,64,152),(17,97,212),(18,6,114),(9,114,2),(10,121,17),(13,84,23),(15,36,255),(19,117,184),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,17),(3,61,22),(14,101,112),(4,52,7),(12,108,40),(16,20,128),(11,106,12),(5,60,231),(6,236,156),(7,3,115),(8,145,71),(17,104,6),(18,9,119),(9,223,153),(10,195,120),(13,182,131),(15,71,89),(19,119,189),(20,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,11),(3,21,67),(14,125,149),(4,23,148),(12,44,135),(16,127,30),(11,151,71),(5,17,211),(6,178,120),(7,149,67),(8,181,98),(17,154,50),(18,47,164),(9,121,58),(10,31,216),(13,123,76),(15,184,227),(19,64,138),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,13),(3,46,52),(14,3,43),(4,65,42),(12,103,45),(16,84,203),(11,219,146),(5,215,177),(6,98,60),(7,165,96),(8,47,159),(17,109,16),(18,12,126),(9,85,47),(10,27,233),(13,37,234),(15,104,175),(19,121,193),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,3),(3,74,44),(14,75,19),(4,50,64),(12,35,142),(16,46,166),(11,129,86),(5,95,116),(6,173,195),(7,89,26),(8,164,105),(17,164,67),(18,49,170),(9,95,112),(10,167,191),(13,83,40),(15,6,155),(19,68,148),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,19),(3,70,9),(14,62,99),(4,114,31),(12,85,60),(16,130,50),(11,173,184),(5,115,232),(6,88,216),(7,50,14),(8,21,169),(17,133,48),(18,15,146),(9,31,155),(10,61,182),(13,195,175),(15,248,44),(19,132,209),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,15),(3,59,36),(14,118,30),(4,126,70),(12,81,65),(16,202,112),(11,31,75),(5,21,179),(6,217,124),(7,18,186),(8,100,85),(17,139,59),(18,17,151),(9,145,48),(10,128,46),(13,48,36),(15,25,140),(19,134,212),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,1),(3,73,60),(14,94,98),(4,124,127),(12,10,11),(16,15,156),(11,53,141),(5,64,71),(6,157,161),(7,108,109),(8,122,123),(17,199,123),(18,62,198),(9,9,12),(10,107,110),(13,194,196),(15,208,214),(19,83,175),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,19),(3,62,9),(14,150,29),(4,137,6),(12,7,16),(16,77,14),(11,166,24),(5,220,11),(6,22,66),(7,75,87),(8,29,38),(17,203,134),(18,66,1),(9,125,167),(10,178,223),(13,47,56),(15,245,49),(19,85,179),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,15),(3,47,36),(14,44,124),(4,150,41),(12,2,20),(16,143,82),(11,28,157),(5,137,212),(6,152,238),(7,47,69),(8,108,129),(17,210,145),(18,69,7),(9,230,62),(10,7,84),(13,147,161),(15,21,145),(19,88,183),(20,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,17),(3,69,22),(14,79,23),(4,28,95),(12,63,82),(16,102,36),(11,94,242),(5,81,180),(6,69,180),(7,68,98),(8,161,4),(17,167,103),(18,25,174),(9,198,50),(10,242,100),(13,64,87),(15,194,97),(19,144,232),(20,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,13),(3,58,52),(14,136,113),(4,40,134),(12,58,87),(16,163,106),(11,207,121),(5,241,139),(6,199,89),(7,38,74),(8,69,95),(17,174,115),(18,27,181),(9,59,204),(10,72,210),(13,162,189),(15,229,193),(19,149,237),(20,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,9),(3,32,1),(14,117,140),(4,79,144),(12,130,48),(16,181,139),(11,73,95),(5,7,120),(6,3,111),(7,35,129),(8,153,62),(17,31,211),(18,80,41),(9,11,120),(10,14,113),(13,121,181),(15,9,34),(19,105,211),(20,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,11),(3,57,67),(14,154,33),(4,117,36),(12,34,112),(16,129,96),(11,135,179),(5,207,86),(6,182,52),(7,55,153),(8,25,114),(17,209,173),(18,37,5),(9,227,109),(10,8,125),(13,33,99),(15,173,250),(19,158,3),(20,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,3),(3,28,44),(14,104,60),(4,140,113),(12,26,122),(16,51,25),(11,107,198),(5,33,236),(6,176,132),(7,185,119),(8,12,119),(17,5,188),(18,40,14),(9,201,161),(10,143,104),(13,235,67),(15,251,174),(19,164,13),(20,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,19),(3,15,9),(14,20,74),(4,68,56),(12,153,149),(16,81,78),(11,147,137),(5,160,140),(6,24,6),(7,178,173),(8,56,51),(17,41,40),(18,51,50),(9,231,208),(10,150,131),(13,207,85),(15,232,70),(19,181,45),(20,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,9),(3,43,1),(14,97,46),(4,54,77),(12,83,92),(16,45,48),(11,56,79),(5,39,74),(6,100,139),(7,103,110),(8,171,183),(17,89,93),(18,102,108),(9,237,23),(10,58,90),(13,8,134),(15,128,46),(19,133,253),(20,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,5),(3,30,29),(14,153,143),(4,66,112),(12,79,95),(16,108,111),(11,167,206),(5,195,16),(6,228,42),(7,72,90),(8,77,92),(17,95,102),(18,105,112),(9,104,176),(10,124,201),(13,108,240),(15,156,143),(19,135,2),(20,0,66),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [572703, 587823, 597273, 653973, 657753, 663423, 672873, 691773, 714453, 739023, 752253, 757923, 776823, 780603, 786273, 852423, 861873, 890223, 903453, 928023, 937473, 960153, 969603, 984723, 1003623, 1035753, 1045203, 1050873, 1060323, 1079223, 1088673, 1111353] [
  [(0,0,0),(0,0,1),(1,7,5),(2,20,1),(3,18,60),(14,47,71),(4,81,151),(12,75,100),(16,179,189),(11,29,91),(5,113,217),(6,93,211),(7,41,71),(8,158,1),(17,100,114),(18,109,117),(9,209,75),(10,202,65),(13,206,102),(15,195,239),(19,137,8),(20,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,21),(3,27,72),(14,139,63),(4,131,83),(12,133,14),(16,201,214),(11,208,58),(5,213,142),(6,144,57),(7,31,77),(8,111,152),(17,68,81),(18,64,81),(9,41,211),(10,25,190),(13,219,128),(15,148,28),(19,192,66),(20,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,17),(3,14,22),(14,32,2),(4,143,119),(12,129,19),(16,47,68),(11,78,191),(5,129,91),(6,11,233),(7,3,57),(8,18,71),(17,73,92),(18,67,89),(9,154,118),(10,91,56),(13,78,231),(15,176,124),(19,197,72),(20,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,15),(3,13,36),(14,50,77),(4,59,22),(12,105,43),(16,17,58),(11,253,251),(5,99,43),(6,251,197),(7,18,139),(8,154,85),(17,105,155),(18,77,121),(9,72,16),(10,30,222),(13,190,138),(15,134,171),(19,206,101),(20,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,9),(3,56,1),(14,70,115),(4,30,9),(12,42,136),(16,124,172),(11,39,48),(5,62,18),(6,201,160),(7,161,91),(8,8,117),(17,157,201),(18,124,166),(9,213,181),(10,105,71),(13,135,92),(15,252,58),(19,154,52),(20,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,11),(3,78,67),(14,107,15),(4,71,62),(12,101,47),(16,80,125),(11,109,131),(5,1,242),(6,121,104),(7,182,121),(8,61,179),(17,113,163),(18,79,129),(9,184,173),(10,97,83),(13,43,7),(15,162,19),(19,208,107),(20,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,7),(3,66,16),(14,6,105),(4,84,97),(12,96,51),(16,145,200),(11,223,15),(5,167,187),(6,246,12),(7,155,100),(8,142,88),(17,119,171),(18,82,132),(9,43,67),(10,165,193),(13,142,111),(15,201,109),(19,210,112),(20,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,21),(3,38,72),(14,114,131),(4,107,15),(12,88,57),(16,66,118),(11,199,30),(5,239,94),(6,242,85),(7,99,59),(8,128,94),(17,131,187),(18,87,143),(9,15,122),(10,69,161),(13,105,82),(15,16,41),(19,216,120),(20,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,7),(3,55,16),(14,88,36),(4,104,72),(12,18,5),(16,94,159),(11,216,104),(5,26,222),(6,183,127),(7,179,166),(8,149,134),(17,186,38),(18,134,191),(9,139,81),(10,40,232),(13,6,237),(15,197,112),(19,170,76),(20,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,1),(3,51,60),(14,73,119),(4,11,39),(12,68,76),(16,183,38),(11,10,204),(5,48,96),(6,96,146),(7,146,157),(8,3,20),(17,162,23),(18,95,169),(9,76,124),(10,177,227),(13,116,127),(15,180,7),(19,223,142),(20,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,13),(3,0,52),(14,0,90),(4,0,61),(12,0,23),(16,142,12),(11,169,142),(5,172,20),(6,170,18),(7,65,92),(8,120,147),(17,0,76),(18,141,11),(9,82,183),(10,81,181),(13,156,180),(15,78,235),(19,180,98),(20,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,15),(3,24,36),(14,27,146),(4,34,116),(12,61,84),(16,97,185),(11,238,222),(5,124,246),(6,92,224),(7,85,122),(8,174,24),(17,172,37),(18,99,178),(9,45,175),(10,77,196),(13,77,95),(15,4,186),(19,228,151),(20,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,7),(3,76,16),(14,142,17),(4,60,29),(12,53,93),(16,16,105),(11,210,244),(5,186,146),(6,81,33),(7,24,78),(8,160,30),(17,180,57),(18,104,183),(9,20,222),(10,215,166),(13,31,63),(15,65,121),(19,231,160),(20,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,1),(3,39,60),(14,5,51),(4,32,14),(12,144,33),(16,121,8),(11,4,42),(5,157,127),(6,30,1),(7,169,32),(8,14,70),(17,15,101),(18,147,23),(9,168,136),(10,49,21),(13,217,12),(15,177,12),(19,187,111),(20,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,3),(3,65,44),(14,35,108),(4,74,67),(12,49,98),(16,79,176),(11,80,125),(5,105,98),(6,213,204),(7,185,61),(8,67,119),(17,185,66),(18,107,189),(9,134,126),(10,43,34),(13,132,171),(15,98,217),(19,236,166),(20,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,19),(3,49,9),(14,110,121),(4,5,10),(12,21,127),(16,109,21),(11,110,70),(5,229,248),(6,59,75),(7,178,123),(8,102,51),(17,14,132),(18,118,21),(9,164,180),(10,51,64),(13,101,185),(15,86,105),(19,246,199),(20,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,15),(3,34,36),(14,9,55),(4,13,46),(12,17,131),(16,182,90),(11,225,200),(5,144,194),(6,190,244),(7,150,102),(8,10,143),(17,19,143),(18,120,28),(9,24,79),(10,116,172),(13,201,45),(15,117,202),(19,248,202),(20,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,3),(3,74,44),(14,16,19),(4,50,4),(12,4,142),(16,160,83),(11,66,100),(5,128,49),(6,50,231),(7,63,42),(8,83,65),(17,32,170),(18,128,44),(9,108,26),(10,87,13),(13,18,125),(15,222,228),(19,254,215),(20,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,15),(3,24,36),(14,91,146),(4,34,18),(12,91,84),(16,120,52),(11,218,36),(5,254,225),(6,128,99),(7,175,167),(8,19,11),(17,80,13),(18,168,96),(9,116,91),(10,238,212),(13,57,179),(15,114,207),(19,213,171),(20,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,9),(3,20,1),(14,76,68),(4,98,149),(12,143,3),(16,213,144),(11,11,140),(5,19,102),(6,39,122),(7,141,158),(8,54,75),(17,56,208),(18,133,68),(9,49,132),(10,122,203),(13,173,62),(15,101,91),(19,9,230),(20,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,5),(3,8,29),(14,133,7),(4,111,25),(12,139,8),(16,63,3),(11,124,21),(5,176,51),(6,169,25),(7,111,142),(8,136,166),(17,60,4),(18,135,73),(9,169,29),(10,200,70),(13,29,169),(15,138,183),(19,11,235),(20,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,13),(3,23,52),(14,109,67),(4,109,85),(12,66,110),(16,92,37),(11,144,92),(5,218,175),(6,109,64),(7,0,54),(8,157,28),(17,117,65),(18,177,131),(9,34,238),(10,173,129),(13,172,90),(15,66,8),(19,224,198),(20,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,9),(3,11,1),(14,8,4),(4,122,121),(12,64,114),(16,157,107),(11,6,230),(5,133,131),(6,239,237),(7,161,34),(8,63,117),(17,122,74),(18,179,136),(9,146,144),(10,2,241),(13,28,191),(15,99,95),(19,226,200),(20,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,7),(3,19,16),(14,95,152),(4,16,53),(12,120,27),(16,180,132),(11,187,193),(5,238,53),(6,23,82),(7,155,43),(8,17,88),(17,83,47),(18,144,101),(9,221,33),(10,66,119),(13,39,214),(15,50,146),(19,21,249),(20,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,21),(3,71,72),(14,45,21),(4,37,128),(12,111,36),(16,95,61),(11,162,211),(5,66,198),(6,20,163),(7,99,5),(8,185,94),(17,97,64),(18,148,114),(9,191,83),(10,207,95),(13,3,184),(15,123,77),(19,27,5),(20,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,3),(3,74,44),(14,75,19),(4,50,64),(12,35,142),(16,194,166),(11,44,168),(5,5,30),(6,83,108),(7,152,94),(8,99,49),(17,164,142),(18,187,170),(9,178,190),(10,10,29),(13,2,205),(15,87,249),(19,239,229),(20,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,21),(3,63,72),(14,132,111),(4,63,99),(12,30,146),(16,40,28),(11,156,50),(5,170,227),(6,214,16),(7,127,73),(8,5,140),(17,169,152),(18,188,176),(9,37,98),(10,79,134),(13,100,68),(15,119,83),(19,240,233),(20,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,1),(3,6,60),(14,12,10),(4,101,154),(12,90,56),(16,212,197),(11,227,133),(5,122,200),(6,138,221),(7,146,104),(8,59,20),(17,127,112),(18,156,140),(9,4,86),(10,75,148),(13,15,228),(15,39,35),(19,39,30),(20,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,19),(3,70,9),(14,62,99),(4,114,31),(12,85,60),(16,62,50),(11,89,17),(5,29,153),(6,4,130),(7,117,82),(8,139,107),(17,133,121),(18,158,146),(9,117,234),(10,140,20),(13,113,94),(15,73,133),(19,40,34),(20,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,11),(3,45,67),(14,18,127),(4,138,106),(12,77,67),(16,196,191),(11,67,32),(5,103,57),(6,254,203),(7,55,44),(8,127,114),(17,147,141),(18,161,157),(9,89,38),(10,39,236),(13,71,61),(15,141,62),(19,44,42),(20,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,7),(3,31,16),(14,69,57),(4,152,145),(12,73,71),(16,44,43),(11,176,170),(5,8,253),(6,125,113),(7,24,21),(8,32,30),(17,153,151),(18,165,162),(9,195,185),(10,111,99),(13,170,167),(15,170,153),(19,49,47),(20,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,15),(3,47,36),(14,44,124),(4,150,41),(12,2,20),(16,75,82),(11,196,245),(5,55,134),(6,61,149),(7,113,137),(8,52,73),(17,210,3),(18,201,7),(9,65,149),(10,85,160),(13,70,88),(15,102,231),(19,255,4),(20,0,1),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [1158603, 1192623, 1215303, 1224753, 1249323, 1253103, 1268223, 1281453, 1287123, 1309803, 1324923, 1334373, 1353273, 1357053, 1366503, 1423203, 1432653, 1442103, 1451553, 1479903, 1498803, 1532823, 1551723, 1555503, 1564953, 1570623, 1574403, 1580073, 1598973, 1621653, 1631103, 1640553] [
  [(0,0,0),(0,0,1),(1,10,5),(2,8,17),(3,61,22),(14,11,112),(4,52,69),(12,137,40),(16,192,1),(11,7,161),(5,109,136),(6,179,209),(7,159,36),(8,104,176),(17,22,46),(18,9,31),(9,127,153),(10,195,225),(13,89,131),(15,22,188),(19,12,29),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,7),(3,42,16),(14,48,128),(4,129,78),(12,29,117),(16,122,164),(11,163,145),(5,40,203),(6,225,141),(7,93,6),(8,48,148),(17,2,36),(18,180,13),(9,179,96),(10,154,78),(13,54,122),(15,42,165),(19,71,100),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,15),(3,59,36),(14,26,30),(4,126,133),(12,113,65),(16,155,208),(11,185,215),(5,77,83),(6,165,174),(7,175,116),(8,72,11),(17,54,99),(18,17,65),(9,42,48),(10,128,139),(13,198,36),(15,226,247),(19,25,57),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,11),(3,45,67),(14,78,127),(4,138,12),(12,109,67),(16,10,60),(11,45,101),(5,233,37),(6,27,78),(7,149,97),(8,150,98),(17,58,110),(18,20,71),(9,157,202),(10,204,9),(13,53,139),(15,11,81),(19,28,60),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,5),(3,41,29),(14,65,49),(4,43,139),(12,6,141),(16,93,153),(11,90,202),(5,255,156),(6,205,102),(7,111,84),(8,7,166),(17,30,90),(18,185,39),(9,97,239),(10,93,240),(13,166,30),(15,253,223),(19,86,126),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,21),(3,5,72),(14,85,84),(4,17,123),(12,97,78),(16,209,56),(11,134,2),(5,216,138),(6,153,63),(7,58,37),(8,43,22),(17,75,140),(18,24,91),(9,236,158),(10,169,89),(13,112,218),(15,107,106),(19,36,73),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,19),(3,15,9),(14,20,74),(4,68,56),(12,153,149),(16,13,78),(11,69,217),(5,79,59),(6,202,177),(7,50,46),(8,178,169),(17,41,108),(18,190,50),(9,66,44),(10,237,214),(13,126,4),(15,57,151),(19,92,136),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,9),(3,43,1),(14,97,46),(4,54,77),(12,83,92),(16,190,48),(11,221,154),(5,202,234),(6,14,47),(7,161,171),(8,110,117),(17,89,168),(18,30,108),(9,74,106),(10,137,170),(13,165,49),(15,212,135),(19,41,87),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,11),(3,68,67),(14,129,102),(4,93,130),(12,145,1),(16,141,9),(11,37,240),(5,151,205),(6,194,252),(7,182,8),(8,162,179),(17,53,130),(18,195,63),(9,39,99),(10,130,189),(13,86,212),(15,129,90),(19,99,145),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,19),(3,4,9),(14,103,13),(4,91,27),(12,72,104),(16,173,42),(11,61,62),(5,182,85),(6,140,29),(7,75,118),(8,187,38),(17,106,198),(18,33,123),(9,159,52),(10,108,12),(13,223,129),(15,54,157),(19,50,102),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,17),(3,14,22),(14,32,2),(4,143,119),(12,129,19),(16,195,68),(11,243,25),(5,45,2),(6,184,145),(7,68,126),(8,133,4),(17,73,166),(18,200,89),(9,233,194),(10,171,133),(13,239,148),(15,14,211),(19,106,162),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,13),(3,0,52),(14,89,90),(4,0,2),(12,126,23),(16,41,135),(11,102,158),(5,204,206),(6,48,49),(7,38,106),(8,39,95),(17,78,179),(18,0,94),(9,100,101),(10,0,3),(13,97,17),(15,43,45),(19,108,168),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,5),(3,54,29),(14,40,116),(4,20,73),(12,118,28),(16,177,65),(11,83,178),(5,27,112),(6,43,129),(7,172,66),(8,26,101),(17,87,197),(18,4,106),(9,71,150),(10,138,220),(13,50,225),(15,111,236),(19,115,177),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,21),(3,17,72),(14,64,1),(4,153,55),(12,54,125),(16,72,178),(11,119,231),(5,244,87),(6,249,90),(7,127,16),(8,60,140),(17,137,29),(18,43,149),(9,212,57),(10,219,68),(13,238,174),(15,230,118),(19,59,125),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,17),(3,3,22),(14,120,87),(4,8,92),(12,50,128),(16,134,32),(11,236,113),(5,155,41),(6,119,255),(7,95,187),(8,141,55),(17,144,35),(18,46,155),(9,78,206),(10,45,176),(13,96,34),(15,13,215),(19,61,131),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,15),(3,2,36),(14,138,14),(4,82,1),(12,25,152),(16,104,23),(11,159,171),(5,126,237),(6,101,227),(7,113,76),(8,97,73),(17,178,88),(18,54,182),(9,240,115),(10,230,94),(13,210,188),(15,216,15),(19,74,157),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,11),(3,68,67),(14,31,102),(4,93,33),(12,22,1),(16,170,91),(11,22,54),(5,35,184),(6,229,134),(7,83,56),(8,2,163),(17,181,98),(18,56,184),(9,107,10),(10,54,205),(13,66,46),(15,254,103),(19,77,161),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,7),(3,55,16),(14,88,36),(4,104,72),(12,18,5),(16,26,159),(11,136,188),(5,191,141),(6,94,35),(7,53,39),(8,89,79),(17,186,107),(18,58,191),(9,215,165),(10,118,74),(13,164,154),(15,27,199),(19,79,167),(20,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,3),(3,40,44),(14,145,130),(4,118,108),(12,13,9),(16,89,18),(11,252,77),(5,107,89),(6,226,208),(7,20,17),(8,173,167),(17,193,120),(18,61,197),(9,80,61),(10,194,180),(13,24,21),(15,59,37),(19,82,173),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,13),(3,0,52),(14,0,90),(4,0,61),(12,0,23),(16,71,12),(11,87,226),(5,88,185),(6,80,189),(7,131,154),(8,66,87),(17,0,150),(18,70,11),(9,166,13),(10,157,18),(13,81,98),(15,160,63),(19,90,186),(20,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,5),(3,54,29),(14,106,116),(4,20,136),(12,148,28),(16,206,146),(11,64,246),(5,161,92),(6,76,7),(7,72,120),(8,50,92),(17,10,165),(18,72,19),(9,141,64),(10,59,235),(13,35,65),(15,233,3),(19,96,196),(20,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,17),(3,35,22),(14,148,134),(4,96,142),(12,41,107),(16,138,101),(11,212,228),(5,93,162),(6,123,193),(7,3,86),(8,168,71),(17,200,161),(18,34,199),(9,186,7),(10,26,88),(13,10,58),(15,5,234),(19,155,251),(20,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,9),(3,11,1),(14,100,4),(4,122,58),(12,32,114),(16,59,29),(11,190,249),(5,165,67),(6,117,10),(7,141,48),(8,156,75),(17,213,177),(18,38,10),(9,163,54),(10,158,63),(13,208,27),(15,67,161),(19,159,6),(20,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,3),(3,53,44),(14,122,38),(4,94,38),(12,124,55),(16,169,133),(11,237,47),(5,132,44),(6,56,235),(7,89,1),(8,9,105),(17,39,12),(18,83,48),(9,51,217),(10,239,151),(13,146,216),(15,179,48),(19,109,220),(20,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,21),(3,38,72),(14,22,131),(4,107,80),(12,121,57),(16,24,211),(11,96,183),(5,42,243),(6,187,142),(7,58,174),(8,93,22),(17,45,20),(18,87,53),(9,171,122),(10,69,24),(13,9,82),(15,219,144),(19,113,222),(20,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,1),(3,64,60),(14,53,28),(4,147,132),(12,24,123),(16,193,162),(11,164,13),(5,235,210),(6,110,79),(7,79,10),(8,144,81),(17,9,196),(18,42,18),(9,137,111),(10,60,36),(13,160,242),(15,136,96),(19,165,16),(20,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,17),(3,25,22),(14,72,66),(4,120,115),(12,116,62),(16,87,64),(11,209,74),(5,201,188),(6,54,45),(7,28,156),(8,180,112),(17,51,28),(18,90,60),(9,27,19),(10,135,123),(13,109,186),(15,2,241),(19,116,225),(20,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,19),(3,49,9),(14,110,121),(4,5,10),(12,21,127),(16,39,21),(11,27,148),(5,150,163),(6,240,250),(7,50,181),(8,46,169),(17,14,206),(18,45,21),(9,241,8),(10,127,142),(13,22,106),(15,166,191),(19,169,19),(20,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,11),(3,21,67),(14,59,149),(4,23,86),(12,12,135),(16,175,158),(11,1,165),(5,219,69),(6,234,65),(7,182,147),(8,33,179),(17,24,11),(18,47,32),(9,216,58),(10,31,115),(13,221,76),(15,243,127),(19,174,32),(20,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,19),(3,37,9),(14,34,54),(4,21,141),(12,94,80),(16,205,198),(11,23,241),(5,3,189),(6,171,106),(7,75,60),(8,53,38),(17,77,71),(18,97,93),(9,87,22),(10,6,185),(13,120,229),(15,163,196),(19,124,244),(20,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,15),(3,24,36),(14,91,146),(4,34,18),(12,91,84),(16,54,52),(11,138,120),(5,168,145),(6,36,13),(7,47,40),(8,135,129),(17,80,79),(18,99,96),(9,192,175),(10,77,50),(13,220,95),(15,203,32),(19,129,247),(20,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,11),(3,12,67),(14,147,80),(4,47,57),(12,86,89),(16,114,117),(11,254,5),(5,82,97),(6,166,181),(7,15,19),(8,41,44),(17,84,86),(18,100,103),(9,55,73),(10,141,155),(13,80,200),(15,238,130),(19,130,250),(20,0,63),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [1646223, 1655673, 1678353, 1684023, 1697253, 1706703, 1721823, 1731273, 1744503, 1750173, 1753953, 1778523, 1787973, 1797423, 1810653, 1839003, 1844673, 1873023, 1895703, 1905153, 1929723, 1942953, 1961853, 1995873, 2018553, 2043123, 2052573, 2080923, 2118723, 2128173, 2160303, 2175423] [
  [(0,0,0),(0,0,1),(1,0,5),(2,0,13),(3,33,52),(14,25,137),(4,88,110),(12,147,154),(16,73,76),(11,72,88),(5,25,70),(6,84,126),(7,38,49),(8,91,95),(17,49,55),(18,55,59),(9,25,60),(10,136,175),(13,233,119),(15,150,84),(19,185,55),(20,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,9),(3,20,1),(14,76,68),(4,98,149),(12,143,3),(16,137,144),(11,180,220),(5,183,10),(6,215,31),(7,11,27),(8,175,13),(17,56,62),(18,57,68),(9,142,210),(10,209,38),(13,93,224),(15,187,172),(19,188,58),(20,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,17),(3,35,22),(14,52,134),(4,96,45),(12,70,107),(16,167,188),(11,201,40),(5,224,147),(6,155,70),(7,95,140),(8,16,55),(17,111,128),(18,111,127),(9,5,177),(10,184,106),(13,232,137),(15,115,1),(19,140,15),(20,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,19),(3,62,9),(14,83,29),(4,137,100),(12,132,16),(16,119,140),(11,16,122),(5,171,118),(6,73,17),(7,117,162),(8,68,107),(17,70,85),(18,66,84),(9,219,167),(10,178,117),(13,144,56),(15,33,205),(19,194,69),(20,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,9),(3,11,1),(14,8,4),(4,122,121),(12,64,114),(16,86,107),(11,175,65),(5,50,46),(6,150,147),(7,35,101),(8,184,62),(17,122,148),(18,113,136),(9,226,224),(10,82,80),(13,192,110),(15,182,178),(19,143,24),(20,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,5),(3,75,29),(14,58,96),(4,135,3),(12,59,119),(16,149,184),(11,34,197),(5,208,247),(6,19,53),(7,7,80),(8,86,151),(17,129,159),(18,115,142),(9,92,128),(10,147,188),(13,44,215),(15,221,24),(19,147,31),(20,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,3),(3,7,44),(14,151,82),(4,26,90),(12,115,31),(16,174,210),(11,214,160),(5,72,166),(6,62,168),(7,185,88),(8,37,119),(17,91,126),(18,74,110),(9,172,14),(10,217,73),(13,60,241),(15,167,69),(19,201,89),(20,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,21),(3,71,72),(14,45,21),(4,37,128),(12,111,36),(16,27,61),(11,85,43),(5,226,119),(6,192,72),(7,160,70),(8,118,34),(17,97,138),(18,75,114),(9,28,170),(10,44,179),(13,157,104),(15,210,159),(19,204,95),(20,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,11),(3,21,67),(14,125,149),(4,23,148),(12,44,135),(16,204,30),(11,239,233),(5,106,47),(6,8,206),(7,83,2),(8,58,163),(17,154,195),(18,122,164),(9,36,225),(10,192,132),(13,204,152),(15,100,142),(19,153,48),(20,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,13),(3,46,52),(14,3,43),(4,65,42),(12,103,45),(16,154,203),(11,55,68),(5,56,13),(6,185,151),(7,105,29),(8,103,40),(17,109,158),(18,78,126),(9,3,214),(10,186,146),(13,118,73),(15,23,93),(19,207,103),(20,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,7),(3,10,16),(14,24,81),(4,35,24),(12,39,138),(16,53,99),(11,97,115),(5,12,249),(6,135,116),(7,53,176),(8,138,79),(17,160,205),(18,125,167),(9,148,130),(10,22,1),(13,59,20),(15,137,237),(19,156,54),(20,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,1),(3,6,60),(14,12,10),(4,101,154),(12,90,56),(16,136,197),(11,143,213),(5,38,121),(6,46,137),(7,13,163),(8,182,137),(17,127,183),(18,85,140),(9,88,174),(10,149,234),(13,178,145),(15,125,122),(19,214,118),(20,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,19),(3,70,9),(14,62,99),(4,114,31),(12,85,60),(16,207,50),(11,3,98),(5,193,73),(6,175,40),(7,178,148),(8,84,51),(17,133,194),(18,88,146),(9,193,70),(10,229,98),(13,32,14),(15,154,218),(19,217,123),(20,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,15),(3,59,36),(14,118,30),(4,126,70),(12,81,65),(16,57,112),(11,116,235),(5,111,14),(6,41,210),(7,150,130),(8,165,143),(17,139,204),(18,92,151),(9,56,218),(10,52,208),(13,133,117),(15,192,51),(19,218,128),(20,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,5),(3,8,29),(14,37,7),(4,111,89),(12,15,8),(16,22,88),(11,26,174),(5,230,196),(6,118,77),(7,72,62),(8,96,92),(17,189,43),(18,135,194),(9,63,29),(10,200,159),(13,177,169),(15,88,31),(19,172,78),(20,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,15),(3,47,36),(14,44,124),(4,150,41),(12,2,20),(16,5,82),(11,111,81),(5,214,52),(6,241,58),(7,175,4),(8,170,11),(17,210,69),(18,139,7),(9,151,228),(10,162,5),(13,230,5),(15,189,55),(19,178,94),(20,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,17),(3,69,22),(14,79,23),(4,28,95),(12,63,82),(16,171,36),(11,181,152),(5,164,15),(6,159,9),(7,3,30),(8,42,71),(17,167,34),(18,98,174),(9,119,220),(10,156,23),(13,140,159),(15,108,17),(19,227,150),(20,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,5),(3,30,29),(14,86,143),(4,66,49),(12,52,95),(16,152,33),(11,18,59),(5,149,125),(6,21,248),(7,111,164),(8,109,166),(17,184,61),(18,105,186),(9,200,176),(10,124,101),(13,203,240),(15,213,40),(19,234,163),(20,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,13),(3,46,52),(14,61,43),(4,65,105),(12,134,45),(16,187,70),(11,35,130),(5,178,250),(6,223,26),(7,0,81),(8,130,28),(17,27,125),(18,150,35),(9,68,138),(10,103,164),(13,103,151),(15,139,110),(19,191,122),(20,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,9),(3,32,1),(14,117,140),(4,79,144),(12,130,48),(16,35,139),(11,149,14),(5,100,199),(6,87,198),(7,161,64),(8,35,117),(17,31,136),(18,153,41),(9,182,35),(10,174,33),(13,202,19),(15,169,209),(19,195,127),(20,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,3),(3,28,44),(14,104,60),(4,140,113),(12,26,122),(16,116,25),(11,192,112),(5,117,75),(6,5,218),(7,128,51),(8,74,186),(17,5,118),(18,116,14),(9,123,77),(10,67,28),(13,75,143),(15,158,92),(19,243,190),(20,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,15),(3,59,36),(14,26,30),(4,126,133),(12,113,65),(16,85,208),(11,99,49),(5,240,251),(6,74,86),(7,47,177),(8,6,129),(17,54,176),(18,160,65),(9,129,140),(10,213,228),(13,115,199),(15,52,72),(19,203,146),(20,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,7),(3,31,16),(14,135,57),(4,152,48),(12,106,71),(16,2,126),(11,82,76),(5,68,154),(6,68,164),(7,179,143),(8,177,134),(17,63,192),(18,165,76),(9,102,185),(10,111,198),(13,74,167),(15,126,10),(19,205,152),(20,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,19),(3,15,9),(14,20,74),(4,68,56),(12,153,149),(16,151,78),(11,232,51),(5,245,221),(6,115,91),(7,117,112),(8,113,107),(17,41,182),(18,130,50),(9,152,131),(10,76,55),(13,41,158),(15,147,246),(19,1,221),(20,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,5),(3,30,29),(14,153,143),(4,66,112),(12,79,95),(16,186,111),(11,255,123),(5,31,104),(6,51,131),(7,7,22),(8,132,151),(17,95,33),(18,171,112),(9,17,93),(10,48,114),(13,187,79),(15,74,53),(19,219,182),(20,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,21),(3,27,72),(14,139,63),(4,131,83),(12,133,14),(16,55,214),(11,41,224),(5,54,223),(6,230,148),(7,160,12),(8,172,34),(17,68,18),(18,137,81),(9,205,133),(10,183,109),(13,55,209),(15,60,200),(19,14,238),(20,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,17),(3,14,22),(14,32,2),(4,143,119),(12,129,19),(16,115,68),(11,153,105),(5,209,173),(6,95,55),(7,136,183),(8,78,125),(17,73,26),(18,138,89),(9,69,32),(10,11,218),(13,155,72),(15,94,38),(19,17,242),(20,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,5),(3,54,29),(14,40,116),(4,20,73),(12,118,28),(16,103,65),(11,247,8),(5,192,22),(6,219,38),(7,45,132),(8,146,45),(17,87,52),(18,145,106),(9,156,229),(10,226,57),(13,213,141),(15,198,64),(19,22,252),(20,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,11),(3,78,67),(14,107,15),(4,71,62),(12,101,47),(16,150,125),(11,194,46),(5,90,78),(6,207,191),(7,124,52),(8,116,57),(17,113,82),(18,152,129),(9,103,84),(10,19,4),(13,130,91),(15,80,181),(19,33,18),(20,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,7),(3,66,16),(14,6,105),(4,84,97),(12,96,51),(16,7,200),(11,57,182),(5,252,23),(6,71,97),(7,93,33),(8,23,148),(17,119,96),(18,154,132),(9,207,232),(10,86,112),(13,227,193),(15,113,26),(19,37,20),(20,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,11),(3,68,67),(14,31,102),(4,93,33),(12,22,1),(16,100,91),(11,189,139),(5,197,108),(6,143,44),(7,149,125),(8,124,98),(17,181,175),(18,195,184),(9,187,99),(10,130,42),(13,226,212),(15,76,190),(19,245,241),(20,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,9),(3,77,1),(14,123,93),(4,146,125),(12,74,69),(16,113,110),(11,117,103),(5,61,24),(6,188,158),(7,141,133),(8,82,75),(17,149,146),(18,163,159),(9,18,235),(10,199,163),(13,1,236),(15,29,242),(19,46,43),(20,0,127),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (checkRows_sound orbitTable_ok rowChunk_3)))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 :=
  A249609OrbitProof.all_rows
