import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and column-23 reduction
   for OeisA249609 progression 340200*t + 295385 with t % 90 = 8.
   Unconditionally proves 46/88 lifts mod 231 via column 22 inline,
   and reduces the rest to H1 (21 finite col-23 checks) and H2 (21 remaining classes). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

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
      congr 1
      omega
  obtain ⟨⟨x, y⟩, hxy⟩ := Exists.intro (run d b e) rfl
  have hj := chain hd start hxy
  rw [he, rep] at hj
  have hx := congrArg Prod.fst hj
  have hy := congrArg Prod.snd hj
  have hym : wt ((b * 2 ^ e) / d) % 2 = y := congrArg Prod.snd hxy
  dsimp only at hx hy
  rw [hxy, ← hx]
  congr 1
  omega

private theorem scaleRun {d a w r p : ℕ} (g : ℕ) (hg : 0 < g)
    (h : run d a w = (r, p)) : run (g * d) (g * a) w = (g * r, p) := by
  simpa only [run, state, Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_div_mul_left _ _ hg]
    using congrArg (fun s : ℕ × ℕ => (g * s.1, s.2)) h

private theorem zeroRun (d w : ℕ) : run d 0 w = (0, 0) := by
  simp [run, state, wt]

private def folded : ℕ → ℕ → ℕ
  | 0, n => wt n % 2
  | j + 1, n =>
    let k := 1 <<< j
    folded j ((n >>> k) ^^^ (n &&& ((1 <<< k) - 1)))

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
  | j + 1, a, x =>
    let v := a * m
    blocks22 d q m j (v % d) (x ^^^ (a * q + v / d))

private theorem blocks22_spec (d w : ℕ) (hd : 0 < d) (j a x : ℕ) (ha : a < d) :
    blocks22 d (2 ^ w / d) (2 ^ w % d) j a x =
      ((a * 2 ^ (j * w)) % d, (wt x + wt ((a * 2 ^ (j * w)) / d)) % 2) := by
  induction j generalizing a x with
  | zero => simp [blocks22, folded_spec, ha, Nat.mod_eq_of_lt, Nat.div_eq_of_lt, wt]
  | succ j ih =>
    let v := a * (2 ^ w % d)
    have hv : a * 2 ^ w = v + a * (2 ^ w / d) * d := by
      dsimp [v]
      conv_lhs => rw [← Nat.mod_add_div (2 ^ w) d]
      ring
    have hr : (a * 2 ^ w) % d = v % d := by rw [hv, Nat.add_mul_mod_self_right]
    have hq : (a * 2 ^ w) / d = a * (2 ^ w / d) + v / d := by
      rw [hv, Nat.add_mul_div_right _ _ hd, Nat.add_comm]
    have h1 : run d a w = (v % d, wt (a * (2 ^ w / d) + v / d) % 2) := by
      simp only [run, state, hr, hq]
    have hj := chain (c := (v % d * 2 ^ (j * w)) % d) (q := wt ((v % d * 2 ^ (j * w)) / d) % 2) hd h1 rfl
    rw [show w + j * w = (j + 1) * w by rw [Nat.succ_mul, Nat.add_comm]] at hj
    have he1 := congrArg Prod.fst hj
    have he2 := congrArg Prod.snd hj
    change (a * 2 ^ ((j + 1) * w)) % d = _ at he1
    change wt ((a * 2 ^ ((j + 1) * w)) / d) % 2 = _ at he2
    simp only [blocks22, ih _ _ (Nat.mod_lt _ hd)]
    rw [he1]
    congr 1
    have hxor := xorParity x (a * (2 ^ w / d) + v / d)
    change (wt (x ^^^ (a * (2 ^ w / d) + v / d)) + wt ((v % d * 2 ^ (j * w)) / d)) % 2 = _
    omega

private def exp22 : ℕ := 4194304

private def checkSegQM (d q m a e : ℕ) : ℕ × ℕ :=
  if e < exp22 then
    let n := a <<< e
    (n % d, folded 22 (n / d))
  else
    let s := blocks22 d q m (e / exp22) a 0
    let n := s.1 <<< (e % exp22)
    (n % d, (s.2 + folded 22 (n / d)) % 2)

private def twoPow22 : ℕ := (1 : ℕ) <<< exp22

private lemma twoPow22_eq : twoPow22 = 2 ^ exp22 := by
  unfold twoPow22
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem segmentQM {d a e r p : ℕ} (hd : 0 < d) (ha : a < d)
    (h : checkSegQM d (twoPow22 / d) (twoPow22 % d) a e = (r, p)) : run d a e = (r, p) := by
  rw [← h, twoPow22_eq]
  unfold checkSegQM
  by_cases hlt : e < exp22
  · rw [if_pos hlt]
    simp only [run, state, Nat.shiftLeft_eq, folded_spec]
  · rw [if_neg hlt]
    simp only [Nat.shiftLeft_eq, blocks22_spec d exp22 hd _ _ _ ha,
      folded_spec, show wt 0 = 0 by rfl, Nat.zero_add]
    conv_lhs => rw [← Nat.div_add_mod' e exp22]
    simpa only [Nat.add_mod_mod] using
      (chain (d := d) (a := a) (w := e / exp22 * exp22) (u := e % exp22) hd rfl rfl)

private abbrev Point := ℕ × ℕ × ℕ

private abbrev edge (d : ℕ) (s t : Point) : Prop :=
  s.1 ≤ t.1 ∧ s.2.1 < d ∧ t.2.2 < 2 ∧
    checkSegQM d (twoPow22 / d) (twoPow22 % d) s.2.1 (t.1 - s.1) = (t.2.1, (s.2.2 + t.2.2) % 2)

private inductive Path (d : ℕ) : Point → List Point → Prop where
  | nil (s) : Path d s []
  | cons {s t ts} : edge d s t → Path d t ts → Path d s (t :: ts)

private def checkPathQM (d q m : ℕ) : Point → List Point → Bool
  | _, [] => true
  | s, t :: ts =>
    decide (s.1 ≤ t.1) && decide (s.2.1 < d) && decide (t.2.2 < 2) &&
    (checkSegQM d q m s.2.1 (t.1 - s.1) == (t.2.1, (s.2.2 + t.2.2) % 2)) &&
    checkPathQM d q m t ts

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
  | nil s =>
    obtain rfl := List.mem_singleton.mp hz
    exact hs
  | @cons s t ts hh _ ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hs
    rcases hh with ⟨hle, hlt, hpar, he⟩
    apply ih _ hz
    obtain ⟨u, b, p⟩ := s
    obtain ⟨v, c, q⟩ := t
    dsimp only at hs hle hlt hpar he ⊢
    have hj := chain hd hs (segmentQM hd hlt he)
    rw [Nat.add_sub_of_le hle] at hj
    rw [hj]
    congr 1
    omega

private def pick (a : ℕ) (xs : List Point) (i : ℕ) : Point :=
  ((0, a, 0) :: xs).getD i (0, a, 0)

private theorem pick_mem (a : ℕ) (xs : List Point) (i : ℕ) :
    pick a xs i ∈ (0, a, 0) :: xs := by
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
  let B := 2 ^ w
  let pad := if b then B - 1 else 0
  have hB : 0 < B := Nat.two_pow_pos _
  have hpad : pad < 2 ^ w := by cases b <;> simp [pad, B]
  have he : r * B + pad = (r + b.toNat) * B - b.toNat := by
    cases b <;> simp [pad, Nat.add_mul]
    omega
  let N := (r + b.toNat) * B
  have hr : N % d = z := congrArg Prod.fst bits
  have hp : wt (N / d) % 2 = v := congrArg Prod.snd bits
  have hh : N - b.toNat = (z - b.toNat) + (N / d) * d := by
    have h := Nat.div_add_mod' N d
    rw [hr] at h
    omega
  have hlt : z - b.toNat < d := by have := Nat.mod_lt N hd; omega
  have h1 := appendState hd hpad prev
  change state d (word w xs * B + pad) = ((r * B + pad) % d, (p + wt ((r * B + pad) / d)) % 2) at h1
  rw [he, hh, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_right _ _ hd,
    Nat.div_eq_of_lt hlt, Nat.zero_add] at h1
  have h2 := appendState hd hc h1
  have hs : ((z - b.toNat) * 2 ^ 90 + c) % d = s := congrArg Prod.fst last
  have ht : wt (((z - b.toNat) * 2 ^ 90 + c) / d) % 2 = t := congrArg Prod.snd last
  change state d ((word w xs * B + pad) * 2 ^ 90 + c) = _
  rw [h2, hs]
  congr 1
  omega

private abbrev Orbit := ℕ × ℕ × List Point

private def OrbitValid (o : Orbit) : Prop :=
  0 < o.1 ∧ o.2.1 < o.1 ∧ Path o.1 (0, o.2.1, 0) o.2.2 ∧
    (pick o.2.1 o.2.2 o.2.2.length).2.1 = o.2.1

private def checkOrbit (o : Orbit) : Bool :=
  decide (0 < o.1) && decide (o.2.1 < o.1) &&
    ((pick o.2.1 o.2.2 o.2.2.length).2.1 == o.2.1) &&
    checkPathQM o.1 (twoPow22 / o.1) (twoPow22 % o.1) (0, o.2.1, 0) o.2.2

private theorem checkOrbit_sound {o : Orbit} (h : checkOrbit o = true) : OrbitValid o := by
  unfold checkOrbit at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  exact ⟨h1, h2, checkPathQM_sound h4, h3⟩

private abbrev StepRef := ℕ × ℕ × ℕ

private def checkArc (orbs : List Orbit) (d w a : ℕ) (ref : StepRef) : Option (ℕ × ℕ) :=
  if a = 0 then some (0, 0)
  else
    let (oid, i, j) := ref
    if oid < orbs.length then
      let o := orbs.getD oid (0, 0, [])
      let d' := o.1
      let a0 := o.2.1
      let pts := o.2.2
      let g := d / d'
      let pi := pick a0 pts i
      let pj := pick a0 pts j
      let pend := pick a0 pts pts.length
      if 0 < pend.1 then
        let k := (pi.1 + w) / pend.1
        if decide (0 < g) && (g * d' == d) && (g * pi.2.1 == a) &&
           (pi.1 + w == k * pend.1 + pj.1) then
          some (g * pj.2.1, (k * pend.2.2 + pj.2.2 + pi.2.2) % 2)
        else none
      else none
    else none

private theorem checkArc_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {d w a z v : ℕ} {ref : StepRef} (h : checkArc orbs d w a ref = some (z, v)) :
    run d a w = (z, v) := by
  unfold checkArc at h
  by_cases ha0 : a = 0
  · subst ha0
    rw [if_pos rfl] at h
    injection h with hEq
    rw [← hEq]
    exact zeroRun d w
  · rw [if_neg ha0] at h
    rcases ref with ⟨oid, i, j⟩
    dsimp only at h
    by_cases hoid : oid < orbs.length
    · rw [if_pos hoid] at h
      have hmem : orbs.getD oid (0, 0, []) ∈ orbs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoid]
        exact List.getElem_mem hoid
      obtain ⟨hd', ha', hpath, hcyc⟩ := horbs _ hmem
      set o := orbs.getD oid (0, 0, [])
      set pend := pick o.2.1 o.2.2 o.2.2.length
      by_cases hpend : 0 < pend.1
      · rw [if_pos hpend] at h
        set pi := pick o.2.1 o.2.2 i
        set pj := pick o.2.1 o.2.2 j
        set g := d / o.1
        set k := (pi.1 + w) / pend.1
        by_cases hcond : (decide (0 < g) && (g * o.1 == d) && (g * pi.2.1 == a) &&
            (pi.1 + w == k * pend.1 + pj.1)) = true
        · rw [if_pos hcond] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          rcases hcond with ⟨⟨⟨hg, hgd⟩, hga⟩, hwidth⟩
          injection h with hEq
          have hz : g * pj.2.1 = z := congrArg Prod.fst hEq
          have hv : (k * pend.2.2 + pj.2.2 + pi.2.2) % 2 = v := congrArg Prod.snd hEq
          have harc := arc hpath i j k w v hd' ha' hcyc hwidth hv
          have hsc := scaleRun g hg harc
          rw [hgd, hga, hz] at hsc
          exact hsc
        · rw [if_neg hcond] at h; cases h
      · rw [if_neg hpend] at h; cases h
    · rw [if_neg hoid] at h; cases h

private def checkStep (orbs : List Orbit) (d w r : ℕ) (b : Bool) (c : ℕ) (ref : StepRef) :
    Option (ℕ × ℕ) :=
  match checkArc orbs d w (r + b.toNat) ref with
  | none => none
  | some (z, v) =>
    if decide (b.toNat ≤ z) && decide (c < 2 ^ 90) then
      let n := (z - b.toNat) * 2 ^ 90 + c
      some (n % d, (v + folded 7 (n / d)) % 2)
    else none

private theorem checkStep_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {d w r c s vt : ℕ} {b : Bool} {ref : StepRef}
    (h : checkStep orbs d w r b c ref = some (s, vt)) :
    ∃ z v t, run d (r + b.toNat) w = (z, v) ∧ b.toNat ≤ z ∧ c < 2 ^ 90 ∧
      state d ((z - b.toNat) * 2 ^ 90 + c) = (s, t) ∧ (v + t) % 2 = vt := by
  unfold checkStep at h
  cases harc : checkArc orbs d w (r + b.toNat) ref with
  | none => rw [harc] at h; cases h
  | some zv =>
    rcases zv with ⟨z, v⟩
    rw [harc] at h
    dsimp only at h
    by_cases hcond : (decide (b.toNat ≤ z) && decide (c < 2 ^ 90)) = true
    · rw [if_pos hcond] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection h with hEq
      have hs1 : ((z - b.toNat) * 2 ^ 90 + c) % d = s := congrArg Prod.fst hEq
      have hs2 : (v + folded 7 (((z - b.toNat) * 2 ^ 90 + c) / d)) % 2 = vt := congrArg Prod.snd hEq
      refine ⟨z, v, wt (((z - b.toNat) * 2 ^ 90 + c) / d) % 2,
        checkArc_sound horbs harc, hcond.1, hcond.2, Prod.ext hs1 rfl, ?_⟩
      rw [← folded_spec 7]
      exact hs2
    · rw [if_neg hcond] at h; cases h

private def checkSteps (orbs : List Orbit) (d w : ℕ) :
    List (Bool × ℕ) → List StepRef → Option (ℕ × ℕ)
  | [], [] => some (0, 0)
  | (b, c) :: xs, ref :: ws =>
    match checkSteps orbs d w xs ws with
    | none => none
    | some (r, p) =>
      match checkStep orbs d w r b c ref with
      | none => none
      | some (s, vt) => some (s, (p + vt) % 2)
  | _, _ => none

private theorem checkSteps_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {d w : ℕ} (hd : 0 < d) :
    ∀ {xs : List (Bool × ℕ)} {ws : List StepRef} {s p : ℕ},
      checkSteps orbs d w xs ws = some (s, p) → state d (word w xs) = (s, p)
  | [], [], s, p, h => by
    simp only [checkSteps, Option.some.injEq] at h
    rw [← h]
    simp [word, state, wt]
  | (b, c) :: xs, ref :: ws, s, p, h => by
    unfold checkSteps at h
    cases hrec : checkSteps orbs d w xs ws with
    | none => rw [hrec] at h; cases h
    | some rp =>
      rcases rp with ⟨r, p0⟩
      rw [hrec] at h
      dsimp only at h
      cases hst : checkStep orbs d w r b c ref with
      | none => rw [hst] at h; cases h
      | some svt =>
        rcases svt with ⟨s1, vt⟩
        rw [hst] at h
        dsimp only at h
        injection h with hEq
        have hs : s1 = s := congrArg Prod.fst hEq
        have hp : (p0 + vt) % 2 = p := congrArg Prod.snd hEq
        subst hs
        have hprev := checkSteps_sound horbs hd hrec
        obtain ⟨z, v, t, hbits, hbz, hc, hlast, hvt⟩ := checkStep_sound horbs hst
        have hrw := readWord hd hc hprev hbits hbz hlast
        rw [hrw, ← hp, ← hvt]
        congr 1
        omega
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h

private def twoPowMod (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % d
  | j + 1, w =>
    let x := twoPowMod d j (w / 2)
    (x * x * (if w % 2 = 0 then 1 else 2)) % d

private theorem twoPowMod_eq (d j w : ℕ) (hw : w < 2 ^ j) :
    twoPowMod d j w = 2 ^ w % d := by
  induction j generalizing w with
  | zero =>
    have : w = 0 := by simpa using hw
    subst w; rfl
  | succ j ih =>
    have hhalf : w / 2 < 2 ^ j := by rw [pow_succ] at hw; omega
    have hexp : 2 ^ w = 2 ^ (w / 2) * 2 ^ (w / 2) * (if w % 2 = 0 then 1 else 2) := by
      conv_lhs => rw [show w = w / 2 + w / 2 + w % 2 by omega, pow_add, pow_add]
      rcases (show w % 2 = 0 ∨ w % 2 = 1 by omega) with h | h <;> simp [h]
    change (twoPowMod d j (w / 2) * twoPowMod d j (w / 2) *
      (if w % 2 = 0 then 1 else 2)) % d = _
    rw [ih _ hhalf, hexp]
    exact ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)).mul (Nat.ModEq.refl _)

private def spec21 : List (Bool × ℕ) :=
  [(false, 0), (false, 2432902008176640000), (true, 1237940030532432238137524224), (false, 13803759753640703999), (true, 1237940026414449029748135424), (false, 8037811822645051775), (true, 1237940035685400756951517024), (false, 1206647803780373359), (true, 1237940038974046631737733584), (false, 63030812099294895), (true, 1237940039275237975033612774), (false, 1307535010540394), (true, 1237940039285244689716224694), (false, 11310276995380), (true, 1237940039285379518787939724), (false, 40171771629), (true, 1237940039285380273226843404), (false, 53327945), (true, 1237940039285380274897867374), (false, 20614), (true, 1237940039285380274899124014), (false, 0)]

private def spec22 : List (Bool × ℕ) :=
  [(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)]

private def spec23 : List (Bool × ℕ) :=
  [(false, 0), (false, 1124000727777607680000), (true, 1237935890808600939444404224), (false, 6756146673770930687999), (true, 1237933490600527571830426624), (false, 4280722865357147142911), (true, 1237938017598003364216382656), (false, 720308216440924653695), (true, 1237939839963402053832986864), (false, 43714229649594412831), (true, 1237940031577979173601763156), (false, 1103230881185949735), (true, 1237940039156373615080792929), (false, 12363045847086206), (true, 1237940039284409024438184311), (false, 62382416421940), (true, 1237940039285377018808020794), (false, 136717357941), (true, 1237940039285380270353077026), (false, 116896625), (true, 1237940039285380274896883909), (false, 30106), (true, 1237940039285380274899123971), (false, 0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma falling21 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    spec21.foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 21 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899124014) 20614) 1237940039285380274897867374) 53327945) 1237940039285380273226843404) 40171771629) 1237940039285379518787939724) 11310276995380) 1237940039285244689716224694) 1307535010540394) 1237940039275237975033612774) 63030812099294895) 1237940038974046631737733584) 1206647803780373359) 1237940035685400756951517024) 8037811822645051775) 1237940026414449029748135424) 13803759753640703999) 1237940030532432238137524224) 2432902008176640000) 0) := rfl
    _ = _ := by
      dsimp only [low, high]
      cases x with
      | zero => omega
      | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 1237940039285380274899124224) :
            y.succ * 1237940039285380274899124224 - j = y * 1237940039285380274899124224 + (1237940039285380274899124224 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 1237940039285380274899124224).descFactorial j = r)
            (hj : j ≤ 1237940039285380274899124224) :
            (y.succ * 1237940039285380274899124224).descFactorial (j+1) = (y * 1237940039285380274899124224 + (1237940039285380274899124224 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 1237940039285380274899124224).descFactorial 0 = 1 := rfl
        have f1 := lift 0 _ f0 (by decide)
        have f2 := lift 1 _ f1 (by decide)
        have f3 := lift 2 _ f2 (by decide)
        have f4 := lift 3 _ f3 (by decide)
        have f5 := lift 4 _ f4 (by decide)
        have f6 := lift 5 _ f5 (by decide)
        have f7 := lift 6 _ f6 (by decide)
        have f8 := lift 7 _ f7 (by decide)
        have f9 := lift 8 _ f8 (by decide)
        have f10 := lift 9 _ f9 (by decide)
        have f11 := lift 10 _ f10 (by decide)
        have f12 := lift 11 _ f11 (by decide)
        have f13 := lift 12 _ f12 (by decide)
        have f14 := lift 13 _ f13 (by decide)
        have f15 := lift 14 _ f14 (by decide)
        have f16 := lift 15 _ f15 (by decide)
        have f17 := lift 16 _ f16 (by decide)
        have f18 := lift 17 _ f17 (by decide)
        have f19 := lift 18 _ f18 (by decide)
        have f20 := lift 19 _ f19 (by decide)
        have f21 := lift 20 _ f20 (by decide)
        rw [f21]; simp only [Nat.succ_sub_one]; ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma falling22 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    spec22.foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 22 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899123993) 25024) 1237940039285380274897434459) 79721795) 1237940039285380272106956538) 75289668849) 1237940039285378675180735494) 27188611869880) 1237940039285007173899321693) 4154823851430524) 1237940039247779739812264479) 276019109275035345) 1237940037650399577652540768) 7744654310169576799) 1237940010345796877563676464) 83637381699544802975) 1237939857620400754202048128) 284093315901811468799) 1237939740653477411682740224) 186244810780170239999) 1237939988194438103189684224) 0) := rfl
    _ = _ := by
      dsimp only [low, high]
      cases x with
      | zero => omega
      | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 1237940039285380274899124224) :
            y.succ * 1237940039285380274899124224 - j = y * 1237940039285380274899124224 + (1237940039285380274899124224 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 1237940039285380274899124224).descFactorial j = r)
            (hj : j ≤ 1237940039285380274899124224) :
            (y.succ * 1237940039285380274899124224).descFactorial (j+1) = (y * 1237940039285380274899124224 + (1237940039285380274899124224 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 1237940039285380274899124224).descFactorial 0 = 1 := rfl
        have f1 := lift 0 _ f0 (by decide)
        have f2 := lift 1 _ f1 (by decide)
        have f3 := lift 2 _ f2 (by decide)
        have f4 := lift 3 _ f3 (by decide)
        have f5 := lift 4 _ f4 (by decide)
        have f6 := lift 5 _ f5 (by decide)
        have f7 := lift 6 _ f6 (by decide)
        have f8 := lift 7 _ f7 (by decide)
        have f9 := lift 8 _ f8 (by decide)
        have f10 := lift 9 _ f9 (by decide)
        have f11 := lift 10 _ f10 (by decide)
        have f12 := lift 11 _ f11 (by decide)
        have f13 := lift 12 _ f12 (by decide)
        have f14 := lift 13 _ f13 (by decide)
        have f15 := lift 14 _ f14 (by decide)
        have f16 := lift 15 _ f15 (by decide)
        have f17 := lift 16 _ f16 (by decide)
        have f18 := lift 17 _ f17 (by decide)
        have f19 := lift 18 _ f18 (by decide)
        have f20 := lift 19 _ f19 (by decide)
        have f21 := lift 20 _ f20 (by decide)
        have f22 := lift 21 _ f21 (by decide)
        rw [f22]; simp only [Nat.succ_sub_one]; ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma falling23 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    spec23.foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 23 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899123971) 30106) 1237940039285380274896883909) 116896625) 1237940039285380270353077026) 136717357941) 1237940039285377018808020794) 62382416421940) 1237940039284409024438184311) 12363045847086206) 1237940039156373615080792929) 1103230881185949735) 1237940031577979173601763156) 43714229649594412831) 1237939839963402053832986864) 720308216440924653695) 1237938017598003364216382656) 4280722865357147142911) 1237933490600527571830426624) 6756146673770930687999) 1237935890808600939444404224) 1124000727777607680000) 0) := rfl
    _ = _ := by
      dsimp only [low, high]
      cases x with
      | zero => omega
      | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 1237940039285380274899124224) :
            y.succ * 1237940039285380274899124224 - j = y * 1237940039285380274899124224 + (1237940039285380274899124224 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 1237940039285380274899124224).descFactorial j = r)
            (hj : j ≤ 1237940039285380274899124224) :
            (y.succ * 1237940039285380274899124224).descFactorial (j+1) = (y * 1237940039285380274899124224 + (1237940039285380274899124224 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 1237940039285380274899124224).descFactorial 0 = 1 := rfl
        have f1 := lift 0 _ f0 (by decide)
        have f2 := lift 1 _ f1 (by decide)
        have f3 := lift 2 _ f2 (by decide)
        have f4 := lift 3 _ f3 (by decide)
        have f5 := lift 4 _ f4 (by decide)
        have f6 := lift 5 _ f5 (by decide)
        have f7 := lift 6 _ f6 (by decide)
        have f8 := lift 7 _ f7 (by decide)
        have f9 := lift 8 _ f8 (by decide)
        have f10 := lift 9 _ f9 (by decide)
        have f11 := lift 10 _ f10 (by decide)
        have f12 := lift 11 _ f11 (by decide)
        have f13 := lift 12 _ f12 (by decide)
        have f14 := lift 13 _ f13 (by decide)
        have f15 := lift 14 _ f14 (by decide)
        have f16 := lift 15 _ f15 (by decide)
        have f17 := lift 16 _ f16 (by decide)
        have f18 := lift 17 _ f17 (by decide)
        have f19 := lift 18 _ f18 (by decide)
        have f20 := lift 19 _ f19 (by decide)
        have f21 := lift 20 _ f20 (by decide)
        have f22 := lift 21 _ f21 (by decide)
        have f23 := lift 22 _ f22 (by decide)
        rw [f23]; simp only [Nat.succ_sub_one]; ring

private lemma period21 : 2 ^ 321489000 ≡ 1 [MOD 194896477400625] := by
  change 2 ^ 321489000 % 194896477400625 = 1 % 194896477400625
  rw [← twoPowMod_eq _ 35 _ (by decide)]
  decide +kernel

private lemma period22 : 2 ^ 3536379000 ≡ 1 [MOD 2143861251406875] := by
  change 2 ^ 3536379000 % 2143861251406875 = 1 % 2143861251406875
  rw [← twoPowMod_eq _ 35 _ (by decide)]
  decide +kernel

private lemma period23 : 2 ^ 3536379000 ≡ 1 [MOD 49308808782358125] := by
  change 2 ^ 3536379000 % 49308808782358125 = 1 % 49308808782358125
  rw [← twoPowMod_eq _ 35 _ (by decide)]
  decide +kernel

private theorem expandCol21 (w : ℕ) : word w spec21 = (2 ^ (w + 90)).descFactorial 21 := by
  rw [pow_add]
  exact falling21 (2 ^ w) (2 ^ 90) (by positivity) (by decide)

private def checkRow21 (orbs : List Orbit) (w : ℕ) (ws : List StepRef) : Bool :=
  match checkSteps orbs 194896477400625 w spec21 ws with
  | some (_, 0) => true
  | _ => false

private theorem checkRow21_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {w : ℕ} {ws : List StepRef} (h : checkRow21 orbs w ws = true) :
    (Nat.digits 2 ((2 ^ (w + 90)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  unfold checkRow21 at h
  cases hcs : checkSteps orbs 194896477400625 w spec21 ws with
  | none => rw [hcs] at h; cases h
  | some sp =>
    rcases sp with ⟨s, p⟩
    rw [hcs] at h
    cases p with
    | zero =>
      have hst := checkSteps_sound horbs (by decide : 0 < 194896477400625) hcs
      have hpar : wt (word w spec21 / 194896477400625) % 2 = 0 := congrArg Prod.snd hst
      rw [expandCol21] at hpar
      exact hpar
    | succ _ => cases h

private lemma valid_cons {o : Orbit} {os : List Orbit}
    (ho : OrbitValid o) (hos : ∀ x ∈ os, OrbitValid x) : ∀ x ∈ o :: os, OrbitValid x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact ho
  · exact hos x hx'

private theorem expandCol22 (w : ℕ) : word w spec22 = (2 ^ (w + 90)).descFactorial 22 := by
  rw [pow_add]; exact falling22 (2 ^ w) (2 ^ 90) (by positivity) (by decide)

private def checkRow22 (orbs : List Orbit) (w : ℕ) (ws : List StepRef) : Bool :=
  match checkSteps orbs 2143861251406875 w spec22 ws with | some (_, 0) => true | _ => false

private theorem checkRow22_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {w : ℕ} {ws : List StepRef} (h : checkRow22 orbs w ws = true) :
    (Nat.digits 2 ((2 ^ (w + 90)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
  unfold checkRow22 at h
  cases hcs : checkSteps orbs 2143861251406875 w spec22 ws with
  | none => rw [hcs] at h; cases h
  | some sp => rcases sp with ⟨s, p⟩; rw [hcs] at h; cases p with
    | zero => have hst := checkSteps_sound horbs (by decide : 0 < 2143861251406875) hcs;
              have hpar : wt (word w spec22 / 2143861251406875) % 2 = 0 := congrArg Prod.snd hst;
              rw [expandCol22] at hpar; exact hpar
    | succ _ => cases h

private lemma lift22 (t : ℕ) (ht : t % 90 = 8)
    (hc : (Nat.digits 2 ((2 ^ (30618000 * (t / 90 % 231) + 3016985)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (340200 * t + 295385)).choose 22) = true := by
  apply (periodic_column (t := 90) (l := 3536379000) (d := 2143861251406875) (z := 19)
    (ds := spec22) (by omega) (by decide) period22 (by decide)
    (fun e => by rw [pow_add]; exact falling22 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (340200 * t + 295385 - 90) % (3536379000 + 3536379000) + 90 = 30618000 * (t / 90 % 231) + 3016985 by omega]
  exact hc

private lemma lift23 (t : ℕ) (ht : t % 90 = 8)
    (hc : (Nat.digits 2 ((2 ^ (30618000 * (t / 90 % 231) + 3016985)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (340200 * t + 295385)).choose 23) = true := by
  apply (periodic_column (t := 90) (l := 3536379000) (d := 49308808782358125) (z := 19)
    (ds := spec23) (by omega) (by decide) period23 (by decide)
    (fun e => by rw [pow_add]; exact falling23 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (340200 * t + 295385 - 90) % (3536379000 + 3536379000) + 90 = 30618000 * (t / 90 % 231) + 3016985 by omega]
  exact hc

private def checkRows22 (orbs : List Orbit) : List ℕ → List (List StepRef) → Bool
  | [], [] => true
  | r :: rs, ws :: wss => checkRow22 orbs (30618000 * r + 3016985 - 90) ws && checkRows22 orbs rs wss
  | _, _ => false

private theorem checkRows22_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)}, checkRows22 orbs rs wss = true →
      ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (30618000 * r + 3016985)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0
  | [], [], _, _, hr => by cases hr
  | r0 :: rs, ws :: wss, h, r, hr => by
    simp only [checkRows22, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have h1 := checkRow22_sound horbs h.1
      rwa [show 30618000 * r + 3016985 - 90 + 90 = 30618000 * r + 3016985 by omega] at h1
    · exact checkRows22_sound horbs h.2 r hr'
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
private def orb2 : Orbit := (10082827755, 3923406551, [
  (455,3307674493,0), (7560,4840027256,1), (8015,2391053788,0), (15120,5756647961,0), (15575,1474433083,1), (22680,6673268666,0), 
  (23135,557812378,1), (30240,7589889371,1), (30695,9724019428,0), (37800,8506510076,0), (38255,8807398723,0), (45360,9423130781,0), 
  (45815,7890778018,0), (52920,256923731,1), (53375,6974157313,1), (60480,1173544436,1), (60935,6057536608,0), (68040,2090165141,0), 
  (68495,5140915903,0), (75600,3006785846,0), (76055,4224295198,1), (83160,3923406551,0)
])
private lemma orb2_ok : OrbitValid orb2 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (1058696914275, 623396941784, [
  (45360,348410730284,1), (90720,73424518784,1), (113400,994628327309,1), (136535,708409851412,1), (181440,582149010059,0), (204120,444655904309,1), 
  (294840,953380395584,1), (295295,612164677387,1), (317520,815887289834,0), (340200,678394184084,1), (362880,540901078334,0), (408240,265914866834,0), 
  (430920,128421761084,1), (454055,515919503362,1), (476280,912132463859,0), (498960,774639358109,0), (521640,637146252359,1), (567000,362160040859,1), 
  (589680,224666935109,1), (612360,87173829359,1), (612815,419674329337,0), (657720,870884532134,1), (680400,733391426384,1), (725760,458405214884,1), 
  (771575,323429155312,0), (839160,829636600409,1), (884520,554650388909,0), (930335,227183981287,1), (952560,142171071659,1), (975240,4677965909,1), 
  (997920,925881774434,1), (1065960,513402457184,0), (1088640,375909351434,0), (1089095,130938807262,1), (1111320,238416245684,1), (1156680,1022126948459,0), 
  (1247400,472154525459,0), (1247855,34693633237,1), (1270080,334661419709,1), (1292760,197168313959,1), (1383480,705892805234,1), (1406615,997145373487,0), 
  (1451520,293413487984,0), (1474200,155920382234,0), (1542240,802137979259,1), (1564920,664644873509,0), (1565375,900900199462,1), (1587600,527151767759,1), 
  (1610280,389658662009,1), (1701000,898383153284,1), (1723680,760890047534,1), (1724135,804655025437,0), (1746360,623396941784,1)
])
private lemma orb3_ok : OrbitValid orb3 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (1077858849375, 57587687074, [
  (465395,596156954432,1), (3016895,946111126307,1), (5103000,281558357074,1), (5568395,218206448807,0), (7654500,393543692074,1), (8119895,568160620682,0), 
  (12757500,617514362074,1), (13222895,190210115057,1), (15309000,729499697074,0), (15774395,540164286932,1), (17860500,841485032074,1), (18325895,890118458807,0), 
  (22963500,1065455702074,0), (23428895,512167953182,1), (25515000,99582187699,1), (30618000,323552857699,0), (35721000,547523527699,0), (36186395,106221113807,0), 
  (38737895,456175285682,1), (40824000,771494197699,0), (43840895,78224780057,1), (48478500,29591353324,0), (48943895,778133123807,1), (51030000,141576688324,1), 
  (51495395,50228446307,1), (53581500,253562023324,0), (56133000,365547358324,1), (61236000,589518028324,1), (61701395,372186284432,1), (66804395,1072094628182,0), 
  (68890500,925474033324,0), (69355895,344189950682,1), (71442000,1037459368324,1), (71907395,694144122557,1), (73993500,71585853949,1), (74458895,1044098294432,1), 
  (77010395,316193616932,1), (79561895,666147788807,0), (84199500,519527193949,1), (86751000,631512528949,1), (89302500,743497863949,1), (89767895,988105626932,1), 
  (91854000,855483198949,1), (94405500,967468533949,0), (94870895,610155121307,1), (97422395,960109293182,0), (102060000,225565689574,1), (105076895,932112959432,0), 
  (107628395,204208281932,0), (109714500,561521694574,0), (110179895,554162453807,0), (114817500,785492364574,0), (115282895,176211948182,1), (119920500,1009463034574,1), 
  (120385895,876120291932,1), (122937395,148215614432,1), (125488895,498169786307,1), (128040395,848123958182,1), (130126500,379545525199,0), (130591895,120219280682,1), 
  (133143395,470173452557,0), (137781000,715501530199,1), (138246395,92222946932,1), (140332500,827486865199,1), (140797895,442177118807,0), (143349395,792131290682,0), 
  (145435500,1051457535199,0), (150538500,197569355824,0), (155641500,421540025824,0), (156106895,386184451307,1), (158193000,533525360824,0), (158658395,736138623182,1), 
  (160744500,645510695824,0), (161209895,8233945682,1), (165847500,869481365824,1), (173967395,680145955682,0), (176053500,239563856449,0), (181156500,463534526449,0), 
  (183708000,575519861449,0), (184173395,1002103793807,0), (186724895,274199116307,1), (191362500,911475866449,0), (193914000,1023461201449,0), (196465500,57587687074,1)
])
private lemma orb4_ok : OrbitValid orb4 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1077858849375, 612447977333, [
  (3016895,76330310194,1), (8505000,883079203583,0), (13222895,552267983944,0), (15309000,668440644833,1), (16624895,351627592069,0), (17860500,318486472958,0), 
  (19561500,803756257958,1), (20026895,150987200194,0), (21262500,211167193583,1), (26365500,589117699208,0), (28066500,1074387484208,0), (30232895,626924873944,0), 
  (33169500,374479140458,0), (33634895,426284482069,1), (34485395,645589096444,0), (37422000,509794753583,0), (37887395,444948704569,1), (42139895,463612927069,1), 
  (45927000,780425979833,0), (48093395,920886378319,1), (51030000,80517636083,1), (51495395,720245986444,1), (53581500,808422313583,1), (55282500,215833249208,0), 
  (56983500,701103034208,0), (62086500,1194690458,0), (69355895,1014207490819,1), (71442000,514460809208,0), (73143000,999730594208,0), (73608395,1032871713319,1), 
  (74458895,174317478319,0), (74844000,407141529833,0), (77860895,1051535935819,1), (78246000,299822250458,0), (79947000,785092035458,1), (80412395,631590929569,1), 
  (83814395,430950537694,0), (86751000,570453476708,0), (87216395,230310145819,0), (89302500,220499304833,0), (91468895,248974368319,0), (92319395,468278982694,0), 
  (96106500,5860746083,1), (97807500,491130531083,0), (98272895,925552433944,1), (99508500,976400316083,0), (101674895,724912042069,0), (102525395,944216656444,0), 
  (102910500,869081036708,0), (105927395,743576264569,0), (108864000,411807585458,1), (110565000,897077370458,1), (113967000,789758091083,1), (115668000,197169026708,0), 
  (116133395,141655088944,0), (120385895,160319311444,0), (123787895,1037537768944,0), (128040395,1056201991444,1), (128425500,603115866083,1), (131827500,495796586708,1), 
  (135229500,388477307333,1), (137395895,234976201444,0), (138246395,454280815819,0), (140332500,766427812958,0), (142884000,416473641083,0), (144585000,901743426083,1), 
  (145900895,272304646444,0), (151389000,687104867333,0), (151854395,729578097694,0), (156106895,748242320194,1), (158193000,472466308583,1), (158658395,328297313944,1), 
  (159508895,547601928319,1), (160744500,122512136708,1), (162910895,346961536444,1), (163761395,566266150819,0), (167548500,985732427333,0), (169714895,1023539602069,1), 
  (170950500,878413147958,0), (173116895,822899210194,0), (176518895,622258818319,0), (177369395,841563432694,1), (180306000,313820417333,1), (181621895,860227655194,0), 
  (188811000,584451643583,1), (190977395,39001865194,0), (191827895,258306479569,1), (192213000,477132364208,1), (193914000,962402149208,0), (194379395,916220322694,0), 
  (195229895,57666087694,0), (196465500,612447977333,0)
])
private lemma orb5_ok : OrbitValid orb5 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 987900543559, [
  (6418895,488504092037,1), (6804000,1048559266684,1), (7654500,651944538559,0), (13222895,273865533287,0), (15774395,1001770210787,0), (16159500,997232654809,1), 
  (18711000,885247319809,0), (22578395,787131652037,1), (22963500,1057891377934,0), (24664500,264661921684,1), (25515000,945906042934,1), (25980395,679812372662,1), 
  (31468500,325320644809,1), (35335895,115219642037,0), (35721000,497964702934,1), (42525000,558623426059,0), (43375500,162008697934,1), (43840895,385850868287,0), 
  (47242895,278531588912,0), (48943895,763801373912,1), (51495395,413847202037,1), (60000395,684478428287,1), (60385500,852584930434,0), (66804395,469839869537,0), 
  (69355895,119885697662,0), (69741000,801258318559,1), (71056895,605155482662,1), (71442000,8028862309,1), (72757895,12566418287,0), (77860895,390516923912,1), 
  (79096500,749931706684,0), (79561895,875786708912,0), (80797500,1034561099809,1), (84664895,175878365162,0), (88917395,311193978287,0), (94405500,78019696684,1), 
  (96957000,1043893211059,1), (97422395,581825204537,0), (98658000,250663754809,1), (102525395,959775710162,1), (102910500,423307812934,1), (105076895,609821538287,1), 
  (105462000,311322477934,1), (106777895,17232473912,1), (107163000,595951871059,1), (108478895,502502258912,1), (112266000,371981201059,1), (113581895,880452764537,0), 
  (114817500,259995866059,1), (116518500,544625259184,0), (120771000,717269317309,1), (122937395,315860033912,0), (123322500,605283982309,1), (124638395,801129818912,0), 
  (125023500,889913375434,0), (126339395,208540754537,1), (129741395,101221475162,0), (131442395,586491260162,1), (138246395,371852701412,0), (140797895,21898529537,0), 
  (141183000,899245486684,0), (142884000,106016030434,0), (147601895,885118820162,1), (147987000,959904209809,0), (149302895,292529755787,1), (149688000,166674753559,0), 
  (151003895,777799540787,1), (154405895,670480261412,1), (160359395,213206810162,1), (161595000,3362806684,0), (162060395,698476595162,1), (165462395,591157315787,0), 
  (165847500,176006864809,0), (167163395,1076427100787,1), (167548500,460636257934,1), (168399000,64021529809,1), (170100000,348650922934,0), (174352500,521294981059,1), 
  (176904000,409309646059,0), (178605000,693939039184,1), (179920895,404515090787,0), (183322895,297195811412,1), (183708000,469968369184,0), (185409000,754597762309,1), 
  (186724895,189876532037,0), (187960500,642612427309,1), (191827895,567827037662,1), (192213000,815256485434,1), (194379395,217872865787,0), (194764500,703271150434,1), 
  (196080395,703142650787,0), (196465500,987900543559,0)
])
private lemma orb6_ok : OrbitValid orb6 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (3233576548125, 1894330926286, [
  (13222895,971167010048,0), (17860500,620497740661,0), (23428895,313253166923,0), (28531895,1601084519423,0), (35721000,2580241103161,0), (53581500,1306407917536,1), 
  (56598395,2217003861923,0), (61701395,271258666298,0), (71442000,32574731911,0), (82113395,2189007528173,0), (89302500,1992318094411,1), (94870895,2175009361298,0), 
  (107163000,718484908786,0), (110179895,2804926870673,0), (115282895,859181675048,0), (120385895,2147013027548,0), (125023500,2678228271286,0), (130591895,1489099184423,1), 
  (135694895,2776930536923,0), (140797895,831185341298,0), (142884000,1404395085661,1), (148452395,2762932370048,1), (163761395,159273331298,0), (168864395,1447104683798,0), 
  (178605000,2090305262536,0), (196465500,816472076911,1), (222445895,2035027692548,1), (227548895,89282496923,0), (232186500,1502382253786,1), (242857895,719200006298,0), 
  (247960895,2007031358798,0), (250047000,228549068161,1), (281130395,677205505673,1), (285768000,914459245036,0), (291336395,19291662548,0), (296439395,1307123015048,0), 
  (301542395,2594954367548,1), (303628500,2874202607536,0), (309196895,1293124848173,1), (321489000,1600369421911,0), (324505895,1923042357548,0), (329608895,3210873710048,0), 
  (344917895,607214671298,1), (357210000,2286279598786,1), (362778395,1881047856923,0), (375070500,1012446413161,1), (378087395,2510965366298,1), (392931000,2972189775661,0), 
  (398499395,1195137680048,0), (408705395,537223836923,1), (410791500,1698356590036,1), (416359895,2468970865673,1), (428652000,424523404411,0), (436771895,1153143179423,1), 
  (446512500,2384266766911,1), (457183895,3070892041298,0), (462286895,1125146845673,1), (464373000,1110433581286,0), (469941395,3056893874423,0), (482233500,3070176943786,1), 
  (485250395,453234835673,0), (490353395,1741066188173,1), (495456395,3028897540673,0), (510765395,425238501923,1), (515868395,1713069854423,1), (517954500,522510572536,0), 
  (528625895,1699071687548,1), (535815000,2482253935036,1), (553675500,1208420749411,0), (569449895,2300992863173,0), (571536000,3168164111911,0), (577104395,999163343798,1), 
  (582207395,2286994696298,0), (589396500,1894330926286,0)
])
private lemma orb7_ok : OrbitValid orb7 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 2653387273189, [
  (5103000,2709379940689,0), (10206000,2765372608189,0), (15774395,3219997041752,1), (25515000,2933350610689,0), (33634895,3024022705502,1), (45927000,3157321280689,1), 
  (51495395,2828048369252,1), (53581500,7733733814,1), (58684500,63726401314,0), (69355895,2632074033002,0), (79096500,287697071314,0), (84199500,343689738814,1), 
  (87216395,2436099696752,1), (99508500,511667741314,0), (105076895,2240125360502,1), (112266000,651649410064,0), (122937395,2044151024252,0), (127575000,819627412564,1), 
  (132678000,875620080064,1), (137781000,931612747564,0), (140797895,1848176688002,0), (158658395,1652202351752,1), (160744500,1183579751314,0), (170950500,1295565086314,1), 
  (176518895,1456228015502,0), (181156500,1407550421314,0), (194379395,1260253679252,0), (206671500,1687513758814,1), (212239895,1064279343002,1), (214326000,1771502760064,1), 
  (224532000,1883488095064,0), (230100395,868305006752,1), (234738000,1995473430064,1), (239841000,2051466097564,0), (247960895,672330670502,0), (260253000,2275436767564,1), 
  (265821395,476356334252,1), (267907500,2359425768814,0), (283681895,280381998002,0), (301542395,84407661752,1), (308731500,2807367108814,0), (313834500,2863359776314,0), 
  (319402895,3122009873627,0), (337263395,2926035537377,0), (352107000,49728234439,1), (355123895,2730061201127,1), (372984395,2534086864877,0), (375070500,301695238189,1), 
  (380173500,357687905689,0), (400585500,581658575689,0), (420997500,805629245689,0), (426565895,1946163856127,0), (433755000,945610914439,0), (438858000,1001603581939,1), 
  (444426395,1750189519877,1), (454167000,1169581584439,0), (459270000,1225574251939,0), (469476000,1337559586939,1), (480147395,1358240847377,0), (482233500,1477541255689,0), 
  (487336500,1533533923189,1), (498007895,1162266511127,1), (502645500,1701511925689,1), (507748500,1757504593189,1), (512851500,1813497260689,1), (533728895,770317838627,1), 
  (540918000,2121456931939,0), (546021000,2177449599439,1), (556227000,2289434934439,1), (566433000,2401420269439,1), (569449895,378369166127,0), (581742000,2569398271939,0), 
  (587310395,182394829877,1), (589396500,2653387273189,1)
])
private lemma orb8_ok : OrbitValid orb8 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (14012165041875, 11330213431934, [
  (2551500,7872666213809,1), (8119895,6602324988412,0), (8970395,7087594773412,1), (11056500,1018230500684,1), (14458500,1078889223809,0), (15774395,10969753053412,1), 
  (16159500,8115301106309,0), (17475395,11940292623412,1), (20412000,11694165770684,0), (22113000,4718412611309,0), (24279395,1810285861537,0), (26830895,3266095216537,0), 
  (27216000,11815483216934,1), (28531895,4236634786537,1), (32784395,6662983711537,0), (34020000,11936800663184,1), (35721000,4961047503809,0), (38272500,1503500285684,1), 
  (43375500,8600570891309,0), (43840895,12971490916537,1), (44691395,13456760701537,1), (51495395,3326753939662,1), (51880500,1746135178184,0), (55747895,5753102864662,0), 
  (56133000,5324999842559,0), (64252895,10605800714662,0), (64638000,12482729171309,0), (69355895,13517419424662,0), (71056895,475793952787,1), (77860895,4357952232787,0), 
  (79096500,2231404963184,0), (79561895,5328491802787,1), (80797500,9267816845684,0), (85900500,2352722409434,1), (87216395,9695919867787,1), (91468895,12122268792787,1), 
  (91854000,12967998956309,1), (93555000,5992245796934,0), (95721395,536452675912,0), (97422395,1506992245912,1), (98272895,1992262030912,1), (98658000,13089316402559,0), 
  (100359000,6113563243184,1), (104226395,5389150525912,1), (105076895,5874420310912,0), (105462000,13210633848809,1), (106777895,6844959880912,1), (107163000,6234880689434,0), 
  (109329395,8300769235912,1), (114817500,9874404076934,0), (115282895,11697657730912,0), (116133395,12182927515912,1), (116518500,2898650917559,1), (121621500,9995721523184,0), 
  (122937395,2052920754037,1), (123322500,3019968363809,0), (125023500,10056380246309,0), (127575000,6598833028184,0), (131442395,6905618604037,0), (132678000,13695903633809,1), 
  (133143395,7876158174037,1), (133993895,8361427959037,0), (134379000,6720150474434,0), (135694895,9331967529037,1), (140797895,12243586239037,1), (141183000,6841467920684,1), 
  (142498895,13214125809037,0), (142884000,13877879803184,1), (145050395,657770122162,0), (150538500,3505238148809,0), (151003895,4054658617162,0), (151854395,4539928402162,0), 
  (152239500,10541650031309,0), (153555395,5510467972162,1), (153940500,3565896871934,1), (157342500,3626555595059,1), (159043500,10662967477559,0), (160359395,9392626252162,1), 
  (160744500,3687214318184,1), (168399000,7326737705684,1), (171415895,1688968415287,1), (175203000,7448055151934,0), (178219895,5571126695287,1), (178605000,7508713875059,0), 
  (180771395,7026936050287,1), (181156500,4051166656934,0), (185023895,9453284975287,1), (187960500,4172484103184,1), (189276395,11879633900287,0), (189661500,11208895985684,0), 
  (196080395,1749627138412,1), (196465500,11330213431934,1)
])
private lemma orb9_ok : OrbitValid orb9 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (14012165041875, 9713388167878, [
  (2551500,9167459659753,0), (5568395,3763962588629,0), (7269395,10800374471129,1), (8970395,3824621311754,0), (9355500,3040928624128,1), (12372395,3885280034879,1), 
  (14073395,10921691917379,0), (15774395,3945938758004,1), (17010000,1403143099753,1), (21262500,9834705614128,1), (23428895,7585462145504,1), (24664500,13777522617253,1), 
  (30232895,7706779591754,1), (30618000,3162246070378,1), (31468500,7650991581628,1), (33634895,7767438314879,0), (34870500,11593808584753,1), (35721000,2070389054128,0), 
  (36186395,4309891096754,1), (39123000,6013206057253,1), (42525000,9956023060378,0), (42990395,4431208543004,0), (44691395,11467620425504,1), (51495395,11588937871754,1), 
  (52731000,7772309027878,0), (54046895,8131390653629,0), (56133000,11715126031003,1), (60385500,6134523503503,1), (62551895,1276954940504,1), (65953895,1337613663629,1), 
  (66339000,9531411998503,1), (67189500,7992467878,0), (67654895,8374025546129,1), (71907395,11952890210504,0), (73608395,4977137051129,0), (73993500,7893626474128,0), 
  (74844000,12382371985378,0), (78711395,12074207656754,1), (84199500,5709912441628,0), (85515395,12195525103004,0), (87216395,5219771943629,1), (89302500,4618055425378,1), 
  (89767895,1762224725504,1), (91854000,4072126917253,0), (92704500,8560872428503,1), (94870895,8859295331129,1), (102060000,1888412884753,1), (103375895,2004859618004,1), 
  (106312500,10319975399128,1), (107163000,796555868503,1), (107628395,5583724282379,0), (110565000,4739372871628,1), (113967000,8682189874753,0), (116133395,12741453611129,1), 
  (119920500,12079078369753,0), (124173000,6498475842253,0), (125023500,10987221353503,0), (130591895,2490129403004,1), (132292895,9526541285504,0), (137395895,2611446849254,1), 
  (138631500,12746324324128,1), (142884000,7165721796628,1), (143349395,13226723396129,1), (145050395,6250970236754,1), (145435500,6619793288503,1), (146286000,11108538799753,0), 
  (149688000,1039190761003,1), (150153395,13348040842379,1), (151854395,6372287683004,1), (156492000,8924824767253,0), (156957395,13469358288629,1), (158658395,6493605129254,0), 
  (159894000,12867641770378,0), (164146500,7287039242878,0), (166312895,10133128516754,1), (168013895,3157375357379,1), (173116895,10254445963004,1), (173502000,614579699128,1), 
  (174817895,3278692803629,0), (176518895,10315104686129,1), (178605000,13534887724753,1), (179070395,6857557468004,1), (181156500,12988959216628,0), (184173395,13954628073629,0), 
  (185874395,6978874914254,0), (187960500,6862428181003,0), (191362500,10805245184128,1), (192213000,1281825653503,1), (192678395,7100192360504,0), (194379395,124439201129,0), 
  (195615000,5224642656628,0), (196465500,9713388167878,0)
])
private lemma orb10_ok : OrbitValid orb10 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (25221897075375, 2712202268098, [
  (7609595,7493121745589,0), (18370800,22038071455723,1), (19856795,16227977875589,1), (22918595,18411691908089,1), (22963500,7953115946098,1), (24494400,3258130776223,1), 
  (29087100,14395072341973,0), (36696695,3016507978964,0), (50519700,24330971189848,0), (56643300,5551030510348,0), (59660195,19394363222714,0), (62721995,21578077255214,1), 
  (62766900,11992986906223,0), (64297800,7298001736348,0), (84199500,21928885754098,0), (87216395,13825892439839,1), (91809095,17101463488589,1), (96446700,9590901470473,1), 
  (104056295,614422543214,0), (107118095,2798136575714,1), (113241695,7165564640714,0), (119365295,11532992705714,0), (119410200,14831815148473,0), (120941100,10136829978598,0), 
  (123957995,14808563754464,0), (127064700,16578786374473,0), (139266995,505236841589,1), (145390595,4872664906589,0), (146966400,5987773316848,1), (151514195,9240092971589,1), 
  (151559100,17124714882598,1), (153090000,12429729712723,1), (165292295,19066806117839,0), (168354095,21250520150339,1), (171415895,23434234182839,0), (180601295,4763479204964,0), 
  (186769800,10027644276973,1), (188255795,10222764286214,0), (189831600,637673937223,1), (191362500,21164585842723,0), (192893400,16469600672848,0), (197441195,16773906383714,1), 
  (200502995,18957620416214,1), (211264200,10573572785098,1), (212750195,2470579470839,1), (215811995,4654293503339,0), (215856900,21710514350848,0), (220404695,7929864552089,0), 
  (221980500,2930573671348,1), (225042300,18762500406973,0), (232651895,16664720682089,0), (241837295,23215862779589,0), (243413100,12866472519223,1), (244899095,177679736714,1), 
  (247960895,2361393769214,0), (248005800,24003414084973,0), (249536700,19308428915098,1), (251067600,14613443745223,1), (252553595,5636964817964,0), (255660300,528488235598,0), 
  (257191200,21055400141098,0), (261738995,12188106915464,0), (267862595,16555534980464,1), (273986195,20922963045464,1), (275562000,15159372253348,0), (277047995,23106677077964,1), 
  (277092900,10464387083473,0), (283216500,16906343479348,0), (286278300,7516373139598,1), (287809200,2821387969723,0), (293887895,9895207181339,1), (296949695,12078921213839,0), 
  (300011495,14262635246339,1), (307710900,17452271987473,1), (309196895,20813777343839,1), (312258695,22997491376339,0), (312303600,3367316477848,0), (313834500,23894228383348,0), 
  (315365400,19199243213473,1), (318427200,9809272873723,0), (319913195,3234879382214,1), (319958100,5114287703848,0), (321489000,419302533973,0), (326036795,7602307447214,0), 
  (329098595,9786021479714,1), (338283995,16337163577214,1), (341345795,18520877609714,1), (345983400,965231042098,0), (347514300,21492142947598,0), (349000295,23980162690964,1), 
  (352107000,7407187437973,0), (353637900,2712202268098,1)
])
private lemma orb11_ok : OrbitValid orb11 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (42036495125625, 19849340988128, [
  (10671395,21837756255004,0), (15309000,41686481313128,0), (30618000,21487126512503,0), (38272500,32405696675003,1), (45927000,1287771711878,0), (48943895,3276186978754,0), 
  (56598395,16378471173754,0), (64252895,29480755368754,0), (76545000,2925557236253,0), (87216395,26751112828129,1), (102525395,10919186092504,1), (107163000,4563342760628,0), 
  (122472000,26400483085628,1), (125488895,8189543551879,1), (140797895,34394111941879,1), (145435500,17119698447503,0), (160744500,38956838772503,1), (171415895,2730258470629,0), 
  (183708000,29676054134378,0), (191362500,40594624296878,1), (199017000,9476699333753,1), (202033895,13102900125004,1), (209688395,26205184320004,1), (217342895,39307468515004,0), 
  (232651895,23475541779379,1), (237289500,22033055020628,0), (247960895,7643615043754,0), (252598500,1833700220003,0), (255615395,20745899238754,1), (263269895,33848183433754,1), 
  (270924395,4913972503129,1), (278578895,18016256698129,1), (283216500,3471485744378,1), (290871000,14390055906878,0), (298525500,25308626069378,1), (301542395,15286614157504,1), 
  (306180000,36227196231878,0), (309196895,28388898352504,1), (316851395,41491182547504,1), (321489000,16027841431253,1), (332160395,25659255811879,0), (336798000,37864981756253,0), 
  (339814895,38761540006879,0), (344452500,6747056793128,0), (352107000,17665626955628,1), (362778395,36031897466254,1), (367416000,39502767280628,1), (375070500,8384842317503,0), 
  (378087395,20199970730629,0), (385741895,33302254925629,0), (393396395,4368043995004,0), (398034000,41140552805003,1), (405688500,10022627841878,1), (408705395,30572612385004,1), 
  (413343000,20941198004378,1), (424014395,14740685649379,0), (428652000,741843203753,1), (431668895,27842969844379,0), (439323395,40945254039379,0), (443961000,22578983528753,1), 
  (451615500,33497553691253,0), (459270000,2379628728128,0), (462286895,38215611498754,0), (469941395,9281400568129,1), (474579000,24216769053128,1), (485250395,35485968958129,1), 
  (492904895,6551758027504,1), (497542500,14935984415003,1), (500559395,19654042222504,0), (505197000,25854554577503,1), (515868395,3822115486879,0), (520506000,5655199776878,0), 
  (528160500,16573769939378,0), (531177395,30026683876879,0), (535815000,27492340101878,0), (538831895,1092472946254,0), (546486395,14194757141254,0), (554140895,27297041336254,1), 
  (558778500,18211555463753,0), (566433000,29130125626253,0), (574087500,40048695788753,0), (581742000,8930770825628,0), (584758895,37669682990629,0), (589396500,19849340988128,1)
])
private lemma orb12_ok : OrbitValid orb12 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (54970801318125, 54402216983431, [
  (13222895,19684557753533,1), (33634895,39198002377283,0), (38737895,16590962874158,0), (56133000,51784559777806,0), (59149895,36104407497908,1), (76545000,859228686556,1), 
  (99973895,20160495427283,1), (107163000,34412834685931,0), (112266000,49166902572181,0), (117369000,8950169140306,1), (125488895,17066900547908,1), (140797895,4216583356658,1), 
  (145900895,36580345171658,0), (163296000,31795177480306,0), (171415895,33486750292283,0), (173502000,6332511934681,1), (191827895,53000194916033,0), (207136895,40149877724783,1), 
  (214326000,14423452388431,0), (227548895,4692521030408,1), (232651895,37056282845408,1), (247960895,24205965654158,0), (270459000,11805795182806,1), (273475895,21112370774783,0), 
  (278578895,53476132589783,0), (290871000,15851265409681,1), (321489000,49404871409056,0), (326592000,9188137977181,0), (334711895,24681903327908,0), (336798000,38696273749681,1), 
  (339814895,2074863824783,1), (355123895,44195347951658,1), (377622000,46787214203431,1), (380638895,41101753072283,0), (387828000,21324548657806,0), (421462895,25157841001658,0), 
  (428652000,29415489111556,0), (438858000,3952823565931,1), (443961000,18706891452181,1), (446977895,22064246122283,0), (449064000,33460959338431,0), (505197000,30843302132806,1), 
  (528625895,45147223299158,0), (535815000,9426106814056,0), (546021000,38934242586556,1), (549037895,9689866604783,0), (551124000,53688310472806,0), (569449895,29203311228533,0), 
  (574552895,6596271725408,0), (602154000,36316585380931,1), (612360000,10853919835306,1), (635788895,10165804278533,0), (656200895,29679248902283,0), (658287000,33698928175306,1), 
  (676612895,49192693526033,0), (681715895,26585654022908,0), (699111000,41789868629056,0), (702127895,46099098646658,0), (707230895,23492059143533,1), (709317000,16327203083431,0), 
  (719523000,45835338855931,0), (755244000,39172211423431,1), (760347000,53926279309681,1), (783775895,14211274505408,0), (788878895,46575036320408,0), (806274000,21800486331556,0), 
  (814393895,43481441441033,1), (816480000,51308622104056,1), (826686000,25845956558431,1), (870526895,14687212179158,0), (872613000,48690964898431,1), (877716000,8474231466556,0), 
  (896041895,11593617299783,0), (913437000,1811104034056,0), (921556895,8500022420408,0), (923643000,31319239806556,1), (933849000,5856574260931,1), (964467000,39410180260306,0), 
  (969570000,54164248146556,0), (977689895,34676594476658,1), (982792895,12069554973533,1), (1003204895,31582999597283,0), (1028719895,28489404717908,1), (1030806000,11329857509056,1), 
  (1076733000,34174865849056,0), (1081836000,48928933735306,0), (1086939000,8712200303431,1), (1089955895,32058937271033,0), (1130779895,16115025200408,1), (1135882895,48478787015408,0), 
  (1156294895,13021430321033,1), (1178793000,54402216983431,1)
])
private lemma orb13_ok : OrbitValid orb13 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (79402268570625, 61952971578214, [
  (1701000,52672186940089,1), (3016895,33183156190952,0), (3402000,43391402301964,1), (4717895,53807122053452,1), (8119895,15652785207827,0), (8505000,15549048387589,1), 
  (9820895,36276751070327,1), (10206000,6268263749464,0), (11521895,56900716932827,0), (13608000,67108963043839,0), (14923895,18746380087202,1), (15309000,57828178405714,0), 
  (17010000,48547393767589,0), (18325895,59994311812202,0), (20026895,1216009104077,1), (20412000,29985824491339,0), (22113000,20705039853214,1), (23814000,11424255215089,1), 
  (25515000,2143470576964,1), (26830895,4309603983452,1), (27216000,72264954509464,1), (28531895,24933569845952,0), (30232895,45557535708452,1), (31933895,66181501570952,1), 
  (32319000,44422600595089,0), (33634895,7403198862827,1), (35335895,28027164725327,1), (37422000,16580246680714,0), (38737895,69275096450327,0), (39123000,7299462042589,1), 
  (40438895,10496793742202,1), (43840895,51744725467202,1), (44226000,58859376698839,0), (45927000,49578592060714,1), (47242895,13590388621577,1), (52345895,75462286209077,0), 
  (52731000,12455453508214,0), (56133000,73296152802589,1), (57448895,57931915225952,0), (57834000,64015368164464,0), (59149895,78555881088452,1), (62551895,40401544242827,0), 
  (62937000,36173014250089,0), (69355895,43495139122202,1), (69741000,78452144268214,0), (71442000,69171359630089,1), (76159895,46588734001577,0), (76545000,41329005715714,0), 
  (79561895,8434397155952,0), (79947000,22767436439464,0), (81262895,29058363018452,0), (81648000,13486651801339,1), (83349000,4205867163214,0), (85050000,74327351095714,0), 
  (86751000,65046566457589,0), (88452000,55765781819464,1), (89767895,52775923760327,1), (91468895,73399889622827,0), (91854000,37204212543214,0), (93555000,27923427905089,1), 
  (94870895,35245552777202,1), (95256000,18642643266964,0), (98272895,76493484502202,1), (101674895,38339147656577,1), (103375895,58963113519077,0), (103761000,51640988646964,1), 
  (105076895,184810810952,0), (107163000,33079419370714,0), (108864000,23798634732589,0), (110179895,62056708398452,0), (113581895,23902371552827,1), (115282895,44526337415327,0), 
  (115668000,66077764750714,1), (116983895,65150303277827,0), (118684895,6372000569702,1), (119070000,47516195474464,1), (122086895,47619932294702,0), (122472000,28954626198214,0), 
  (123787895,68243898157202,1), (124173000,19673841560089,0), (127189895,30089561311577,0), (129276000,71233756216339,0), (130591895,71337493036577,0), (130977000,61952971578214,1)
])
private lemma orb14_ok : OrbitValid orb14 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (79402268570625, 57920348011216, [
  (3016895,25326508183913,1), (4536000,33515321740591,1), (5670000,47264632315591,0), (10954895,8483602729538,0), (11907000,43483571907466,1), (12655895,33232361764538,0), 
  (13222895,15014525252663,1), (14923895,39763284287663,0), (15309000,5329235061841,1), (21727895,59356051857038,1), (22680000,15297485228716,0), (23247000,22172140516216,1), 
  (23814000,29046795803716,0), (24562895,47669137868288,0), (25129895,29451301356413,0), (26830895,54200060391413,1), (27216000,70294727528716,0), (28350000,4641769533091,0), 
  (29484000,18391080108091,1), (33634895,73792827960788,1), (34020000,73388322408091,1), (34587000,860709124966,0), (35154000,7735364412466,0), (36469895,62105913972038,1), 
  (37036895,43888077460163,1), (40257000,69607261999966,1), (41391000,3954304004341,1), (45541895,8827335493913,0), (45927000,58951546304341,0), (47809895,15358258017038,1), 
  (50644895,3671344028288,0), (51030000,41421175321216,0), (52164000,55170485896216,0), (57834000,44514770200591,0), (58015895,5046275085788,0), (58401000,51389425488091,1), 
  (58582895,66230707144538,0), (59716895,29795034120788,1), (60283895,11577197608913,0), (60850895,72761629667663,0), (62551895,18108120132038,1), (62937000,26984399217466,0), 
  (64071000,40733709792466,1), (65205000,54483020367466,0), (69355895,37700887701413,1), (69741000,30077994096841,0), (69922895,19483051189538,1), (70308000,36952649384341,0), 
  (71442000,50701959959341,1), (72190895,26013973712663,0), (72757895,7796137200788,1), (74458895,32544896235788,1), (74844000,12547623113716,1), (75978000,26296933688716,0), 
  (77112000,40046244263716,1), (81081000,8766562705591,0), (81829895,33919827293288,0), (82396895,15701990781413,0), (83349000,36265183855591,0), (84097895,40450749816413,1), 
  (85798895,65199508851413,1), (86751000,77513115580591,0), (93169895,66574439908913,0), (93555000,1204441889341,1), (93736895,48356603397038,0), (94303895,30138766885163,0), 
  (95256000,21828407751841,0), (95437895,73105362432038,0), (98272895,61418448443288,1), (98658000,63076339476841,0), (100926000,11172692056216,0), (104895000,59295279068716,0), 
  (105462000,66169934356216,1), (105643895,62793379500788,0), (106596000,516976360591,0), (107344895,8139869965163,1), (107911895,69324302023913,1), (116983895,16045723545788,1), 
  (117550895,77230155604538,0), (117936000,58607813539966,0), (118503000,65482468827466,0), (119070000,72357124114966,1), (119251895,22576646068913,0), (120385895,65543241615788,0), 
  (121519895,29107568592038,0), (123606000,47952097844341,1), (124740000,61701408419341,0), (128890895,30482499649538,0), (129457895,12264663137663,0), (130024895,73449095196413,0), 
  (130410000,51045692723716,0), (130977000,57920348011216,0)
])
private lemma orb15_ok : OrbitValid orb15 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (126109485376875, 21366268574587, [
  (45927000,59035335635212,1), (61236000,113628186447712,0), (64252895,2675472538616,0), (87216395,100942604001116,1), (110179895,73100250086741,0), (133143395,45257896172366,1), 
  (156106895,17415542257991,0), (168399000,117449686004587,0), (179070395,115682673720491,1), (224997395,59997965891741,1), (229635000,83602118500837,0), (244944000,12085483936462,0), 
  (247960895,32155611977366,0), (293887895,102580389525491,1), (306180000,104347401809587,0), (321489000,32830767245212,0), (367416000,70499834305837,0), (382725000,125092685118337,1), 
  (405688500,80872475960212,1), (408705395,89478105330491,0), (431668895,61635751416116,1), (443961000,91245117614587,1), (466924500,47024908456462,0), (482233500,101617759268962,1), 
  (500559395,104218175049866,1), (546486395,48533467221116,1), (551124000,95066617171462,1), (566433000,23549982607087,0), (569449895,20691113306741,1), (592413395,118958244769241,1), 
  (604705500,33922624261462,0), (615376895,91115890854866,0), (627669000,115811900480212,0), (661303895,35431183026116,1), (704214000,10447698412087,1), (707230895,105855960574241,0), 
  (711868500,37744123818337,0), (727177500,92336974630837,0), (753157895,50171252745491,0), (776121395,22328898831116,1), (788413500,58489407127087,0), (822048395,92753676379241,1), 
  (849649500,24641839623337,0), (867975395,37068968550491,1), (872613000,106531115842087,1), (913902395,107493746098616,1), (926194500,45387122932087,1), (959829395,51809038269866,0), 
  (964467000,55759764586462,1), (982792895,23966684355491,0), (1010394000,93428831647087,1), (1025703000,21912197082712,0), (1028719895,94391461903616,1), (1033357500,49208622488962,1), 
  (1074646895,38706754074866,0), (1086939000,114174114955837,0), (1109902500,69953905797712,1), (1120573895,109131531622991,0), (1125211500,124546756610212,1), (1132866000,25733696639587,1), 
  (1143537395,81289177708616,0), (1186447500,90699189106462,1), (1189464395,25604469879866,1), (1212427895,123871601342366,0), (1235391395,96029247427991,1), (1270647000,12631412444587,1), 
  (1281318395,40344539599241,1), (1285956000,67224263257087,0), (1331883000,104893330317712,0), (1347192000,33376695753337,0), (1354846500,60673121159587,0), (1373172395,55084609318616,0), 
  (1396135895,27242255404241,1), (1408428000,125638613626462,1), (1419099395,125509386866741,0), (1442062895,97667032952366,0), (1465026395,69824679037991,1), (1492627500,47570836964587,1), 
  (1507936500,102163687777087,1), (1515591000,3350627806462,0), (1533916895,112407102671741,1), (1607445000,78688761927712,0), (1625770895,1037687014241,1), (1691644500,620985265837,0), 
  (1717624895,15777756733616,0), (1752880500,92882903138962,0), (1763551895,86202534281741,1), (1768189500,21366268574587,1)
])
private lemma orb16_ok : OrbitValid orb16 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (126109485376875, 43906524033304, [
  (3016895,28808859219197,1), (22963500,52095451655179,1), (45927000,60284379277054,1), (68890500,68473306898929,1), (79561895,19528074581072,1), (91854000,76662234520804,0), 
  (160744500,101229017386429,1), (163761395,97595851242947,0), (183708000,109417945008304,0), (206671500,117606872630179,0), (224997395,39727429381697,1), (232651895,966505304822,0), 
  (247960895,49554142527947,1), (252598500,7875242497054,0), (275562000,16064170118929,0), (293887895,69207568820447,0), (309196895,117795206043572,0), (344452500,40630952984554,1), 
  (385741895,108514421405447,1), (390379500,57008808228304,0), (401050895,30992573251697,1), (408705395,118341134551697,0), (413343000,65197735850179,0), (436306500,73386663472054,0), 
  (454632395,11885075467322,0), (469941395,60472712690447,0), (482233500,89764518715804,0), (485250395,109060349913572,1), (528160500,106142373959554,1), (551124000,114331301581429,1), 
  (554140895,12431003975447,1), (574087500,122520229203304,1), (642978000,20977526692054,0), (645994895,51737856560447,1), (665941500,29166454313929,0), (707230895,119978920076072,0), 
  (711868500,45544309557679,0), (730194395,3696147845447,0), (734832000,53733237179554,0), (757795500,61922164801429,0), (803722500,78300020045179,0), (849649500,94677875288929,1), 
  (872613000,102866802910804,1), (875629895,23895502646072,1), (883284395,111244063946072,1), (890938895,72483139869197,1), (895576500,111055730532679,1), (918540000,119244658154554,0), 
  (936865895,92136566161697,1), (952174895,14614718007947,1), (1010394000,25890883265179,0), (1044028895,53921570592947,0), (1051683395,15160646516072,0), (1056321000,42268738508929,1), 
  (1097610395,34814072808572,1), (1112919395,83401710031697,0), (1128228395,5879861877947,1), (1171138500,83213376618304,1), (1189464395,74120925393572,1), (1194102000,91402304240179,1), 
  (1197118895,35360001316697,0), (1204773395,122708562616697,0), (1212427895,83947638539822,1), (1217065500,99591231862054,0), (1258354895,103601064832322,0), (1273663895,26079216678572,0), 
  (1285956000,124158014727679,0), (1288972895,74666853901697,0), (1331883000,14426384594554,1), (1342554395,55559356117322,0), (1350208895,16798432040447,0), (1357863395,104146993340447,0), 
  (1400773500,38993167460179,0), (1419099395,46278571479197,1), (1434408395,94866208702322,1), (1446700500,55371022703929,0), (1503298895,124346348141072,1), (1510953395,85585424064197,0), 
  (1538554500,88126733191429,0), (1610461895,86131352572322,1), (1630408500,120882443678929,1), (1653372000,2961885923929,0), (1676335500,11150813545804,1), (1694661395,38089643857322,1), 
  (1722262500,27528668789554,0), (1740588395,57743070149822,0), (1755897395,106330707372947,0), (1768189500,43906524033304,0)
])
private lemma orb17_ok : OrbitValid orb17 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (126109485376875, 61172458597142, [
  (18325895,43735133442856,1), (30618000,14222606898392,0), (61236000,93382240576517,0), (91854000,46432388877767,1), (110179895,76490843930356,1), (133143395,84679771552231,1), 
  (137781000,102117096706517,0), (156106895,92868699174106,0), (160744500,3849965244017,1), (176053500,106484524771517,0), (191362500,83009598922142,0), (202033895,109246554417856,0), 
  (221980500,36059747223392,1), (237289500,12584821374017,0), (247960895,125624409661606,1), (252598500,115219380901517,0), (270924395,7703851906606,1), (293887895,15892779528481,0), 
  (298525500,44794603353392,0), (316851395,24081707150356,1), (336798000,49162031418392,0), (339814895,32270634772231,1), (398034000,81371813397767,0), (408705395,56837417637856,1), 
  (431668895,65026345259731,0), (454632395,73215272881606,1), (482233500,15314463914642,0), (500559395,89593128125356,0), (512851500,94474097592767,0), (523522895,97782055747231,0), 
  (543469500,47524245894017,1), (558778500,24049320044642,1), (574087500,574394195267,1), (592413395,122348838612856,1), (604705500,79734027873392,0), (638340395,12617208479731,0), 
  (642978000,84101455938392,1), (658287000,60626530089017,1), (661303895,20806136101606,0), (673596000,37151604239642,0), (684267395,28995063723481,1), (704214000,116311237917767,0), 
  (719523000,92836312068392,0), (730194395,45372918967231,1), (734832000,69361386219017,1), (776121395,61750774210981,1), (799084895,69939701832856,1), (803722500,26778962585267,1), 
  (822048395,78128629454731,1), (834340500,105938596263392,0), (880267500,35513818715267,0), (890938895,102695412320356,0), (895576500,12038892865892,1), (913902395,110884339942231,1), 
  (926194500,91198526544017,1), (941503500,67723600694642,1), (959829395,1152709809106,1), (979776000,72091028759642,1), (982792895,9341637430981,1), (1005756395,17530565052856,1), 
  (1051683395,33908420296606,0), (1056321000,80825884889642,0), (1097610395,50286275540356,0), (1102248000,10401107341517,0), (1120573895,58475203162231,1), (1140520500,14768535406517,1), 
  (1143537395,66664130784106,0), (1166500895,74853058405981,0), (1186447500,70453243235267,0), (1201756500,46978317385892,1), (1258354895,107608768893481,1), (1262992500,79188099365267,0), 
  (1304281895,123986624137231,0), (1362501000,115765309409642,0), (1419099395,38821776869731,1), (1423737000,21865606012142,1), (1442062895,47010704491606,1), (1446700500,49707959926517,0), 
  (1462009500,26233034077142,1), (1465026395,55199632113481,1), (1533916895,79766414979106,1), (1579843895,96144270222856,1), (1584481500,90652598035892,0), (1607445000,118494951950267,1), 
  (1622754000,95020026100892,1), (1648734395,120711053088481,0), (1694661395,10979422955356,1), (1768189500,61172458597142,1)
])
private lemma orb18_ok : OrbitValid orb18 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (2143861251406875, 1061577375583526, [
  (48943895,2073121902148243,0), (61236000,2045340547224776,1), (122472000,885242467459151,0), (183708000,1869005639100401,1), (232651895,40630066398868,1), (247960895,1479151685308243,1), 
  (275562000,1200789145155401,0), (293887895,1506994039222618,0), (321489000,866680898182901,1), (352107000,1358562484003526,0), (370432895,124157128141993,1), (382725000,1850444069824151,1), 
  (416359895,151999482056368,1), (443961000,690345990058526,1), (474579000,1182227575879151,0), (477595895,1618363454880118,0), (492904895,913023822382618,0), (505197000,1674109161699776,0), 
  (597051000,1005892667754776,1), (615376895,1701890516623243,1), (630685895,996550884125743,1), (673596000,1163666006602901,0), (796068000,987331098478526,1), (799084895,1813259932280743,0), 
  (890938895,1868944640109493,0), (936865895,1896786994023868,1), (952174895,1191447361526368,1), (964467000,476887943381651,1), (1013410895,513950082943243,0), (1025703000,1460651115022901,1), 
  (1086939000,300553035257276,0), (1117557000,792434621077901,1), (1120573895,2008156409681368,1), (1135882895,1302816777183868,0), (1148175000,1284316206898526,1), (1197118895,625319498600743,1), 
  (1209411000,124218127132901,1), (1258354895,2091683471424493,0), (1273663895,1386343838926993,0), (1285956000,281991465981026,0), (1316574000,773873051801651,0), (1347192000,1265754637622276,0), 
  (1408428000,105656557856651,0), (1439046000,597538143677276,0), (1442062895,59191635675118,1), (1457371895,1497713254584493,1), (1469664000,1089419729497901,0), (1518607895,820215976001368,0), 
  (1595152895,1581240316327618,0), (1607445000,87094988580401,1), (1668681000,1070858160221651,1), (1760535000,402641666276651,0), (1763551895,254088113075743,1), (1791153000,894523252097276,0), 
  (1840096895,1015112453401993,1), (1852389000,1878286423738526,1), (1883007000,226306758152276,1), (1959552000,384080097000401,0), (2112642000,699626774696651,0), (2161585895,1210008930802618,0), 
  (2176894895,504669298305118,0), (2204496000,31410280751651,1), (2281041000,189183619599776,0), (2299366895,1293535992545743,1), (2372895000,1664828377061651,0), (2403513000,12848711475401,0), 
  (2406529895,643881067876993,0), (2421838895,2082402686786368,1), (2483074895,1404905408203243,0), (2498383895,699565775705743,1), (2525985000,1980375054757901,0), (2544310895,727408129620118,1), 
  (2559619895,22068497122618,0), (2666782895,1516274823860743,1), (2725002000,1961813485481651,1), (2819872895,894462253106368,0), (2847474000,1785478577357276,1), (2881108895,216964974523243,0), 
  (2893401000,1451370330384776,0), (2924019000,1943251916205401,0), (2942344895,1683328947346993,1), (3049507895,1033674022678243,0), (3064816895,328334390180743,0), (3126052895,1794698363004493,0), 
  (3141361895,1089358730506993,1), (3168963000,1590582099956651,1), (3187288895,1117201084421368,0), (3202597895,411861451923868,1), (3214890000,1256473852984151,0), (3245508000,1748355438804776,1), 
  (3462850895,1284255207907618,0), (3536379000,1061577375583526,1)
])
private lemma orb19_ok : OrbitValid orb19 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (2143861251406875, 1, [
  (247960895,626315793816668,1), (309196895,1610078965457918,0), (370432895,449980885692293,0), (431668895,1433744057333543,1), (523522895,765527563388543,0), (569449895,431419316416043,0), 
  (600067895,923300902236668,0), (630685895,1415182488057293,0), (691921895,255084408291668,1), (722539895,746965994112293,1), (753157895,1238847579932918,0), (845011895,570631085987918,1), 
  (921556895,728404424836043,0), (1044028895,552069516711668,0), (1212427895,41626361614793,1), (1273663895,1025389533256043,1), (1334899895,2009152704897293,1), (1365517895,357173039311043,1), 
  (1396135895,849054625131668,1), (1457371895,1832817796772918,1), (1533916895,1990591135621043,1), (1564534895,338611470034793,0), (1595152895,830493055855418,0), (1656388895,1814256227496668,1), 
  (1687006895,162276561910418,1), (1717624895,654158147731043,1), (1855405895,1795694658220418,1), (1916641895,635596578454793,1), (2008495895,2111241335916668,1), (2039113895,459261670330418,1), 
  (2100349895,1443024841971668,1), (2130967895,1934906427792293,0), (2207512895,2092679766640418,0), (2360602895,264365192929793,1), (2452456895,1740009950391668,0), (2529001895,1897783289239793,0), 
  (2620855895,1229566795294793,0), (2651473895,1721448381115418,0), (2773945895,1545113472991043,0), (2972962895,1526551903714793,1), (3095434895,1350216995590418,0), (3141361895,1016108748617918,1), 
  (3171979895,1507990334438543,1), (3416923895,1155320518189793,0), (3462850895,821212271217293,1), (3493468895,1313093857037918,0), (3536379000,1,1)
])
private lemma orb20_ok : OrbitValid orb20 := checkOrbit_sound (by decide +kernel)

private def orbitTable : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19, orb20]

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  valid_cons orb0_ok (valid_cons orb1_ok (valid_cons orb2_ok (valid_cons orb3_ok (valid_cons orb4_ok (valid_cons orb5_ok (valid_cons orb6_ok (valid_cons orb7_ok (valid_cons orb8_ok (valid_cons orb9_ok (valid_cons orb10_ok (valid_cons orb11_ok (valid_cons orb12_ok (valid_cons orb13_ok (valid_cons orb14_ok (valid_cons orb15_ok (valid_cons orb16_ok (valid_cons orb17_ok (valid_cons orb18_ok (valid_cons orb19_ok (valid_cons orb20_ok (fun _ h => nomatch h)))))))))))))))))))))

private def list22 : List ℕ := [8, 10, 12, 14, 17, 30, 34, 50, 51, 52, 54, 55, 56, 72, 77, 80, 97, 101, 113, 114, 134, 135, 136, 138, 139, 140, 143, 155, 157, 159, 160, 161, 163, 176, 178, 181, 182, 184, 185, 198, 201, 202, 206, 218, 219, 227]
private def list23 : List ℕ := [9, 29, 31, 33, 35, 37, 38, 58, 71, 76, 98, 117, 119, 142, 164, 180, 197, 220, 222, 223, 226]
private def listRem : List ℕ := [13, 16, 59, 73, 75, 79, 92, 93, 94, 96, 100, 115, 118, 121, 122, 156, 177, 199, 203, 205, 224]

private lemma col22_ok : checkRows22 orbitTable list22 [
  [(0,0,0),(0,0,1),(1,0,5),(2,0,17),(3,0,52),(14,0,74),(4,0,25),(12,0,27),(16,0,13),(11,0,55),(5,0,22),(6,0,21),(7,0,31),(8,0,35),(17,0,13),(18,0,15),(9,0,22),(10,0,24),(13,0,22),(15,0,78),(19,0,6),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,9),(3,36,38),(14,59,5),(4,16,66),(12,79,32),(16,56,73),(11,80,64),(5,25,78),(6,88,46),(7,51,18),(8,68,37),(17,6,21),(18,2,22),(9,82,36),(10,53,13),(13,79,7),(15,23,58),(19,2,11),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,1),(3,18,25),(14,37,23),(4,28,19),(12,73,38),(16,19,40),(11,68,73),(5,53,41),(6,86,72),(7,29,1),(8,63,39),(17,9,31),(18,3,25),(9,75,59),(10,15,4),(13,63,89),(15,48,30),(19,3,17),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,15),(3,51,8),(14,10,36),(4,43,60),(12,68,43),(16,78,7),(11,56,84),(5,79,3),(6,83,12),(7,6,61),(8,57,40),(17,15,36),(18,4,30),(9,60,81),(10,65,84),(13,47,81),(15,73,7),(19,4,20),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,3),(3,26,14),(14,16,15),(4,62,34),(12,61,50),(16,71,5),(11,2,38),(5,71,42),(6,31,4),(7,46,39),(8,14,5),(17,23,49),(18,7,39),(9,1,61),(10,55,26),(13,69,15),(15,17,16),(19,7,24),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,17),(3,16,52),(14,60,63),(4,64,38),(12,28,83),(16,70,25),(11,82,36),(5,16,80),(6,66,35),(7,48,19),(8,16,55),(17,51,8),(18,21,71),(9,77,41),(10,37,7),(13,4,80),(15,87,89),(19,22,49),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,1),(3,32,25),(14,12,9),(4,3,30),(12,20,7),(16,86,53),(11,57,51),(5,68,5),(6,61,1),(7,5,62),(8,4,59),(17,60,26),(18,23,77),(9,53,83),(10,49,76),(13,68,56),(15,43,39),(19,23,55),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,3),(3,48,14),(14,62,39),(4,26,10),(12,75,36),(16,82,72),(11,83,16),(5,6,81),(6,45,25),(7,46,20),(8,38,5),(17,7,84),(18,37,24),(9,68,45),(10,18,90),(13,27,55),(15,59,28),(19,40,76),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,21),(3,40,34),(14,8,2),(4,31,29),(12,72,39),(16,18,9),(11,26,66),(5,66,62),(6,2,91),(7,34,10),(8,67,44),(17,10,1),(18,38,26),(9,16,12),(10,45,40),(13,66,1),(15,71,65),(19,41,78),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,17),(3,31,52),(14,38,49),(4,39,49),(12,70,41),(16,47,39),(11,69,21),(5,32,45),(6,41,56),(7,26,3),(8,31,7),(17,14,5),(18,40,28),(9,54,69),(10,67,77),(13,9,43),(15,81,4),(19,42,81),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,9),(3,12,38),(14,13,64),(4,52,2),(12,65,46),(16,12,6),(11,58,27),(5,60,8),(6,39,82),(7,2,63),(8,26,10),(17,18,12),(18,42,34),(9,43,87),(10,32,69),(13,86,34),(15,11,76),(19,43,83),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,5),(3,3,4),(14,43,35),(4,59,23),(12,62,49),(16,41,36),(11,10,85),(5,26,82),(6,90,48),(7,66,54),(8,56,47),(17,20,17),(18,43,36),(9,88,47),(10,56,22),(13,35,73),(15,26,14),(19,44,84),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,1),(3,46,25),(14,69,79),(4,67,45),(12,60,51),(16,69,67),(11,47,33),(5,85,63),(6,36,18),(7,53,47),(8,20,13),(17,24,19),(18,45,41),(9,31,14),(10,83,58),(13,71,21),(15,34,51),(19,47,87),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,3),(3,10,14),(14,40,29),(4,83,21),(12,21,6),(16,62,83),(11,70,3),(5,24,47),(6,23,44),(7,25,4),(8,49,32),(17,58,80),(18,58,75),(9,46,72),(10,52,71),(13,33,20),(15,55,35),(19,58,21),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,5),(3,20,4),(14,19,22),(4,35,37),(12,13,14),(16,17,48),(11,5,62),(5,46,48),(6,64,67),(7,40,41),(8,70,71),(17,73,11),(18,62,86),(9,70,74),(10,1,2),(13,39,40),(15,21,25),(19,59,26),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,15),(3,44,8),(14,25,81),(4,54,12),(12,9,18),(16,11,46),(11,29,25),(5,38,84),(6,17,59),(7,6,22),(8,28,40),(17,79,25),(18,64,1),(9,9,51),(10,78,34),(13,61,67),(15,62,31),(19,62,33),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,13),(3,50,21),(14,21,75),(4,79,8),(12,53,58),(16,33,3),(11,6,34),(5,35,50),(6,43,58),(7,38,42),(8,19,22),(17,30,87),(18,74,47),(9,63,78),(10,73,85),(13,60,13),(15,86,60),(19,75,60),(20,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,19),(3,17,42),(14,50,24),(4,22,1),(12,44,67),(16,54,30),(11,74,48),(5,89,67),(6,37,20),(7,68,12),(8,6,27),(17,39,16),(18,76,59),(9,37,20),(10,87,63),(13,26,83),(15,42,8),(19,77,67),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,15),(3,15,8),(14,68,26),(4,17,72),(12,17,10),(16,24,20),(11,18,4),(5,65,27),(6,28,89),(7,6,70),(8,48,40),(17,67,63),(18,84,81),(9,79,35),(10,42,8),(13,19,12),(15,5,45),(19,89,85),(20,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,11),(3,5,28),(14,17,70),(4,24,6),(12,16,11),(16,52,50),(11,60,45),(5,29,12),(6,75,54),(7,69,64),(8,9,3),(17,69,68),(18,85,82),(9,23,3),(10,66,48),(13,57,53),(15,19,79),(19,90,88),(20,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,19),(3,39,42),(14,18,44),(4,73,65),(12,57,54),(16,68,4),(11,61,22),(5,23,14),(6,55,42),(7,68,65),(8,30,27),(17,27,53),(18,9,44),(9,17,6),(10,50,41),(13,78,32),(15,82,20),(19,9,25),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,15),(3,30,8),(14,45,11),(4,77,81),(12,55,56),(16,2,34),(11,13,75),(5,83,86),(6,10,14),(7,55,56),(8,61,62),(17,29,57),(18,10,46),(9,56,62),(10,74,79),(13,23,70),(15,3,57),(19,10,27),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,11),(3,23,28),(14,73,58),(4,82,18),(12,52,59),(16,31,65),(11,49,28),(5,52,69),(6,51,71),(7,44,49),(8,24,29),(17,32,62),(18,11,49),(9,5,24),(10,12,30),(13,62,18),(15,12,90),(19,12,29),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,3),(3,2,14),(14,48,71),(4,15,58),(12,47,64),(16,84,32),(11,37,35),(5,77,30),(6,50,8),(7,25,33),(8,18,32),(17,35,72),(18,13,54),(9,90,39),(10,61,23),(13,45,5),(15,36,68),(19,14,34),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,21),(3,45,34),(14,78,41),(4,20,76),(12,45,66),(16,23,63),(11,88,1),(5,44,15),(6,6,65),(7,11,27),(8,50,66),(17,37,75),(18,14,57),(9,33,8),(10,91,59),(13,84,49),(15,54,6),(19,15,36),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,17),(3,37,52),(14,28,4),(4,27,14),(12,42,69),(16,51,87),(11,31,42),(5,11,87),(6,47,32),(7,0,23),(8,12,35),(17,40,78),(18,16,60),(9,80,64),(10,27,11),(13,30,88),(15,64,40),(19,18,38),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,5),(3,11,4),(14,33,65),(4,47,74),(12,34,77),(16,45,85),(11,65,11),(5,4,31),(6,3,24),(7,40,72),(8,42,71),(17,47,86),(18,19,67),(9,18,40),(10,14,43),(13,51,25),(15,9,52),(19,19,45),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,1),(3,9,25),(14,46,67),(4,41,56),(12,12,15),(16,16,81),(11,14,46),(5,74,90),(6,80,5),(7,53,57),(8,8,13),(17,76,46),(18,27,87),(9,48,65),(10,57,72),(13,44,48),(15,67,88),(19,28,61),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,15),(3,44,8),(14,25,81),(4,54,12),(12,9,18),(16,74,46),(11,7,52),(5,9,55),(6,78,29),(7,32,43),(8,2,15),(17,79,52),(18,29,1),(9,34,85),(10,21,60),(13,28,36),(15,91,66),(19,30,64),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,7),(3,27,47),(14,80,14),(4,68,51),(12,5,22),(16,38,14),(11,89,63),(5,34,17),(6,77,57),(7,9,28),(8,69,17),(17,81,61),(18,31,5),(9,27,11),(10,70,54),(13,10,24),(15,22,38),(19,31,68),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,3),(3,19,14),(14,30,61),(4,75,70),(12,3,24),(16,66,44),(11,32,19),(5,2,91),(6,26,22),(7,71,24),(8,34,52),(17,83,66),(18,32,8),(9,73,67),(10,9,3),(13,50,65),(15,33,77),(19,32,69),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,21),(3,7,34),(14,54,31),(4,78,4),(12,2,25),(16,1,76),(11,77,71),(5,61,70),(6,73,85),(7,60,14),(8,65,21),(17,85,71),(18,33,12),(9,19,26),(10,36,46),(13,87,11),(15,46,15),(19,35,72),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,13),(3,43,21),(14,34,42),(4,9,46),(12,81,30),(16,60,42),(11,67,81),(5,88,33),(6,70,19),(7,38,73),(8,58,22),(17,3,77),(18,35,18),(9,10,44),(10,86,35),(13,72,91),(15,72,85),(19,37,74),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,5),(3,35,4),(14,76,7),(4,11,48),(12,48,63),(16,59,64),(11,50,76),(5,28,72),(6,15,52),(7,40,50),(8,60,71),(17,33,38),(18,48,52),(9,84,28),(10,62,16),(13,8,64),(15,49,63),(19,50,91),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,19),(3,17,42),(14,50,24),(4,22,1),(12,44,67),(16,22,30),(11,39,86),(5,59,36),(6,13,81),(7,21,35),(8,54,73),(17,39,45),(18,50,59),(9,76,49),(10,28,6),(13,85,52),(15,75,37),(19,51,1),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,7),(3,41,47),(14,55,83),(4,44,63),(12,35,76),(16,15,26),(11,78,43),(5,54,73),(6,53,74),(7,58,15),(8,11,43),(17,43,56),(18,51,65),(9,13,29),(10,17,38),(13,16,82),(15,18,50),(19,52,5),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,3),(3,33,14),(14,1,47),(4,50,80),(12,33,78),(16,43,58),(11,23,8),(5,19,56),(6,9,38),(7,46,7),(8,45,5),(17,48,59),(18,53,68),(9,50,89),(10,44,75),(13,54,31),(15,29,84),(19,54,8),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,17),(3,16,52),(14,60,63),(4,64,38),(12,28,83),(16,8,25),(11,15,12),(5,49,18),(6,7,68),(7,26,67),(8,41,7),(17,51,70),(18,55,71),(9,38,15),(10,5,64),(13,41,17),(15,56,61),(19,56,13),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,13),(3,6,21),(14,6,32),(4,69,57),(12,26,1),(16,37,55),(11,53,59),(5,13,1),(6,49,34),(7,13,59),(8,72,46),(17,54,74),(18,56,73),(9,86,71),(10,31,19),(13,77,59),(15,70,1),(19,57,16),(20,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,5),(3,49,4),(14,52,77),(4,71,61),(12,4,23),(16,35,77),(11,40,54),(5,51,37),(6,84,69),(7,17,36),(8,1,25),(17,82,34),(18,66,6),(9,66,52),(10,10,89),(13,14,29),(15,44,74),(19,63,39),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,15),(3,24,8),(14,56,57),(4,5,36),(12,82,29),(16,28,75),(11,79,20),(5,43,75),(6,33,63),(7,55,16),(8,33,62),(17,2,44),(18,69,17),(9,4,30),(10,88,29),(13,38,58),(15,80,83),(19,65,46),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,11),(3,13,28),(14,3,27),(4,13,55),(12,80,31),(16,57,10),(11,24,72),(5,10,57),(6,79,30),(7,44,8),(8,64,29),(17,4,50),(18,70,20),(9,42,91),(10,25,68),(13,76,3),(15,2,24),(19,66,48),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,17),(3,31,52),(14,38,49),(4,39,49),(12,70,41),(16,80,39),(11,9,90),(5,64,76),(6,76,87),(7,0,52),(8,51,35),(17,14,65),(18,72,28),(9,25,32),(10,39,51),(13,42,75),(15,53,69),(19,71,53),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,13),(3,29,21),(14,53,51),(4,33,32),(12,40,71),(16,49,29),(11,41,30),(5,40,39),(6,62,60),(7,13,37),(8,23,46),(17,41,22),(18,78,61),(9,57,55),(10,81,80),(13,37,2),(15,13,10),(19,79,70),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,9),(3,22,38),(14,82,20),(4,40,53),(12,37,74),(16,79,61),(11,91,87),(5,7,20),(6,16,27),(7,2,30),(8,53,10),(17,42,28),(18,79,63),(9,7,21),(10,20,33),(13,74,46),(15,27,47),(19,80,73),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,21),(3,1,34),(14,66,72),(4,7,42),(12,19,8),(16,27,21),(11,44,17),(5,21,58),(6,11,40),(7,60,45),(8,36,21),(17,64,55),(18,83,80),(9,58,2),(10,47,82),(13,6,90),(15,32,41),(19,86,82),(20,0,44),(0,0,0)]
] = true := by decide +kernel

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (30618000 * r + 3016985)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  checkRows22_sound orbitTable_ok col22_ok

private lemma route (t : ℕ) (h21 : t / 90 % 21 ∈ ([8, 9, 10, 12, 13, 14, 16, 17] : List ℕ)) :
    t / 90 % 231 ∈ list22 ∨ t / 90 % 231 ∈ list23 ∨ t / 90 % 231 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([8, 9, 10, 12, 13, 14, 16, 17] : List ℕ), ∀ j : Fin 11,
      r0 + 21 * j.val ∈ list22 ∨ r0 + 21 * j.val ∈ list23 ∨ r0 + 21 * j.val ∈ listRem := by decide +kernel
  have h := hfin (t / 90 % 21) h21 ⟨(t / 90 / 21) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : t / 90 % 21 + 21 * (t / 90 / 21 % 11) = t / 90 % 231 := by omega
  rwa [h1] at h

def H1 : Prop :=
  ∀ r ∈ ([9, 29, 31, 33, 35, 37, 38, 58, 71, 76, 98, 117, 119, 142, 164, 180, 197, 220, 222, 223, 226] : List ℕ),
    (Nat.digits 2 ((2 ^ (30618000 * r + 3016985)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

def H2 : Prop :=
  ∀ t : ℕ, t % 90 = 8 → t / 90 % 231 ∈ ([13, 16, 59, 73, 75, 79, 92, 93, 94, 96, 100, 115, 118, 121, 122, 156, 177, 199, 203, 205, 224] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (340200 * t + 295385)),
      OeisA249609.isEvil ((2 ^ (340200 * t + 295385)).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h23 hrem t ht h21
  have bound : 23 ≤ 2 ^ (340200 * t + 295385) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route t h21 with h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 t ht (column22 _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 t ht (h23 _ h))
  · exact hrem t ht h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
