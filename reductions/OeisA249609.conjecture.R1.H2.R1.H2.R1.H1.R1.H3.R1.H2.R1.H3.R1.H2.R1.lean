import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
import Mathlib.Tactic

/- Column-21 shared-orbit binary long-division proof and column-22/23 reduction
   for OeisA249609 progression 3240*q + 2705 on 2 classes mod 9450.
   Unconditionally proves 23/42 mod-198450 lifts via column 21 inline, and reduces the rest to
   H1 (103 finite column-22 checks), H2 (57 finite column-23 checks), and H3 (49 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1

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

private def checkSegQM (d q m a e : ℕ) : ℕ × ℕ :=
  if e < 4194304 then
    let n := a <<< e
    (n % d, folded 22 (n / d))
  else
    let s := blocks22 d q m (e / 4194304) a 0
    let n := s.1 <<< (e % 4194304)
    (n % d, (s.2 + folded 22 (n / d)) % 2)

private def twoPow22 : ℕ := (1 : ℕ) <<< 4194304

private lemma twoPow22_eq : twoPow22 = 2 ^ 4194304 := by
  unfold twoPow22
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem segmentQM {d a e r p : ℕ} (hd : 0 < d) (ha : a < d)
    (h : checkSegQM d (twoPow22 / d) (twoPow22 % d) a e = (r, p)) : run d a e = (r, p) := by
  rw [← h, twoPow22_eq]
  unfold checkSegQM
  by_cases hlt : e < 4194304
  · rw [if_pos hlt]
    simp only [run, state, Nat.shiftLeft_eq, folded_spec]
  · rw [if_neg hlt]
    simp only [Nat.shiftLeft_eq, blocks22_spec d 4194304 hd _ _ _ ha,
      folded_spec, show wt 0 = 0 by rfl, Nat.zero_add]
    conv_lhs => rw [← Nat.div_add_mod' e 4194304]
    simpa only [Nat.add_mod_mod] using
      (chain (d := d) (a := a) (w := e / 4194304 * 4194304) (u := e % 4194304) hd rfl rfl)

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

private lemma lift21 (q : ℕ)
    (hc : (Nat.digits 2 ((2 ^ (3240 * (q % 198450) + 2705)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (3240 * q + 2705)).choose 21) = true := by
  apply (periodic_column (t := 90) (l := 321489000) (d := 194896477400625) (z := 18)
    (ds := spec21) (by omega) (by decide) period21 (by decide)
    (fun e => by rw [pow_add]; exact falling21 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (3240 * q + 2705 - 90) % (321489000 + 321489000) + 90 = 3240 * (q % 198450) + 2705 by omega]
  exact hc

private lemma lift22 (q : ℕ)
    (hc : (Nat.digits 2 ((2 ^ (3240 * (q % 2182950) + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (3240 * q + 2705)).choose 22) = true := by
  apply (periodic_column (t := 90) (l := 3536379000) (d := 2143861251406875) (z := 19)
    (ds := spec22) (by omega) (by decide) period22 (by decide)
    (fun e => by rw [pow_add]; exact falling22 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (3240 * q + 2705 - 90) % (3536379000 + 3536379000) + 90 = 3240 * (q % 2182950) + 2705 by omega]
  exact hc

private lemma lift23 (q : ℕ)
    (hc : (Nat.digits 2 ((2 ^ (3240 * (q % 2182950) + 2705)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (3240 * q + 2705)).choose 23) = true := by
  apply (periodic_column (t := 90) (l := 3536379000) (d := 49308808782358125) (z := 19)
    (ds := spec23) (by omega) (by decide) period23 (by decide)
    (fun e => by rw [pow_add]; exact falling23 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (3240 * q + 2705 - 90) % (3536379000 + 3536379000) + 90 = 3240 * (q % 2182950) + 2705 by omega]
  exact hc

private def checkRows21 (orbs : List Orbit) : List ℕ → List (List StepRef) → Bool
  | [], [] => true
  | r :: rs, ws :: wss => checkRow21 orbs (3240 * r + 2705 - 90) ws && checkRows21 orbs rs wss
  | _, _ => false

private theorem checkRows21_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)},
      checkRows21 orbs rs wss = true →
        ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0
  | [], [], _, _, hr => by cases hr
  | r0 :: rs, ws :: wss, h, r, hr => by
    simp only [checkRows21, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have h1 := checkRow21_sound horbs h.1
      rwa [show 3240 * r + 2705 - 90 + 90 = 3240 * r + 2705 by omega] at h1
    · exact checkRows21_sound horbs h.2 r hr'
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h

set_option maxRecDepth 4096 in
private def orb0 : Orbit := (21, 19, [
  (5,20,1), (6,19,0)
])
private lemma orb0_ok : OrbitValid orb0 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb1 : Orbit := (20369349, 6710794, [
  (1175,20216150,1), (2520,6710794,1)
])
private lemma orb1_ok : OrbitValid orb1 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10693908225, 4445226724, [
  (1175,8215977557,0), (2520,10556031424,0), (3695,577471682,0), (5040,5972927899,1), (6215,3632874032,1), (7560,1389824374,0), 
  (8735,6688276382,1), (10080,7500629074,0), (11255,9743678732,0), (12600,2917525549,1), (13775,2105172857,0), (15120,9028330249,0), 
  (16295,5160575207,1), (17640,4445226724,0)
])
private lemma orb2_ok : OrbitValid orb2 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (19249034805, 568845259, [
  (22680,11568293719,1), (45360,3318707374,0), (68040,14318155834,0), (86855,17767707767,0), (90720,6068569489,1), (113400,17068017949,0), 
  (136080,8818431604,0), (158760,568845259,0)
])
private lemma orb3_ok : OrbitValid orb3 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (97987168125, 79030205621, [
  (222935,79698424153,1), (1016735,94940872528,0), (1701000,74364149996,0), (1867235,20283982528,0), (1923935,28371812278,1), (2324700,56322068246,0), 
  (2551500,23037538121,1), (2717735,43614260653,0), (3402000,69698094371,1), (3568235,66944538778,1), (3624935,75032368528,0), (4025700,51656012621,0), 
  (4418735,90274816903,0), (4475435,375478528,0), (4876200,329400746,0), (5103000,65032038746,0), (5325935,23705756653,1), (5726700,46989956996,1), 
  (5953500,13705426871,1), (6176435,47036034778,1), (6804000,60365983121,1), (7026935,70366312903,0), (7654500,9039371246,1), (7820735,85608761278,1), 
  (7877435,93696591028,0), (8278200,88984457621,1), (8505000,55699927496,1), (9128700,37657845746,0), (10206000,51033871871,0), (10428935,65700257278,1), 
  (11279435,89030535403,1), (11907000,46367816246,0), (12073235,6285815653,1), (12129935,14373645403,1), (13381200,74986290746,0), (13608000,41701760621,0), 
  (13774235,52946371903,0), (13830935,61034201653,1), (14231700,23659678871,0), (14458500,88362316871,1), (14624735,76276650028,0), (14681435,84364479778,0), 
  (15309000,37035704996,1), (16783200,65654179496,1), (17232935,56368146028,0), (17860500,79030205621,1)
])
private lemma orb4_ok : OrbitValid orb4 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (97987168125, 32114224253, [
  (222935,91748423854,1), (850500,92772947378,0), (1073435,73084201354,0), (1587600,8161805378,0), (1701000,55444502378,1), (1923935,54419978854,0), 
  (2551500,18116057378,1), (2831135,47576430604,0), (3402000,78774780503,0), (3681635,28912208104,1), (4139100,92150806628,1), (4252500,41446335503,0), 
  (4475435,96414479479,0), (4532135,10247985604,1), (5103000,4117890503,0), (5325935,77750256979,1), (5953500,64776613628,1), (6233135,70906708729,1), 
  (6804000,27448168628,1), (7026935,40421811979,1), (7654500,88106891753,0), (7877435,21757589479,1), (8391600,3495749753,1), (8727935,3093366979,0), 
  (9578435,82416312604,1), (9635135,94236986854,1), (10092600,26826027878,0), (10206000,74108724878,0), (11279435,45087867604,1), (11907000,97439003003,0), 
  (12186635,38244319354,1), (12644100,12827861003,1), (12757500,60110558003,1), (12980435,7759422604,0), (13037135,19580096854,0), (13830935,87082368229,0), 
  (14345100,36158139128,0), (14681435,68418145729,0), (15588635,61574597479,0), (16046100,59488417253,0), (16159500,8783946128,0), (16896600,22159972253,1), 
  (17232935,12425478229,0), (17289635,24246152479,0), (17747100,82818695378,0), (17860500,32114224253,0)
])
private lemma orb5_ok : OrbitValid orb5 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (141537020625, 22254572051, [
  (33935,105396567268,1), (94500,130092302051,0), (128435,17778411643,0), (222935,71697276643,0), (283500,62693720801,0), (317435,125616141643,1), 
  (371700,87855857801,1), (386735,14183820643,1), (472500,136832160176,1), (567000,103132869551,1), (575735,122021550643,0), (600935,4298695393,1), 
  (661500,69433578926,1), (670235,34403395018,1), (695435,58217560393,1), (756000,35734288301,1), (789935,112136425393,1), (844200,60896425301,1), 
  (850500,2034997676,0), (978935,78437134768,0), (1033200,135034864676,0), (1039500,76173437051,1), (1073435,132355999768,0), (1127700,101335574051,0), 
  (1134000,42474146426,0), (1142735,20923678768,0), (1237235,74842543768,1), (1316700,33936992801,1), (1323000,116612585801,1), (1331735,128761408768,0), 
  (1356935,11038553518,1), (1411200,237702176,1), (1417500,82913295176,0), (1426235,41143253143,0), (1451435,64957418518,0), (1505700,108075432176,1), 
  (1512000,49214004551,1), (1520735,95062118143,0), (1640435,31258127893,1), (1694700,40676850926,1), (1795500,89653153301,1), (1829435,139095857893,1), 
  (1883700,114815290301,1), (1898735,27663536893,0), (1923935,51477702268,1), (1984500,22254572051,0)
])
private lemma orb6_ok : OrbitValid orb6 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (293961504375, 171182985142, [
  (1923935,139738259756,0), (7026935,251723594756,1), (9578435,13754757881,1), (9748535,76279903256,1), (11907000,105858206392,1), (12129935,69747425381,0), 
  (17232935,181732760381,0), (17403035,244257905756,0), (17860500,73195817017,1), (19954535,6289068881,1), (24887435,55749258506,1), (27438935,111741926006,0), 
  (29767500,7871038267,1), (29990435,167734593506,1), (32712035,286252406381,1), (35093435,279719928506,0), (35263535,48283569506,1), (35721000,269170153267,1), 
  (40196435,97743759131,0), (42918035,216261572006,0), (45299435,209729094131,1), (45469535,272254239506,1), (47628000,203845374517,1), (47850935,265721761631,0), 
  (48021035,34285402631,0), (50402435,27752924756,1), (52953935,83745592256,0), (53124035,146270737631,0), (53581500,171182985142,0)
])
private lemma orb7_ok : OrbitValid orb7 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (293961504375, 67528052111, [
  (2551500,291498722111,1), (5103000,221507887736,1), (5783400,261635966111,0), (7654500,151517053361,0), (11279435,260150865598,0), (13437900,51663462986,1), 
  (15309000,235506054611,1), (15989400,275634132986,1), (17232935,31514139973,0), (17860500,165515220236,1), (22963500,25533551486,1), (23643900,65661629861,1), 
  (25515000,249504221486,0), (28066500,179513387111,0), (28746900,219641465486,1), (29139935,162163697473,0), (30618000,109522552736,1), (35093435,227488476223,1), 
  (35721000,263502388361,0), (38952900,233639632361,0), (40824000,123520719611,0), (41504400,163648797986,0), (43375500,53529885236,0), (44055900,93657963611,1), 
  (45927000,277500555236,0), (47000435,64176529348,1), (49158900,247637799236,0), (52953935,129501308098,0), (53581500,67528052111,1)
])
private lemma orb8_ok : OrbitValid orb8 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (881884513125, 287108176171, [
  (1923935,108782127803,0), (9578435,654710635928,1), (17232935,318754630928,0), (20805035,44390560178,0), (22963500,35141172421,1), (24887435,864683139053,1), 
  (28459535,590319068303,0), (36114035,254363063303,1), (40196435,192771129053,1), (43768535,800291571428,0), (45927000,665058681796,0), (51423035,464335566428,0), 
  (63159935,66787627178,1), (68890500,413091678046,1), (70814435,612716135303,1), (78468935,276760130303,0), (86123435,822688638428,0), (89695535,548324567678,0), 
  (91854000,161124674296,1), (93777935,486732633428,0), (112659035,422341065803,1), (114817500,791042183671,1), (124395935,24793126553,1), (132050435,570721634678,1), 
  (137781000,539075179921,1), (143277035,842286072053,0), (147359435,780694137803,1), (150931535,506330067053,1), (155013935,444738132803,1), (160744500,287108176171,0)
])
private lemma orb9_ok : OrbitValid orb9 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (1273833185625, 238602125194, [
  (1530900,347787826819,1), (1923935,393734698892,1), (2551500,420578294569,0), (4082400,529763996194,1), (4475435,1121639376392,0), (5103000,602554463944,0), 
  (6633900,711740165569,0), (7026935,575710868267,1), (7654500,784530633319,1), (9578435,29782360142,1), (10206000,966506802694,0), (11736900,1075692504319,0), 
  (12129935,757687037642,1), (12757500,1148482972069,0), (14288400,1257668673694,0), (14681435,211758529517,1), (15309000,56625955819,1), (16839900,165811657444,1), 
  (17232935,939663207017,0), (17860500,238602125194,1)
])
private lemma orb10_ok : OrbitValid orb10 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1273833185625, 771189971767, [
  (510300,334447165267,0), (903335,662037422381,0), (1923935,225294615881,0), (2551500,1135142310517,0), (3061800,698399504017,0), (3454835,844013591756,1), 
  (4475435,407270785256,0), (5103000,225261463642,1), (5613300,1062351842767,1), (6006335,1025989761131,0), (7026935,589246954631,1), (7654500,589213802392,0), 
  (8164800,152470995892,1), (9578435,771223124006,1), (10206000,953166141142,1), (10716300,516423334642,0), (11109335,116108914256,0), (12129935,953199293381,1), 
  (12757500,43285294267,0), (13267800,880375673392,1), (13660835,298085083631,1), (14681435,1135175462756,0), (15309000,407237633017,0), (16212335,480061253006,1), 
  (17232935,43318446506,1), (17860500,771189971767,1)
])
private lemma orb11_ok : OrbitValid orb11 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1273833185625, 129914802848, [
  (226800,728414204348,1), (619835,838303012189,1), (1073435,162969228064,1), (1077300,425120588723,1), (1927800,121826973098,1), (2320835,535009396564,1), 
  (2551500,493867141598,0), (3171335,1020279181564,1), (3402000,190573525973,1), (3624935,344945397439,0), (3628800,789072927473,1), (4252500,1161113095973,1), 
  (4475435,830215182439,0), (4872335,716985565939,1), (5325935,41651781814,1), (5953500,554525864723,0), (7026935,1012191351814,0), (7030800,849731650598,1), 
  (7654500,1221771819098,0), (7877435,223627951189,0), (9124835,595668119689,0), (9355500,615184587848,1), (9578435,1194167521189,0), (9582300,1213683989348,0), 
  (10206000,311890972223,1), (10428935,405604120564,0), (10432800,910390373723,1), (11056500,8597356598,0), (11279435,890873905564,1), (11907000,979136926598,1), 
  (12129935,102310504939,0), (12757500,675843310973,0), (12980435,587580289939,0), (13377335,474350673439,1), (14458500,69256079723,1), (14681435,284286674314,1), 
  (14685300,667755481223,0), (15078335,171057057814,1), (15309000,1039795649723,0), (15535800,364461865598,1), (16159500,736502034098,0), (16382435,1254826244314,1), 
  (16779335,1141596627814,0), (17232935,466262843689,0), (17629835,353033227189,0), (17860500,129914802848,1)
])
private lemma orb12_ok : OrbitValid orb12 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (3821499556875, 2983716675083, [
  (52835,749378897794,0), (1923935,2945224674919,1), (2211300,2267943742208,1), (2551500,981978811958,1), (4475435,33605964919,0), (5103000,2801740505708,0), 
  (5155835,2569140591544,1), (7314300,2085967572833,0), (7654500,800002642583,1), (9578435,1853367658669,0), (10206000,2619764336333,0), (12417300,1903991403458,0), 
  (12757500,618026473208,0), (14681435,3673129352419,1), (14968800,3723753097208,0), (15309000,2437788166958,1), (17232935,761510642419,1), (17520300,1722015234083,0), 
  (17860500,436050303833,0), (17913335,3297045269044,0), (20412000,2255811997583,0), (22335935,2581272336169,0), (22623300,1540039064708,0), (22963500,254074134458,1), 
  (29990435,1489415319919,0), (30277800,3177824589083,1), (30618000,1891859658833,1), (30670835,203450389669,1), (32541935,2399296166794,1), (35093435,3309177013669,0), 
  (35721000,1709883489458,1), (35773835,2023212083419,1), (38272500,3529645183208,1), (40196435,1307439150544,1), (40876835,21474220294,0), (42747935,2217319997419,1), 
  (43035300,812134387208,0), (43428335,931355067169,1), (45979835,1841235914044,1), (47850935,215582134294,1), (48138300,630158217833,1), (48478500,3165692844458,0), 
  (50402435,1125462981169,1), (51082835,3660997607794,0), (52953935,2035343828044,0), (53581500,2983716675083,1)
])
private lemma orb13_ok : OrbitValid orb13 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (11464498670625, 4469278528714, [
  (7654500,8836706593714,1), (12640235,10063396550252,0), (14798700,2977073939839,0), (17232935,4494925767377,0), (22963500,6107064053089,1), (30107700,247431399214,0), 
  (35603735,5150039977127,0), (37762200,4614859464214,0), (38272500,3377421512464,1), (40196435,11046067864877,1), (45927000,7744849577464,1), (53071200,1885216923589,0), 
  (53581500,647778971839,0), (58567235,236683404002,1), (60725700,6252644988589,0), (61236000,5015207036839,1), (63159935,6132711291752,1), (68380200,10620073053589,0), 
  (68890500,9382635101839,1), (81530735,6787825501502,1), (83689200,7890430512964,1), (84199500,6652992561214,1), (86123435,1219354718627,1), (91854000,11020420626214,0), 
  (98998200,5160787972339,0), (107163000,8290778085589,0), (109086935,7770496816127,1), (114817500,1193707479964,0), (122472000,5561135544964,0), (127457735,8425611025877,1), 
  (132050435,2857140243002,0), (137270700,4068930956089,1), (145435500,7198921069339,0), (150421235,3512254452752,1), (155013935,9408282340502,0), (160744500,4469278528714,1)
])
private lemma orb14_ok : OrbitValid orb14 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (11464498670625, 8663499274862, [
  (1923935,1356336367966,1), (9068135,8489802207466,0), (17232935,10091192497966,1), (18881100,10337680033112,1), (22963500,474571652987,0), (24887435,2994121892341,1), 
  (26535600,7608037492487,0), (30618000,9209427782987,1), (34190100,4878394951862,1), (40196435,264479351716,1), (41844600,2148752411237,1), (45927000,3750142701737,0), 
  (47340635,7397945191216,0), (49499100,10883608541237,0), (53581500,1020500161112,0), (55505435,8999335481716,0), (61236000,9755356291112,0), (63159935,1902264876091,1), 
  (70814435,6269692941091,1), (78468935,10637121006091,0), (84199500,1566428669237,0), (85613135,6306088174966,1), (86123435,3540050400466,1), (87771600,8699894508737,1), 
  (91854000,10301284799237,1), (95426100,5970251968112,0), (99508500,7571642258612,1), (100922135,3576445634341,1), (101432435,810407859841,0), (107163000,4841999717987,0), 
  (108576635,7943873699341,1), (109086935,5177835924841,1), (110735100,510966886862,1), (114817500,2112357177362,1), (122472000,10847213307362,1), (123885635,5214231158716,0), 
  (124395935,2448193384216,1), (131540135,9581659223716,0), (132050435,6815621449216,0), (137781000,5387928226112,0), (139194635,2484588618091,0), (139704935,11183049514216,1), 
  (149007600,9791751524987,0), (153090000,11393141815487,1), (154503635,11219444748091,0), (160744500,8663499274862,0)
])
private lemma orb15_ok : OrbitValid orb15 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (11464498670625, 2298851925164, [
  (15309000,1752923417039,1), (17232935,7792426858477,1), (22963500,7212208498289,0), (30618000,1206994908914,0), (34700400,10233012909914,0), (40196435,4516855809727,0), 
  (42354900,4227799320539,1), (45927000,661066400789,1), (53581500,6120351482039,0), (61236000,115137892664,0), (63159935,1241284760977,1), (65318400,9141155893664,0), 
  (68890500,5574422973914,0), (76545000,11033708055164,1), (86123435,9430212382852,1), (91854000,10487779547039,0), (95936400,8049298877414,0), (107163000,9941851038914,0), 
  (109086935,6154641334102,1), (111245400,7503370369289,1), (118899900,1498156779914,1), (122472000,9395922530789,0), (126554400,6957441861164,1), (130126500,3390708941414,0), 
  (132050435,2879070285352,1), (137781000,8849994022664,1), (149517900,406299763664,0), (155013935,11067997907227,0), (157172400,5865584844914,1), (160744500,2298851925164,1)
])
private lemma orb16_ok : OrbitValid orb16 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (64965492466875, 61604370157298, [
  (1923935,60243909576289,1), (6686735,27039324537664,1), (8845200,3238546766423,1), (11789735,23945729658289,1), (12129935,54056719817539,0), (15309000,43042800881048,1), 
  (17232935,50963124938164,1), (19051200,55829659715798,0), (20412000,36855611122298,1), (22335935,47869530058789,0), (24154200,49642469957048,1), (25515000,30668421363548,1), 
  (27438935,44775935179414,1), (29257200,43455280198298,1), (32201735,11571350140789,1), (32541935,41682340300039,0), (35721000,18294041846048,0), (37644935,38588745420664,1), 
  (45927000,5919662328548,0), (47510735,2290565502664,1), (47850935,32401555661914,1), (49669200,18706521163298,1), (51030000,64697965036673,0), (52953935,29307960782539,0), 
  (56133000,58510775277923,0), (59875200,6332141645798,0), (61236000,52323585519173,1), (71442000,39949206001673,0), (73025735,51788083572664,0), (73365935,16933581265039,1), 
  (75184200,52736064836423,0), (76545000,33762016242923,1), (78128735,48694488693289,1), (78468935,13839986385664,1), (80287200,46548875077673,1), (83231735,45600893813914,0), 
  (83571935,10746391506289,1), (88334735,42507298934539,0), (88674935,7652796626914,0), (91854000,15200446966673,0), (93437735,39413704055164,0), (93777935,4559201747539,1), 
  (95596200,27987305801423,1), (96957000,9013257207923,1), (102060000,2826067449173,0), (107163000,61604370157298,1)
])
private lemma orb17_ok : OrbitValid orb17 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (194896477400625, 179627194021097, [
  (1923935,90305596950571,1), (17232935,164551874055571,1), (30618000,86819347639847,0), (41844600,156734591913722,0), (45927000,40415424449222,0), (54995135,113816918033821,1), 
  (57153600,110330668723097,0), (61236000,188907978659222,1), (63159935,192394227969946,0), (70304135,188063195138821,0), (78468935,71744027674321,0), (85613135,67412994843196,1), 
  (91854000,96100132277972,0), (100922135,141659271948196,1), (107163000,49696209087347,0), (109086935,25340104483696,1), (116231135,21009071652571,0), (122472000,3292285896722,1), 
  (124395935,99586381588696,0), (133698600,73207530170597,1), (137781000,151784840106722,0), (139704935,173832658693696,1), (149007600,26803606979972,1), (153090000,105380916916097,1), 
  (183708000,12573070534847,0), (185631935,6778535207446,0), (192776135,2447502376321,0), (194934600,82488314808722,1), (200940935,81024812312446,1), (208085135,76693779481321,0), 
  (214326000,114661701554222,1), (216249935,155271089417446,1), (231558935,34620889121821,1), (238703135,30289856290696,1), (244944000,21853855172972,1), (246867935,108867166226821,1), 
  (256170600,91769099446847,1), (260253000,170346409382972,1), (262176935,183113443331821,0), (275562000,123942486192347,1), (286788600,193857730466222,0), (292794935,136709520141196,0), 
  (302097600,147453807275597,1), (315248135,11728287014446,0), (317406600,101049884084972,1), (321489000,179627194021097,1)
])
private lemma orb18_ok : OrbitValid orb18 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (194896477400625, 1, [
  (17232935,168559342114118,1), (47850935,75751495732868,0), (59077535,2742656579618,1), (63159935,29347572542243,1), (78468935,177840126752243,1), (89695535,104831287598993,1), 
  (105004535,58427364408368,0), (109086935,85032280370993,0), (120313535,12023441217743,0), (124395935,38628357180368,0), (139704935,187120911390368,1), (155013935,140716988199743,1), 
  (166240535,67708149046493,0), (170322935,94313065009118,1), (181549535,21304225855868,1), (200940935,1505218627868,1), (231558935,103593849647243,1), (258094535,179077564703993,1), 
  (262176935,10786003265993,1), (273403535,132673641513368,1), (277485935,159278557475993,1), (292794935,112874634285368,0), (319330535,188358349342118,1), (321489000,1,1)
])
private lemma orb19_ok : OrbitValid orb19 := checkOrbit_sound (by decide +kernel)

private def orbitTable : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19]

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  valid_cons orb0_ok (valid_cons orb1_ok (valid_cons orb2_ok (valid_cons orb3_ok (valid_cons orb4_ok (valid_cons orb5_ok (valid_cons orb6_ok (valid_cons orb7_ok (valid_cons orb8_ok (valid_cons orb9_ok (valid_cons orb10_ok (valid_cons orb11_ok (valid_cons orb12_ok (valid_cons orb13_ok (valid_cons orb14_ok (valid_cons orb15_ok (valid_cons orb16_ok (valid_cons orb17_ok (valid_cons orb18_ok (valid_cons orb19_ok (fun _ h => nomatch h))))))))))))))))))))

private def list21 : List ℕ := [5318, 14768, 24218, 32408, 33668, 43118, 51308, 52568, 62018, 71468, 79658, 80918, 90368, 98558, 117458, 118718, 126908, 136358, 137618, 147068, 155258, 183608, 184868]
private def list22 : List ℕ := [4058, 13508, 22958, 60758, 109268, 128168, 156518, 174158, 194318, 202508, 221408, 240308, 268658, 287558, 344258, 363158, 364418, 372608, 392768, 400958, 410408, 457658, 504908, 553418, 561608, 562868, 589958, 608858, 618308, 656108, 665558, 704618, 723518, 741158, 751868, 789668, 807308, 835658, 854558, 882908, 903068, 939608, 950318, 958508, 959768, 967958, 986858, 988118, 996308, 1062458, 1092068, 1138058, 1148768, 1158218, 1185308, 1186568, 1251458, 1279808, 1290518, 1336508, 1347218, 1356668, 1364858, 1366118, 1459358, 1488968, 1545668, 1555118, 1563308, 1564568, 1591658, 1601108, 1610558, 1648358, 1687418, 1695608, 1696868, 1715768, 1733408, 1753568, 1761758, 1781918, 1799558, 1827908, 1846808, 1875158, 1895318, 1914218, 1942568, 1960208, 1980368, 1988558, 1998008, 2026358, 2045258, 2054708, 2092508, 2093768, 2112668, 2130308, 2141018, 2150468, 2178818]
private def list23 : List ℕ := [41858, 70208, 89108, 145808, 164708, 165968, 175418, 259208, 307718, 391508, 419858, 467108, 496718, 506168, 525068, 542708, 571058, 572318, 599408, 684458, 703358, 760058, 769508, 770768, 788408, 797858, 901808, 921968, 969218, 1015208, 1034108, 1156958, 1232558, 1298708, 1318868, 1355408, 1383758, 1385018, 1393208, 1402658, 1412108, 1431008, 1449908, 1478258, 1553858, 1582208, 1657808, 1780658, 1790108, 1809008, 1885868, 1931858, 1961468, 1979108, 2007458, 2159918, 2177558]
private def listRem : List ℕ := [99818, 108008, 193058, 211958, 298268, 306458, 326618, 354968, 373868, 438758, 486008, 591218, 637208, 695168, 761318, 816758, 864008, 893618, 1005758, 1053008, 1081358, 1100258, 1101518, 1120418, 1166408, 1167668, 1194758, 1204208, 1213658, 1260908, 1299968, 1497158, 1498418, 1517318, 1534958, 1583468, 1629458, 1676708, 1744118, 1752308, 1763018, 1856258, 1894058, 1950758, 1952018, 2073608, 2084318, 2149208, 2158658]

private lemma col21_ok : checkRows21 orbitTable list21 [
  [(0,0,0),(0,0,1),(1,0,1),(3,0,4),(2,0,13),(10,0,19),(11,0,25),(14,0,4),(15,0,3),(4,0,45),(5,0,43),(7,0,7),(8,0,9),(9,0,3),(16,0,2),(12,0,44),(6,0,31),(13,0,17),(17,0,7),(18,0,2),(19,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,4),(2,8,3),(10,17,10),(11,4,22),(14,16,27),(15,8,20),(4,3,38),(5,2,34),(7,9,6),(8,21,18),(9,11,20),(16,1,11),(12,41,26),(6,16,20),(13,4,43),(17,12,30),(18,3,11),(19,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,4),(2,2,7),(10,14,2),(11,8,18),(14,29,10),(15,17,42),(4,9,30),(5,5,24),(7,18,2),(8,14,28),(9,19,2),(16,4,19),(12,35,10),(6,37,12),(13,6,25),(17,23,10),(18,8,22),(19,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,4),(2,8,3),(10,12,10),(11,20,17),(14,18,2),(15,9,41),(4,15,8),(5,23,18),(7,23,22),(8,27,26),(9,11,28),(16,21,11),(12,4,43),(6,36,30),(13,37,35),(17,3,2),(18,43,12),(19,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,4),(2,10,11),(10,11,13),(11,12,14),(14,5,31),(15,25,10),(4,16,22),(5,7,13),(7,0,1),(8,7,9),(9,25,17),(16,8,28),(12,32,36),(6,5,4),(13,9,10),(17,32,34),(18,13,29),(19,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,4),(2,4,1),(10,9,5),(11,15,11),(14,22,17),(15,35,29),(4,21,11),(5,9,1),(7,9,26),(8,1,18),(9,5,1),(16,10,6),(12,28,20),(6,22,42),(13,11,36),(17,45,13),(18,18,39),(19,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,4),(2,10,11),(10,7,13),(11,1,10),(14,6,7),(15,26,28),(4,26,37),(5,27,39),(7,13,17),(8,12,16),(9,25,26),(16,27,28),(12,40,8),(6,21,11),(13,41,1),(17,26,4),(18,4,30),(19,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,4),(2,12,5),(10,6,16),(11,19,7),(14,33,35),(15,44,1),(4,27,1),(5,12,36),(7,18,21),(8,23,28),(9,14,16),(16,14,15),(12,22,3),(6,41,35),(13,13,22),(17,9,37),(18,24,1),(19,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,4),(2,6,9),(10,3,8),(11,23,3),(14,11,23),(15,5,18),(4,29,42),(5,15,25),(7,0,19),(8,17,9),(9,22,29),(16,16,25),(12,19,31),(6,10,23),(13,16,2),(17,19,16),(18,25,9),(19,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,4),(2,0,13),(10,0,19),(11,0,25),(14,26,4),(15,15,37),(4,32,31),(5,17,16),(7,9,16),(8,10,18),(9,0,15),(16,18,2),(12,16,15),(6,29,15),(13,19,30),(17,28,39),(18,31,19),(19,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,4),(2,6,9),(10,18,8),(11,13,24),(14,12,34),(15,7,36),(4,35,10),(5,32,8),(7,13,10),(8,20,16),(9,22,12),(16,5,25),(12,27,2),(6,28,34),(13,3,39),(17,14,29),(18,20,10),(19,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,4),(2,8,3),(10,17,10),(11,4,22),(14,1,27),(15,21,6),(4,36,25),(5,19,3),(7,18,14),(8,2,28),(9,11,27),(16,22,11),(12,12,42),(6,2,6),(13,21,14),(17,44,18),(18,35,26),(19,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,4),(2,2,7),(10,14,2),(11,8,18),(14,19,10),(15,34,23),(4,43,14),(5,21,38),(7,0,11),(8,25,9),(9,19,13),(16,26,19),(12,7,23),(6,19,45),(13,24,40),(17,6,42),(18,40,36),(19,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,4),(2,8,3),(10,12,10),(11,20,17),(14,3,2),(15,24,22),(4,44,41),(5,37,31),(7,5,4),(8,6,5),(9,11,10),(16,12,11),(12,18,14),(6,18,14),(13,8,7),(17,35,33),(18,28,27),(19,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,4),(2,10,11),(10,7,13),(11,1,10),(14,32,7),(15,43,13),(4,6,24),(5,40,10),(7,23,28),(8,22,26),(9,25,8),(16,17,28),(12,11,21),(6,7,44),(13,12,20),(17,11,36),(18,37,44),(19,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,4),(2,12,5),(10,6,16),(11,19,7),(14,24,35),(15,12,32),(4,7,34),(5,28,6),(7,0,3),(8,4,9),(9,14,24),(16,3,15),(12,39,17),(6,25,17),(13,27,34),(17,40,21),(18,5,16),(19,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,4),(2,4,1),(10,4,5),(11,5,6),(14,8,30),(15,4,31),(4,12,13),(5,42,44),(7,5,25),(8,15,5),(9,5,21),(16,20,6),(12,5,6),(6,24,38),(13,15,44),(17,22,15),(18,41,6),(19,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,4),(2,12,5),(10,1,16),(11,9,2),(14,25,14),(15,14,2),(4,18,2),(5,45,35),(7,13,20),(8,8,16),(9,14,7),(16,23,15),(12,1,34),(6,43,26),(13,18,28),(17,31,38),(18,45,17),(19,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,4),(2,0,13),(10,0,19),(11,0,25),(14,13,4),(15,30,19),(4,19,17),(5,30,29),(7,18,27),(8,19,28),(9,0,23),(16,9,2),(12,30,29),(6,13,1),(13,31,45),(17,17,24),(18,15,33),(19,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,4),(2,8,3),(10,17,10),(11,4,22),(14,28,27),(15,40,39),(4,23,5),(5,33,20),(7,0,24),(8,11,9),(9,11,9),(16,13,11),(12,25,13),(6,33,39),(13,33,29),(17,27,1),(18,21,42),(19,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,4),(2,0,13),(10,15,19),(11,16,21),(14,15,20),(15,33,38),(4,28,33),(5,4,14),(7,5,15),(8,24,5),(9,0,4),(16,29,2),(12,37,45),(6,32,8),(13,23,38),(17,8,41),(18,7,34),(19,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,4),(2,10,11),(10,7,13),(11,1,10),(14,21,7),(15,11,45),(4,39,4),(5,11,26),(7,5,8),(8,3,5),(9,25,18),(16,7,28),(12,24,38),(6,40,27),(13,26,32),(17,43,20),(18,23,14),(19,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,4),(2,12,5),(10,6,16),(11,19,7),(14,9,35),(15,27,16),(4,40,20),(5,41,22),(7,9,12),(8,13,18),(9,14,6),(16,24,15),(12,9,33),(6,9,3),(13,42,5),(17,25,5),(18,38,32),(19,0,21),(0,0,0)]
] = true := by decide +kernel

private lemma column21 : ∀ r ∈ list21,
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 :=
  checkRows21_sound orbitTable_ok col21_ok

private lemma route (q : ℕ) (hq : q % 9450 ∈ ([4058, 5318] : List ℕ)) :
    q % 198450 ∈ list21 ∨ q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([4058, 5318] : List ℕ), ∀ j : Fin 231,
      (r0 + 9450 * j.val) % 198450 ∈ list21 ∨ r0 + 9450 * j.val ∈ list22 ∨
      r0 + 9450 * j.val ∈ list23 ∨ r0 + 9450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 9450) hq ⟨(q / 9450) % 231, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 9450 + 9450 * (q / 9450 % 231) = q % 2182950 := by omega
  have h2 : (q % 9450 + 9450 * (q / 9450 % 231)) % 198450 = q % 198450 := by omega
  rwa [h2, h1] at h

def H1 : Prop :=
  ∀ r ∈ ([4058, 13508, 22958, 60758, 109268, 128168, 156518, 174158, 194318, 202508, 221408, 240308, 268658, 287558, 344258, 363158, 364418, 372608, 392768, 400958, 410408, 457658, 504908, 553418, 561608, 562868, 589958, 608858, 618308, 656108, 665558, 704618, 723518, 741158, 751868, 789668, 807308, 835658, 854558, 882908, 903068, 939608, 950318, 958508, 959768, 967958, 986858, 988118, 996308, 1062458, 1092068, 1138058, 1148768, 1158218, 1185308, 1186568, 1251458, 1279808, 1290518, 1336508, 1347218, 1356668, 1364858, 1366118, 1459358, 1488968, 1545668, 1555118, 1563308, 1564568, 1591658, 1601108, 1610558, 1648358, 1687418, 1695608, 1696868, 1715768, 1733408, 1753568, 1761758, 1781918, 1799558, 1827908, 1846808, 1875158, 1895318, 1914218, 1942568, 1960208, 1980368, 1988558, 1998008, 2026358, 2045258, 2054708, 2092508, 2093768, 2112668, 2130308, 2141018, 2150468, 2178818] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

def H2 : Prop :=
  ∀ r ∈ ([41858, 70208, 89108, 145808, 164708, 165968, 175418, 259208, 307718, 391508, 419858, 467108, 496718, 506168, 525068, 542708, 571058, 572318, 599408, 684458, 703358, 760058, 769508, 770768, 788408, 797858, 901808, 921968, 969218, 1015208, 1034108, 1156958, 1232558, 1298708, 1318868, 1355408, 1383758, 1385018, 1393208, 1402658, 1412108, 1431008, 1449908, 1478258, 1553858, 1582208, 1657808, 1780658, 1790108, 1809008, 1885868, 1931858, 1961468, 1979108, 2007458, 2159918, 2177558] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

def H3 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([99818, 108008, 193058, 211958, 298268, 306458, 326618, 354968, 373868, 438758, 486008, 591218, 637208, 695168, 761318, 816758, 864008, 893618, 1005758, 1053008, 1081358, 1100258, 1101518, 1120418, 1166408, 1167668, 1194758, 1204208, 1213658, 1260908, 1299968, 1497158, 1498418, 1517318, 1534958, 1583468, 1629458, 1676708, 1744118, 1752308, 1763018, 1856258, 1894058, 1950758, 1952018, 2073608, 2084318, 2149208, 2158658] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2705)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2705)).choose k) = true

theorem main : H1 → H2 → H3 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro h22 h23 hrem q hq
  have hq' : q % 9450 ∈ ([4058, 5318] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 2705) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h
  · exact witness _ 21 (by decide) (by omega) (lift21 q (column21 _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22 _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
