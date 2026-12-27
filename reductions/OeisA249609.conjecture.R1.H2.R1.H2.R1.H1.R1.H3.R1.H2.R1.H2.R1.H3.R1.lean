import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- Column-21 shared-orbit binary long-division proof and column-22/23 reduction
   for OeisA249609 progression 3240*q + 2705 on 5 classes mod 9450.
   Unconditionally proves 57/105 mod-198450 lifts via column 21 inline, and reduces the rest to
   H1 (297 finite column-22 checks), H2 (117 finite column-23 checks), and H3 (114 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1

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
private def orb2 : Orbit := (10693908225, 2917525549, [
  (1175,2105172857,1), (2520,9028330249,1), (3695,5160575207,0), (5040,4445226724,1), (6215,8215977557,1), (7560,10556031424,1), 
  (8735,577471682,1), (10080,5972927899,0), (11255,3632874032,0), (12600,1389824374,1), (13775,6688276382,0), (15120,7500629074,1), 
  (16295,9743678732,1), (17640,2917525549,0)
])
private lemma orb2_ok : OrbitValid orb2 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (19249034805, 14318155834, [
  (18815,17767707767,0), (22680,6068569489,1), (45360,17068017949,0), (68040,8818431604,0), (90720,568845259,0), (113400,11568293719,1), 
  (136080,3318707374,0), (158760,14318155834,0)
])
private lemma orb3_ok : OrbitValid orb3 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (97987168125, 1787975171, [
  (45275,76705235878,0), (113400,34139294171,0), (120875,22164230128,1), (177575,30252059878,0), (340200,854764046,1), (895775,2048345878,1), 
  (963900,80799850421,0), (1028075,53582338003,0), (1368275,4122148378,1), (1663200,84325314671,0), (1701000,95109087671,0), (1746275,25378624003,1), 
  (1814400,29473238546,1), (1821875,68824786378,1), (2041200,94175876546,1), (2218775,27452426503,0), (2513700,32998702796,1), (2551500,43782475796,1), 
  (2596775,48708902128,1), (3515400,24807182921,1), (3522875,17498174503,1), (3742200,89509820921,1), (3780000,2306425796,0), (4052075,27659806753,1), 
  (4214700,28332647171,1), (4252500,39116420171,0), (4297775,95369458378,1), (4365900,71467739171,0), (4430075,48916282378,1), (4592700,38183209046,1), 
  (4630500,48966982046,0), (5103000,85776976421,0), (5216400,20141127296,1), (5223875,64158730753,0), (5280575,72246560503,1), (5443200,84843765296,1), 
  (5481000,95627538296,0), (5620775,22786370878,1), (5953500,34450364546,0), (6331500,44300926421,1), (6471275,46116649003,1), (6804000,81110920796,1), 
  (6917400,15475071671,0), (6924875,12832118878,1), (7144200,80177709671,1), (7321775,69446927128,0), (7454075,22993751128,1), (7699775,90703402753,0), 
  (7775375,36162397003,0), (7832075,44250226753,1), (8172275,92777205253,0), (8505000,76444865171,0), (9022775,18120315253,0), (9155075,69654307378,0), 
  (9533075,90910783003,1), (9733500,34968815171,1), (10005575,92984585503,0), (10168200,60995036546,0), (10251275,62707069003,0), (10546200,70845598421,0), 
  (10723775,64780871503,1), (10856075,18327695503,1), (11018700,9668424671,0), (11056500,20452197671,1), (11169900,52803516671,0), (11177375,31496341378,0), 
  (11234075,39584171128,0), (11434500,30302759546,1), (11574275,88111149628,1), (11869200,56328980921,1), (11907000,67112753921,0), (11952275,11380457128,0), 
  (12027875,54826619503,1), (12084575,62914449253,1), (12285000,76963315796,0), (12557075,64988251753,1), (12719700,5002369046,1), (12757500,15786142046,1), 
  (12870900,48137461046,0), (12878375,78156897628,1), (13097700,14852930921,1), (13135500,25636703921,1), (13275275,36784537753,0), (13407575,88318529878,0), 
  (13570200,51662925296,0), (13721400,94798017296,0), (13728875,3500007628,1), (13986000,72297260171,1), (14125775,60114815878,1), (14258075,13661639878,1), 
  (14420700,336313421,1), (14458500,11120086421,1), (14503775,81371291503,0), (14579375,26830285753,0), (14636075,34918115503,0), (14798700,10186875296,1), 
  (14976275,83445094003,0), (15108575,36991918003,1), (15309000,57780642671,1), (15486575,58248393628,0), (15826775,8788204003,0), (15959075,60322196128,0), 
  (16121700,93657425921,0), (16204775,30044679628,1), (16272900,38805349796,1), (16499700,5520819671,0), (16537500,16304592671,1), (17055275,53374957753,1), 
  (17123400,85465906046,0), (17130875,96821120128,1), (17187575,6921781753,1), (17350200,52181375921,0), (17388000,62965148921,1), (17860500,1787975171,1)
])
private lemma orb4_ok : OrbitValid orb4 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (97987168125, 80634290078, [
  (7475,52581207304,0), (139775,14838001804,0), (170100,53571167453,0), (517775,60980107429,1), (850500,43305845078,1), (857975,33916984804,1), 
  (914675,45737659054,1), (1020600,16242722453,0), (1235975,80059090429,1), (1323000,44342746328,1), (1368275,42315884929,0), (1840775,75496724929,1), 
  (1871100,76901445578,1), (2173500,7014301328,1), (2218775,23651662429,1), (2249100,38536099328,1), (2551500,66636123203,0), (2558975,94575707929,1), 
  (2608200,90277471703,1), (2615675,8409214054,1), (2691275,56832502429,0), (2721600,39573000578,0), (2936975,42730645429,1), (3099600,1207654328,0), 
  (3402000,29307678203,1), (3409475,75911485429,0), (3458700,52949026703,1), (3541775,38168279929,0), (3572100,2244555578,1), (3874500,30344579453,1), 
  (3919775,84310385554,1), (4252500,89966401328,0), (4316675,69067937179,1), (4392275,19504057429,0), (4725000,91003302578,0), (5159700,76279304828,1), 
  (5167175,50403714679,1), (5273100,25574833703,1), (5488475,84725146054,1), (5575500,53674857578,0), (5953500,15309511328,0), (5960975,19918817929,0), 
  (6010200,38950859828,0), (6338975,66060923554,1), (6471275,28317718054,1), (6501600,47868210578,1), (6860700,1622414828,1), (7276500,77005135703,0), 
  (7321775,9653495554,1), (7352100,10539765578,0), (7654500,38639789453,0), (7661975,80577541054,0), (7711200,62281137953,0), (7718675,92398215304,1), 
  (7794275,42834335554,0), (8202600,71198488703,1), (8512475,61913318554,0), (8561700,24952692953,1), (8569175,73733992804,1), (8675100,72235389953,0), 
  (8890475,10068256054,0), (9053100,33870043703,1), (9412200,85611416078,1), (9419675,55069770304,1), (9495275,5505890554,1), (9740975,89391201679,0), 
  (9828000,63006968828,1), (9873275,51647996179,0), (10206000,24641622578,0), (10270175,36405547804,0), (10345775,84828836179,0), (10678500,25678523828,1), 
  (10754100,57200321828,0), (11056500,85300345703,1), (11120675,17741325304,1), (11196275,66164613679,0), (11226600,58237223078,1), (11907000,47971900703,1), 
  (11914475,85243596679,1), (12292475,33398534179,0), (12764975,66579374179,1), (12814200,34284804203,0), (13142975,14734311679,1), (13275275,74978274304,1), 
  (13672175,59735825929,1), (14080500,72339080078,1), (14125775,56314051804,1), (14458500,33973733828,0), (14515200,57615082328,1), (14522675,41071603429,1), 
  (14598275,89494891804,1), (14843975,75393034804,0), (14931000,35010635078,1), (14976275,37649829304,1), (15006600,66532433078,0), (15309000,94632456953,0), 
  (15365700,20286637328,1), (15448775,70830669304,1), (15479100,67569334328,1), (15826775,18985606804,0), (15857100,29203988078,0), (16159500,57304011953,0), 
  (16166975,89909652304,0), (16223675,3743158429,1), (16329600,30240889328,1), (16544975,38064589804,1), (16632000,58340913203,1), (16677275,321384304,1), 
  (16707600,89862711203,1), (17017475,71245429804,0), (17066700,43616915453,1), (17180100,90899612453,1), (17527775,79644329929,0), (17860500,80634290078,0)
])
private lemma orb5_ok : OrbitValid orb5 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (141537020625, 25230094601, [
  (45275,108951218368,0), (56700,61625328476,0), (83075,73903956118,0), (139775,21333062743,1), (151200,27926037851,0), (152375,56829648868,1), 
  (177575,127822821118,0), (234275,75251927743,0), (239400,100267181726,0), (283500,65669243351,0), (333900,66567891101,0), (341375,23130358243,1), 
  (423275,41552637118,1), (428400,32868600476,0), (434700,68365186601,1), (461075,6505374868,1), (472500,139807682726,0), (517775,95471502118,0), 
  (530375,130968088243,0), (555575,60424239868,1), (617400,107007039851,0), (623700,966605351,1), (624875,43349932618,1), (661500,72409101476,1), 
  (706775,61772211493,1), (711900,73307749226,0), (718200,108804335351,0), (744575,26724949243,0), (756000,38709810851,1), (801275,115691076493,1), 
  (806400,39608458601,0), (839075,80643814243,0), (850500,5010520226,1), (895775,28072920868,1), (907200,41405754101,1), (933575,134562679243,0), 
  (945000,112848250226,1), (990275,81991785868,0), (995400,113746897976,1), (1002875,117488371993,1), (1039500,79148959601,0), (1089900,80047607351,0), 
  (1097375,29870216368,0), (1134000,45449668976,1), (1190700,81844902851,1), (1191875,83789081368,1), (1286375,137707946368,0), (1311575,67164097993,1), 
  (1323000,119588108351,0), (1368275,14593204618,0), (1379700,14446321601,0), (1380875,50089790743,1), (1406075,121082962993,0), (1462775,68512069618,1), 
  (1467900,86787465476,0), (1656900,19388884226,1), (1663200,54885470351,0), (1664375,70309365118,1), (1689575,141302537368,0), (1701000,126327966476,0), 
  (1751400,127226614226,1), (1757700,21186179726,1), (1758875,124228230118,1), (1795500,92628675851,0), (1840775,1113488368,0), (1852200,129023909726,0), 
  (1878575,107603246743,1), (1890000,58929385226,1), (1935275,55032353368,0), (1940400,59828032976,0), (1947875,90528939493,0), (1984500,25230094601,0)
])
private lemma orb6_ok : OrbitValid orb6 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (141537020625, 138309936476, [
  (45275,47543622118,1), (139775,101462487118,0), (189000,70911355226,1), (234275,13844331493,0), (283500,37212064601,0), (378000,3512773976,1), 
  (423275,121682061493,0), (567000,77651213351,0), (756000,10252632101,0), (801275,54283480243,1), (850500,118090362101,0), (945000,84391071476,0), 
  (1084775,74503054618,0), (1273775,40803763993,1), (1323000,91130929601,0), (1557275,61023338368,1), (1606500,131570078351,0), (1746275,27324047743,0), 
  (1840775,81242912743,1), (1890000,30472206476,1), (1935275,135161777743,1), (1984500,138309936476,0)
])
private lemma orb7_ok : OrbitValid orb7 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (141537020625, 96822365351, [
  (120875,121831836118,1), (189000,29423784101,0), (283500,137261514101,1), (378000,103562223476,0), (498875,54433254868,0), (687875,20733964243,1), 
  (756000,110302081601,0), (782375,74652829243,0), (876875,128571694243,1), (945000,42903500351,0), (1065875,94872403618,1), (1134000,117041939726,1), 
  (1160375,7254247993,1), (1254875,61173112993,1), (1349375,115091977993,0), (1443875,27473822368,0), (1512000,123781797851,1), (1606500,90082507226,1), 
  (1795500,22683925976,0), (1984500,96822365351,0)
])
private lemma orb8_ok : OrbitValid orb8 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (293961504375, 220539484642, [
  (7475,54422024906,0), (234275,39801717281,0), (971375,212756845781,1), (1368275,260661683531,0), (2388875,47889547031,1), (2558975,110414692406,0), 
  (2785775,95794384781,1), (3522875,268749513281,0), (3919775,22692846656,0), (6074375,30780676406,0), (6471275,78685514156,1), (7491875,159874882031,1), 
  (7888775,207779719781,0), (7938000,176989632142,1), (8625875,86773343906,0), (9922500,166102169017,0), (10043375,215867549531,1), (10213475,278392694906,0), 
  (11177375,142766011406,1), (11574275,190670849156,0), (11907000,155214705892,0), (12594875,271860217031,0), (12764975,40423858031,1), (13728875,198758678906,0), 
  (14125775,246663516656,1), (17697875,89884047656,0), (17860500,122552316517,1), (17867975,152409193031,0), (18094775,137788885406,1), (19228775,64687347281,1), 
  (20646275,193781552906,0), (22800875,201869382656,1), (23197775,249774220406,0), (25749275,11805383531,0), (25798500,79002464017,1), (26883275,232665349781,0), 
  (27783000,68115000892,0), (29434775,288658017281,1), (29767500,57227537767,1), (30455375,75885880781,0), (30625475,138411026156,1), (31589375,2784342656,0), 
  (34537775,106681847906,0), (35721000,24565148392,1), (35728475,250396361156,0), (36692375,114769677656,0), (37089275,162674515406,0), (38279975,12427524281,1), 
  (38506775,291768721031,0), (39243875,170762345156,0), (39640775,218667182906,0), (40661375,5895046406,1), (40831475,68420191781,0), (41058275,53799884156,1), 
  (43659000,274976800267,0), (45643500,264089337142,0), (45764375,117880381406,0), (45934475,180405526781,1), (47295275,92683681031,1), (47628000,253201874017,1), 
  (48315875,173873048906,1), (48485975,236398194281,1), (48712775,221777886656,1), (49449875,100771510781,0), (50867375,229865716406,0), (51037475,292390861781,0), 
  (51264275,277770554156,1), (52398275,204669016031,1), (53581500,220539484642,0)
])
private lemma orb9_ok : OrbitValid orb9 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (293961504375, 139986711461, [
  (1368275,218052674848,1), (1530900,156784511711,0), (1814400,149007752336,0), (2551500,69995877086,0), (4082400,86793677336,1), (4762800,126921755711,0), 
  (5337275,261602527348,0), (6633900,16802842961,1), (7314300,56930921336,0), (7654500,223975712711,1), (9185400,240773512961,0), (9468900,232996753586,1), 
  (9865800,280901591336,1), (9922500,161761637711,1), (12020400,163005919211,1), (12417300,210910756961,0), (12474000,91770803336,1), (13275275,54740727973,0), 
  (14288400,100791844211,1), (14968800,140919922586,0), (15259775,76515654223,1), (15309000,14003209586,1), (16839900,30801009836,0), (17860500,237973879586,1), 
  (19228775,120065506723,1), (19674900,246994920461,1), (20128500,175759804586,1), (22226400,177004086086,1), (22623300,224908923836,0), (23197775,163615359223,0), 
  (24494400,114790011086,1), (25174800,154918089461,1), (25231500,35778135836,1), (25515000,28001376461,1), (27329400,37022417336,0), (27783000,259748805836,1), 
  (29597400,268769846711,1), (30277800,14936420711,1), (30334500,189757971461,1), (31135775,250715064223,1), (32148900,198779012336,1), (32432400,191002252961,1), 
  (32886000,119767137086,0), (33120275,272489990473,0), (35721000,41999543336,1), (37089275,22078338598,0), (37932300,98925421961,0), (38272500,265970213336,1), 
  (40086900,274991254211,0), (40824000,195979378961,1), (41058275,65628191098,1), (42354900,212777179211,0), (43035300,252905257586,1), (43092000,133765303961,0), 
  (43375500,125988544586,0), (44906400,142786344836,0), (45189900,135009585461,0), (45927000,55997710211,0), (48138300,112923588836,1), (48195000,287745139586,1), 
  (48478500,279968380211,0), (48996275,152727896098,0), (50689800,42932754461,0), (50746500,217754305211,1), (50980775,174502822348,0), (51030000,209977545836,1), 
  (52844400,218998586711,0), (53298000,147763470836,1), (53581500,139986711461,1)
])
private lemma orb10_ok : OrbitValid orb10 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (881884513125, 754646949796, [
  (2388875,663793890878,1), (3919775,420225787253,0), (7654500,82734939796,1), (10043375,327837885878,1), (10893875,388496609003,1), (15309000,292707442921,1), 
  (18378275,569539567253,1), (19228775,630198290378,1), (22963500,502679946046,0), (26202875,598469112128,1), (26883275,294242285378,1), (28924475,263446318253,1), 
  (30618000,712652449171,0), (33006875,201854384003,0), (33687275,779512070378,0), (33857375,262513107128,0), (34537775,840170793503,1), (36578975,809374826378,1), 
  (38272500,40740439171,0), (45927000,250712942296,1), (48996275,107600060378,0), (49846775,168258783503,1), (51887975,137462816378,0), (53581500,460685445421,1), 
  (56650775,653528568503,0), (59542475,683391324503,1), (64305275,317572563503,0), (64475375,682458113378,0), (65155775,378231286628,0), (67196975,347435319503,1), 
  (68890500,880630451671,0), (71279375,285843385253,0), (71959775,863501071628,1), (72129875,346502108378,1), (72810275,42275281628,0), (78933875,831771893378,0), 
  (80464775,588203789753,0), (82505975,557407822628,0), (84199500,418690944796,0), (86588375,495815888378,0), (87268775,191589061628,0), (87438875,556474611503,0), 
  (88119275,252247784753,1), (91854000,628663447921,1), (94242875,159859883378,0), (94923275,737517569753,1), (95773775,798176292878,0), (97814975,767380325753,1), 
  (99508500,838635951046,1), (105469475,431424320753,0), (107163000,166723941046,1), (110402375,430491109628,1), (111082775,126264282878,0), (114817500,376696444171,1), 
  (117886775,611534067878,0), (122472000,586668947296,1), (124860875,579804889628,0), (126391775,336236786003,0), (130126500,796641450421,0), (133365875,304507607753,1), 
  (134046275,280781003,0), (136087475,851369327003,1), (137781000,124729440421,0), (140169875,789777392753,0), (140850275,485550566003,0), (141020375,850436115878,1), 
  (143741975,515413322003,1), (145435500,334701943546,0), (147824375,453821387753,1), (148674875,514480110878,0), (151396475,179457317003,0), (153090000,544674446671,0), 
  (155478875,117865382753,1), (156159275,695523069128,0), (159050975,725385825128,1), (160744500,754646949796,0)
])
private lemma orb11_ok : OrbitValid orb11 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1273833185625, 213529852969, [
  (510300,249925086844,1), (680400,1111278955219,0), (850500,698799637969,0), (1368275,757687037642,0), (1530900,322715554594,1), (2551500,395506022344,0), 
  (3061800,431901256219,1), (3231900,19421938969,1), (3402000,880775807344,1), (3919775,211758529517,0), (4082400,504691723969,1), (5103000,577482191719,1), 
  (5613300,613877425594,0), (5783400,201398108344,0), (5953500,1062751976719,0), (6471275,939663207017,1), (6633900,686667893344,1), (7654500,759458361094,0), 
  (8164800,795853594969,1), (8334900,383374277719,0), (9022775,393734698892,1), (9185400,868644062719,1), (10206000,941434530469,1), (10716300,977829764344,0), 
  (10886400,565350447094,1), (11056500,152871129844,0), (11574275,1121639376392,0), (11736900,1050620232094,0), (12757500,1123410699844,0), (13437900,747326616469,0), 
  (13608000,334847299219,0), (14125775,575710868267,1), (14288400,1232596401469,0), (15309000,31553683594,0), (15819300,67948917469,1), (16159500,516823468594,1), 
  (16677275,29782360142,1), (16839900,140739385219,1), (17860500,213529852969,1)
])
private lemma orb12_ok : OrbitValid orb12 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (1273833185625, 1081762634167, [
  (347675,404035653356,1), (510300,645019827667,1), (517775,1180467309356,0), (1198175,464694376481,0), (1368275,1241126032481,0), (1878575,1022754629231,0), 
  (2551500,171881787292,0), (2899175,586011822731,0), (3061800,1008972166417,0), (3069275,88610293106,1), (3572100,572229359917,1), (3749675,646670545856,0), 
  (3919775,149269016231,1), (4430075,1204730798606,1), (5103000,535834126042,1), (5450675,767987992106,1), (5613300,99091319542,0), (5620775,270586462481,1), 
  (6123600,936181698667,1), (6301175,828646715231,0), (6471275,331245185606,0), (6981575,112873782356,1), (7654500,899786464792,1), (8002175,949964161481,0), 
  (8164800,463043658292,1), (8172275,452562631856,0), (8675100,26300851792,1), (8852675,1010622884606,1), (9022775,513221354981,1), (9533075,294849951731,0), 
  (10206000,1263738803542,0), (10553675,1131940330856,1), (10716300,826995997042,0), (10723775,634538801231,0), (11226600,390253190542,0), (11574275,695197524356,1), 
  (12084575,476826121106,1), (12757500,353857956667,0), (13105175,40083314606,0), (13267800,1190948335792,1), (13275275,816514970606,1), (13778100,754205529292,1), 
  (13955675,100742037731,0), (14125775,877173693731,0), (15309000,717810295417,0), (15656675,222059483981,1), (15819300,281067488917,1), (16329600,1118157868042,0), 
  (16507175,282718207106,1), (16677275,1059149863106,1), (17187575,840778459856,1), (17860500,1081762634167,1)
])
private lemma orb13_ok : OrbitValid orb13 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (1273833185625, 26031122948, [
  (347675,738642976714,0), (442175,651024821089,0), (510300,98821590698,1), (737100,697320992198,1), (744575,625413360214,0), (756000,322584880448,0), 
  (1273775,899051600089,0), (1360800,1069361160698,1), (1368275,811433444464,1), (1455300,469513787573,0), (1587600,394027376573,0), (1606500,19291264823,1), 
  (2048675,435349361089,1), (2124275,110488199464,0), (2218775,22870043839,1), (2305800,166220171948,0), (2438100,90733760948,1), (2445575,322119744589,0), 
  (2457000,989830834823,0), (2551500,389983461698,1), (2899175,920619146089,0), (2974775,595757984464,1), (3061800,462773929448,1), (3069275,508139828839,1), 
  (3402000,86689846073,0), (3844175,44437589839,0), (3919775,993409613839,1), (4139100,757979715323,0), (4158000,383243603573,1), (4600175,617325530464,1), 
  (4675775,292464368839,1), (4762800,1130019883823,1), (4989600,454686099698,1), (5103000,753935800448,1), (5545175,1014977159839,1), (5707800,226878895073,0), 
  (5840100,151392484073,1), (5847575,989365698964,0), (5953500,450642184823,0), (6376775,1263003938839,0), (6690600,1121932054073,1), (6698075,200802298339,0), 
  (6804000,147348569198,1), (7151675,799301699839,1), (7227275,474440538214,0), (7246175,711683544214,0), (7314300,220139036948,0), (7321775,386822382589,1), 
  (7408800,894124849448,1), (7541100,818638438448,0), (7560000,443902326698,1), (8002175,10738299214,1), (8077775,959710323214,0), (8259300,590831233823,0), 
  (8399075,1171341868339,0), (8410500,140608711073,1), (9022775,83528766964,0), (9109800,287537618198,1), (9249575,382778467714,0), (9261000,1111148281073,0), 
  (9355500,511300907948,1), (9703175,981277869214,1), (9778775,656416707589,0), (9873275,568798551964,0), (9960300,1258077188198,1), (10092600,1182590777198,0), 
  (10100075,868048252714,0), (10111500,807854665448,1), (10553675,192714468589,1), (10629275,1141686492589,0), (10648175,105096312964,1), (10716300,280797760073,1), 
  (10723775,1054068336964,0), (10810800,954783572573,1), (10943100,879297161573,1), (11056500,1178546862323,0), (11404175,677984253589,0), (11498675,590366097964,0), 
  (11574275,265504936339,0), (11661300,651489956948,1), (11801075,564754637089,0), (11907000,875253246698,0), (12349175,1075635882964,0), (12417300,948043714448,0), 
  (12424775,750774721339,1), (12644100,272709930323,0), (12651575,1050024422089,1), (12757500,571959631073,1), (13180775,49829476339,0), (13267800,644750098823,1), 
  (13275275,1236044506339,0), (13502075,261461021464,1), (13608000,268666015448,0), (13955675,859960422964,0), (14050175,772342267339,0), (14118300,341456483198,1), 
  (14364000,565219772948,0), (14976275,932750890714,0), (15214500,261926157323,1), (15309000,935911969823,0), (15656675,556666807339,0), (15732275,231805645714,1), 
  (15751175,469048651714,0), (15819300,1008702437573,1), (16053575,443437190839,0), (16159500,632618354198,0), (16677275,629457275089,0), (16896600,30075037823,1), 
  (17452175,165755036089,0), (17520300,402115206323,0), (17614800,1076101018823,1), (17754575,140143575214,1), (17766000,625878496073,0), (17860500,26031122948,1)
])
private lemma orb14_ok : OrbitValid orb14 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (3821499556875, 769808078183, [
  (510300,2662360239683,1), (1028075,2045318818069,1), (1368275,1402336352944,1), (2268000,2387374028183,0), (2551500,2589569771933,1), (2721600,1946587306808,0), 
  (2785775,3181658897944,0), (3061800,660622376558,1), (3345300,862818120308,0), (3579575,2955199664944,1), (4033175,3371722897069,1), (4819500,385636165058,1), 
  (5337275,270040187944,0), (5450675,1329545885194,0), (5613300,2480384070308,0), (5896800,2682579814058,0), (6131075,43580954944,1), (6471275,3222098046694,1), 
  (7654500,2407593602558,0), (7824600,1764611137433,0), (8164800,478646207183,1), (8448300,680841950933,0), (9136175,1369985033944,0), (9922500,203659995683,0), 
  (10206000,405855739433,1), (10376100,3584372831183,0), (10553675,3149307578944,1), (10716300,2298407900933,0), (11234075,1863342648694,1), (11574275,1220360183569,0), 
  (12757500,2225617433183,1), (12991775,2999682728569,0), (13105175,237688868944,0), (13785575,2773223495569,1), (14239175,3189746727694,1), (15479100,3402396661808,1), 
  (15819300,2116431731558,0), (16337075,3683104342444,0), (17577000,1841445520058,1), (17860500,2043641263808,0), (18208175,2057450562694,1), (18654300,316889612183,1), 
  (19228775,128503167319,0), (20128500,3661207213808,0), (20646275,1907825712319,0), (21205800,2136651305933,0), (21780275,1038384014194,0), (22963500,1861665094433,0), 
  (23991575,2591247326194,0), (24331775,1948264861069,1), (24445175,3007770558319,0), (25685100,3038444323058,0), (25862675,965593546444,0), (26025300,1752479392808,0), 
  (26883275,2858145707944,1), (26996675,96151848319,1), (28236600,1036706459933,1), (28414175,1875474393319,0), (29094575,589509463069,0), (29548175,1006032695194,0), 
  (30334500,3297254875058,1), (30618000,3499450618808,0), (30852275,1725849542944,0), (31411800,1772698967183,1), (31646075,1499390309944,0), (32886000,1295517011933,1), 
  (33169500,1497712755683,1), (33339600,854730290558,0), (33403775,2635730389819,0), (33517175,3695236087069,1), (33679800,3390264917183,0), (33963300,3592460660933,0), 
  (34651175,2825794388944,0), (35721000,3317474449433,0), (35891100,2674491984308,0), (35955275,3545611236694,0), (36068675,783617377069,0), (36514800,1590722797808,1), 
  (36749075,3319152003694,1), (37089275,2676169538569,1), (37989000,1113540842558,1), (38442600,672754121183,0), (38620175,1693498223944,1), (39066300,3410484491558,0), 
  (39754175,824056525819,1), (40994100,2492515814933,0), (41058275,1543873373569,1), (42192275,674431675444,0), (43375500,1133760416933,0), (43545600,490777951808,0), 
  (44169300,3228508322183,1), (44743775,1584312522319,1), (44857175,2643818219569,0), (45643500,2751326366933,1), (45927000,2953522110683,0), (46097100,2310539645558,0), 
  (46161275,3363635067319,1), (46274675,601641207694,0), (46437300,1024574715308,0), (46955075,3137175834319,0), (47295275,2494193369194,1), (47408675,3553699066444,1), 
  (48195000,749588503808,1), (48478500,951784247558,1), (48712775,452016357319,0), (48988800,2844336409058,1), (49506575,225557124319,0), (49846775,3404074216069,0), 
  (51264275,1361897204194,1), (51377675,2421402901444,1), (51540300,842598545933,1), (52398275,492455506069,1), (53298000,567612334433,1), (53581500,769808078183,1)
])
private lemma orb15_ok : OrbitValid orb15 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (11464498670625, 6084418129789, [
  (850500,7843521100414,0), (4592700,6411975234664,1), (10043375,1918143209027,0), (11396700,9020300329039,1), (12247200,10779403299664,0), (14636075,7814171096777,1), 
  (19228775,2245700313902,1), (19391400,4919770645789,1), (22963500,7722203654164,0), (26705700,6290657788414,0), (27045900,9287198710789,1), (31468500,2384236019164,1), 
  (33006875,8469285306527,0), (34700400,2190128105164,0), (35210700,952690153414,0), (37599575,2900814523652,0), (38272500,4992561113539,0), (42014700,3561015247789,0), 
  (42192275,8796842411402,1), (50009400,10924984235164,1), (50519700,9687546283414,1), (53581500,2262918572914,1), (54432000,4022021543539,0), (57663900,3827913629539,0), 
  (58174200,2590475677789,1), (60563075,9451956621152,0), (61236000,6630346637914,0), (65155775,3883485838277,1), (65318400,8195341694539,0), (68890500,10997774702914,0), 
  (72632700,9566228837164,1), (73483200,11325331807789,0), (76545000,3900704097289,0), (77395500,5659807067914,0), (78933875,10107070830902,1), (80287200,2469158231539,0), 
  (80627400,5465699153914,1), (83526575,4538600048027,1), (84199500,8268132162289,0), (85050000,10027235132914,1), (88119275,10434627935777,0), (88281900,9833127218914,0), 
  (91854000,1171061556664,1), (95596200,11204014361539,0), (96446700,1498618661539,1), (100359000,7297592592289,1), (101897375,5193714257777,0), (106490075,11089742145527,1), 
  (107163000,9905917686664,1), (108013500,200521986664,1), (110905200,8474371820914,1), (111082775,5521271362652,1), (111755700,10233474791539,0), (115668000,4567950051664,0), 
  (118899900,4373842137664,1), (124860875,280357684652,0), (126214200,5744729280289,0), (129453575,6176385572402,0), (130977000,1838307511039,1), (133868700,10112157345289,1), 
  (134046275,607914789527,1), (134208900,1644199597039,0), (134719200,406761645289,0), (137781000,4446632605414,1), (141523200,3015086739664,0), (141863400,6011627662039,0), 
  (142373700,4774189710289,1), (145435500,8814060670414,1), (146286000,10573163641039,1), (147824375,6831499782152,1), (150028200,9141617775289,1), (152417075,1263028999277,0), 
  (153090000,1716990064789,1), (153940500,3476093035414,0), (157009775,7159056887027,0), (157172400,3281985121414,0), (160744500,6084418129789,1)
])
private lemma orb16_ok : OrbitValid orb16 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (11464498670625, 5455057213037, [
  (347675,3837682535266,0), (857975,1071644760766,0), (1871100,4278277984412,1), (3919775,7404415455016,0), (6123600,7857142648787,0), (7321775,428662295641,0), 
  (8512475,5439072825766,1), (9525600,1548635443787,0), (9695700,3526109817662,1), (11574275,307344849391,1), (11907000,6304279336787,1), (12764975,5317755379516,1), 
  (17180100,10283491573787,1), (17350200,796467277037,1), (19228775,4674772914391,1), (22630775,9163518425641,1), (23821475,2709430285141,0), (25004700,9531323407037,0), 
  (27216000,844994255537,1), (28073975,2588112838891,1), (29087100,11132713697537,1), (30285275,2066447820016,1), (30618000,6000985721162,0), (30965675,9842896124641,1), 
  (31475975,7076858350141,0), (32489100,4824206492537,1), (32659200,6801680866412,1), (36741600,8403071156912,0), (37939775,6433875885016,0), (38272500,3271343180537,1), 
  (40143600,2094563951912,0), (40313700,4072038325787,0), (42192275,6312558438766,0), (43382975,11322968968891,0), (45927000,541700639912,1), (46274675,7113253584016,0), 
  (47798100,10829420081912,0), (50179500,4120565304287,0), (53581500,9276556769912,1), (53929175,16182978391,1), (54439475,8714643874516,1), (57501275,3582915898141,1), 
  (63107100,5370135000662,0), (67359600,8948999665037,1), (68557775,974590803766,0), (68890500,3817271688662,0), (69238175,8751039108391,0), (69748475,5985001333891,1), 
  (70931700,4617966833912,0), (72810275,853273357516,1), (74000975,5863683887641,1), (75014100,6219357124412,1), (76545000,1087629148037,1), (77402975,10352429398891,0), 
  (78586200,1888324293287,0), (80464775,5220701422516,1), (80797500,4666493812412,0), (81655475,10231111952641,0), (82668600,3489714583787,1), (88119275,9588129487516,0), 
  (91521275,2612376328141,1), (91854000,7092842737412,0), (92201675,10388824632766,0), (92711975,7622786858266,0), (93725100,5916063508787,0), (93895200,7893537882662,0), 
  (95773775,2491058881891,1), (96106500,10671707401787,1), (96964475,7501469412016,1), (97977600,9494928173162,0), (99508500,4363200196787,1), (99856175,3291754027141,1), 
  (103428275,6858486946891,0), (103761000,7942064861162,0), (105632100,6765285632537,1), (107163000,1633557656162,0), (107510675,7659182092141,1), (109204200,2434252801412,1), 
  (111082775,11225915011891,0), (111415500,5212422320537,0), (112273475,4771826871391,0), (114484775,4250161852516,0), (114817500,10368413786162,0), (115675475,9260572382641,1), 
  (119070000,2482779779912,1), (122139275,8617589917516,1), (122472000,7638771245537,0), (122819675,4929539551516,0), (124513200,8439466390787,1), (126391775,8496272471266,1), 
  (126724500,11217635909912,1), (127582475,2042184330766,0), (128595600,10040856681287,0), (130474175,9296967616516,1), (130984475,6530929842016,0), (134379000,8487993369287,0), 
  (135236975,6409612395766,0), (136250100,7311214140662,1), (137448275,5887947376891,1), (138128675,2199897010891,0), (139822200,2980181309537,1), (142891475,10777040460766,1), 
  (145102775,10255375441891,1), (147306600,9737563065662,0), (147476700,250538768912,0), (149688000,3028708288037,0), (151559100,1851929059412,0), (152757275,3158304836266,1), 
  (153090000,8184699753662,1), (153437675,10934753140891,1), (153947975,8168715366391,0), (154961100,7007920525037,1), (157009775,3036987390016,0), (160744500,5455057213037,0)
])
private lemma orb17_ok : OrbitValid orb17 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (11464498670625, 3418207562564, [
  (850500,1477128422564,1), (1530900,6802964312939,1), (3919775,1532446631977,0), (5613300,4364483643314,0), (9185400,797750723564,1), (11574275,4262089172602,1), 
  (15309000,2872279054439,1), (16839900,6257035804814,0), (19228775,6991731713227,0), (22963500,8331564135689,1), (23643900,2192901355439,0), (23814000,6390484995689,0), 
  (26883275,9721374253852,1), (28576800,9277840216439,1), (31298400,7652186436689,1), (31468500,385271406314,1), (32148900,5711107296689,0), (34537775,986518123852,0), 
  (36231300,3272626627064,1), (38272500,7785635627564,1), (38952900,1646972847314,0), (42192275,3716160664477,0), (43885800,8731911708314,1), (45927000,1780422038189,0), 
  (46607400,7106257928564,0), (49846775,6445803205102,0), (51540300,2726698118939,1), (53581500,7239707119439,0), (54261900,1101044339189,1), (57501275,9175445745727,0), 
  (59194800,8185983200189,1), (61236000,1234493530064,0), (61916400,6560329420439,0), (62766900,4619250280439,1), (65155775,440589615727,1), (69741000,4752699471314,0), 
  (72810275,3170232156352,1), (74503800,7640054692064,0), (76545000,688565021939,1), (77225400,6014400912314,1), (77395500,10211984552564,0), (82158300,1634841102689,0), 
  (85050000,4206770963189,0), (85730400,9532606853564,0), (88119275,8629517237602,0), (89812800,7094126183939,0), (92704500,9666056044439,1), (99508500,5601921595064,1), 
  (101039400,8986678345439,0), (103428275,2624303648227,1), (105121800,6548197675814,1), (107163000,11061206676314,1), (107843400,4922543896064,0), (111082775,5353946188852,1), 
  (114817500,5055993086939,1), (115497900,10381828977314,0), (116348400,8440749837314,0), (118737275,8083588729477,0), (123322500,8574199028189,0), (124002900,2435536247939,1), 
  (126391775,10813231270102,1), (130126500,4510064578814,1), (130806900,9835900469189,0), (131657400,7894821329189,0), (134046275,2078375140102,0), (137781000,9969349660064,1), 
  (138631500,8028270520064,1), (141700775,4808017680727,1), (143394300,10915625740814,1), (146286000,2023056930689,0), (146966400,7348892821064,0), (149355275,7537660221352,0), 
  (153940500,7482342011939,1), (157009775,10267302761977,1), (158703300,10369697232689,1), (160744500,3418207562564,1)
])
private lemma orb18_ok : OrbitValid orb18 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (64965492466875, 17336173209323, [
  (1084775,45403820362339,1), (1538375,42241478930089,0), (4713575,20105088904339,0), (5103000,11148983450573,0), (5670000,46553458181198,0), (5783400,1661959153823,1), 
  (6187775,42310225482964,0), (6641375,39147884050714,0), (9022775,55028337764839,0), (10206000,4961793691823,0), (10773000,40366268422448,0), (10886400,60440261861948,0), 
  (11290775,39216630603589,1), (11680200,6061738537823,0), (11744375,36054289171339,1), (12084575,1199786863714,1), (14125775,51934742885464,1), (14919575,13917899145589,0), 
  (15309000,63740096399948,0), (15876000,34179078663698,1), (16783200,64840041245948,0), (17187575,63071684451214,1), (17350200,35279023509698,0), (19228775,48841148006089,1), 
  (20022575,10824304266214,0), (20412000,57552906641198,1), (20979000,27991888904948,0), (21092400,48065882344448,0), (21496775,33029440844839,0), (21950375,29867099412589,1), 
  (22290575,59978089571839,1), (22453200,29091833750948,1), (25515000,51365716882448,0), (27053375,26773504533214,1), (27393575,56884494692464,0), (29434775,42653958247339,0), 
  (30618000,45178527123698,1), (31185000,15617509387448,0), (31298400,35691502826948,1), (31702775,26842251086089,0), (32092200,46278471969698,1), (35721000,38991337364948,1), 
  (37195200,40091282210948,0), (40434575,63415417215589,1), (42865200,4343074715948,0), (45537575,60321822336214,0), (46494000,62021432578073,1), (46607400,17129933550698,1), 
  (47011775,17561466447964,0), (47465375,14399125015714,1), (47968200,63121377424073,0), (49846775,30279578729839,0), (51597000,55834242819323,1), (52504200,21529712934698,0), 
  (52568375,11305530136339,0), (52908575,41416520295589,1), (54949775,27185983850464,0), (55743575,54134632577464,0), (56133000,14242578329948,1), (56813400,4755554033198,1), 
  (57217775,11374276689214,1), (57671375,8211935256964,0), (58174200,50746997906573,0), (61916400,63533856741323,1), (62710200,9155333417198,0), (62774375,5118340377589,0), 
  (65155775,20998794091714,0), (68217575,32135735657464,1), (71052575,44853847939339,0), (71442000,60646501520573,1), (72009000,31085483784323,1), (72526775,2093492051089,0), 
  (73320575,29042140778089,1), (73483200,32185428630323,1), (75361775,14811604332964,0), (76155575,41760253059964,1), (76545000,54459311761823,1), (77112000,24898294025573,0), 
  (77225400,44972287465073,1), (78019200,55559256607823,1), (78423575,25948545898714,0), (78586200,25998238871573,1), (80464775,11718009453589,1), (81258575,38666658180589,1), 
  (82215000,18711104266823,0), (82328400,38785097706323,0), (83186375,57709453326964,0), (83526575,22854951019339,0), (85567775,8624414574214,0), (87431400,32597907947573,1), 
  (87835775,57778199879839,0), (88225200,43184877090323,0), (88289375,54615858447589,1), (88629575,19761356139964,0), (88792200,13623859354073,1), (90670775,5530819694839,1), 
  (91854000,35897742485573,1), (92421000,6336724749323,0), (92534400,26410718188823,0), (92938775,54684605000464,1), (93895200,7436669595323,1), (95773775,2437224815464,1), 
  (96567575,29385873542464,1), (97637400,20223528430073,1), (98431200,30810497572823,0), (98495375,48428668688839,0), (98835575,13574166381214,0), (98998200,1249479836573,1), 
  (102060000,23523362968073,1), (103144775,48497415241714,1), (103534200,24623307814073,1), (104101200,60027782544698,0), (105979775,61215527523589,1), (107163000,17336173209323,1)
])
private lemma orb19_ok : OrbitValid orb19 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (194896477400625, 163183018573397, [
  (857975,194717861457121,1), (3919775,53649934957621,0), (4422600,167101572087272,0), (6123600,183600744777272,0), (12424775,159863359149496,0), (17350200,58619511650522,0), 
  (19228775,127896212062621,1), (19731600,120697648896647,1), (30618000,70375172192147,0), (31475975,148313938266496,0), (32319000,86874344882147,0), (35040600,74293725706022,1), 
  (36741600,90792898396022,1), (38620175,143982905435371,0), (45927000,23971249001522,0), (50349600,27889802515397,1), (53929175,23332705139746,1), (62937000,188962975901522,1), 
  (65658600,176382356725397,0), (67359600,192881529415397,1), (69238175,97578982244746,0), (73660775,67055512768246,0), (76545000,126059880020897,0), (77402975,176156292180871,0), 
  (78246000,142559052710897,1), (80464775,35088365681371,0), (80967600,129978433534772,0), (82668600,146477606224772,1), (84547175,171825259349746,0), (91854000,79655956830272,1), 
  (92711975,55506091885246,1), (93555000,96155129520272,0), (93895200,21496373098022,1), (95773775,109334642786371,0), (97977600,100073683034147,0), (99515975,23538944798371,0), 
  (99856175,51175059054121,1), (104278775,20651589577621,1), (107163000,33252033639647,0), (108864000,49751206329647,0), (111082775,183580919891371,1), (111585600,37170587153522,1), 
  (114824975,97785221903371,0), (119587775,94897866682621,1), (122472000,181744587849647,1), (124513200,123585004117397,0), (126391775,62930719595746,0), (128595600,7265836652897,0), 
  (130133975,172031499008371,0), (134896775,169144143787621,0), (139822200,77181080926772,1), (145442975,51381298712746,0), (150205775,48493943491996,1), (153090000,88936741468397,0), 
  (153947975,157594722904621,0), (154791000,105435914158397,1), (157009775,16526796405121,0), (160751975,125627575817746,1), (161092175,153263690073496,0), (165514775,122740220596996,1), 
  (169256975,36944522608996,0), (170100000,59031990967772,0), (172318775,90773073510121,1), (172821600,46451371791647,0), (176401175,32613489777871,1), (180823775,2090020301371,0), 
  (184565975,111190799713996,0), (185749200,132865788755522,0), (188130600,47448601022,1), (189831600,16546621291022,1), (191369975,79223652627121,0), (199017000,144621449297147,0), 
  (201058200,86461865564897,1), (202936775,44369150319496,1), (206678975,153469929732121,1), (207019175,181106043987871,1), (211441775,150582574511371,1), (214326000,98217526106522,1), 
  (215183975,64786876523371,0), (216367200,40057942374272,0), (218245775,118615427424496,1), (218748600,102136079620397,0), (221987975,32819729436496,0), (229635000,51813602915897,0), 
  (230492975,139033153628371,0), (231676200,188550496584272,0), (233554775,192861704529496,1), (235758600,72231329119772,0), (237637175,134702120797246,1), (246645000,21908852415272,1), 
  (246985200,142146573393647,1), (248863775,72211504233871,1), (252605975,181312283646496,0), (257368775,178424928425746,1), (260253000,153902233935272,1), (261954000,170401406625272,0), 
  (264172775,146457781338871,0), (266376600,174319960139147,0), (268255175,88298197606621,1), (275562000,107498310744647,1), (276419975,166875507542746,0), (277263000,123997483434647,1), 
  (277603200,49338727012397,0), (287986775,132021005235121,1), (291728975,46225307247121,0), (292572000,77593560244022,1), (292912200,2934803821772,0), (296994600,81512113757897,0), 
  (298873175,41894274415996,0), (308221200,151427358031772,1), (312303600,35108190567272,1), (313841975,88504437265246,1), (314182175,116140551520996,0), (321489000,163183018573397,1)
])
private lemma orb20_ok : OrbitValid orb20 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (194896477400625, 1, [
  (5960975,187134660700943,0), (10043375,18843099262943,1), (10723775,55759998156818,1), (19228775,29980040828693,1), (21269975,140730737510318,0), (25352375,167335653472943,1), 
  (26032775,9356074966193,1), (36578975,94326814319693,0), (41341775,157848629176193,0), (49846775,132068671848068,1), (51887975,47922891129068,0), (55970375,74527807091693,0), 
  (56650775,111444705985568,0), (65155775,85664748657443,1), (82505975,150011522148443,0), (86588375,176616438111068,1), (95093375,150836480782943,0), (95773775,187753379676818,0), 
  (97814975,103607598957818,0), (101897375,130212514920443,1), (102577775,167129413814318,1), (110402375,104432557592318,0), (111082775,141349456486193,1), (113123975,57203675767193,1), 
  (117206375,83808591729818,0), (117886775,120725490623693,1), (125711375,58028634401693,0), (126391775,94945533295568,1), (141020375,11624711211068,0), (141700775,48541610104943,1), 
  (143741975,159292306786568,0), (147824375,185897222749193,1), (156329375,160117265421068,1), (171638375,113713342230443,1), (172318775,150630241124318,0), (194431775,83602352071193,1), 
  (202256375,20905495849193,1), (209060375,281529986693,1), (209740775,37198428880568,0), (218245775,11418471552443,1), (220286975,122169168234068,1), (225049775,185690983090568,1), 
  (233554775,159911025762443,1), (240358775,139287059899943,0), (248863775,113507102571818,1), (250904975,29361321852818,0), (254987375,55966237815443,0), (263492375,30186280487318,1), 
  (266213975,177853876062818,0), (278801375,178678834697318,0), (279481775,20699256190568,1), (285605375,158054868834818,1), (294790775,169191810400568,1), (301594775,148567844538068,1), 
  (309419375,85870988316068,0), (312140975,38642106490943,1), (316223375,65247022453568,1), (321489000,1,1)
])
private lemma orb21_ok : OrbitValid orb21 := checkOrbit_sound (by decide +kernel)

private def orbitTable : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19, orb20, orb21]

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  valid_cons orb0_ok (valid_cons orb1_ok (valid_cons orb2_ok (valid_cons orb3_ok (valid_cons orb4_ok (valid_cons orb5_ok (valid_cons orb6_ok (valid_cons orb7_ok (valid_cons orb8_ok (valid_cons orb9_ok (valid_cons orb10_ok (valid_cons orb11_ok (valid_cons orb12_ok (valid_cons orb13_ok (valid_cons orb14_ok (valid_cons orb15_ok (valid_cons orb16_ok (valid_cons orb17_ok (valid_cons orb18_ok (valid_cons orb19_ok (valid_cons orb20_ok (valid_cons orb21_ok (fun _ h => nomatch h))))))))))))))))))))))

private def list21 : List ℕ := [5934, 6564, 7824, 8034, 15384, 16014, 17274, 17484, 25464, 26724, 34074, 34284, 34914, 36174, 36384, 43524, 43734, 44364, 45624, 52974, 53184, 62424, 64524, 64734, 72084, 74184, 81324, 82164, 90984, 93084, 101064, 102324, 102534, 110514, 111984, 119334, 128574, 128784, 129414, 130674, 130884, 138024, 138234, 147474, 159234, 166584, 167214, 168684, 176034, 176664, 177924, 185274, 185484, 187374, 194724, 195564, 196824]
private def list22 : List ℕ := [5724, 26934, 45834, 53814, 55074, 62634, 72714, 73974, 81534, 91614, 92874, 109674, 111774, 119124, 119964, 121434, 149574, 149784, 156924, 157134, 186114, 187584, 197034, 204174, 213624, 244284, 253734, 261084, 261714, 271164, 272424, 279984, 281874, 282084, 291324, 298674, 308334, 310224, 317574, 319674, 337314, 338574, 338784, 346134, 346764, 348234, 355374, 356214, 357474, 374274, 376584, 384564, 393384, 395484, 402624, 412074, 421524, 451974, 459534, 460164, 468774, 487674, 488514, 489774, 497124, 506784, 516024, 516864, 518124, 518334, 537024, 544584, 545214, 546474, 553824, 554034, 554664, 575034, 610524, 619974, 620184, 622284, 641184, 649164, 658614, 667224, 668064, 676884, 678774, 678984, 705234, 707124, 714474, 715314, 735474, 735684, 743034, 752274, 754374, 761724, 763824, 771174, 773484, 781464, 782934, 790284, 808974, 818424, 818634, 820734, 848874, 856434, 866514, 877434, 884574, 885414, 886674, 894024, 894234, 903684, 905574, 912924, 913764, 932664, 933924, 934134, 941484, 952824, 960174, 962274, 969624, 979914, 997974, 1038084, 1047324, 1047534, 1055514, 1064124, 1064964, 1066224, 1075674, 1083864, 1085124, 1102134, 1104024, 1131114, 1132374, 1132584, 1139934, 1140564, 1141824, 1142034, 1149174, 1150014, 1151274, 1160724, 1178364, 1179834, 1196424, 1215324, 1236534, 1244514, 1245774, 1245984, 1253964, 1262574, 1274124, 1274334, 1281474, 1290924, 1300374, 1300584, 1302474, 1309824, 1310664, 1311924, 1312134, 1330824, 1339014, 1340274, 1347624, 1349724, 1357074, 1368834, 1385634, 1387734, 1394874, 1404324, 1413774, 1413984, 1416084, 1434984, 1442964, 1451784, 1461864, 1463124, 1470684, 1472574, 1479924, 1482024, 1489584, 1498824, 1508274, 1509114, 1529274, 1536834, 1537464, 1546074, 1546284, 1546914, 1555524, 1586184, 1602774, 1612224, 1633434, 1641414, 1642884, 1650864, 1659474, 1671024, 1671234, 1678374, 1679214, 1680474, 1688034, 1697484, 1699374, 1706724, 1708824, 1709034, 1726464, 1727724, 1735914, 1737384, 1744524, 1744734, 1745364, 1753974, 1756074, 1763424, 1765734, 1784634, 1791774, 1810674, 1812984, 1831884, 1839864, 1841124, 1841334, 1848684, 1849314, 1869474, 1876824, 1877664, 1895934, 1905174, 1906014, 1934364, 1935624, 1943184, 1943814, 1945074, 1972164, 1973634, 1983084, 1990224, 1999674, 2009124, 2011434, 2030334, 2039574, 2039784, 2047134, 2047764, 2056374, 2058474, 2066034, 2067924, 2077374, 2084724, 2094174, 2096274, 2104464, 2123364, 2124624, 2132184, 2132814, 2134284, 2141424, 2141634, 2142264, 2143524, 2152974, 2162634, 2170614, 2172084, 2179434]
private def list23 : List ℕ := [24834, 55284, 83424, 90774, 121224, 140334, 147684, 148314, 166374, 175824, 178134, 225384, 290064, 298884, 308124, 318414, 355584, 364824, 366924, 421734, 442734, 452184, 546684, 563274, 565374, 583014, 591834, 601074, 650424, 650634, 669324, 686124, 695784, 734214, 744924, 745134, 752484, 792384, 839634, 847614, 849084, 857064, 865674, 867774, 875334, 903474, 915234, 942114, 943584, 950934, 951564, 971934, 981384, 990834, 1007424, 1017084, 1046064, 1054884, 1075884, 1092474, 1112214, 1113684, 1158624, 1168074, 1263414, 1282314, 1283574, 1291134, 1338384, 1348464, 1359174, 1378284, 1444224, 1452414, 1461024, 1480764, 1499034, 1500924, 1510374, 1510584, 1529484, 1538724, 1538934, 1548174, 1564974, 1575264, 1584084, 1612434, 1614534, 1642674, 1650234, 1661574, 1669134, 1697274, 1727934, 1735284, 1746624, 1775184, 1782534, 1801224, 1810884, 1858764, 1867584, 1895724, 1897824, 1907484, 1924914, 1926174, 1933734, 1961874, 2009334, 2057214, 2076114, 2103624, 2105934, 2160324, 2181534]
private def listRem : List ℕ := [15174, 24624, 63264, 71874, 83634, 100224, 100434, 109884, 138864, 140124, 157764, 159024, 168474, 194934, 223074, 223284, 252264, 253524, 270324, 289224, 319884, 348024, 386034, 423834, 450714, 469614, 470874, 478434, 480324, 480534, 497334, 506574, 508674, 535764, 537234, 555924, 572724, 584484, 593934, 657984, 686964, 688224, 695574, 705024, 716574, 716784, 743664, 753114, 799524, 877224, 915024, 943374, 950724, 988734, 1016874, 1019184, 1073784, 1083024, 1092684, 1101924, 1111374, 1113474, 1149384, 1170384, 1187184, 1189284, 1205874, 1215534, 1217634, 1253334, 1264674, 1272234, 1329564, 1331034, 1340484, 1347834, 1366524, 1376814, 1444434, 1472784, 1489374, 1528014, 1557624, 1567284, 1576734, 1593324, 1660314, 1687824, 1707564, 1737174, 1773714, 1857924, 1860024, 1869684, 1878924, 1886274, 1886484, 1907274, 1926384, 1935834, 1942974, 1952424, 1954524, 1964184, 1980984, 2038314, 2068134, 2075274, 2084934, 2094384, 2105724, 2124834, 2134074, 2150874]

private lemma col21_ok : checkRows21 orbitTable list21 [
  [(0,0,0),(0,0,1),(1,0,1),(3,0,1),(2,0,1),(12,0,4),(13,0,5),(16,0,7),(17,0,15),(4,0,9),(5,0,11),(9,0,30),(10,0,25),(11,0,8),(18,0,9),(14,0,9),(6,0,50),(15,0,43),(19,0,24),(20,0,7),(21,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,1),(2,8,5),(12,19,27),(13,19,30),(16,24,35),(17,78,94),(4,2,21),(5,43,64),(9,39,66),(10,13,40),(11,20,30),(18,23,35),(14,37,59),(6,26,6),(15,75,10),(19,90,2),(20,80,89),(21,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(12,17,32),(13,2,24),(16,5,16),(17,5,25),(4,5,50),(5,3,52),(9,44,12),(10,37,1),(11,63,1),(18,64,74),(14,110,44),(6,5,59),(15,1,53),(19,51,73),(20,4,10),(21,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,1),(2,8,5),(12,9,27),(13,7,34),(16,40,52),(17,68,86),(4,75,19),(5,86,34),(9,37,2),(10,43,7),(11,72,7),(18,70,6),(14,12,63),(7,0,4),(15,61,7),(19,5,40),(20,25,38),(21,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,1),(2,8,5),(12,34,27),(13,7,50),(16,27,52),(17,23,56),(4,11,101),(5,5,94),(9,27,25),(10,50,46),(11,20,47),(18,7,35),(14,106,85),(6,29,38),(15,5,112),(19,33,75),(20,9,26),(21,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,1),(2,2,9),(12,13,10),(13,27,22),(16,55,3),(17,101,24),(4,13,3),(5,47,37),(9,60,58),(10,63,62),(11,44,67),(18,31,54),(14,28,18),(6,55,63),(15,82,79),(19,6,62),(20,91,109),(21,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,1),(2,4,3),(12,11,16),(13,9,16),(16,32,58),(17,28,64),(4,15,29),(5,8,26),(9,0,5),(10,23,25),(11,9,36),(18,71,22),(14,104,1),(6,35,48),(15,8,14),(19,74,31),(20,13,31),(21,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,1),(2,2,9),(12,3,10),(13,15,26),(16,69,19),(17,91,16),(4,88,108),(5,93,2),(9,56,63),(10,27,30),(11,19,46),(18,1,30),(14,113,22),(7,9,19),(15,66,76),(19,38,91),(20,40,60),(21,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(12,7,32),(13,35,14),(16,8,47),(17,9,63),(4,20,94),(5,53,7),(9,21,53),(10,47,18),(11,63,26),(18,38,74),(14,17,92),(6,9,52),(15,86,38),(19,39,8),(20,103,14),(21,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(12,5,37),(13,17,8),(16,63,26),(17,44,111),(4,22,8),(5,13,110),(9,27,65),(10,5,46),(11,31,73),(18,2,45),(14,96,77),(6,57,36),(15,15,83),(19,108,81),(20,20,55),(21,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(12,30,37),(13,17,28),(16,51,26),(17,3,81),(4,63,90),(5,46,66),(9,14,19),(10,15,21),(11,56,34),(18,15,68),(14,74,95),(8,0,14),(15,64,73),(19,14,18),(20,8,49),(21,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(12,23,32),(13,23,36),(16,9,61),(17,62,33),(4,32,53),(5,17,45),(9,0,9),(10,22,25),(11,63,43),(18,24,74),(14,88,107),(6,10,8),(15,19,30),(19,77,83),(20,30,74),(21,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,1),(2,4,3),(12,1,16),(13,42,6),(16,37,13),(17,32,110),(4,33,66),(5,58,90),(9,39,45),(10,32,40),(11,9,62),(18,46,22),(14,4,42),(6,39,40),(15,90,107),(19,60,66),(20,110,37),(21,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,1),(2,6,11),(12,38,21),(13,25,1),(16,15,72),(17,70,41),(4,36,100),(5,22,81),(9,44,57),(10,56,1),(11,54,32),(18,8,65),(14,84,30),(6,15,20),(15,21,41),(19,23,35),(20,35,79),(21,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,1),(2,4,3),(12,31,16),(13,31,10),(16,50,28),(17,19,103),(4,113,59),(5,107,65),(9,37,49),(10,60,7),(11,59,41),(18,16,72),(14,97,45),(7,5,13),(15,81,105),(19,85,100),(20,62,104),(21,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,1),(2,6,11),(12,25,21),(13,25,20),(16,4,72),(17,26,12),(4,77,62),(5,50,39),(9,35,10),(10,67,44),(11,3,70),(18,25,13),(14,58,46),(8,7,9),(15,72,35),(19,43,69),(20,16,71),(21,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,1),(2,4,3),(12,18,16),(13,31,29),(16,39,28),(17,87,73),(4,42,38),(5,25,15),(9,27,68),(10,4,46),(11,9,2),(18,32,22),(14,76,64),(6,41,65),(15,25,92),(19,109,36),(20,45,97),(21,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(12,35,37),(13,48,51),(16,66,56),(17,49,40),(4,43,49),(5,63,70),(9,60,41),(10,16,62),(11,31,23),(18,51,45),(14,108,112),(6,61,23),(15,96,59),(19,86,15),(20,6,59),(21,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,1),(2,0,1),(12,33,4),(13,33,46),(16,45,38),(17,93,84),(4,45,74),(5,29,57),(9,0,52),(10,41,25),(11,0,69),(18,17,9),(14,72,101),(6,45,7),(15,28,110),(19,45,88),(20,48,101),(21,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,1),(2,0,1),(12,20,4),(13,33,12),(16,31,38),(17,43,51),(4,91,47),(5,56,9),(9,55,3),(10,49,65),(11,24,28),(18,33,37),(14,49,2),(8,17,5),(15,78,102),(19,65,25),(20,27,93),(21,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(12,12,37),(13,38,21),(16,68,75),(17,109,4),(4,52,16),(5,32,100),(9,44,59),(10,55,1),(11,31,37),(18,39,45),(14,61,24),(6,64,54),(15,31,50),(19,26,89),(20,54,2),(21,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,1),(2,8,5),(12,14,27),(13,40,4),(16,60,6),(17,65,97),(4,103,24),(5,62,92),(9,14,64),(10,35,21),(11,49,66),(18,40,58),(14,36,78),(8,3,1),(15,84,56),(19,92,76),(20,42,112),(21,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,1),(2,2,9),(12,22,10),(13,47,32),(16,25,48),(17,21,54),(4,60,35),(5,38,1),(9,44,40),(10,8,1),(11,44,64),(18,34,54),(14,47,13),(6,27,53),(15,37,27),(19,101,94),(20,70,24),(21,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,1),(2,0,1),(12,15,4),(13,0,41),(16,59,7),(17,85,6),(4,31,1),(5,10,91),(9,37,33),(10,14,7),(11,51,74),(18,41,61),(14,60,31),(7,8,21),(15,94,87),(19,53,49),(20,96,53),(21,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,1),(2,0,1),(12,0,4),(13,0,5),(16,49,7),(17,39,90),(4,71,83),(5,41,49),(9,27,47),(10,24,46),(11,0,35),(18,52,9),(14,39,48),(6,49,25),(15,40,80),(19,70,96),(20,78,47),(21,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,1),(2,8,5),(12,9,27),(13,7,34),(16,12,52),(17,106,45),(4,40,93),(5,14,71),(9,56,29),(10,64,30),(11,72,33),(18,47,6),(14,51,102),(7,15,16),(15,103,45),(19,78,110),(20,106,77),(21,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(12,2,32),(13,2,43),(16,44,16),(17,112,69),(4,10,98),(5,73,44),(9,55,50),(10,3,65),(11,13,60),(18,53,26),(14,16,103),(8,19,15),(15,91,85),(19,41,84),(20,64,43),(21,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,1),(2,2,9),(12,13,10),(13,27,22),(16,29,3),(17,27,100),(4,86,73),(5,82,75),(9,21,18),(10,20,18),(11,44,18),(18,4,54),(14,66,55),(6,31,43),(15,6,2),(19,79,30),(20,51,29),(21,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,1),(2,2,9),(12,29,10),(13,15,44),(16,30,19),(17,83,60),(4,99,41),(5,51,108),(9,0,36),(10,58,25),(11,44,29),(18,66,54),(14,20,79),(6,33,69),(15,48,108),(19,19,102),(20,100,92),(21,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(12,36,32),(13,23,18),(16,74,61),(17,38,22),(4,56,48),(5,30,12),(9,37,13),(10,33,7),(11,39,27),(18,59,50),(14,29,14),(7,11,10),(15,113,69),(19,27,1),(20,11,5),(21,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,1),(2,4,3),(12,1,16),(13,42,6),(16,11,13),(17,66,72),(4,109,34),(5,89,20),(9,60,1),(10,53,62),(11,9,12),(18,19,22),(14,41,87),(6,11,12),(15,20,34),(19,28,34),(20,73,76),(21,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,1),(2,6,11),(12,38,21),(13,25,1),(16,67,72),(17,107,2),(4,112,55),(5,60,6),(9,0,17),(10,11,25),(11,54,57),(18,60,65),(14,3,69),(6,62,67),(15,54,77),(19,95,107),(20,111,1),(21,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,1),(2,4,3),(12,31,16),(13,31,10),(16,23,28),(17,57,61),(4,68,27),(5,35,98),(9,56,7),(10,17,30),(11,59,65),(18,67,72),(14,19,89),(7,17,7),(15,4,32),(19,47,61),(20,18,22),(21,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(12,35,37),(13,48,51),(16,42,56),(17,89,1),(4,7,14),(5,97,104),(9,21,62),(10,38,18),(11,31,50),(18,27,45),(14,33,38),(6,42,71),(15,26,100),(19,48,87),(20,86,99),(21,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(12,26,37),(13,38,3),(16,54,75),(17,80,108),(4,82,6),(5,40,76),(9,16,67),(10,68,51),(11,6,25),(18,73,18),(14,6,40),(7,6,1),(15,12,97),(19,71,7),(20,32,50),(21,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(12,12,37),(13,38,21),(16,43,75),(17,35,79),(4,18,89),(5,69,31),(9,0,20),(10,10,25),(11,31,61),(18,10,45),(14,100,57),(6,44,30),(15,62,88),(19,97,52),(20,15,41),(21,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,1),(2,8,5),(12,14,27),(13,40,4),(16,36,6),(17,104,58),(4,58,102),(5,95,23),(9,35,24),(10,57,44),(11,49,16),(18,11,58),(14,80,109),(8,18,16),(15,9,93),(19,54,44),(20,3,36),(21,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,1),(2,6,11),(12,6,21),(13,45,13),(16,73,41),(17,53,10),(4,26,61),(5,74,113),(9,27,11),(10,61,46),(11,54,22),(18,20,65),(14,93,15),(6,68,13),(15,67,47),(19,10,113),(20,23,63),(21,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,1),(2,0,1),(12,24,4),(13,11,37),(16,20,70),(17,18,88),(4,28,80),(5,111,54),(9,60,48),(10,6,62),(11,0,48),(18,42,9),(14,11,67),(6,21,46),(15,36,17),(19,104,93),(20,107,21),(21,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,1),(2,2,9),(12,22,10),(13,47,32),(16,2,48),(17,59,17),(4,30,111),(5,77,42),(9,0,61),(10,31,25),(11,44,14),(18,5,54),(14,90,52),(6,2,28),(15,71,58),(19,63,56),(20,28,67),(21,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,1),(2,0,1),(12,15,4),(13,0,41),(16,34,7),(17,11,82),(4,107,72),(5,48,21),(9,56,54),(10,36,30),(11,51,21),(18,12,61),(14,99,70),(7,20,14),(15,24,13),(19,20,13),(20,56,94),(21,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,1),(2,2,9),(12,8,10),(13,47,49),(16,65,48),(17,13,102),(4,70,76),(5,101,106),(9,55,15),(10,42,65),(11,68,52),(18,21,3),(14,65,71),(8,4,11),(15,16,51),(19,80,103),(20,12,58),(21,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,1),(2,0,1),(12,0,4),(13,0,5),(16,22,7),(17,76,50),(4,39,46),(5,78,84),(9,44,4),(10,45,1),(11,0,58),(18,28,9),(14,82,91),(6,24,1),(15,74,3),(19,42,57),(20,39,87),(21,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(12,2,32),(13,2,43),(16,18,16),(17,37,34),(4,85,54),(5,109,80),(9,14,8),(10,26,21),(11,13,10),(18,29,26),(14,54,26),(8,12,6),(15,22,11),(19,111,46),(20,19,83),(21,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(12,36,32),(13,23,18),(16,46,61),(17,74,99),(4,23,12),(5,67,55),(9,56,34),(10,54,30),(11,39,55),(18,36,50),(14,68,53),(7,3,2),(15,39,109),(19,98,72),(20,90,44),(21,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(12,23,32),(13,23,36),(16,33,61),(17,30,67),(4,64,97),(5,88,4),(9,44,51),(10,66,1),(11,63,17),(18,48,74),(14,43,73),(6,37,34),(15,89,101),(19,4,9),(20,72,34),(21,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,1),(2,4,3),(12,1,16),(13,42,6),(16,62,13),(17,105,36),(4,65,110),(5,19,59),(9,21,28),(10,9,18),(11,9,38),(18,69,22),(14,86,5),(6,56,58),(15,52,65),(19,99,106),(20,33,113),(21,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,1),(2,4,3),(12,31,16),(13,31,10),(16,1,28),(17,96,29),(4,37,104),(5,72,28),(9,16,31),(10,39,51),(11,59,15),(18,43,72),(14,56,7),(7,12,18),(15,44,63),(19,11,29),(20,102,66),(21,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,1),(2,4,3),(12,18,16),(13,31,29),(16,64,28),(17,46,113),(4,78,69),(5,96,87),(9,0,43),(10,48,25),(11,9,53),(18,55,22),(14,34,27),(6,60,18),(15,95,55),(19,37,67),(20,84,57),(21,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(12,35,37),(13,48,51),(16,14,56),(17,14,77),(4,79,87),(5,27,33),(9,39,23),(10,59,40),(11,31,75),(18,75,45),(14,75,81),(6,14,47),(15,57,29),(19,12,50),(20,46,17),(21,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,1),(2,0,1),(12,33,4),(13,33,46),(16,71,38),(17,52,7),(4,81,4),(5,99,18),(9,44,32),(10,19,1),(11,0,45),(18,44,9),(14,32,62),(6,66,32),(15,99,70),(19,82,16),(20,88,61),(21,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,1),(2,0,1),(12,20,4),(13,33,12),(16,57,38),(17,8,92),(4,17,84),(5,16,83),(9,35,46),(10,28,44),(11,24,5),(18,56,37),(14,10,83),(8,2,13),(15,42,60),(19,105,58),(20,69,52),(21,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(12,12,37),(13,38,21),(16,17,75),(17,71,42),(4,92,51),(5,102,68),(9,27,38),(10,34,46),(11,31,11),(18,62,45),(14,25,98),(6,17,4),(15,104,18),(19,59,17),(20,95,81),(21,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,1),(2,8,5),(12,28,27),(13,40,39),(16,21,6),(17,75,48),(4,96,95),(5,105,103),(9,0,26),(10,2,25),(11,20,4),(18,49,35),(14,23,21),(6,22,16),(15,106,33),(19,112,68),(20,98,85),(21,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,1),(2,8,5),(12,14,27),(13,40,4),(16,10,6),(17,31,20),(4,25,57),(5,24,61),(9,55,42),(10,12,65),(11,49,42),(18,63,58),(14,111,35),(8,10,8),(15,46,23),(19,21,3),(20,82,75),(21,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,1),(2,0,1),(12,24,4),(13,11,37),(16,76,70),(17,55,47),(4,105,44),(5,36,85),(9,21,6),(10,29,18),(11,0,71),(18,14,9),(14,50,105),(6,70,19),(15,68,49),(19,64,55),(20,68,65),(21,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,1),(2,2,9),(12,22,10),(13,47,32),(16,53,48),(17,98,95),(4,106,67),(5,112,79),(9,27,22),(10,52,46),(11,44,40),(18,57,54),(14,8,94),(6,51,3),(15,111,98),(19,32,22),(20,108,105),(21,0,57),(0,0,0)]
] = true := by decide +kernel

private lemma column21 : ∀ r ∈ list21,
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 :=
  checkRows21_sound orbitTable_ok col21_ok

private lemma route (q : ℕ) (hq : q % 9450 ∈ ([5724, 5934, 6564, 7824, 8034] : List ℕ)) :
    q % 198450 ∈ list21 ∨ q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([5724, 5934, 6564, 7824, 8034] : List ℕ), ∀ j : Fin 231,
      (r0 + 9450 * j.val) % 198450 ∈ list21 ∨ r0 + 9450 * j.val ∈ list22 ∨
      r0 + 9450 * j.val ∈ list23 ∨ r0 + 9450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 9450) hq ⟨(q / 9450) % 231, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 9450 + 9450 * (q / 9450 % 231) = q % 2182950 := by omega
  have h2 : (q % 9450 + 9450 * (q / 9450 % 231)) % 198450 = q % 198450 := by omega
  rwa [h2, h1] at h

private lemma split22 (r : ℕ) (h : r ∈ list22) : r ∈ ([5724, 26934, 45834, 53814, 55074, 62634, 72714, 73974, 81534, 91614, 92874, 109674, 111774, 119124, 119964, 121434, 149574, 149784, 156924, 157134, 186114, 187584, 197034, 204174, 213624, 244284, 253734, 261084, 261714, 271164, 272424, 279984, 281874, 282084, 291324, 298674, 308334, 310224, 317574, 319674, 337314, 338574, 338784, 346134, 346764, 348234, 355374, 356214, 357474, 374274, 376584, 384564, 393384, 395484, 402624, 412074, 421524, 451974, 459534, 460164, 468774, 487674, 488514, 489774, 497124, 506784, 516024, 516864, 518124, 518334, 537024, 544584, 545214, 546474, 553824, 554034, 554664, 575034, 610524, 619974, 620184, 622284, 641184, 649164, 658614, 667224, 668064, 676884, 678774, 678984, 705234, 707124, 714474, 715314, 735474, 735684, 743034, 752274, 754374, 761724, 763824, 771174, 773484, 781464, 782934, 790284, 808974, 818424, 818634, 820734, 848874, 856434, 866514, 877434, 884574, 885414, 886674, 894024, 894234, 903684, 905574, 912924, 913764, 932664, 933924, 934134, 941484, 952824, 960174, 962274, 969624, 979914, 997974, 1038084, 1047324, 1047534, 1055514, 1064124, 1064964, 1066224, 1075674, 1083864, 1085124, 1102134, 1104024, 1131114, 1132374, 1132584] : List ℕ) ∨ r ∈ ([1139934, 1140564, 1141824, 1142034, 1149174, 1150014, 1151274, 1160724, 1178364, 1179834, 1196424, 1215324, 1236534, 1244514, 1245774, 1245984, 1253964, 1262574, 1274124, 1274334, 1281474, 1290924, 1300374, 1300584, 1302474, 1309824, 1310664, 1311924, 1312134, 1330824, 1339014, 1340274, 1347624, 1349724, 1357074, 1368834, 1385634, 1387734, 1394874, 1404324, 1413774, 1413984, 1416084, 1434984, 1442964, 1451784, 1461864, 1463124, 1470684, 1472574, 1479924, 1482024, 1489584, 1498824, 1508274, 1509114, 1529274, 1536834, 1537464, 1546074, 1546284, 1546914, 1555524, 1586184, 1602774, 1612224, 1633434, 1641414, 1642884, 1650864, 1659474, 1671024, 1671234, 1678374, 1679214, 1680474, 1688034, 1697484, 1699374, 1706724, 1708824, 1709034, 1726464, 1727724, 1735914, 1737384, 1744524, 1744734, 1745364, 1753974, 1756074, 1763424, 1765734, 1784634, 1791774, 1810674, 1812984, 1831884, 1839864, 1841124, 1841334, 1848684, 1849314, 1869474, 1876824, 1877664, 1895934, 1905174, 1906014, 1934364, 1935624, 1943184, 1943814, 1945074, 1972164, 1973634, 1983084, 1990224, 1999674, 2009124, 2011434, 2030334, 2039574, 2039784, 2047134, 2047764, 2056374, 2058474, 2066034, 2067924, 2077374, 2084724, 2094174, 2096274, 2104464, 2123364, 2124624, 2132184, 2132814, 2134284, 2141424, 2141634, 2142264, 2143524, 2152974, 2162634, 2170614, 2172084, 2179434] : List ℕ) := by
  have h0 : list22 = ([5724, 26934, 45834, 53814, 55074, 62634, 72714, 73974, 81534, 91614, 92874, 109674, 111774, 119124, 119964, 121434, 149574, 149784, 156924, 157134, 186114, 187584, 197034, 204174, 213624, 244284, 253734, 261084, 261714, 271164, 272424, 279984, 281874, 282084, 291324, 298674, 308334, 310224, 317574, 319674, 337314, 338574, 338784, 346134, 346764, 348234, 355374, 356214, 357474, 374274, 376584, 384564, 393384, 395484, 402624, 412074, 421524, 451974, 459534, 460164, 468774, 487674, 488514, 489774, 497124, 506784, 516024, 516864, 518124, 518334, 537024, 544584, 545214, 546474, 553824, 554034, 554664, 575034, 610524, 619974, 620184, 622284, 641184, 649164, 658614, 667224, 668064, 676884, 678774, 678984, 705234, 707124, 714474, 715314, 735474, 735684, 743034, 752274, 754374, 761724, 763824, 771174, 773484, 781464, 782934, 790284, 808974, 818424, 818634, 820734, 848874, 856434, 866514, 877434, 884574, 885414, 886674, 894024, 894234, 903684, 905574, 912924, 913764, 932664, 933924, 934134, 941484, 952824, 960174, 962274, 969624, 979914, 997974, 1038084, 1047324, 1047534, 1055514, 1064124, 1064964, 1066224, 1075674, 1083864, 1085124, 1102134, 1104024, 1131114, 1132374, 1132584] : List ℕ) ++ ([1139934, 1140564, 1141824, 1142034, 1149174, 1150014, 1151274, 1160724, 1178364, 1179834, 1196424, 1215324, 1236534, 1244514, 1245774, 1245984, 1253964, 1262574, 1274124, 1274334, 1281474, 1290924, 1300374, 1300584, 1302474, 1309824, 1310664, 1311924, 1312134, 1330824, 1339014, 1340274, 1347624, 1349724, 1357074, 1368834, 1385634, 1387734, 1394874, 1404324, 1413774, 1413984, 1416084, 1434984, 1442964, 1451784, 1461864, 1463124, 1470684, 1472574, 1479924, 1482024, 1489584, 1498824, 1508274, 1509114, 1529274, 1536834, 1537464, 1546074, 1546284, 1546914, 1555524, 1586184, 1602774, 1612224, 1633434, 1641414, 1642884, 1650864, 1659474, 1671024, 1671234, 1678374, 1679214, 1680474, 1688034, 1697484, 1699374, 1706724, 1708824, 1709034, 1726464, 1727724, 1735914, 1737384, 1744524, 1744734, 1745364, 1753974, 1756074, 1763424, 1765734, 1784634, 1791774, 1810674, 1812984, 1831884, 1839864, 1841124, 1841334, 1848684, 1849314, 1869474, 1876824, 1877664, 1895934, 1905174, 1906014, 1934364, 1935624, 1943184, 1943814, 1945074, 1972164, 1973634, 1983084, 1990224, 1999674, 2009124, 2011434, 2030334, 2039574, 2039784, 2047134, 2047764, 2056374, 2058474, 2066034, 2067924, 2077374, 2084724, 2094174, 2096274, 2104464, 2123364, 2124624, 2132184, 2132814, 2134284, 2141424, 2141634, 2142264, 2143524, 2152974, 2162634, 2170614, 2172084, 2179434] : List ℕ) := rfl
  rw [h0, List.mem_append] at h; exact h

def H1 : Prop :=
  ∀ r ∈ ([5724, 26934, 45834, 53814, 55074, 62634, 72714, 73974, 81534, 91614, 92874, 109674, 111774, 119124, 119964, 121434, 149574, 149784, 156924, 157134, 186114, 187584, 197034, 204174, 213624, 244284, 253734, 261084, 261714, 271164, 272424, 279984, 281874, 282084, 291324, 298674, 308334, 310224, 317574, 319674, 337314, 338574, 338784, 346134, 346764, 348234, 355374, 356214, 357474, 374274, 376584, 384564, 393384, 395484, 402624, 412074, 421524, 451974, 459534, 460164, 468774, 487674, 488514, 489774, 497124, 506784, 516024, 516864, 518124, 518334, 537024, 544584, 545214, 546474, 553824, 554034, 554664, 575034, 610524, 619974, 620184, 622284, 641184, 649164, 658614, 667224, 668064, 676884, 678774, 678984, 705234, 707124, 714474, 715314, 735474, 735684, 743034, 752274, 754374, 761724, 763824, 771174, 773484, 781464, 782934, 790284, 808974, 818424, 818634, 820734, 848874, 856434, 866514, 877434, 884574, 885414, 886674, 894024, 894234, 903684, 905574, 912924, 913764, 932664, 933924, 934134, 941484, 952824, 960174, 962274, 969624, 979914, 997974, 1038084, 1047324, 1047534, 1055514, 1064124, 1064964, 1066224, 1075674, 1083864, 1085124, 1102134, 1104024, 1131114, 1132374, 1132584] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

def H2 : Prop :=
  ∀ r ∈ ([1139934, 1140564, 1141824, 1142034, 1149174, 1150014, 1151274, 1160724, 1178364, 1179834, 1196424, 1215324, 1236534, 1244514, 1245774, 1245984, 1253964, 1262574, 1274124, 1274334, 1281474, 1290924, 1300374, 1300584, 1302474, 1309824, 1310664, 1311924, 1312134, 1330824, 1339014, 1340274, 1347624, 1349724, 1357074, 1368834, 1385634, 1387734, 1394874, 1404324, 1413774, 1413984, 1416084, 1434984, 1442964, 1451784, 1461864, 1463124, 1470684, 1472574, 1479924, 1482024, 1489584, 1498824, 1508274, 1509114, 1529274, 1536834, 1537464, 1546074, 1546284, 1546914, 1555524, 1586184, 1602774, 1612224, 1633434, 1641414, 1642884, 1650864, 1659474, 1671024, 1671234, 1678374, 1679214, 1680474, 1688034, 1697484, 1699374, 1706724, 1708824, 1709034, 1726464, 1727724, 1735914, 1737384, 1744524, 1744734, 1745364, 1753974, 1756074, 1763424, 1765734, 1784634, 1791774, 1810674, 1812984, 1831884, 1839864, 1841124, 1841334, 1848684, 1849314, 1869474, 1876824, 1877664, 1895934, 1905174, 1906014, 1934364, 1935624, 1943184, 1943814, 1945074, 1972164, 1973634, 1983084, 1990224, 1999674, 2009124, 2011434, 2030334, 2039574, 2039784, 2047134, 2047764, 2056374, 2058474, 2066034, 2067924, 2077374, 2084724, 2094174, 2096274, 2104464, 2123364, 2124624, 2132184, 2132814, 2134284, 2141424, 2141634, 2142264, 2143524, 2152974, 2162634, 2170614, 2172084, 2179434] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

def H3 : Prop :=
  ∀ r ∈ ([24834, 55284, 83424, 90774, 121224, 140334, 147684, 148314, 166374, 175824, 178134, 225384, 290064, 298884, 308124, 318414, 355584, 364824, 366924, 421734, 442734, 452184, 546684, 563274, 565374, 583014, 591834, 601074, 650424, 650634, 669324, 686124, 695784, 734214, 744924, 745134, 752484, 792384, 839634, 847614, 849084, 857064, 865674, 867774, 875334, 903474, 915234, 942114, 943584, 950934, 951564, 971934, 981384, 990834, 1007424, 1017084, 1046064, 1054884, 1075884, 1092474, 1112214, 1113684, 1158624, 1168074, 1263414, 1282314, 1283574, 1291134, 1338384, 1348464, 1359174, 1378284, 1444224, 1452414, 1461024, 1480764, 1499034, 1500924, 1510374, 1510584, 1529484, 1538724, 1538934, 1548174, 1564974, 1575264, 1584084, 1612434, 1614534, 1642674, 1650234, 1661574, 1669134, 1697274, 1727934, 1735284, 1746624, 1775184, 1782534, 1801224, 1810884, 1858764, 1867584, 1895724, 1897824, 1907484, 1924914, 1926174, 1933734, 1961874, 2009334, 2057214, 2076114, 2103624, 2105934, 2160324, 2181534] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

def H4 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([15174, 24624, 63264, 71874, 83634, 100224, 100434, 109884, 138864, 140124, 157764, 159024, 168474, 194934, 223074, 223284, 252264, 253524, 270324, 289224, 319884, 348024, 386034, 423834, 450714, 469614, 470874, 478434, 480324, 480534, 497334, 506574, 508674, 535764, 537234, 555924, 572724, 584484, 593934, 657984, 686964, 688224, 695574, 705024, 716574, 716784, 743664, 753114, 799524, 877224, 915024, 943374, 950724, 988734, 1016874, 1019184, 1073784, 1083024, 1092684, 1101924, 1111374, 1113474, 1149384, 1170384, 1187184, 1189284, 1205874, 1215534, 1217634, 1253334, 1264674, 1272234, 1329564, 1331034, 1340484, 1347834, 1366524, 1376814, 1444434, 1472784, 1489374, 1528014, 1557624, 1567284, 1576734, 1593324, 1660314, 1687824, 1707564, 1737174, 1773714, 1857924, 1860024, 1869684, 1878924, 1886274, 1886484, 1907274, 1926384, 1935834, 1942974, 1952424, 1954524, 1964184, 1980984, 2038314, 2068134, 2075274, 2084934, 2094384, 2105724, 2124834, 2134074, 2150874] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2705)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2705)).choose k) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro h22a h22b h23 hrem q hq
  have hq' : q % 9450 ∈ ([5724, 5934, 6564, 7824, 8034] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 2705) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h
  · exact witness _ 21 (by decide) (by omega) (lift21 q (column21 _ h))
  · rcases split22 _ h with ha | hb
    · exact witness _ 22 (by decide) (by omega) (lift22 q (h22a _ ha))
    · exact witness _ 22 (by decide) (by omega) (lift22 q (h22b _ hb))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
