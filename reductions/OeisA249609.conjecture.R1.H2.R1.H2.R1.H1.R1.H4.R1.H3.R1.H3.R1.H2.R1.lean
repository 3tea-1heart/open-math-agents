import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
import Mathlib.Tactic

/- Column-21 shared-orbit binary long-division proof and column-22/23 reduction
   for OeisA249609 progression 3240*q + 2801 on 4 classes mod 9450.
   Unconditionally proves 53/105 mod-198450 lifts via column 21 inline, and reduces the rest to
   H1 (0 finite column-22 checks), H2 (0 finite column-23 checks), and H3 (0 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1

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

private lemma lift21 (q : ℕ)
    (hc : (Nat.digits 2 ((2 ^ (3240 * (q % 198450) + 2801)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (3240 * q + 2801)).choose 21) = true := by
  apply (periodic_column (t := 90) (l := 321489000) (d := 194896477400625) (z := 18)
    (ds := spec21) (by omega) (by decide) period21 (by decide)
    (fun e => by rw [pow_add]; exact falling21 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (3240 * q + 2801 - 90) % (321489000 + 321489000) + 90 = 3240 * (q % 198450) + 2801 by omega]
  exact hc

private lemma lift22 (q : ℕ)
    (hc : (Nat.digits 2 ((2 ^ (3240 * (q % 2182950) + 2801)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (3240 * q + 2801)).choose 22) = true := by
  apply (periodic_column (t := 90) (l := 3536379000) (d := 2143861251406875) (z := 19)
    (ds := spec22) (by omega) (by decide) period22 (by decide)
    (fun e => by rw [pow_add]; exact falling22 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (3240 * q + 2801 - 90) % (3536379000 + 3536379000) + 90 = 3240 * (q % 2182950) + 2801 by omega]
  exact hc

private lemma lift23 (q : ℕ)
    (hc : (Nat.digits 2 ((2 ^ (3240 * (q % 2182950) + 2801)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (3240 * q + 2801)).choose 23) = true := by
  apply (periodic_column (t := 90) (l := 3536379000) (d := 49308808782358125) (z := 19)
    (ds := spec23) (by omega) (by decide) period23 (by decide)
    (fun e => by rw [pow_add]; exact falling23 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (3240 * q + 2801 - 90) % (3536379000 + 3536379000) + 90 = 3240 * (q % 2182950) + 2801 by omega]
  exact hc

private def checkRows21 (orbs : List Orbit) : List ℕ → List (List StepRef) → Bool
  | [], [] => true
  | r :: rs, ws :: wss => checkRow21 orbs (3240 * r + 2801 - 90) ws && checkRows21 orbs rs wss
  | _, _ => false

private theorem checkRows21_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)},
      checkRows21 orbs rs wss = true →
        ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 2801)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0
  | [], [], _, _, hr => by cases hr
  | r0 :: rs, ws :: wss, h, r, hr => by
    simp only [checkRows21, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have h1 := checkRow21_sound horbs h.1
      rwa [show 3240 * r + 2801 - 90 + 90 = 3240 * r + 2801 by omega] at h1
    · exact checkRows21_sound horbs h.2 r hr'
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h

set_option maxRecDepth 4096 in
private def orb0 : Orbit := (21, 19, [
  (5,20,1), (6,19,0)
])
private lemma orb0_ok : OrbitValid orb0 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb1 : Orbit := (20369349, 4274269, [
  (2351,20216150,1), (2520,4274269,1)
])
private lemma orb1_ok : OrbitValid orb1 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (3564636075, 1005139903, [
  (2351,760110644,1), (2520,3042074803,1), (4871,1778578094,1), (5040,1514373628,1), (7391,2797045544,1), (7560,3551308528,1), 
  (9911,250876919,1), (10080,2023607353,0), (12431,1269344369,0), (12600,495906178,1), (14951,2287811819,1), (15120,2532841078,0), 
  (17471,3306279269,0), (17640,1005139903,0)
])
private lemma orb2_ok : OrbitValid orb2 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (19249034805, 884131594, [
  (22680,11883580054,0), (45360,3633993709,1), (57791,15465191642,1), (68040,14633442169,1), (90720,6383855824,1), (113400,17383304284,1), 
  (136080,9133717939,1), (158760,884131594,0)
])
private lemma orb3_ok : OrbitValid orb3 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (26723773125, 2649711122, [
  (500051,18250499506,1), (1010351,8579038756,0), (1520651,25631351131,1), (2541251,6288429631,0), (4072151,3997820506,1), (5092751,11378672131,0), 
  (5603051,1707211381,0), (6113351,18759523756,0), (6623651,9088063006,1), (7133951,26140375381,0), (7644251,16468914631,1), (8154551,6797453881,0), 
  (8664851,23849766256,1), (11216351,2216235631,1), (13767851,7306478131,1), (16319351,12396720631,1), (17850251,10106111506,0), (17860500,20465559872,0), 
  (18360551,434650756,0), (18870851,17486963131,0), (19381151,7815502381,1), (22953251,20286596506,0), (24994451,8324526631,0), (25504751,25376839006,1), 
  (26015051,15705378256,1), (26525351,6033917506,0), (28056251,3743308381,1), (28566551,20795620756,1), (29076851,11124160006,1), (29587151,1452699256,0), 
  (30097451,18505011631,0), (30607751,8833550881,1), (31628351,16214402506,0), (32138651,6542941756,1), (32648951,23595254131,0), (33159251,13923793381,1), 
  (34690151,11633184256,1), (35721000,11557635497,1), (36221051,9342575131,1), (37241651,16723426756,1), (38772551,14432817631,1), (39282851,4761356881,1), 
  (42854951,17232451006,0), (43365251,7560990256,1), (44896151,5270381131,1), (46427051,2979772006,0), (46937351,20032084381,0), (47447651,10360623631,1), 
  (47957951,689162881,0), (48978551,8070014506,1), (49488851,25122326881,1), (49999151,15450866131,1), (51019751,22831717756,1), (52040351,3488796256,1), 
  (53060951,10869647881,1), (53581500,2649711122,0)
])
private lemma orb4_ok : OrbitValid orb4 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (32662389375, 20601613397, [
  (46451,12270845206,1), (159851,32179349206,0), (170100,15002346647,1), (216551,9471211831,0), (443351,16625830456,0), (453600,16557698522,0), 
  (567000,23712317147,0), (613451,13826197081,1), (623700,10958431772,1), (670151,23780449081,1), (726851,1072311706,0), (896951,30935067706,1), 
  (963900,32422287647,0), (1010351,18181182331,1), (1020600,19668402272,0), (1067051,28135434331,0), (1123751,5427296956,0), (1134000,26823020897,1), 
  (1180451,15381548956,0), (1190700,14069135522,0), (1247400,1315250147,1), (1304100,21223754147,1), (1360800,8469868772,0), (1463951,32490419581,1), 
  (1474200,15624487397,1), (1701000,29933724647,1), (1804151,26891152831,0), (1927800,11580572522,1), (1974251,24091519456,1), (2041200,18735191147,1), 
  (2087651,11337634081,0), (2144351,21291886081,0), (2154600,25889809772,1), (2201051,31246138081,1), (2211300,13135924397,0), (2268000,382039022,0), 
  (2314451,18492252706,0), (2324700,20290543022,1), (2371151,28446504706,0), (2381400,7536657647,1), (2438100,27445161647,1), (2484551,15692619331,1), 
  (2494800,14691276272,0), (2541251,25646871331,1), (2551500,1937390897,1), (2608200,21845894897,0), (2654651,12892985956,1), (2664900,9092009522,1), 
  (2835000,3492742772,1), (2891700,23401246772,0), (2938151,30001856581,1), (2948400,10647361397,0), (3005100,30555865397,0), (3051551,17247971206,0), 
  (3108251,27202223206,1), (3164951,4494085831,1), (3288600,32111217272,0), (3448451,21602956456,0), (3505151,31557208456,1), (3515400,13758065147,0), 
  (3561851,8849071081,0), (3572100,1004179772,1), (3618551,18803323081,0), (3731951,6049437706,1), (3798900,15313417022,0), (3845351,25957941706,0), 
  (3902051,3249804331,1), (3912300,22468035647,1), (3969000,9714150272,1), (4082400,16868768897,1), (4128851,10404422956,0), (4139100,4114883522,1), 
  (4195800,24023387522,0), (4242251,30312926956,1), (4309200,31178006147,1), (4365900,18424120772,1), (4525751,14759408206,1), (4536000,12824854022,0), 
  (4582451,24713660206,0), (4592700,70968647,1), (4639151,2005522831,1), (4695851,11959774831,0), (4706100,7225587272,0), (4752551,21914026831,0), 
  (4865951,9160141456,0), (4922651,19114393456,1), (4932900,21534824522,1), (4979351,29068645456,1), (5036051,6360508081,1), (5092751,16314760081,1), 
  (5103000,15935557772,0), (5149451,26269012081,1), (5159700,3181672397,0), (5206151,3560874706,0), (5262851,13515126706,0), (5273100,10336291022,1), 
  (5432951,10715493331,0), (5556600,11891642897,1), (5716451,27824363956,0), (5726700,6292376147,0), (5773151,5116226581,1), (5783400,26200880147,0), 
  (5840100,13446994772,0), (5886551,25024730581,1), (5896800,693109397,1), (5953500,20601613397,0)
])
private lemma orb5_ok : OrbitValid orb5 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (97987168125, 51459259858, [
  (159851,65669304284,1), (170100,89720915983,0), (340200,29995403983,1), (510300,68257060108,0), (670151,74068204409,1), (840251,44205448409,0), 
  (1020600,85054860358,0), (1180451,82467104534,0), (1350551,52604348534,1), (1360800,63591004483,0), (1520651,22741592534,0), (1871100,80388804733,1), 
  (2030951,31140492659,1), (2041200,20663292733,0), (2201051,1277736659,0), (2211300,58924948858,1), (2371151,69402148784,0), (2551500,37461092983,1), 
  (2881451,77801048909,1), (3061800,54258893233,1), (3402000,32795037358,1), (3561851,56337193034,0), (3572100,71056693483,1), (4082400,87854493733,1), 
  (4252500,28128981733,1), (4412351,5010581159,1), (4582451,73134993284,0), (4752551,43272237284,0), (4922651,13409481284,1), (4932900,83188438108,1), 
  (5092751,81533893409,0), (5273100,61724582233,0), (5443200,1999070233,0), (5613300,40260726358,1), (5943251,30207281534,0), (6113351,344525534,1), 
  (6463800,35594670733,0), (6633900,73856326858,0), (6793751,76867837784,1), (7133951,17142325784,1), (7144200,90654127108,1), (7474151,55403981909,0), 
  (8154551,33940126034,1), (8324651,4077370034,0), (8494751,72201782159,1), (8505000,4798703608,1), (8845200,81322015858,1), (9005051,80600682284,1), 
  (9015300,21596503858,1), (9175151,50737926284,1), (9345251,20875170284,0), (9865800,16930448233,1), (10035900,55192104358,0), (10195751,67535726534,0), 
  (10206000,93453760483,1), (10535951,7810214534,1), (10706051,75934626659,0), (10716300,12264392608,1), (10886400,50526048733,1), (11226600,29062192858,0), 
  (11386451,54470770784,1), (11396700,67323848983,1), (11566800,7598336983,0), (11726651,92732426909,0), (11907000,84121649233,0), (12066851,33006914909,0), 
  (12077100,24396137233,1), (12236951,3144158909,1), (12407051,71268571034,0), (12577151,41405815034,0), (12747251,11543059034,0), (12757500,79455593608,0), 
  (13087451,49804715159,0), (13097700,57991737733,1), (13257551,19941959159,1), (13427651,88066371284,0), (13597751,58203615284,0), (13937951,96465271409,1), 
  (14118300,91587338233,1), (14278151,36739759409,1), (14448251,6877003409,1), (14618351,75001415534,1), (14628600,10397970358,1), (14798700,48659626483,1), 
  (14968800,86921282608,1), (15128651,83400315659,1), (15138900,27195770608,1), (15298751,53537559659,1), (15479100,5731914733,0), (15638951,91799215784,1), 
  (15649200,43993570858,1), (15809051,61936459784,1), (15979151,32073703784,0), (16159500,60791371108,1), (16319351,70335359909,0), (16329600,1065859108,1), 
  (16499700,39327515233,1), (16659551,10609847909,0), (16669800,77589171358,1), (16839900,17863659358,0), (17010000,56125315483,0), (17180100,94386971608,1), 
  (17350200,34661459608,1), (17520300,72923115733,1), (17680151,27407648159,0), (17860500,51459259858,0)
])
private lemma orb6_ok : OrbitValid orb6 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (115803016875, 98063535482, [
  (500051,1330283911,1), (510300,58359643982,0), (1010351,97281355036,1), (1020600,18655752482,0), (1530900,94754877857,0), (2030951,57577463536,1), 
  (2041200,55050986357,1), (2541251,37725517786,1), (2551500,15347094857,1), (3061800,91446220232,1), (3561851,113824643161,1), (3572100,51742328732,0), 
  (4072151,93972697411,1), (4082400,12038437232,1), (4582451,74120751661,0), (5092751,54268805911,0), (5603051,34416860161,0), (5613300,8729779607,1), 
  (6113351,14564914411,1), (6123600,84828904982,1), (6623651,110515985536,1), (6633900,45125013482,0), (7133951,90664039786,0), (7644251,70812094036,0), 
  (7654500,81520247357,0), (8154551,50960148286,0), (8164800,41816355857,0), (8664851,31108202536,0), (8675100,2112464357,1), (9175151,11256256786,1), 
  (9185400,78211589732,1), (9685451,107207327911,0), (9695700,38507698232,0), (10195751,87355382161,0), (10206000,114606823607,0), (10706051,67503436411,1), 
  (10716300,74902932107,1), (11216351,47651490661,0), (11226600,35199040607,0), (11736900,111298165982,0), (12236951,7947599161,1), (12247200,71594274482,0), 
  (12747251,103898670286,1), (12757500,31890382982,1), (13257551,84046724536,1), (13267800,107989508357,0), (13767851,64194778786,0), (13778100,68285616857,0), 
  (14288400,28581725357,0), (14788451,24490887286,1), (14798700,104680850732,0), (15298751,4638941536,0), (15309000,64976959232,0), (15809051,100590012661,1), 
  (15819300,25273067732,1), (16319351,80738066911,0), (16329600,101372193107,1), (16829651,60886121161,1), (16839900,61668301607,1), (17339951,41034175411,0), 
  (17850251,21182229661,0), (17860500,98063535482,0)
])
private lemma orb7_ok : OrbitValid orb7 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (115803016875, 36149355899, [
  (329951,52849579702,0), (500051,1013943577,1), (670151,64981324327,0), (680400,84676334399,0), (1010351,77113068952,1), (1020600,108939823649,1), 
  (1180451,25277432827,0), (1530900,29532040649,1), (1690751,101376558202,1), (1701000,41663785274,1), (1860851,49540922077,1), (2030951,113508302827,0), 
  (2041200,65927274524,0), (2211300,78059019149,0), (2371151,9837030577,1), (2711351,21968775202,1), (2721600,114454253024,1), (2881451,85936155952,1), 
  (3051551,34100519827,1), (3061800,22914725399,1), (3221651,98067900577,1), (3561851,110199645202,1), (3572100,59309959274,0), (3731951,58364009077,0), 
  (3742200,71441703899,0), (3902051,6528372952,0), (4072151,70495753702,1), (4242251,18660117577,0), (4252500,107836937774,1), (4582451,30791862202,0), 
  (4592700,16297410149,1), (4922651,42923606827,1), (5103000,52692644024,0), (5273100,64824388649,0), (5443200,76956133274,0), (5603051,67187096077,1), 
  (5613300,89087877899,0), (5773151,15351459952,1), (5953500,113351367149,1), (6113351,27483204577,0), (6293700,21811839524,1), (6963851,115714074577,1), 
  (6974100,70338818024,1), (7133951,63878438452,0), (7144200,82470562649,1), (7304051,12042802327,0), (7484400,106734051899,0), (7814351,88141927702,0), 
  (7824600,15194524274,0), (7984451,36306291577,0), (7994700,27326268899,1), (8154551,100273672327,0), (8334900,51589758149,0), (8505000,63721502774,0), 
  (8675100,75853247399,1), (8834951,8734144702,1), (9015300,100116736649,1), (9175151,20865889327,0), (9185400,112248481274,0), (9515351,32997633952,0), 
  (10035900,57104187524,1), (10195751,57261123202,0), (10206000,69235932149,1), (10365851,5425487077,1), (10376100,81367676774,0), (10886400,1959893774,0), 
  (11056500,14091638399,1), (11216351,93656357077,0), (11386451,41820720952,0), (11396700,38355127649,0), (11556551,105788101702,0), (11726651,53952465577,0), 
  (11736900,62618616899,1), (11896751,2116829452,0), (12077100,86882106149,0), (12747251,90347699452,1), (12927600,31737812399,1), (13097700,43869557024,1), 
  (13427651,114611188702,0), (13437900,68133046274,1), (13937951,74907297202,0), (13948200,104528280149,0), (14108051,23071661077,1), (14278151,87039041827,0), 
  (14288400,12988752524,1), (14628600,37252241774,1), (14788451,47335150327,1), (14798700,49383986399,0), (14958551,111302531077,1), (14968800,61515731024,0), 
  (15128651,59466894952,1), (15138900,73647475649,0), (15309000,85779220274,1), (15468851,71598639577,1), (15479100,97910964899,0), (15638951,19763003452,1), 
  (15819300,6371437274,1), (16149251,95862128827,1), (16329600,42766671149,0), (16489451,107993873452,0), (17010000,91293649649,0), (17180100,103425394274,1), 
  (17510051,28586090452,1), (17520300,11885866649,1), (17850251,40717835077,1), (17860500,36149355899,1)
])
private lemma orb8_ok : OrbitValid orb8 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (293961504375, 249263438426, [
  (510300,58888368926,0), (1020600,162474803801,0), (1530900,266061238676,0), (3061800,282859038926,1), (6633900,126079569926,1), (7654500,39290935301,0), 
  (8154551,44370285898,0), (8164800,142877370176,0), (9695700,159675170426,1), (10716300,72886535801,0), (11736900,280059405551,1), (12247200,89684336051,0), 
  (13267800,2895701426,0), (13778100,106482136301,0), (14798700,19693501676,0), (15309000,123279936551,1), (16839900,140077736801,1), (17350200,243664171676,0), 
  (17860500,53289102176,1), (18370800,156875537051,0), (18881100,260461971926,0), (20412000,277259772176,0), (20922300,86884702676,0), (21942900,96068051,0), 
  (22963500,207268937801,1), (23473800,16893868301,1), (24494400,224066738051,1), (25004700,33691668551,1), (25515000,137278103426,1), (26015051,240344622148,1), 
  (26535600,50489468801,0), (29087100,274460138801,0), (29597400,84085069301,1), (30107700,187671504176,0), (32148900,14094234926,0), (32659200,117680669801,0), 
  (33679800,30892035176,1), (35210700,47689835426,1), (36231300,254862705176,1), (36741600,64487635676,0), (37762200,271660505426,0), (40313700,201669671051,0), 
  (42354900,28092401801,0), (42865200,131678836676,0), (43375500,235265271551,1), (43875551,142357454023,1), (44906400,252063071801,1), (45416700,61688002301,1), 
  (46437300,268860872051,1), (47968200,285658672301,0), (48478500,95283602801,0), (49499100,8494968176,0), (50009400,112081403051,1), (50519700,215667837926,0), 
  (51030000,25292768426,1), (53581500,249263438426,1)
])
private lemma orb9_ok : OrbitValid orb9 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (881884513125, 505788566071, [
  (2030951,742257616358,0), (5092751,255121409108,1), (8154551,649869714983,1), (9685451,406301611358,1), (15809051,313913709983,1), (18870851,708662015858,1), 
  (21932651,221525808608,0), (22963500,253821562321,1), (23463551,859842218108,1), (26525351,372706010858,0), (28056251,129137907233,1), (29587151,767454316733,0), 
  (31118051,523886213108,1), (32648951,280318109483,0), (37241651,431498311733,1), (38772551,187930208108,0), (41834351,582678513983,0), (43365251,339110410358,1), 
  (45927000,1854558571,1), (46427051,733858716233,1), (51019751,3154405358,1), (55612451,154334607608,0), (57143351,792651017108,0), (58674251,549082913483,0), 
  (60205151,305514809858,0), (61736051,61946706233,1), (64797851,456695012108,1), (67859651,851443317983,1), (68890500,631772067946,0), (69390551,607875214358,1), 
  (72452351,120739007108,1), (75514151,515487312983,0), (77045051,271919209358,1), (80106851,666667515233,0), (86230451,574279613858,0), (87761351,330711510233,0), 
  (89292251,87143406608,0), (91854000,379805064196,1), (95415851,876640018358,0), (98477651,389503811108,0), (103070351,540684013358,0), (104601251,297115909733,0), 
  (109193951,448296111983,1), (110724851,204728008358,1), (112255751,843044417858,1), (114817500,127838060446,1), (118379351,750656516483,0), (119910251,507088412858,1), 
  (122972051,19952205608,1), (127564751,171132407858,1), (129095651,809448817358,0), (133688351,78744506483,1), (136750151,473492812358,0), (137781000,757755569821,1), 
  (148997351,288717009608,0), (150528251,45148905983,1), (152059151,683465315483,1), (155120951,196329108233,1), (159713651,347509310483,0), (160744500,505788566071,0)
])
private lemma orb10_ok : OrbitValid orb10 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1273833185625, 1059300682054, [
  (500051,878533661267,1), (510300,1095695915929,0), (1020600,1132091149804,0), (1530900,1168486383679,0), (2041200,1204881617554,0), (2551500,1241276851429,1), 
  (3051551,332605153142,1), (3061800,3838899679,0), (4082400,76629367429,0), (4592700,113024601304,1), (5103000,149419835179,1), (5603051,1060509830642,1), 
  (5613300,185815069054,1), (6633900,258605536804,1), (7144200,295000770679,0), (7654500,331396004554,1), (8154551,514581322517,1), (8164800,367791238429,1), 
  (8675100,404186472304,0), (9185400,440581706179,0), (9695700,476976940054,0), (10206000,513372173929,0), (10706051,1242486000017,1), (10716300,549767407804,0), 
  (11736900,622557875554,0), (12247200,658953109429,0), (13257551,696557491892,1), (13267800,731743577179,0), (13778100,768138811054,1), (14288400,804534044929,1), 
  (14798700,840929278804,1), (15309000,877324512679,0), (15809051,150628983767,1), (15819300,913719746554,1), (16329600,950114980429,1), (16839900,986510214304,0), 
  (17350200,1022905448179,1), (17860500,1059300682054,1)
])
private lemma orb11_ok : OrbitValid orb11 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1273833185625, 1048404383038, [
  (170100,1072667872288,0), (329951,221081483174,0), (680400,1145458340038,1), (840251,257476717049,0), (850500,1169721829288,1), (1010351,269608461674,0), 
  (1020600,1193985318538,0), (1360800,1242512297038,0), (1520651,306003695549,1), (1701000,17206089913,0), (1860851,330267184799,0), (2041200,65733068413,1), 
  (2201051,354530674049,1), (2381400,114260046913,0), (2541251,378794163299,0), (2711351,390925907924,1), (2721600,162787025413,0), (2881451,403057652549,0), 
  (3061800,211314003913,1), (3221651,427321141799,0), (3391751,439452886424,1), (3402000,259840982413,0), (3572100,284104471663,1), (3902051,475848120299,1), 
  (4072151,487979864924,1), (4242251,500111609549,0), (4412351,512243354174,0), (4422600,405421917913,1), (4582451,524375098799,0), (4592700,429685407163,1), 
  (4762800,453948896413,1), (4922651,548638588049,1), (4932900,478212385663,1), (5092751,560770332674,0), (5262851,572902077299,0), (5432951,585033821924,0), 
  (5443200,551002853413,1), (5603051,597165566549,1), (5783400,599529831913,1), (5943251,621429055799,1), (6113351,633560800424,1), (6123600,648056810413,0), 
  (6463800,696583788913,1), (6633900,720847278163,0), (6963851,694219523549,0), (6974100,769374256663,1), (7133951,706351268174,0), (7314300,817901235163,0), 
  (7484400,842164724413,1), (7644251,742746502049,1), (7984451,767009991299,1), (7994700,914955192163,1), (8154551,779141735924,0), (8494751,803405225174,1), 
  (8664851,815536969799,0), (8834951,827668714424,0), (9175151,851932203674,0), (9355500,1109063106163,0), (9525600,1133326595413,0), (9685451,888327437549,0), 
  (9695700,1157590084663,0), (9855551,900459182174,0), (10025651,912590926799,0), (10206000,1230380552413,0), (10716300,29337834538,0), (11046251,985381394549,0), 
  (11056500,77864813038,0), (11216351,997513139174,0), (11556551,1021776628424,1), (11566800,150655280788,1), (11736900,174918770038,0), (11896751,1046040117674,1), 
  (11907000,199182259288,1), (12587400,296236216288,0), (12757500,320499705538,0), (12927600,344763194788,1), (13257551,1143094074674,1), (13267800,393290173288,0), 
  (13437900,417553662538,0), (13597751,1167357563924,0), (13778100,466080641038,0), (13937951,1191621053174,0), (13948200,490344130288,1), (14118300,514607619538,1), 
  (14288400,538871108788,0), (14448251,1228016287049,1), (14618351,1240148031674,1), (14788451,1252279776299,0), (14958551,1264411520924,0), (15128651,2710079924,1), 
  (15138900,660188555038,1), (15298751,14841824549,1), (15309000,684452044288,1), (15468851,26973569174,1), (15649200,732979022788,1), (15809051,51237058424,1), 
  (15819300,757242512038,0), (15989400,781506001288,0), (16489451,99764036924,1), (16659551,111895781549,0), (16839900,902823447538,1), (16999751,136159270799,1), 
  (17180100,951350426038,0), (17520300,999877404538,1), (17690400,1024140893788,0), (17860500,1048404383038,1)
])
private lemma orb12_ok : OrbitValid orb12 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (3821499556875, 1318223829248, [
  (500051,2990434845379,1), (510300,3210775990748,1), (1010351,115211369254,1), (1530900,3174380756873,0), (2030951,2007763530754,1), (2541251,2954039611504,1), 
  (3061800,1209038127623,1), (3572100,3101590289123,1), (4072151,1971368296879,1), (4582451,2917644377629,1), (6113351,1934973063004,1), (6123600,1099852425998,1), 
  (6623651,2881249143754,0), (6633900,2992404587498,0), (7133951,6025667629,0), (7654500,2956009353623,1), (8154551,1898577829129,0), (8164800,1027061958248,1), 
  (8675100,2919614119748,1), (9185400,990666724373,0), (9695700,2883218885873,0), (10195751,1862182595254,1), (10706051,2808458676004,0), (10716300,2846823651998,0), 
  (11226600,917876256623,1), (11736900,2810428418123,0), (12247200,881481022748,0), (12747251,2772063442129,0), (12757500,2774033184248,1), (13257551,3718339522879,0), 
  (13767851,843116046754,1), (14288400,808690554998,1), (14788451,2735668208254,0), (14798700,2701242716498,0), (15819300,2664847482623,0), (16329600,735900087248,1), 
  (16839900,2628452248748,1), (17339951,3645549055129,1), (17860500,2592057014873,1), (18870851,2662877740504,1), (18881100,2555661780998,0), (19901700,2519266547123,1), 
  (20401751,1680206425879,0), (21432600,553923917873,1), (21932651,697535111254,1), (21942900,2446476079373,0), (22953251,2590087272754,0), (23463551,3536363353504,0), 
  (23473800,481133450123,0), (23973851,661139877379,0), (25504751,3499968119629,1), (26015051,624744643504,0), (27035651,2517296805004,1), (27045900,2264499909998,0), 
  (28056251,588349409629,0), (28066500,2228104676123,1), (28576800,299157280748,1), (30607751,1498230256504,1), (30618000,226366812998,0), (31118051,2444506337254,0), 
  (31638600,189971579123,0), (32148900,2082523740623,1), (32659200,153576345248,0), (33159251,2408111103379,0), (33169500,2046128506748,1), (33679800,117181111373,0), 
  (34179851,479163708004,0), (34190100,2009733272873,0), (34700400,80785877498,0), (35200451,2371715869504,0), (36221051,442768474129,0), (36231300,1936942805123,1), 
  (37251900,1900547571248,1), (38262251,406373240254,1), (38272500,1864152337373,1), (39282851,2298925401754,0), (39793151,3245201482504,0), (40303451,369978006379,0), 
  (40813751,1316254087129,0), (41834351,3208806248629,0), (42344651,333582772504,0), (42354900,1718571401873,1), (43375500,1682176167998,0), (44385851,297187538629,1), 
  (44396100,1645780934123,0), (44906400,3538333095623,0), (45406451,2189739700129,1), (46937351,1207068385504,1), (47957951,3099620547004,1), (47968200,3429147393998,1), 
  (48468251,224397070879,0), (48478500,1500199998623,1), (48978551,1170673151629,1), (48988800,3392752160123,1), (49488851,2116949232379,1), (50509451,188001837004,1), 
  (50519700,1427409530873,1), (51019751,1134277917754,1), (51530051,2080553998504,1), (51540300,1391014296998,1), (52050600,3283566458498,0), (52550651,151606603129,1), 
  (52560900,1354619063123,0), (53060951,1097882683879,1), (53571251,2044158764629,0), (53581500,1318223829248,1)
])
private lemma orb13_ok : OrbitValid orb13 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (11464498670625, 3372245244094, [
  (3561851,6380285565062,0), (4592700,3699802348969,0), (6123600,11451987164344,0), (8154551,811814782187,0), (12247200,8067230413969,0), (16839900,8394787518844,1), 
  (17339951,1139371887062,1), (21432600,8722344623719,0), (21932651,7035399774812,0), (22963500,5010030768469,1), (26025300,9049901728594,1), (26525351,1466928991937,1), 
  (29087100,1625274018094,0), (30618000,9377458833469,1), (32148900,5665144978219,0), (33679800,1952831122969,1), (35210700,9705015938344,1), (35710751,1794486096812,1), 
  (36741600,5992702083094,0), (38272500,2280388227844,1), (40303451,7690513984562,0), (42865200,2607945332719,1), (44396100,10360130148094,0), (44896151,2122043201687,0), 
  (47457900,2935502437594,1), (49488851,8018071089437,0), (50519700,6975373397719,1), (52050600,3263059542469,0), (54081551,2449600306562,0), (58174200,11342801462719,0), 
  (58674251,8345628194312,1), (59705100,7630487607469,0), (63266951,2777157411437,1), (65828700,4245730857094,0), (67859651,8673185299187,0), (70421400,4573287961969,1), 
  (71952300,860974106719,0), (72452351,3104714516312,1), (73483200,8613158922094,1), (76545000,1188531211594,0), (77045051,9000742404062,1), (81137700,1516088316469,1), 
  (81637751,3432271621187,0), (82668600,9268273131844,1), (85730400,1843645421344,0), (86230451,9328299508937,1), (87261300,9595830236719,0), (90323100,2171202526219,1), 
  (90823151,3759828726062,0), (91854000,9923387341594,0), (95415851,9655856613812,0), (96446700,10250944446469,0), (100008551,4087385830937,1), (101039400,10578501551344,0), 
  (107163000,7193744800969,1), (108693900,3481430945719,1), (109193951,4414942935812,0), (111755700,7521301905844,0), (113286600,3808988050594,1), (113786651,10310970823562,1), 
  (114817500,96674195344,0), (116348400,7848859010719,1), (118379351,4742500040687,0), (120941100,8176416115594,0), (122972051,10638527928437,0), (124002900,751788405094,1), 
  (127564751,5070057145562,0), (128595600,1079345509969,1), (131657400,5119216470094,1), (132157451,10966085033312,1), (133188300,1406902614844,0), (136250100,5446773574969,1), 
  (136750151,5397614250437,1), (140842800,5774330679844,0), (141342851,11293642138187,0), (145435500,6101887784719,0), (145935551,5725171355312,1), (146966400,2389573929469,0), 
  (153090000,10469315849719,1), (155120951,6052728460187,1), (156151800,3044688139219,1), (159213600,7084559099344,1), (159713651,484257677312,0), (160744500,3372245244094,1)
])
private lemma orb14_ok : OrbitValid orb14 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (11464498670625, 9113546740457, [
  (500051,6558428405836,1), (3061800,10314589458332,1), (3561851,1426700429461,0), (6123600,51133505582,1), (6623651,7759471123711,0), (8154551,10925856470836,1), 
  (10716300,7584946917707,1), (12747251,8960513841586,0), (14278151,662400518086,0), (15309000,3654261659207,0), (16839900,9987032353457,1), (18370800,4855304377082,1), 
  (20401751,1863443235961,1), (21432600,6056347094957,1), (24994451,11362599277336,1), (26025300,2125661836457,1), (29087100,3326704554332,1), (29587151,9397256648086,1), 
  (31118051,1099143324586,1), (34179851,7431914018836,1), (35210700,5728789990082,0), (36741600,597062013707,1), (37241651,2300186042461,1), (38272500,6929832707957,0), 
  (38772551,5466571389586,0), (40303451,8632956736711,1), (41334300,8130875425832,1), (41834351,334843413211,1), (42865200,2999147449457,1), (43365251,3501228760336,1), 
  (44896151,6667614107461,0), (45927000,4200190167332,0), (46427051,9833999454586,0), (50519700,269504908832,1), (51019751,7868656825336,0), (52550651,11035042172461,0), 
  (53581500,1470547626707,1), (55612451,5903314196086,0), (56643300,2671590344582,0), (58174200,9004361038832,1), (58674251,771586219711,0), (60205151,3937971566836,0), 
  (64297800,11406446474582,1), (65828700,6274718498207,1), (66328751,5139014284711,1), (67859651,8305399631836,0), (70421400,2344033239707,0), (73483200,3545075957582,1), 
  (73983251,9506442349711,0), (76545000,4746118675457,1), (78075900,11078889369707,1), (78575951,7541099720461,0), (79606800,5947161393332,0), (80106851,10707485067586,1), 
  (81637751,2409371744086,1), (82668600,7148204111207,1), (84699551,8742142438336,0), (88792200,9550289546957,1), (89292251,6776799809086,0), (90823151,9943185156211,1), 
  (91854000,10751332264832,1), (93384900,5619604288457,1), (93884951,4811457179836,0), (94915800,487876312082,1), (95415851,7977842526961,0), (96446700,6820647006332,0), 
  (97977600,1688919029957,1), (98477651,2846114550586,1), (99508500,8021689724207,1), (100008551,6012499897711,0), (102570300,9222732442082,1), (104101200,4091004465707,0), 
  (104601251,4047157268461,0), (105632100,10423775159957,0), (109193951,2081814639211,1), (110224800,6493089901457,1), (113286600,7694132619332,0), (115317551,3282857357086,1), 
  (116348400,8895175337207,1), (116848451,6449242704211,1), (119910251,1317514727836,1), (120941100,4964490078707,0), (121441151,4483900074961,0), (122972051,7650285422086,1), 
  (124002900,6165532796582,0), (124502951,10816670769211,0), (125533800,1033804820207,1), (128595600,2234847538082,0), (129095651,8851328139961,0), (132157451,3719600163586,1), 
  (134719200,4636932973832,1), (136250100,10969703668082,0), (136750151,1754257534336,0), (137781000,5837975691707,0), (139811951,8087028228586,1), (140842800,7039018409582,1), 
  (141342851,11253413575711,1), (142373700,1907290433207,1), (144404651,6121685599336,0), (146966400,9441103845332,0), (148497300,4309375868957,0), (148997351,4156342970086,0), 
  (153090000,378690610457,1), (153590051,2191000340836,1), (155120951,5357385687961,0), (160744500,9113546740457,0)
])
private lemma orb15_ok : OrbitValid orb15 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (11464498670625, 11442032925299, [
  (3061800,6747047755424,1), (4592700,10131804505799,1), (7654500,5436819335924,1), (8154551,9718112033527,0), (9185400,8821576086299,1), (12247200,4126590916424,1), 
  (13778100,7511347666799,1), (16839900,2816362496924,0), (22963500,4890890827799,0), (24494400,8275647578174,0), (31118051,6442540984777,1), (32148900,2270433988799,1), 
  (33679800,5655190739174,1), (35210700,9039947489549,1), (38272500,4344962319674,0), (41334300,11114475820424,1), (45927000,9804247400924,0), (48988800,5109262231049,0), 
  (54081551,3166969936027,1), (58174200,2488805392049,0), (62766900,1178576972549,1), (64297800,4563333722924,1), (65828700,7948090473299,1), (67359600,11332847223674,1), 
  (68890500,3253105303424,1), (73483200,1942876883924,0), (76545000,8712390384674,0), (77045051,11355897557902,0), (87261300,9476690296049,0), (90323100,4781705126174,0), 
  (96446700,6856233457049,1), (99508500,2161248287174,0), (100008551,8080326509152,0), (101039400,5546005037549,1), (104101200,851019867674,0), (105632100,4235776618049,0), 
  (107163000,7620533368424,0), (108693900,11005290118799,1), (111755700,6310304948924,0), (116348400,5000076529424,1), (117879300,8384833279799,1), (119410200,305091359549,0), 
  (120941100,3689848109924,0), (122972051,4804755460402,0), (125533800,2379619690424,1), (127064700,5764376440799,1), (130126500,1069391270924,1), (131657400,4454148021299,1), 
  (133188300,7838904771674,1), (134719200,11223661522049,1), (139311900,9913433102549,1), (140842800,1833691182299,0), (145935551,1529184411652,1), (146966400,3908219513174,1), 
  (148497300,7292976263549,0), (150028200,10677733013924,1), (151559100,2597991093674,0), (157682700,4672519424549,1), (159213600,8057276174924,0), (160744500,11442032925299,0)
])
private lemma orb16_ok : OrbitValid orb16 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (64965492466875, 55207109872883, [
  (3051551,4851722329984,0), (5092751,55586678351734,1), (5103000,49019920114133,1), (6113351,15988663895734,0), (6123600,34789383669008,0), (7133951,41356141906609,1), 
  (7144200,20558847223883,1), (8154551,1758127450609,1), (8164800,6328310778758,0), (10206000,42832730355383,1), (11216351,12895069016359,0), (11226600,28602193910258,1), 
  (14278151,24032010582109,0), (14288400,50876077041758,1), (16319351,9801474136984,1), (16329600,22415004151508,0), (17339951,35168952147859,0), (17350200,8184467706383,1), 
  (19381151,20938415702734,0), (20401751,46305893713609,0), (20412000,30458350837883,0), (21432600,16227814392758,0), (22442951,32075357268484,1), (22453200,1997277947633,1), 
  (24484151,17844820823359,0), (26535600,10040624634008,0), (29587151,14751225943984,1), (31628351,520689498859,1), (31638600,3853434875258,0), (33679800,40357854451883,1), 
  (34700400,26127318006758,1), (36731351,62392587086359,0), (36741600,62631737583383,1), (38772551,48162050641234,1), (39793151,8564036185234,0), (39803400,19940128248008,1), 
  (40813751,33931514196109,1), (41834351,59298992206984,1), (41844600,56444547824633,0), (42854951,19700977750984,0), (42865200,42214011379508,1), (46947600,50257358065883,0), 
  (47968200,36026821620758,1), (48988800,21796285175633,0), (53060951,13513787992234,1), (54091800,15609095416883,1), (56122751,24650729557984,0), (56133000,52113514993508,0), 
  (57143351,50018207568859,1), (57153600,37882978548383,0), (58174200,23652442103258,0), (60205151,61155149134609,0), (60215400,60156861679883,1), (61236000,45926325234758,0), 
  (62246351,46924612689484,0), (63266951,7326598233484,0), (63277200,17465252344508,1), (65308151,58061554255234,0), (65318400,53969671921133,0), (66339000,39739135476008,1), 
  (68369951,4233003354109,1), (69390551,29600481364984,0), (69400800,62013018607508,0), (70411151,54967959375859,1), (70421400,47782482162383,0), (71431751,15369944919859,1), 
  (71442000,33551945717258,1), (72452351,40737422930734,1), (72462600,19321409272133,1), (73472951,1139408474734,1), (73483200,5090872827008,1), (74493551,26506886485609,1), 
  (76534751,12276350040484,1), (76545000,27364755958508,0), (77555351,37643828051359,1), (77565600,13134219513383,1), (78575951,63011306062234,0), (79596551,23413291606234,1), 
  (79606800,49638639090008,1), (80617151,48780769617109,1), (80627400,35408102644883,1), (81637751,9182755161109,1), (82668600,6947029754633,1), (83678951,59917711182859,0), 
  (83689200,57681985776383,1), (85730400,29220912886133,0), (87771600,759839995883,0), (88781951,56824116303484,0), (89802551,17226101847484,1), (90833400,23033723127383,0), 
  (91854000,8803186682258,1), (93884951,53730521424109,0), (93895200,45307606258883,1), (94905551,14132506968109,0), (95926151,39499984978984,1), (97967351,25269448533859,0), 
  (98987951,50636926544734,0), (100008551,11038912088734,0), (101039400,10659343609883,1), (104090951,47543331665359,1), (104101200,32933226741383,0), (105111551,7945317209359,0), 
  (105121800,18702690296258,1), (106132151,33312795220234,1), (106142400,4472153851133,1), (107163000,55207109872883,0)
])
private lemma orb17_ok : OrbitValid orb17 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (194896477400625, 153091236101717, [
  (3061800,65851860503342,1), (6123600,173508962305592,1), (8154551,74003921180191,0), (14278151,181661022982441,0), (15309000,106687312911092,0), (18370800,19447937312717,1), 
  (20401751,94421647384066,1), (21432600,127105039114967,0), (29587151,61010822686816,0), (36741600,80701115924342,1), (38772551,27599997989566,1), (41834351,81428548890691,0), 
  (42865200,101118842128217,0), (44896151,135257099791816,0), (45927000,13879466529842,1), (51019751,48017724193441,1), (58174200,54714918937592,1), (60205151,14606899496191,1), 
  (64297800,75132645141467,0), (66328751,122264001298441,1), (70421400,95550371345342,1), (73483200,8310995746967,0), (76545000,115968097549217,0), (78575951,142681727502316,0), 
  (79606800,28728721950842,1), (81637751,1613801002816,1), (82668600,136385823753092,0), (84699551,55442351903941,0), (88792200,156803549956967,1), (90823151,163099453706191,0), 
  (91854000,69564174358592,1), (93884951,22031527206691,1), (94915800,177221276160842,1), (97977600,89981900562467,0), (100008551,129688629008941,1), (104101200,110399626766342,0), 
  (109193951,96277804311691,1), (110224800,130817352970217,1), (113286600,43577977371842,0), (115317551,9038428713316,1), (116348400,151235079174092,0), (121441151,116695530515566,0), 
  (124502951,170524081416691,1), (125533800,84413429779592,1), (128595600,192070531581842,0), (134719200,17591780385092,1), (136750151,190941807620566,0), (137781000,125248882187342,0), 
  (139811951,49873881121066,1), (140842800,38009506588967,1), (146966400,58427232792842,0), (148997351,16463056423816,0), (153090000,78844958996717,1), (155120951,124120158226066,0), 
  (161244551,36880782627691,0), (164306351,90709333528816,0), (167368151,144537884429941,0), (171460800,140098137608342,0), (173491751,57298508831566,1), (177584400,160515863812217,1), 
  (185738951,77716235035441,0), (186769800,93694214417717,0), (189831600,6454838819342,0), (191862551,185373336837691,0), (194924351,44305410338191,1), (195955200,26872565023217,1), 
  (197986151,98133961239316,0), (199017000,134529666825467,1), (201047951,151962512140441,0), (202078800,47290291227092,0), (204109751,10894585640941,1), (207171551,64723136542066,1), 
  (211264200,175365119233217,1), (213295151,172380238344316,1), (214326000,88125743634842,0), (216356951,31312311844816,1), (217387800,886368036467,1), (219418751,85140862745941,0), 
  (226573200,128961196042592,1), (228604151,51730038048691,1), (234727751,159387139850941,0), (238820400,169796648450342,1), (240851351,72147764252566,0), (250036751,38736939555316,1), 
  (254129400,123392725259717,0), (256160351,146394041357566,0), (257191200,36153349661342,1), (259222151,5326114858066,0), (260253000,143810451463592,1), (263314800,56571075865217,1), 
  (265345751,112983216660316,0), (266376600,164228177667467,1), (277592951,133400942864191,0), (280654751,187229493765316,1), (281685600,117824254476842,1), (283716551,46161567265816,0), 
  (284747400,30584878878467,1), (289840151,153818669068066,1), (292901951,12750742568566,0), (296994600,71420331286217,1), (302087351,174236395271941,0), (303118200,91838057490092,1), 
  (305149151,33168468772441,0), (309241800,112255783693967,1), (314334551,194654121475816,0), (321489000,153091236101717,0)
])
private lemma orb18_ok : OrbitValid orb18 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (194896477400625, 1, [
  (8154551,41100694712123,1), (11216351,109778501034248,0), (14278151,178456307356373,0), (23463551,189593248922123,0), (26525351,63374577843623,1), (29587151,132052384165748,1), 
  (44896151,85648460975123,1), (51019751,28107596218748,0), (54081551,96785402540873,1), (66328751,176600150428748,0), (72452351,119059285672373,0), (78575951,61518420915998,0), 
  (81637751,130196227238123,1), (84699551,3977556159623,1), (87761351,72655362481748,1), (90823151,141333168803873,1), (96946751,83792304047498,1), (100008551,152470110369623,0), 
  (103070351,26251439291123,0), (106132151,94929245613248,1), (112255751,37388380856873,0), (118379351,174743993501123,0), (121441151,48525322422623,0), (124502951,117203128744748,1), 
  (133688351,128340070310498,1), (136750151,2121399231998,0), (142873751,139477011876248,1), (145935551,13258340797748,0), (148997351,81936147119873,1), (155120951,24395282363498,0), 
  (161244551,161750895007748,1), (179615351,184024778139248,1), (185738951,126483913382873,1), (194924351,137620854948623,1), (197986151,11402183870123,0), (204109751,148757796514373,0), 
  (207171551,22539125435873,1), (210233351,91216931757998,1), (219418751,102353873323748,0), (222480551,171031679645873,1), (225542351,44813008567373,0), (234727751,55949950133123,0), 
  (246974951,135764698020998,1), (262283951,89360774830373,0), (265345751,158038581152498,1), (268407551,31819910073998,0), (271469351,100497716396123,1), (274531151,169175522718248,0), 
  (289840151,122771599527623,0), (292901951,191449405849748,0), (305149151,76367676336998,1), (311272751,18826811580623,1), (317396351,156182424224873,0), (321489000,1,1)
])
private lemma orb19_ok : OrbitValid orb19 := checkOrbit_sound (by decide +kernel)

private def orbitTable : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19]

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  valid_cons orb0_ok (valid_cons orb1_ok (valid_cons orb2_ok (valid_cons orb3_ok (valid_cons orb4_ok (valid_cons orb5_ok (valid_cons orb6_ok (valid_cons orb7_ok (valid_cons orb8_ok (valid_cons orb9_ok (valid_cons orb10_ok (valid_cons orb11_ok (valid_cons orb12_ok (valid_cons orb13_ok (valid_cons orb14_ok (valid_cons orb15_ok (valid_cons orb16_ok (valid_cons orb17_ok (valid_cons orb18_ok (valid_cons orb19_ok (fun _ h => nomatch h))))))))))))))))))))

set_option maxRecDepth 4096 in
private def list21 : List ℕ := [2516, 4406, 8186, 13856, 15746, 25196, 27086, 30866, 32756, 34646, 36536, 38426, 42206, 44096, 45986, 47876, 49766, 55436, 57326, 61106, 62996, 64886, 68666, 72446, 76226, 81896, 83786, 89456, 102686, 106466, 108356, 115916, 119696, 121586, 123476, 125366, 127256, 129146, 131036, 136706, 140486, 144266, 159386, 163166, 166946, 168836, 180176, 182066, 183956, 189626, 193406, 195296, 197186]
set_option maxRecDepth 4096 in
private def listSurv : List ℕ := [626, 6296, 10076, 11966, 17636, 19526, 21416, 23306, 28976, 40316, 51656, 53546, 59216, 66776, 70556, 74336, 78116, 80006, 85676, 87566, 91346, 93236, 95126, 97016, 98906, 100796, 104576, 110246, 112136, 114026, 117806, 132926, 134816, 138596, 142376, 146156, 148046, 149936, 151826, 153716, 155606, 157496, 161276, 165056, 170726, 172616, 174506, 176396, 178286, 185846, 187736, 191516]

set_option maxRecDepth 4096 in
private lemma col21_ok : checkRows21 orbitTable list21 [
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,3),(11,0,17),(7,0,26),(14,0,4),(15,0,6),(5,0,34),(6,0,43),(4,0,12),(9,0,7),(10,0,3),(16,0,4),(12,0,53),(8,0,52),(13,0,17),(17,0,8),(18,0,3),(19,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,1),(11,14,7),(7,2,50),(14,5,12),(15,4,13),(5,38,82),(6,67,45),(4,38,52),(9,33,46),(10,54,57),(16,48,53),(12,70,51),(8,70,48),(13,2,33),(17,43,55),(18,2,7),(19,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,11),(11,5,23),(7,5,34),(14,19,33),(15,12,31),(5,15,64),(6,4,50),(4,0,26),(9,38,7),(10,38,47),(16,26,33),(12,101,50),(8,99,44),(13,4,55),(17,33,56),(18,6,14),(19,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,5),(11,9,27),(7,10,41),(14,39,63),(15,22,55),(5,30,95),(6,7,54),(4,0,45),(9,17,7),(10,8,28),(16,54,11),(12,97,47),(8,88,40),(13,7,89),(17,71,11),(18,10,26),(19,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,3),(11,24,17),(7,12,3),(14,45,73),(15,29,63),(5,76,27),(6,74,56),(4,38,36),(9,49,46),(10,0,21),(16,41,4),(12,59,45),(8,53,38),(13,8,3),(17,14,58),(18,13,32),(19,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,7),(11,18,1),(7,20,56),(14,78,35),(15,48,105),(5,70,39),(6,14,68),(4,0,27),(9,37,7),(10,19,50),(16,49,19),(12,81,41),(8,73,27),(13,12,67),(17,36,13),(18,22,54),(19,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,5),(11,31,27),(7,22,16),(14,82,46),(15,53,5),(5,6,85),(6,79,70),(4,38,16),(9,9,46),(10,8,44),(16,35,11),(12,49,40),(8,34,24),(13,14,79),(17,87,61),(18,25,57),(19,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,1),(11,22,7),(7,25,1),(14,10,65),(15,61,19),(5,91,67),(6,18,75),(4,0,46),(9,16,7),(10,54,33),(16,17,53),(12,75,38),(8,63,19),(13,16,1),(17,74,62),(18,31,64),(19,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,13),(11,36,33),(7,27,23),(14,17,75),(15,67,30),(5,25,5),(6,83,77),(4,38,37),(9,47,46),(10,46,25),(16,8,44),(12,43,36),(8,25,16),(13,18,15),(17,18,15),(18,34,71),(19,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,11),(11,13,23),(7,29,47),(14,25,83),(15,72,38),(5,65,51),(6,47,78),(4,18,22),(9,23,30),(10,38,18),(16,55,33),(12,1,35),(8,92,15),(13,19,31),(17,59,64),(18,36,76),(19,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,9),(11,26,12),(7,31,8),(14,32,7),(15,76,46),(5,3,97),(6,20,80),(4,0,14),(9,54,7),(10,29,10),(16,42,28),(12,71,34),(8,55,12),(13,20,43),(17,5,17),(18,38,80),(19,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,7),(11,3,1),(7,33,30),(14,37,18),(15,79,54),(5,43,29),(6,87,82),(4,38,55),(9,31,46),(10,19,4),(16,30,19),(12,37,32),(8,14,9),(13,21,53),(17,46,66),(18,41,83),(19,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,3),(11,30,17),(7,37,15),(14,52,38),(15,88,73),(5,20,14),(6,23,88),(4,0,30),(9,35,7),(10,0,53),(16,12,4),(12,65,29),(8,45,5),(13,24,78),(17,41,68),(18,45,91),(19,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,1),(11,8,7),(7,39,38),(14,56,49),(15,91,80),(5,60,59),(6,91,90),(4,38,17),(9,8,46),(10,54,48),(16,1,53),(12,28,27),(8,4,3),(13,25,88),(17,90,19),(18,46,93),(19,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,13),(11,21,33),(7,40,61),(14,64,57),(15,96,89),(5,103,1),(6,52,93),(4,18,8),(9,41,30),(10,46,41),(16,50,44),(12,98,26),(8,75,1),(13,26,105),(17,29,70),(18,50,98),(19,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,11),(11,35,23),(7,42,21),(14,71,67),(15,100,97),(5,35,44),(6,24,95),(4,0,49),(9,14,7),(10,38,35),(16,36,33),(12,61,25),(8,37,105),(13,27,13),(17,79,20),(18,51,101),(19,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,9),(11,11,12),(7,44,45),(14,76,77),(15,103,104),(5,78,89),(6,94,98),(4,38,39),(9,45,46),(10,29,30),(16,27,28),(12,22,24),(8,101,103),(13,29,30),(17,21,72),(18,53,105),(19,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,3),(11,15,17),(7,49,52),(14,8,21),(15,7,18),(5,98,8),(6,99,105),(4,38,2),(9,28,46),(10,0,6),(16,56,4),(12,14,21),(8,95,100),(13,32,64),(17,50,23),(18,58,9),(19,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,1),(11,29,7),(7,51,13),(14,16,31),(15,11,28),(5,28,55),(6,59,1),(4,18,43),(9,2,30),(10,54,1),(16,43,53),(12,83,20),(8,57,98),(13,34,77),(17,103,73),(18,60,12),(19,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,11),(11,20,23),(7,55,60),(14,30,51),(15,17,45),(5,9,32),(6,102,6),(4,38,21),(9,5,46),(10,38,51),(16,21,33),(12,8,18),(8,82,94),(13,35,104),(17,93,75),(18,63,20),(19,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,9),(11,34,12),(7,57,19),(14,36,60),(15,21,52),(5,52,81),(6,62,8),(4,18,11),(9,39,30),(10,29,45),(16,13,28),(12,76,16),(8,47,91),(13,36,11),(17,31,25),(18,66,24),(19,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,7),(11,10,1),(7,59,43),(14,44,70),(15,27,60),(5,96,19),(6,34,11),(4,0,51),(9,12,7),(10,19,39),(16,2,19),(12,44,15),(8,6,87),(13,37,28),(17,83,77),(18,70,30),(19,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,3),(11,0,17),(7,0,26),(14,55,4),(15,37,78),(5,69,4),(6,65,15),(4,18,25),(9,19,30),(10,0,26),(16,37,4),(12,73,13),(8,39,83),(13,39,52),(17,67,78),(18,75,40),(19,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,13),(11,28,33),(7,4,11),(14,69,24),(15,44,95),(5,48,94),(6,3,19),(4,38,4),(9,26,46),(10,46,11),(16,18,44),(12,103,11),(8,66,79),(13,41,76),(17,53,80),(18,79,49),(19,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,9),(11,19,12),(7,7,58),(14,81,43),(15,51,3),(5,23,74),(6,38,22),(4,0,35),(9,32,7),(10,29,58),(16,57,28),(12,30,9),(8,97,76),(13,42,102),(17,44,82),(18,82,56),(19,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,3),(11,24,17),(7,12,3),(14,15,73),(15,66,26),(5,40,101),(6,41,27),(4,0,53),(9,10,7),(10,0,42),(16,22,4),(12,23,6),(8,85,72),(13,44,40),(17,86,27),(18,87,69),(19,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,1),(11,37,7),(7,14,24),(14,23,80),(15,71,36),(5,83,37),(6,10,29),(4,38,42),(9,42,46),(10,54,36),(16,14,53),(12,91,4),(8,49,69),(13,46,51),(17,26,84),(18,90,74),(19,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,9),(11,4,12),(7,18,32),(14,42,26),(15,82,59),(5,100,66),(6,12,35),(4,38,5),(9,24,46),(10,29,15),(16,38,28),(12,84,2),(8,41,64),(13,49,87),(17,57,28),(18,95,84),(19,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,9),(11,26,12),(7,31,8),(14,3,7),(15,2,9),(5,72,58),(6,85,44),(4,18,29),(9,15,30),(10,29,34),(16,23,28),(12,39,102),(8,86,50),(13,54,74),(17,76,88),(18,1,4),(19,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,5),(11,16,27),(7,35,54),(14,14,29),(15,10,25),(5,49,42),(6,21,48),(4,38,7),(9,22,46),(10,8,20),(16,3,11),(12,67,100),(8,10,46),(13,56,99),(17,60,89),(18,5,11),(19,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,3),(11,30,17),(7,37,15),(14,22,38),(15,14,35),(5,93,88),(6,89,51),(4,18,48),(9,53,30),(10,0,12),(16,51,4),(12,31,99),(8,78,42),(13,57,10),(17,7,32),(18,8,16),(19,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,9),(11,11,12),(7,44,45),(14,50,77),(15,32,70),(5,45,54),(6,55,57),(4,0,1),(9,6,7),(10,29,49),(16,9,28),(12,93,96),(8,33,36),(13,59,60),(17,91,34),(18,15,35),(19,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,5),(11,2,27),(7,48,28),(14,62,9),(15,40,86),(5,21,31),(6,97,61),(4,18,32),(9,13,30),(10,8,37),(16,45,11),(12,17,94),(8,61,32),(13,61,84),(17,81,35),(18,17,43),(19,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,3),(11,15,17),(7,49,52),(14,68,21),(15,43,93),(5,62,79),(6,58,64),(4,0,20),(9,44,7),(10,0,31),(16,31,4),(12,85,92),(8,23,30),(13,62,98),(17,22,92),(18,19,47),(19,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,1),(11,29,7),(7,51,13),(14,74,31),(15,47,102),(5,105,17),(6,30,66),(4,38,10),(9,21,46),(10,54,22),(16,24,53),(12,52,90),(8,90,28),(13,63,9),(17,63,37),(18,21,52),(19,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,13),(11,6,33),(7,53,36),(14,79,41),(15,50,1),(5,36,63),(6,101,69),(4,18,50),(9,51,30),(10,46,16),(16,15,44),(12,10,89),(8,54,26),(13,65,23),(17,10,94),(18,23,55),(19,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,11),(11,20,23),(7,55,60),(14,2,51),(15,56,8),(5,80,2),(6,60,71),(4,0,40),(9,27,7),(10,38,7),(16,5,33),(12,78,88),(8,13,22),(13,66,38),(17,51,38),(18,27,59),(19,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,9),(11,34,12),(7,57,19),(14,6,60),(15,58,15),(5,13,47),(6,33,73),(4,38,24),(9,1,46),(10,29,2),(16,52,28),(12,46,87),(8,80,21),(13,68,50),(17,105,95),(18,29,61),(19,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,7),(11,10,1),(7,59,43),(14,13,70),(15,64,23),(5,57,92),(6,104,76),(4,18,15),(9,34,30),(10,19,55),(16,39,19),(12,3,86),(8,43,18),(13,69,58),(17,42,40),(18,33,67),(19,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,1),(11,14,7),(7,2,50),(14,34,12),(15,77,49),(5,75,11),(6,2,81),(4,18,34),(9,11,30),(10,54,40),(16,10,53),(12,104,82),(8,35,11),(13,72,96),(17,85,96),(18,39,81),(19,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,11),(11,5,23),(7,5,34),(14,48,33),(15,87,68),(5,53,99),(6,37,86),(4,38,13),(9,18,46),(10,38,27),(16,46,33),(12,33,80),(8,65,7),(13,73,22),(17,69,97),(18,44,88),(19,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,7),(11,32,1),(7,9,17),(14,61,53),(15,94,84),(5,26,84),(6,72,92),(4,0,41),(9,25,7),(10,19,13),(16,25,19),(12,64,77),(8,93,2),(13,75,48),(17,54,98),(18,48,96),(19,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,5),(11,31,27),(7,22,16),(14,28,46),(15,16,42),(5,41,12),(6,16,5),(4,18,54),(9,48,30),(10,8,23),(16,58,11),(12,79,72),(8,102,96),(13,82,47),(17,16,100),(18,62,18),(19,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,1),(11,22,7),(7,25,1),(14,40,65),(15,24,57),(5,18,104),(6,46,9),(4,38,28),(9,55,46),(10,54,9),(16,32,53),(12,5,69),(8,29,89),(13,83,71),(17,3,102),(18,68,28),(19,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,11),(11,13,23),(7,29,47),(14,54,83),(15,34,75),(5,102,86),(6,84,13),(4,0,6),(9,4,7),(10,38,56),(16,16,33),(12,42,68),(8,59,84),(13,85,95),(17,99,104),(18,73,37),(19,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,9),(11,26,12),(7,31,8),(14,59,7),(15,39,83),(5,33,24),(6,49,17),(4,38,47),(9,36,46),(10,29,52),(16,6,28),(12,105,66),(8,17,81),(13,86,6),(17,39,45),(18,77,42),(19,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,11),(11,35,23),(7,42,21),(14,11,67),(15,62,20),(5,73,77),(6,53,26),(4,38,31),(9,52,46),(10,38,14),(16,59,33),(12,95,63),(8,104,74),(13,90,81),(17,9,47),(18,85,65),(19,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,9),(11,11,12),(7,44,45),(14,20,77),(15,69,33),(5,7,16),(6,25,28),(4,18,19),(9,29,30),(10,29,5),(16,47,28),(12,58,62),(8,67,71),(13,92,93),(17,48,1),(18,89,72),(19,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,7),(11,25,1),(7,46,6),(14,27,1),(15,74,41),(5,50,61),(6,96,31),(4,0,9),(9,3,7),(10,19,59),(16,34,19),(12,19,60),(8,31,68),(13,94,5),(17,101,49),(18,92,78),(19,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,1),(11,29,7),(7,51,13),(14,47,31),(15,85,65),(5,68,90),(6,100,36),(4,0,23),(9,40,7),(10,54,43),(16,7,53),(12,12,57),(8,20,62),(13,97,45),(17,30,2),(18,97,86),(19,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,11),(11,20,23),(7,55,60),(14,58,51),(15,92,81),(5,46,71),(6,32,39),(4,18,3),(9,43,30),(10,38,32),(16,40,33),(12,48,56),(8,51,60),(13,100,70),(17,24,4),(18,100,94),(19,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,9),(11,34,12),(7,57,19),(14,66,60),(15,98,90),(5,87,10),(6,103,40),(4,0,44),(9,20,7),(10,29,24),(16,29,28),(12,7,55),(8,8,58),(13,101,80),(17,65,52),(18,102,99),(19,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,7),(11,10,1),(7,59,43),(14,72,70),(15,101,99),(5,22,56),(6,63,42),(4,38,33),(9,50,46),(10,19,17),(16,20,19),(12,74,54),(8,77,56),(13,103,91),(17,12,6),(18,104,103),(19,0,53),(0,0,0)]
] = true := by decide +kernel

private lemma column21 : ∀ r ∈ list21,
    (Nat.digits 2 ((2 ^ (3240 * r + 2801)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 :=
  checkRows21_sound orbitTable_ok col21_ok

set_option maxRecDepth 4096 in
private lemma route1890 (q : ℕ) (hq : q % 1890 = 626) :
    q % 198450 ∈ list21 ∨ q % 198450 ∈ listSurv := by
  have hfin : ∀ j : Fin 105,
      626 + 1890 * j.val ∈ list21 ∨ 626 + 1890 * j.val ∈ listSurv := by decide +kernel
  have h := hfin ⟨(q / 1890) % 105, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : 626 + 1890 * (q / 1890 % 105) = q % 198450 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ q : ℕ, q % 198450 ∈ ([626, 6296, 10076, 11966, 17636, 19526, 21416, 23306, 28976, 40316, 51656, 53546, 59216, 66776, 70556, 74336, 78116, 80006, 85676, 87566, 91346, 93236, 95126, 97016, 98906, 100796, 104576, 110246, 112136, 114026, 117806, 132926, 134816, 138596, 142376, 146156, 148046, 149936, 151826, 153716, 155606, 157496, 161276, 165056, 170726, 172616, 174506, 176396, 178286, 185846, 187736, 191516] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2801)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2801)).choose k) = true

def H2 : Prop :=
  ∀ q : ℕ, q % 1890 = 1046 →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2801)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2801)).choose k) = true

def H3 : Prop :=
  ∀ q : ℕ, q % 1890 = 1466 →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2801)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2801)).choose k) = true

def H4 : Prop :=
  ∀ q : ℕ, q % 1890 = 1886 →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2801)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2801)).choose k) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 q _ hq
  have hq' : q % 1890 ∈ ([626, 1046, 1466, 1886] : List ℕ) := hq
  have bound : 21 ≤ 2 ^ (3240 * q + 2801) :=
    le_trans (by decide : 21 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
  rcases hq' with hq0 | hq1 | hq2 | hq3
  · rcases route1890 q hq0 with h | h
    · exact witness _ 21 (by decide) (by omega) (lift21 q (column21 _ h))
    · exact h1 q h
  · exact h2 q hq1
  · exact h3 q hq2
  · exact h4 q hq3

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
