import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

/- Column-21 shared-orbit binary long-division proof and column-22/23 reduction
   for OeisA249609 progression 3240*q + 2705 on 6 classes mod 9450.
   Unconditionally proves 64/126 mod-198450 lifts via column 21 inline, and reduces the rest to
   H1 (322 finite column-22 checks), H2 (183 finite column-23 checks), and H3 (177 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1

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
private def orb1 : Orbit := (20369349, 15440515, [
  (95,20216150,0), (2520,15440515,1)
])
private lemma orb1_ok : OrbitValid orb1 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10693908225, 2044553449, [
  (95,6470033357,0), (2520,8155358149,0), (2615,9525435707,1), (5040,3572254624,0), (5135,1886929832,1), (7560,9683059324,1), 
  (7655,4942332182,1), (10080,5099955799,1), (10175,7997734532,0), (12600,516852274,0), (12695,359228657,1), (15120,6627656974,1), 
  (15215,3414631007,1), (17640,2044553449,0)
])
private lemma orb2_ok : OrbitValid orb2 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (19249034805, 11175456274, [
  (22680,2925869929,1), (45360,13925318389,1), (68040,5675732044,0), (90720,16675180504,1), (113400,8425594159,0), (136080,176007814,0), 
  (138695,6768259307,1), (158760,11175456274,0)
])
private lemma orb3_ok : OrbitValid orb3 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (97987168125, 51938444771, [
  (127355,75226910953,1), (410855,17678891578,1), (467555,25766721328,0), (567000,17720703521,0), (737100,66247682021,1), (850500,611832896,1), 
  (907200,16787492396,0), (977855,570020953,1), (1077300,65314470896,1), (1318055,49096999453,0), (1431455,65272658953,0), (1530900,96732578771,1), 
  (1658255,97623977953,0), (1757700,63448048646,0), (2111855,64339447828,1), (2168555,72427277578,0), (2268000,13054647896,0), (2338655,96690766828,1), 
  (2551500,93932945396,0), (2678855,47230577203,0), (3019055,95757555703,1), (3118500,59715204146,1), (3189155,22033876828,0), (3288600,10255014521,1), 
  (3529355,70560855328,0), (3628800,9321803396,0), (3869555,21100665703,0), (3969000,8388592271,1), (3982955,37276325203,0), (4082400,40739911271,0), 
  (4139100,56915570771,1), (4252500,89266889771,0), (4309200,7455381146,0), (4379855,93891133453,1), (4720055,44430943828,1), (4833455,60606603328,1), 
  (5103000,37940277896,0), (5329800,4655747771,0), (5513855,59673392203,1), (5740655,92024711203,1), (5783400,36073855646,0), (5910755,18301032328,1), 
  (5953500,84600834146,0), (6010200,2789325521,0), (6080855,42564521578,1), (6180300,51316304021,1), (6534455,9279991453,1), (6761255,41631310453,0), 
  (6860700,49449881771,0), (7030800,97976860271,1), (7271555,16434610078,0), (7384955,32610269578,1), (7541100,47583459521,0), (7611755,64961588578,1), 
  (7654500,79934778521,0), (7711200,96110438021,1), (7881300,46650248396,0), (8122055,39764888203,0), (8221500,45717037271,0), (8292155,64028377453,0), 
  (8391600,94244015771,0), (8462255,88291866703,1), (8505000,28608166646,0), (8915855,55007336578,0), (9072000,92377593521,1), (9085955,79270825828,0), 
  (9185400,26741744396,0), (9242100,42917403896,1), (9312755,13634976703,0), (9355500,75268722896,0), (9412200,91444382396,1), (9582300,41984192771,1), 
  (9766355,78337614703,0), (9922500,41050981646,0), (9993155,12701765578,0), (10035900,73402300646,1), (10092600,89577960146,1), (10163255,36965254828,1), 
  (10616855,3680724703,1), (10773000,87711537896,0), (10843655,36032043703,0), (11013755,60295532953,1), (11467355,27011002828,1), (11623500,36384926021,1), 
  (11736900,68736245021,1), (11864255,83625811078,1), (11963700,35451714896,0), (12034355,9902132203,1), (12984300,32652081521,1), (13168355,73671559078,1), 
  (13225055,81759388828,1), (13324500,31718870396,1), (13338455,97935048328,0), (13437900,64070189396,0), (13494600,80245848896,1), (13664700,30785659271,0), 
  (13735355,56562688453,0), (14018855,97001837203,1), (14075555,7102498828,1), (14175000,78379426646,0), (14245655,31365988078,0), (14458500,61270556021,1), 
  (14585855,79892966578,0), (14685300,27986025896,0), (15309000,9943944146,1), (15535800,74646582146,0), (15719855,45675225328,1), (15889955,69938714578,0), 
  (15946655,78026544328,0), (16046100,24253181396,0), (16159500,56604500396,1), (16286855,28566354703,0), (16386300,23319970271,1), (16570355,69005503453,0), 
  (16627055,77093333203,1), (16740455,93268992703,0), (16839900,54738078146,1), (16896600,70913737646,0), (16967255,27633143578,1), (17137355,51896632828,0), 
  (17236800,69980526521,1), (17420855,92335781578,0), (17477555,2436443203,1), (17647655,26699932453,0), (17690400,3411466271,0), (17747100,19587125771,1), 
  (17817755,50963421703,0), (17860500,51938444771,1)
])
private lemma orb4_ok : OrbitValid orb4 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (97987168125, 58657908728, [
  (184055,949450204,0), (240755,12770124454,0), (354155,36411472954,1), (410855,48232147204,0), (694355,9348350329,1), (793800,95675283353,1), 
  (864455,44810373079,0), (1134000,41549038103,0), (1261355,29567924704,1), (1814400,31283715728,0), (1941755,73428847579,1), (2041200,27861941603,1), 
  (2055155,97070196079,1), (2494800,21018393353,1), (2551500,44659741853,0), (2565455,7481928079,0), (2664900,91942438853,0), (2735555,42943950829,0), 
  (2891700,88520664728,0), (2905655,78405973579,0), (3345300,81677116478,0), (3515400,54613993853,0), (3586055,24279728329,0), (3756155,59741751079,0), 
  (3855600,487748603,0), (4252500,67990019978,1), (4266455,68140651204,1), (4436555,5615505829,1), (4493255,17436180079,0), (4536000,88209594353,1), 
  (4592700,13863774728,1), (4663355,52898202829,0), (4946855,14014405954,1), (5046300,7020226478,0), (5967455,30812206204,0), (6066900,40615826978,0), 
  (6307655,3749083579,0), (6407100,84476749853,1), (6647855,74673129079,1), (6747300,30350504603,1), (6817955,12147983704,1), (6917400,3287381978,1), 
  (7087500,74211427478,0), (7214855,94892703454,1), (7498355,56008906579,1), (7597800,91009227728,0), (7654500,16663408103,1), (7767900,63946105103,0), 
  (7938000,36882982478,1), (8065355,76228480954,1), (8689055,10281561454,1), (8745755,22102235704,1), (8788500,97541705603,1), (8845200,23195885978,0), 
  (8915855,57564258454,0), (8958600,70478582978,0), (9355500,39993686228,0), (9369455,54142484329,0), (9468900,87276383228,1), (9596255,3438013204,0), 
  (9639000,60213260603,1), (9695700,83854609103,0), (9709655,27079361704,0), (9809100,33150137978,0), (10049855,16239079,0), (10206000,2665241228,1), 
  (10219955,35478261829,1), (10319400,49947938228,1), (10390055,70940284579,0), (10446755,82760958829,1), (10616855,20235813454,0), (10900355,79339184704,0), 
  (10999800,39682615853,0), (11056500,63323964353,0), (11169900,12619493228,0), (11750855,60674962204,0), (11850300,2354170853,1), (11907000,25995519353,0), 
  (11920955,96136984954,0), (12147755,45432513829,0), (12190500,46215093728,0), (12261155,69073862329,0), (12360600,19151971103,0), (12757500,86654242478,0), 
  (12771455,77472762454,1), (12941555,14947617079,1), (13041000,8886648728,0), (13111655,50409639829,1), (13168355,62230314079,0), (13551300,25684448978,1), 
  (13608000,49325797478,1), (13621955,58808539954,0), (13721400,96608494478,1), (13891500,69545371853,0), (13948200,93186720353,0), (13962155,31745417329,0), 
  (14018855,43566091579,0), (14061600,42482249228,0), (14302355,4682294704,0), (14571900,59280049478,0), (14699255,87427014454,0), (14798700,55858275353,1), 
  (14869355,24901869079,0), (14912100,5153804228,0), (15152855,84005240329,1), (15422400,21951604478,1), (15493055,56942117704,0), (15649200,18529830353,1), 
  (15663155,92404140454,1), (15719855,6237646579,1), (15762600,65812527353,1), (16102800,11686282103,0), (16159500,35327630603,1), (16343555,38277895204,1), 
  (16400255,50098569454,1), (16443000,55547204978,1), (16513655,73739917954,0), (16613100,28484082353,1), (16853855,46676795329,0), (16953300,72345005228,1), 
  (17010000,95986353728,0), (17023955,82138818079,1), (17293500,18218759978,0), (17350200,41860108478,0), (17364155,55075695454,1), (17420855,66896369704,0), 
  (17704355,28012572829,1), (17860500,58657908728,0)
])
private lemma orb5_ok : OrbitValid orb5 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (141537020625, 15148122701, [
  (1355,120368324068,0), (18900,121637881076,1), (20255,102844692943,0), (25200,15597446576,0), (39155,85321061818,0), (58055,67797430693,1), 
  (95855,32750168443,0), (100800,16945418201,0), (113400,87938590451,0), (114755,15226537318,0), (119700,123435176576,0), (127355,50723123443,1), 
  (133655,139239926818,0), (152555,121716295693,1), (157500,53340652076,0), (189000,89286562076,1), (190355,86669033443,0), (202955,122165619568,0), 
  (209255,69145402318,1), (283500,55587271451,1), (284855,140587898443,1), (289800,91083857576,1), (303755,123064267318,0), (346500,127479091451,1), 
  (378000,21887980826,0), (403200,22337304701,0), (417155,17922480568,0), (436055,398849443,1), (472500,129725710826,1), (473855,106888607818,1), 
  (478800,23685276326,0), (486455,848173318,1), (491400,94678448576,0), (505355,124861562818,0), (516600,95127772451,1), (530555,54317714443,0), 
  (535500,60080510201,0), (568355,19270452193,1), (580955,54767038318,1), (585900,60979157951,1), (599855,37243407193,0), (625055,108236579443,1), 
  (661500,62327129576,1), (662855,73189317193,0), (667800,97823715701,0), (680400,27279867326,0), (686700,62776453451,1), (694355,91162272193,1), 
  (700655,38142054943,1), (705600,27729191201,0), (719555,20618423818,0), (724500,134218949576,0), (781200,29077162826,0), (788855,3544116568,0), 
  (800100,135566921201,1), (814055,74537288818,1), (850500,136465568951,1), (851855,39490026568,1), (856800,30425134451,0), (864455,74986612693,0), 
  (870755,21966395443,0), (889655,4442764318,1), (894600,101867630576,1), (908555,128456153818,0), (951300,138262864451,1), (965255,75885260443,0), 
  (977855,111381846568,1), (984155,58361629318,0), (1003055,40837998193,0), (1008000,33121077701,1), (1045800,104563573826,0), (1072355,23763690943,0), 
  (1083600,34469049326,0), (1097555,94756863193,0), (1102500,140958807701,0), (1134000,35367697076,1), (1140300,70864283201,1), (1147955,95206187068,0), 
  (1154255,42185969818,1), (1178100,769758701,0), (1228500,1668406451,1), (1242455,7588031443,1), (1247400,108158164826,0), (1253700,2117730326,1), 
  (1261355,131601420943,1), (1272600,108607488701,0), (1291500,73560226451,0), (1355855,43983265318,1), (1362155,132500068693,0), (1367100,74908198076,1), 
  (1381055,114976437568,1), (1386000,39860935826,0), (1417500,75806845826,1), (1431455,115425761443,0), (1442700,76256169701,1), (1450355,97902130318,1), 
  (1461600,41208907451,1), (1475555,27358281943,1), (1513355,133848040318,0), (1525955,27807605818,1), (1530900,7060292951,1), (1537200,42556879076,1), 
  (1544855,10283974693,1), (1551155,98800778068,0), (1575000,113999375201,1), (1612800,43904850701,0), (1626755,28706253568,0), (1650600,115347346826,1), 
  (1669500,80300084576,1), (1702355,100148749693,0), (1707300,10205560076,1), (1714955,135645335818,0), (1721255,82625118568,1), (1726200,116695318451,0), 
  (1733855,118121704693,1), (1740155,65101487443,0), (1764000,46600793951,1), (1795500,82546703951,1), (1796855,12530594068,0), (1801800,118043290076,1), 
  (1814400,47499441701,1), (1815755,136543983568,0), (1839600,47948765576,1), (1890000,48847413326,0), (1896300,84343999451,1), (1908900,13800151076,1), 
  (1910255,48925827943,0), (1984500,15148122701,0)
])
private lemma orb6_ok : OrbitValid orb6 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (293961504375, 30475485517, [
  (240755,130527614081,1), (1261355,211716981956,0), (1771655,105330913706,1), (2452055,61469990831,0), (2792255,186520281581,1), (2962355,249045426956,0), 
  (3812855,267709649456,0), (4323155,161323581206,0), (5343755,242512949081,0), (5953500,291774600517,0), (6874655,217316248706,1), (7555055,173455325831,0), 
  (8065355,67069257581,1), (8915855,85733480081,0), (9426155,273308916206,1), (10446755,60536779706,0), (10616855,123061925081,0), (12487955,222915515456,0), 
  (12658055,285440660831,1), (15209555,47471823956,1), (15719855,235047260081,1), (17590955,40939346081,1), (17860500,226449821767,1), (18101255,228514782206,0), 
  (18271355,291039927581,0), (19632155,203318081831,1), (20822855,53071090706,0), (21673355,71735313206,0), (22183655,259310749331,0), (23204255,46538612831,1), 
  (23814000,193787432392,1), (24224855,127727980706,1), (25245455,208917348581,1), (25415555,271442493956,1), (25755755,102531280331,1), (28307255,158523947831,0), 
  (29327855,239713315706,1), (29838155,133327247456,1), (30348455,26941179206,1), (30518555,89466324581,0), (30858755,214516615331,1), (31879355,1744478831,1), 
  (32389655,189319914956,0), (32899955,82933846706,1), (34430855,57737146331,1), (34941155,245312582456,1), (35451455,138926514206,1), (35721000,128462653642,1), 
  (35961755,32540445956,1), (36131855,95065591331,1), (36982355,113729813831,0), (37492655,7343745581,0), (38173055,257444327081,0), (38683355,151058258831,1), 
  (39533855,169722481331,1), (40554455,250911849206,0), (41234855,207050926331,1), (41674500,95800264267,0), (43276055,75468157706,1), (45147155,175321748081,1), 
  (45827555,131460825206,0), (46167755,256511115956,0), (46337855,25074756956,0), (48208955,124928347331,1), (48889355,81067424456,1), (50760455,180921014831,0), 
  (51270755,74534946581,1), (51440855,137060091956,0), (52291355,155724314456,0), (53581500,30475485517,0)
])
private lemma orb7_ok : OrbitValid orb7 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (293961504375, 245368466786, [
  (340200,118451753786,1), (850500,222038188661,0), (1871100,135249554036,1), (2891700,48460919411,1), (3061800,278964067286,1), (3402000,152047354286,0), 
  (4422600,65258719661,1), (5953500,82056519911,0), (7484400,98854320161,0), (7654500,35395963661,1), (10035900,28863485786,0), (10206000,259366633661,0), 
  (10546200,132449920661,1), (10616855,106378410223,1), (12077100,149247720911,1), (12757500,189375799286,1), (13097700,62459086286,1), (15138900,182843321411,0), 
  (15309000,119384964911,1), (15819300,222971399786,0), (16570355,171703188973,0), (18200700,216438921911,0), (18370800,152980565411,0), (18711000,26063852411,0), 
  (20412000,273364800536,0), (20752200,146448087536,0), (20922300,82989731036,1), (22283100,163245887786,0), (22793400,266832322661,1), (22963500,203373966161,1), 
  (23303700,76457253161,0), (23814000,180043688036,0), (25344900,196841488286,0), (25515000,133383131786,1), (26025300,236969566661,0), (26365500,110052853661,1), 
  (27896400,126850653911,0), (28477355,8391242098,0), (29937600,247234889036,1), (32489100,177244054661,1), (33509700,90455420036,1), (33679800,26997063536,1), 
  (34020000,194041854911,0), (34430855,73716020848,0), (35040600,107253220286,1), (35721000,147381298661,1), (36571500,124051020536,1), (38612700,244435255661,0), 
  (38782800,180976899161,1), (39123000,54060186161,1), (40143600,261233055911,0), (40653900,70857986411,1), (42695100,191242221536,0), (43375500,231370299911,0), 
  (43715700,104453586911,0), (43885800,40995230411,0), (45246600,121251387161,0), (45756900,224837822036,0), (45927000,161379465536,0), (46337855,204365578348,0), 
  (46777500,138049187411,0), (47798100,51260552786,0), (48478500,91388631161,0), (48818700,258433422536,1), (48988800,194975066036,0), (49329000,68058353036,0), 
  (52291355,269690357098,0), (52901100,205240388411,0), (53411400,14865318911,1), (53581500,245368466786,1)
])
private lemma orb8_ok : OrbitValid orb8 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (881884513125, 377896287046, [
  (921155,174204671528,1), (3982955,568952977403,1), (5513855,325384873778,0), (10616855,689337212528,0), (14699255,627745278278,1), (15209555,840517414778,1), 
  (18271355,353381207528,1), (19291955,778925480528,0), (20822855,535357376903,0), (22963500,125929283296,0), (23884655,48221169653,1), (28477355,199401371903,1), 
  (30008255,837717781403,1), (33580355,563353710653,1), (37662755,501761776403,1), (38173055,714533912903,1), (41234855,227397705653,0), (43786355,409373875028,1), 
  (45317255,165805771403,0), (45827555,378577907903,0), (45927000,755846792671,1), (46848155,804122180903,0), (48889355,773326213778,1), (52971755,711734279528,1), 
  (56543855,437370208778,1), (57564455,862914481778,0), (59095355,619346378153,1), (61136555,588550411028,0), (62157155,132210170903,1), (65218955,526958476778,1), 
  (66749855,283390373153,0), (68280755,39822269528,1), (68791055,252594406028,1), (68890500,503879788921,0), (71852855,647342711903,0), (72873455,191002471778,1), 
  (76445555,798522914153,0), (79507355,311386706903,1), (82058855,493362876278,1), (85120655,6226669028,1), (88182455,400974974903,0), (89713355,157406871278,1), 
  (91244255,795723280778,0), (91854000,251912785171,0), (92775155,552155177153,1), (94816355,521359210028,0), (98898755,459767275778,0), (99409055,672539412278,0), 
  (100429655,216199172153,1), (105022355,367379374403,0), (110125355,731331713153,1), (111145955,274991473028,0), (112676855,31423369403,1), (114207755,669739778903,0), 
  (114817500,881830294546,1), (115738655,426171675278,1), (117779855,395375708153,0), (123393155,90215670278,1), (125434355,59419703153,0), (129516755,879712282028,0), 
  (130027055,210599905403,1), (134109455,149007971153,0), (137781000,629863290796,1), (141763955,694936479278,0), (144825755,207800272028,1), (146356655,846116681528,0), 
  (150949355,115412370653,1), (152480255,753728780153,1), (152990555,84616403528,0), (154011155,510160676528,1), (160744500,377896287046,0)
])
private lemma orb9_ok : OrbitValid orb9 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (1273833185625, 85973223769, [
  (410855,471724485767,0), (510300,122368457644,1), (1020600,158763691519,0), (1530900,195158925394,0), (2041200,231554159269,0), (2551500,267949393144,1), 
  (2962355,1199629163267,1), (3061800,304344627019,1), (3572100,340739860894,1), (4082400,377135094769,0), (4592700,413530328644,0), (5103000,449925562519,0), 
  (5513855,653700655142,1), (5613300,486320796394,1), (6123600,522716030269,0), (6633900,559111264144,0), (7144200,595506498019,0), (7654500,631901731894,1), 
  (8065355,107772147017,0), (8164800,668296965769,1), (8675100,704692199644,0), (9695700,777482667394,1), (10206000,813877901269,0), (10616855,835676824517,0), 
  (11226600,886668369019,0), (11736900,923063602894,1), (12247200,959458836769,1), (12757500,995854070644,1), (13168355,289748316392,1), (13778100,1068644538394,0), 
  (14798700,1141435006144,1), (15309000,1177830240019,0), (15719855,1017652993892,1), (15819300,1214225473894,1), (16329600,1250620707769,0), (16839900,13182756019,1), 
  (17350200,49577989894,0), (17860500,85973223769,1)
])
private lemma orb10_ok : OrbitValid orb10 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1273833185625, 337220135467, [
  (410855,320153304806,0), (510300,1174310514592,0), (921155,101781901556,0), (1431455,1157243683931,0), (1530900,300824901592,0), (2041200,1137915280717,1), 
  (2452055,720500877431,1), (2551500,701172474217,0), (2962355,502129474181,1), (3061800,264429667717,1), (3982955,65386667681,1), (4082400,664777240342,0), 
  (4493255,1120848450056,0), (4592700,228034433842,0), (5003555,902477046806,1), (5103000,1065124812967,0), (5513855,684105643556,1), (5613300,628382006467,0), 
  (6123600,191639199967,0), (6534455,247362837056,1), (6633900,1028729579092,1), (7144200,591986772592,1), (7555055,1084453216181,1), (7654500,155243966092,1), 
  (8065355,866081812931,1), (8164800,992334345217,0), (8575655,647710409681,1), (8675100,555591538717,1), (9085955,429339006431,0), (9185400,118848732217,1), 
  (9596255,210967603181,0), (9695700,955939111342,1), (10106555,1266429385556,1), (10206000,519196304842,1), (10616855,1048057982306,1), (11127155,829686579056,0), 
  (11226600,919543877467,0), (11637455,611315175806,1), (11736900,482801070967,1), (12147755,392943772556,0), (12247200,46058264467,1), (12658055,174572369306,0), 
  (12757500,883148643592,1), (13168355,1230034151681,1), (13267800,446405837092,0), (13678655,1011662748431,0), (13778100,9663030592,1), (14188955,793291345181,1), 
  (14288400,846753409717,1), (14699255,574919941931,0), (14798700,410010603217,1), (15209555,356548538681,1), (15309000,1247100982342,1), (15719855,138177135431,0), 
  (16230155,1193638917806,1), (16329600,373615369342,0), (16740455,975267514556,0), (16839900,1210705748467,1), (17250755,756896111306,0), (17350200,773962941967,0), 
  (17761055,538524708056,0), (17860500,337220135467,1)
])
private lemma orb11_ok : OrbitValid orb11 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1273833185625, 904407947273, [
  (170100,79449312773,1), (283500,378699013523,1), (410855,145073300014,0), (694355,1156052018764,1), (864455,743572701514,0), (921155,181468533889,0), 
  (1020600,1049988882773,1), (1034555,331093384264,1), (1134000,75405397898,0), (1544855,367488618139,1), (1701000,297820716023,1), (1771655,666738318889,0), 
  (1814400,597070416773,0), (1885055,816363169264,1), (1984500,1045944967898,1), (2225255,1265237720389,1), (2324700,669860884523,0), (2494800,1118735435648,0), 
  (2551500,1268360286023,1), (2565455,440279085889,1), (2622155,1152008103889,1), (2664900,293776801148,1), (2735555,27799768639,0), (2835000,742651352273,1), 
  (2962355,327049469389,0), (3402000,965066670398,0), (3515400,1264316371148,1), (3586055,513069553639,0), (3685500,439357736648,1), (3926255,961944104764,0), 
  (4025700,63273653273,1), (4096355,549464787514,0), (4195800,512148204398,0), (4266455,136985470264,0), (4365900,961022755523,0), (4422600,1110647605898,1), 
  (4436555,998339338639,1), (4663355,23755853764,0), (4776755,173380704139,0), (4876200,1033813223273,0), (5046300,208854588773,1), (5116955,622255255264,1), 
  (5726700,730519607648,1), (5797355,246171171889,0), (5896800,1179394158773,1), (5967455,1107525040264,0), (6024155,545420872639,0), (6123600,504060374648,1), 
  (6137555,695045723014,0), (6364355,994295423764,1), (6477755,1143920274139,0), (6577200,427225992023,0), (6817955,318961639639,0), (6874655,1030690657639,1), 
  (6988055,1180315508014,1), (7214855,205732023139,0), (7498355,1216710741889,0), (7597800,572806927523,0), (7725155,242127257014,0), (7767900,1021681478648,1), 
  (7824600,1171306329023,0), (7838555,391752107389,0), (7938000,196722844148,1), (8065355,691001808139,1), (8278200,1094471946398,0), (8505000,419138162273,0), 
  (8575655,727397042014,0), (8618400,718387863023,1), (8675100,868012713398,0), (8788500,1167262414148,1), (8915855,1176271593139,0), (9199355,913417126264,0), 
  (9355500,115844546648,0), (9539555,88458491764,1), (9639000,863968798523,1), (10149300,936759266273,1), (10206000,1086384116648,0), (10616855,872977977514,1), 
  (10730255,1022602827889,1), (10829700,184591099523,0), (10999800,633465650648,0), (11070455,197644193389,0), (11127155,909373211389,0), (11169900,1082340201773,1), 
  (11340000,257381567273,1), (11467355,84414576889,1), (11580755,234039427264,1), (11907000,479796885398,1), (11920955,682913978389,0), (12020400,779046586148,0), 
  (12077100,928671436523,1), (12317855,569684361889,0), (12530700,851837053898,0), (12601355,306829895014,0), (12757500,176503269773,0), (12771455,1168183763389,1), 
  (12870900,475752970523,1), (13381200,548543438273,1), (13451855,792099680014,0), (13608000,1147042839773,1), (13621955,379620362764,1), (13678655,1091349380764,1), 
  (13721400,172459354898,1), (13778100,322084205273,0), (14132255,416015596639,0), (14231700,245249822648,0), (14302355,3536279389,1), (15082200,1215789392648,0), 
  (15309000,540455608523,0), (15322955,76326747139,0), (15493055,937680615514,1), (15592500,14746674773,0), (15719855,1236930316264,1), (16003355,974075849389,0), 
  (16102800,87537142523,1), (16272900,536411693648,0), (16329600,686036544023,1), (16443000,985286244773,1), (16683755,597991766014,1), (16783200,609202161398,1), 
  (16853855,185512448764,0), (17010000,1207701562898,0), (17023955,1046866317139,0), (17194055,634386999889,0), (17420855,933636700639,1), (17534255,1083261551014,1), 
  (17803800,754783096898,1), (17860500,904407947273,1)
])
private lemma orb12_ok : OrbitValid orb12 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (3821499556875, 2778940528508, [
  (240755,261490196494,1), (340200,1492975598258,0), (410855,1850748742369,1), (1261355,2154042357994,0), (1360800,1456580364383,1), (2381400,1420185130508,1), 
  (2891700,3312737292008,1), (2962355,2760629589244,1), (3402000,1383789896633,0), (4833455,1134975809494,0), (4932900,3239946824258,0), (5343755,2081251890244,0), 
  (5443200,1310999428883,1), (5513855,3670510436119,0), (5953500,3203551590383,0), (6123600,2560569125258,0), (7654500,595226496008,0), (8505000,1201813727258,0), 
  (8675100,558831262133,0), (8915855,1062185341744,1), (9015300,3094365888758,0), (9936455,2954737503244,0), (10546200,1129023259508,1), (10616855,1668772572994,0), 
  (10957055,1025790107869,0), (11056500,3021575421008,1), (11566800,1092628025633,0), (12757500,413250326633,0), (13097700,2948784953258,1), (13168355,2578653419869,1), 
  (13678655,3524929500619,1), (13778100,376855092758,0), (14018855,2881947035494,1), (15039455,952999640119,1), (15138900,2875994485508,1), (15649200,947047090133,0), 
  (15719855,3488534266744,1), (16060055,2845551801619,1), (16230155,613310790619,1), (17690400,874256622383,0), (18101255,2809156567744,1), (18711000,837861388508,1), 
  (18781655,1523191637494,1), (19121855,880209172369,0), (19221300,2730413550008,0), (20142455,2772761333869,1), (20652755,3719037414619,1), (21163055,843813938494,0), 
  (21262500,2657623082258,0), (22693955,3682642180744,1), (22793400,692280453008,0), (22963500,49297987883,1), (23303700,2584832614508,1), (23714555,1753694785369,0), 
  (23814000,655885219133,1), (24224855,2699970866119,1), (24324300,2548437380633,0), (25245455,771023470744,0), (25855200,583094751383,1), (25925855,3306558097369,1), 
  (26266055,2663575632244,1), (26535600,1832664447758,0), (26875800,546699517508,1), (27796955,1680904317619,1), (28066500,3688821375383,0), (28307255,2627180398369,0), 
  (28406700,2402856445133,1), (28817555,3573456479119,1), (28987655,1341215468119,0), (29087100,3652426141508,1), (29427300,2366461211258,0), (30447900,2330065977383,0), 
  (30618000,1687083512258,1), (31028855,1304820234244,1), (31369055,661837769119,1), (31468500,2293670743508,1), (31539155,2251096314994,1), (31978800,364723348133,0), 
  (32999400,328328114258,1), (33169500,3506845206008,1), (33580355,2214701081119,0), (34020000,291932880383,0), (34090655,3160977161869,1), (34430855,2517994696744,0), 
  (35721000,1505107342883,1), (35961755,1535323382119,1), (36472055,2481599462869,1), (36642155,249358451869,0), (36982355,3427875543619,0), (38102400,146351944883,0), 
  (38272500,3324869036633,0), (38513255,2445204228994,0), (39023555,3391480309744,1), (39123000,109956711008,0), (39533855,516256833619,1), (40554455,2408808995119,1), 
  (40824000,1323131173508,1), (41164200,37166243258,0), (41234855,1122844064869,0), (41575055,479861599744,1), (41844600,1286735939633,1), (43105955,3318689841994,0), 
  (43205400,3785875332383,1), (43715700,1856927937008,0), (44296655,2979000992494,0), (44396100,3106497633383,0), (44636855,2336018527369,1), (45657455,407071131994,1), 
  (45756900,1784137469258,0), (46167755,1353347212744,1), (46267200,3676689630758,1), (46337855,2942605758619,1), (46678055,2299623293494,0), (46947600,1104759770258,0), 
  (47188355,3245899374244,0), (47287800,3640294396883,0), (48208955,1316951978869,1), (48478500,2960916697883,0), (49329000,3567503929133,1), (50859900,1602161299883,1), 
  (51030000,959178834758,0), (51270755,3173108906494,1), (51440855,940867895494,1), (51951155,1887143976244,0), (52050600,922783600883,0), (52291355,1244161511119,0), 
  (53311955,3136713672619,1), (53581500,2778940528508,1)
])
private lemma orb13_ok : OrbitValid orb13 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (11464498670625, 10691361495814, [
  (1431455,5109485287952,1), (1530900,6979047640564,0), (2041200,5741609688814,0), (6024155,11005513175702,1), (8164800,2356852938439,1), (9185400,11346475705564,1), 
  (9695700,10109037753814,0), (10616855,5437042392827,0), (12757500,2684410043314,0), (15209555,11333070280577,0), (15309000,7961718955189,1), (19802255,5764599497702,0), 
  (22963500,864648349564,0), (23473800,11091709068439,1), (24394955,196128714827,0), (28066500,11419266173314,0), (28987655,6092156602577,0), (30618000,5232076414564,1), 
  (32659200,282324607564,0), (33580355,523685819702,1), (38173055,6419713707452,0), (38272500,9599504479564,0), (38782800,8362066527814,0), (39803400,5887190624314,1), 
  (41844600,937438817314,0), (42765755,851242924577,1), (43375500,8689623632689,0), (47457900,10254618689314,1), (51951155,1178800029452,0), (53581500,6869861938939,1), 
  (54091800,5632423987189,1), (55112400,3157548083689,1), (55622700,1920110131939,1), (56543855,7074827917202,0), (57153600,9672294947314,0), (58684500,5959981092064,1), 
  (61136555,1506357134327,1), (63277200,6287538196939,0), (64808100,2575224341689,1), (65729255,7402385022077,0), (68890500,4140219398314,1), (69400800,2902781446564,0), 
  (70321955,1833914239202,1), (72462600,6942652406689,1), (77055300,7270209511564,0), (79507355,2161471344077,0), (81648000,7597766616439,0), (84100055,8057499231827,0), 
  (84709800,173138905939,0), (87771600,4213009866064,0), (88692755,2489028448952,0), (89302500,500696010814,1), (91854000,5778004922689,0), (92364300,4540566970939,0), 
  (93285455,8385056336702,1), (95426100,8580437931064,1), (99508500,10145432987689,0), (101039400,6433119132439,1), (101549700,5195681180689,0), (102470855,8712613441577,0), 
  (103080600,1483367325439,0), (104611500,9235552140814,1), (107063555,3144142658702,0), (110735100,5850795390439,1), (111656255,9040170546452,1), (112266000,2138481535189,0), 
  (114817500,7415790447064,1), (116248955,3471699763577,0), (116858700,2466038640064,0), (118389600,10218223455439,1), (120841655,9367727651327,1), (124002900,8070904656814,0), 
  (124513200,6833466705064,0), (125434355,3799256868452,0), (127575000,10873337665189,0), (130027055,9695284756202,0), (130636800,3448709954689,1), (133698600,7488580914814,0), 
  (134619755,4126813973327,0), (135229500,3776267059564,0), (138291300,7816138019689,0), (139822200,4103824164439,0), (142884000,8143695124564,1), (143805155,4454371078202,1), 
  (145435500,1956505365814,1), (145945800,719067414064,1), (146966400,9708690181189,0), (148397855,10350398965952,1), (149007600,4758938374189,1), (152990555,4781928183077,0), 
  (153090000,6323933430814,0), (153600300,5086495479064,1), (154620900,2611619575564,1), (157583255,10677956070827,1), (160744500,10691361495814,1)
])
private lemma orb14_ok : OrbitValid orb14 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (11464498670625, 7499776114262, [
  (410855,1514973371491,0), (1020600,7900123686887,0), (2962355,10613781840241,0), (4082400,9101166404762,1), (4493255,2315668516741,1), (4592700,3569090855762,1), 
  (7654500,4770133573637,1), (10616855,3516711234616,0), (11127155,750673460116,1), (11736900,6371523864137,1), (12147755,6683096581741,0), (12658055,3917058807241,0), 
  (14188955,7083444154366,1), (15309000,2040491033012,1), (15719855,10249829501491,0), (16329600,2440838605637,1), (19391400,3641881323512,0), (19802255,11050524646741,1), 
  (19901700,9574304445137,0), (20312555,8284486872241,1), (20922300,9974652017762,0), (21843455,11450872219366,1), (25925855,787068693991,0), (26436155,9485529590116,1), 
  (27045900,912238782887,0), (27556200,6844661904512,0), (28576800,7245009477137,0), (29497955,4353801613741,0), (31638600,8446052195012,0), (33580355,5154496758991,0), 
  (34090655,2388458984491,1), (34700400,9647094912887,0), (36231300,4515366936512,0), (38683355,423116355241,0), (40824000,584681678012,1), (41234855,9521924823991,1), 
  (41745155,6755887049491,1), (42354900,6917452372262,1), (43885800,1785724395887,0), (44806955,1624159073116,1), (45927000,2586419541137,1), (46337855,4790544420241,0), 
  (48889355,2424854218366,0), (49399655,11123315114491,0), (50420255,5591239565491,1), (50519700,10120232953262,1), (51540300,10520580525887,1), (52461455,5991587138116,1), 
  (56133000,6589895267387,0), (58074755,9958667630491,0), (58585055,7192629855991,1), (59194800,7790937985262,1), (60115955,10359015203116,0), (61646855,2060901879616,0), 
  (62256600,8991980703137,0), (63787500,3860252726762,0), (64198355,11159710348366,0), (65318400,10193023421012,0), (65729255,2861597024866,1), (66849300,5061295444637,1), 
  (67770455,3261944597491,0), (69301355,6428329944616,0), (69911100,6262338162512,0), (71442000,1130610186137,1), (72972900,7463380880387,0), (73483200,1931305331387,0), 
  (73894055,4462987315366,1), (74503800,2331652904012,0), (75424955,7629372662491,1), (76545000,3132348049262,0), (79507355,8430067807741,1), (81137700,10666161461387,1), 
  (81548555,8830415380366,1), (84610355,3698687403991,0), (85220100,803053081262,1), (86751000,7135823775512,1), (87672155,10031458098241,0), (90733955,4899730121866,0), 
  (91854000,9137561638637,1), (92264855,8066115468991,1), (94405500,4406181234887,0), (95326655,2934387492616,1), (96857555,6100772839741,0), (99508500,6407919098012,1), 
  (99919355,969044863366,0), (102060000,1676538694262,1), (102470855,10067853332116,1), (102981155,7301815557616,0), (104101200,2477233839512,0), (106042955,2170087581241,1), 
  (107163000,3678276557387,1), (108183600,4078624130012,0), (109714500,10411394824262,1), (110125355,2970782726491,1), (110635655,204744951991,1), (111656255,6137168073616,0), 
  (112776300,147938871512,0), (114817500,948634016762,0), (118899900,2550024307262,0), (119821055,7738558364116,1), (125023500,4952109743012,1), (125434355,241140185866,1), 
  (125944655,8939601081991,0), (126554400,11284880437262,1), (127475555,641487758491,1), (128085300,6153152460887,0), (130126500,6953847606137,1), (130537355,6974258452741,1), 
  (131147100,7354195178762,1), (132678000,2222467202387,0), (134619755,7774953597991,0), (135739800,3423509920262,1), (137781000,4224205065512,0), (138801600,4624552638137,1), 
  (141253655,6209958541366,0), (142373700,293519807012,0), (145846355,4244615912116,1), (147987000,8227680791762,1), (149517900,3095952815387,0), (150439055,2279273282866,0), 
  (153090000,10229418654887,1), (156052355,6246353775241,1), (156562655,3480316000741,0), (157172400,366310274762,0), (157583255,9412739122366,0), (157682700,6298733396387,0), 
  (159624455,9813086694991,1), (160744500,7499776114262,0)
])
private lemma orb15_ok : OrbitValid orb15 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (11464498670625, 1417162941989, [
  (7654500,6876448023239,1), (10616855,7990000985227,0), (11226600,3309715103489,0), (12757500,6694471853864,1), (18370800,7640747934614,0), (20412000,689258264489,0), 
  (22963500,6330519515114,1), (25004700,10843528515614,0), (26025300,1635534345239,0), (29597400,9533300096114,1), (32659200,4838314926239,0), (33580355,4714429936477,0), 
  (37251900,3528086506739,1), (38272500,5784591006989,0), (40313700,10297600007489,0), (41334300,1089605837114,1), (41844600,2217858087239,0), (45927000,11243876088239,1), 
  (47968200,4292386418114,1), (53581500,5238662498864,1), (56543855,1438858887727,1), (56643300,543677328989,0), (57153600,1671929579114,1), (58684500,5056686329489,1), 
  (60215400,8441443079864,0), (64808100,7131214660364,1), (68890500,4692733990739,0), (72462600,1126001070989,1), (73993500,4510757821364,1), (75524400,7895514571739,0), 
  (76545000,10152019071989,0), (78586200,3200529401864,0), (79507355,9627786509602,1), (80117100,6585286152239,1), (81648000,9970042902614,1), (83178900,1890300982364,0), 
  (84199500,4146805482614,1), (87261300,10916318983364,0), (89302500,3964829313239,1), (90833400,7349586063614,0), (94915800,4911105393989,1), (95426100,6039357644114,0), 
  (101549700,8113885974989,0), (102470855,6352215460852,0), (106142400,6803657555489,0), (109204200,2108672385614,0), (110224800,4365176885864,1), (116858700,7567957466864,1), 
  (118389600,10952714217239,0), (124513200,1562743877489,0), (125434355,3076644412102,0), (127575000,8332257378239,1), (129105900,252515457989,1), (130126500,2509019958239,1), 
  (133188300,9278533458989,0), (133698600,10406785709114,1), (135229500,2327043788864,0), (137781000,7968305039489,0), (141353100,4401572119739,0), (142884000,7786328870114,0), 
  (144414900,11171085620489,1), (145435500,1963091450114,0), (147476700,6476100450614,1), (148397855,11265572033977,1), (148497300,8732604950864,1), (149007600,9860857200989,0), 
  (150538500,1781115280739,1), (155131200,470886861239,1), (156662100,3855643611614,0), (158193000,7240400361989,0), (160744500,1417162941989,1)
])
private lemma orb16_ok : OrbitValid orb16 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (64965492466875, 28429902656123, [
  (340200,23686390507748,1), (751055,62867408979814,1), (1360800,9455854062623,0), (1431455,58123896831439,1), (2792255,48636872534689,0), (5513855,29662823941189,1), 
  (7895255,45543277655314,0), (8505000,39773083880498,0), (9185400,30286059583748,1), (9525600,25542547435373,1), (10206000,16055523138623,1), (10616855,26569229061814,0), 
  (10957055,56680219221064,0), (11566800,62046967011998,0), (11977655,17082204765064,0), (12998255,42449682775939,0), (13608000,33585894121748,1), (14018855,2851668319939,0), 
  (15309000,9868333379873,1), (15649200,5124821231498,0), (16060055,53586624341689,0), (16669800,55859777253248,1), (16740455,48843112193314,0), (19121855,64723565907439,0), 
  (19391400,17911680066248,0), (19731600,13168167917873,0), (20412000,3681143621123,0), (21163055,50493029462314,0), (21772800,49672587494498,0), (22183655,10895015006314,0), 
  (25855200,57715934180873,1), (26266055,47399434582939,0), (26875800,43485397735748,1), (28307255,33168898137814,1), (28917000,15024324845498,1), (29327855,58536376148689,0), 
  (29597400,5537300548748,0), (29937600,793788400373,1), (33410255,30075303258439,0), (34020000,8837135086748,0), (34430855,55442781269314,0), (35721000,50085066811748,0), 
  (36472055,41212244824189,0), (37081800,31111018218248,0), (37152455,36468732675814,0), (37492655,1614230368189,0), (39123000,2649945327998,0), (39803400,58128413498123,1), 
  (40143600,53384901349748,1), (41234855,8007659785564,1), (42184800,24923828459498,0), (42595655,63486127955689,1), (43616255,23888113499689,1), (44636855,49255591510564,1), 
  (46337855,4914064906189,1), (47287800,18736638700748,0), (48719255,20794518620314,1), (49739855,46161996631189,0), (51370200,26779985387123,1), (51440855,1820470026814,0), 
  (51781055,31931460186064,1), (52461455,27187948037689,1), (53822255,17700923740939,0), (54432000,49053868518623,1), (55112400,39566844221873,1), (56133000,25336307776748,1), 
  (56473200,20592795628373,1), (56884055,28837865306689,1), (57564455,24094353158314,0), (57904655,54205343317564,1), (59535000,42866678759873,0), (59945855,39974806872439,1), 
  (60555600,28636142314748,0), (61236000,19149118017998,0), (61576200,14405605869623,1), (61646855,60598772734939,0), (62596800,175069424498,0), (62667455,21000758278939,1), 
  (65318400,27192464704373,1), (65658600,22448952555998,0), (66339000,12961928259248,0), (67090055,22650675547939,0), (69131255,8420139102814,0), (69741000,30492299242373,0), 
  (70151855,33787617113689,1), (70421400,21005274945623,0), (70761600,16261762797248,1), (71852855,54411582976189,0), (72873455,14813568520189,0), (73213655,44924558679439,0), 
  (75254855,30694022234314,1), (75524400,14818085186873,0), (76545000,587548741748,1), (76885200,60809529060248,0), (76955855,51317988096814,1), (77296055,16463485789189,0), 
  (77976455,11719973640814,1), (79337255,2232949344064,0), (80967600,3887383279748,1), (81648000,59365851449873,0), (83008800,40391802856373,0), (83419655,38737368920689,0), 
  (85460855,24506832475564,1), (86070600,62665685987873,1), (86751000,53178661691123,0), (87091200,48435149542748,0), (87161855,45130798338064,0), (87502055,10276296030439,0), 
  (88522655,35643774041314,0), (91854000,46991471932373,0), (92194200,42247959783998,0), (92264855,42037203458689,1), (92605055,7182701151064,0), (93285455,2439189002689,1), 
  (93625655,32550179161939,0), (94646255,57917657172814,0), (95256000,64521842915498,0), (95666855,18319642716814,1), (97367855,38943608579314,1), (98317800,21830233580123,1), 
  (100359000,58334653156748,1), (101039400,48847628859998,1), (101379600,44104116711623,0), (102470855,35850013699939,0), (103420800,15643043821373,1), (105462000,52147463397998,0), 
  (106482600,37916926952873,0), (107163000,28429902656123,1)
])
private lemma orb17_ok : OrbitValid orb17 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (194896477400625, 8868613428497, [
  (1020600,174685298962997,1), (3472655,38547299384596,0), (4493255,121455642151846,0), (10616855,34216266553471,1), (12658055,5136474687346,0), (15309000,157361167638497,0), 
  (18781655,112793576489596,0), (19391400,41042000173997,0), (19802255,805441856221,1), (25515000,61459726377872,1), (25925855,108462543658471,1), (27556200,3300142645622,1), 
  (28576800,169116828180122,1), (31638600,81877452581747,1), (34090655,187039853594596,0), (40824000,15055803187247,0), (41234855,182708820763471,0), (43276055,153629028897346,1), 
  (45927000,64553321257247,0), (49399655,66389653298971,0), (50009400,143130631193372,0), (50420255,149297996066221,1), (52461455,120218204200096,0), (64708655,140635930403971,1), 
  (65318400,96726708002747,1), (65729255,28647795770596,1), (67770455,194464481305096,1), (73483200,58984850474372,0), (73894055,107225105706721,0), (74503800,29905058608247,1), 
  (76545000,166641952276622,1), (80017655,19985730108346,0), (80627400,50322784812122,1), (83079455,73814281009471,0), (89812800,178397612818247,0), (91854000,120238029085997,1), 
  (92264855,40403456312221,1), (95326655,94232007213346,0), (95936400,3918861621497,1), (98388455,148060558114471,0), (102470855,89900974382221,0), (104101200,161073481493747,1), 
  (105121800,131993689627622,1), (107163000,73834105895372,0), (111656255,56490149684971,1), (113697455,27410357818846,1), (117369000,172829142035372,1), (120430800,85589766436997,0), 
  (122882855,188896010522221,1), (123492600,193246868239247,1), (126554400,106007492640872,0), (129006455,101656634923846,1), (135130055,14417259325471,0), (137781000,175922736914747,1), 
  (138191855,68245810226596,0), (138801600,146842945048622,0), (141253655,122074361127721,1), (144315455,175902912028846,1), (147987000,80021295654122,0), (150439055,88663536430471,0), 
  (153090000,129518813724122,0), (153500855,142492087331596,0), (156562655,1424160832096,1), (157583255,84332503599346,0), (159624455,55252711733221,0), (163296000,33617372463497,1), 
  (163706855,191989605401596,0), (165337200,170354266131872,0), (166357800,141274474265747,0), (168399000,83114890533497,0), (172481400,161692200469622,1), (172892255,158578780704346,0), 
  (178605000,182109926673497,0), (180646200,123950342941247,0), (181057055,42259613239846,1), (181666800,94870551075122,0), (184118855,96088164140971,1), (184728600,7631175476747,0), 
  (194324855,145585682210971,0), (199427855,170334441245971,1), (203099400,68884354088372,0), (209633855,24935481915346,0), (211264200,31142496559997,0), (214736855,49684240950346,1), 
  (215346600,109719806496122,1), (218408400,22480430897747,0), (218819255,186421134618721,0), (224942855,99181759020346,1), (226984055,70101967154221,1), (230045855,123930518055346,0), 
  (230655600,63315883305497,0), (233717400,170972985107747,0), (236169455,36691142456971,0), (240251855,173428036125346,0), (241882200,133231127579372,1), (242902800,104151335713247,0), 
  (245964600,16911960114872,0), (248416655,57108868660846,0), (249026400,124569061917122,0), (255150000,144986788120997,1), (258211800,57747412522622,0), (260253000,194484306190997,0), 
  (260663855,77526594864721,1), (263725655,131355145765846,0), (266787455,185183696666971,0), (270459000,98582864930372,0), (270869855,127024112934721,0), (272911055,97944321068596,0), 
  (273520800,11343489331997,0), (275562000,148080383000372,0), (275972855,151772871969721,1), (276582600,119000591134247,0), (279644400,31761215535872,0), (282096455,64533496371346,1), 
  (285768000,52178941739747,1), (286178855,6373912639096,0), (288220055,172190598173596,1), (288829800,159836043541997,0), (290871000,101676459809747,0), (295364255,167859565342471,1), 
  (301077000,5775018549122,1), (303118200,142511912217497,1), (306590855,105368948779096,0), (309652655,159197499680221,1), (316386000,154267572759122,0), (316796855,154866466849096,0), 
  (318427200,96107989026872,0), (321489000,8868613428497,1)
])
private lemma orb18_ok : OrbitValid orb18 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (194896477400625, 1, [
  (7555055,178961677657718,0), (8575655,136888787298218,0), (10616855,52743006579218,1), (20822855,21807057785468,0), (23884655,90484864107593,0), (25925855,6339083388593,1), 
  (26946455,159162670429718,0), (30008255,32943999351218,0), (38173055,86153831276468,0), (42255455,112758747239093,1), (51440855,123895688804843,1), (56543855,108427714407968,1), 
  (66749855,77491765614218,1), (69811655,146169571936343,0), (75935255,88628707179968,1), (82058855,31087842423593,0), (84100055,141838539105218,1), (85120655,99765648745718,0), 
  (87161855,15619868026718,1), (88182455,168443455067843,0), (102470855,164112422236718,0), (106553255,190717338199343,1), (114718055,49030692723968,0), (117779855,117708499046093,1), 
  (118800455,75635608686593,1), (121862255,144313415008718,1), (134109455,29231685495968,0), (137171255,97909491818093,1), (146356655,109046433383843,0), (148397855,24900652664843,1), 
  (149418455,177724239705968,1), (152480255,51505568627468,1), (158603855,188861181271718,0), (161665655,62642510193218,0), (163706855,173393206874843,0), (173912855,142457258081093,1), 
  (175954055,58311477362093,1), (176974655,16238587002593,0), (179015855,126989283684218,0), (180036455,84916393324718,0), (183098255,153594199646843,0), (189221855,96053334890468,1), 
  (191263055,11907554171468,1), (192283655,164731141212593,1), (204530855,49649411699843,0), (219839855,3245488509218,1), (221881055,113996185190843,1), (225963455,140601101153468,1), 
  (244334255,162874984284968,1), (250457855,105334119528593,0), (252499055,21188338809593,1), (253519655,174011925850718,0), (256581455,47793254772218,1), (265766855,58930196337968,1), 
  (270869855,43462221941093,0), (274952255,70067137903718,1), (286178855,191954776151093,0), (290261255,23663214713093,1), (299446655,34800156278843,0), (301487855,145550852960468,0), 
  (305570255,172155768923093,0), (313735055,30469123447718,1), (314755655,183292710488843,0), (320879255,125751845732468,1), (321489000,1,1)
])
private lemma orb19_ok : OrbitValid orb19 := checkOrbit_sound (by decide +kernel)

private def orbitTable : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19]

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  valid_cons orb0_ok (valid_cons orb1_ok (valid_cons orb2_ok (valid_cons orb3_ok (valid_cons orb4_ok (valid_cons orb5_ok (valid_cons orb6_ok (valid_cons orb7_ok (valid_cons orb8_ok (valid_cons orb9_ok (valid_cons orb10_ok (valid_cons orb11_ok (valid_cons orb12_ok (valid_cons orb13_ok (valid_cons orb14_ok (valid_cons orb15_ok (valid_cons orb16_ok (valid_cons orb17_ok (valid_cons orb18_ok (valid_cons orb19_ok (fun _ h => nomatch h))))))))))))))))))))

set_option maxRecDepth 4096 in
private def list21 : List ℕ := [3276, 7371, 9261, 13041, 20601, 25956, 26271, 31626, 35406, 37611, 41391, 45171, 47061, 48951, 50526, 54306, 54621, 56511, 58401, 67851, 69741, 75411, 77301, 79191, 84861, 88326, 92421, 94311, 101556, 101871, 105651, 107226, 107541, 111006, 115101, 116676, 120771, 122661, 124551, 126126, 126441, 132111, 135576, 135891, 141561, 145026, 145341, 149121, 152901, 154476, 154791, 158256, 158571, 162351, 167706, 177156, 177471, 181251, 182826, 188811, 192276, 196056, 196371, 198261]
set_option maxRecDepth 4096 in
private def list22a : List ℕ := [12726, 16506, 16821, 18711, 22176, 22491, 35721, 41076, 44856, 60291, 63756, 69426, 73206, 73521, 78876, 86751, 88641, 98091, 103761, 130221, 134001, 139356, 148806, 160461, 163926, 164241, 168021, 171801, 173691, 179361, 183141, 190701, 192591, 205506, 211176, 217161, 220626, 220941, 230391, 234171, 237951, 239526, 249291, 262206, 262521, 264411, 267876, 271656, 277326, 281106, 281421, 296541, 309771, 311661, 328356, 332451, 337806, 338121, 341901, 347256, 358911, 366471, 370251, 377811, 381591, 385371, 398601, 408051, 419391, 425061, 428841, 436401, 441756, 447741, 456876, 462861, 466326, 470421, 475776, 479556, 479871, 517356, 526806, 530901, 540351, 545706, 547911, 557361, 560826, 561141, 570276, 576261, 583506, 583821, 587601, 589491, 598941, 606501, 608076, 614061, 617526, 617841, 623511, 631071, 634851, 655326, 659106, 664776, 668556, 674226, 678006, 678321, 706671, 708561, 715806, 725571, 746361, 763371, 765261, 787941, 795501, 815976, 823851, 825741, 829521, 834876, 838656, 853776, 857556, 857871, 859761, 863226, 867321, 885906, 890001, 891576, 891891, 914256, 923706, 924021, 927801, 942606, 944811, 961821, 965601, 967176, 967491, 973161, 980721, 993951, 1003401, 1004976, 1010961, 1014741, 1022301, 1024191, 1027971, 1033326, 1056006, 1058211, 1065456]
set_option maxRecDepth 4096 in
private def list22b : List ℕ := [1074906, 1075221, 1079001, 1084356, 1088451, 1090026, 1126251, 1131921, 1135701, 1141056, 1162161, 1164051, 1165941, 1175391, 1178856, 1179171, 1182951, 1184841, 1197756, 1207206, 1207521, 1209411, 1212876, 1250676, 1250991, 1254771, 1263906, 1264221, 1279341, 1288476, 1302021, 1330056, 1334151, 1351161, 1354941, 1358721, 1370061, 1383291, 1390851, 1392741, 1405971, 1407861, 1411326, 1411641, 1417311, 1424871, 1428651, 1430226, 1449441, 1453221, 1462356, 1468026, 1472121, 1475901, 1481256, 1486926, 1487241, 1500471, 1506141, 1509606, 1519056, 1519371, 1523151, 1557171, 1575756, 1579851, 1589301, 1591191, 1598751, 1604421, 1606311, 1609776, 1610091, 1615761, 1619541, 1623321, 1627101, 1651356, 1661121, 1666476, 1670256, 1670571, 1676241, 1685691, 1691361, 1698921, 1700811, 1751841, 1755621, 1757511, 1759401, 1760976, 1766961, 1774206, 1774521, 1793106, 1797201, 1802871, 1808226, 1816101, 1817991, 1821771, 1825551, 1830906, 1836891, 1846341, 1850121, 1852011, 1855476, 1859256, 1859571, 1864926, 1868706, 1869021, 1874691, 1878156, 1882251, 1883826, 1889811, 1906506, 1916271, 1925721, 1954071, 1959741, 1972656, 1972971, 1986201, 1988091, 1991556, 2001006, 2003211, 2006991, 2016441, 2029356, 2035341, 2044476, 2044791, 2048256, 2048571, 2053926, 2057706, 2058021, 2067156, 2067471, 2071251, 2073141, 2076606, 2080701, 2082276, 2082591, 2088261, 2101491, 2104956, 2123856, 2127951, 2133306, 2135511, 2144961, 2148741, 2171421, 2177091]
private def list22 : List ℕ := list22a ++ list22b
set_option maxRecDepth 4096 in
private def list23 : List ℕ := [1701, 11151, 28161, 30051, 31941, 39501, 59976, 82971, 96201, 111321, 113211, 116991, 120456, 139671, 143451, 173376, 200151, 209601, 228501, 271971, 287091, 290556, 296226, 302211, 315441, 318906, 349461, 372141, 385056, 389151, 400491, 403956, 413406, 413721, 460656, 460971, 470106, 489006, 493101, 494676, 494991, 508221, 513891, 527121, 566811, 568701, 570591, 625401, 646191, 655641, 661311, 687456, 693126, 693441, 699111, 712341, 725256, 735021, 755811, 768726, 769041, 774711, 778491, 781956, 782271, 786051, 797391, 800856, 806526, 810306, 810621, 812511, 821961, 854091, 880551, 882441, 905121, 910791, 933471, 957726, 958041, 980406, 984501, 986391, 995841, 1008756, 1009071, 1020411, 1037106, 1052226, 1061676, 1065771, 1071126, 1080891, 1105461, 1122471, 1131606, 1143261, 1152711, 1165626, 1194291, 1201851, 1203426, 1213191, 1218861, 1220751, 1222641, 1231776, 1235556, 1260126, 1269576, 1273671, 1282806, 1288791, 1320606, 1324701, 1339506, 1362501, 1396206, 1400301, 1401876, 1405656, 1419201, 1421091, 1449126, 1455111, 1462671, 1485351, 1528506, 1528821, 1532601, 1553391, 1559061, 1560951, 1562841, 1576071, 1604106, 1647576, 1647891, 1653561, 1657026, 1660806, 1679706, 1708056, 1717506, 1717821, 1721601, 1727271, 1731051, 1738611, 1761291, 1778301, 1789641, 1802556, 1804761, 1814211, 1846026, 1849806, 1872801, 1884141, 1899261, 1929501, 1937061, 1946511, 1949976, 1950291, 1955961, 1957851, 1965411, 1976751, 1978641, 1995651, 1997226, 2012661, 2020221, 2095821, 2114721, 2118501, 2124171, 2148426, 2167641, 2171106, 2175201]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [3591, 7056, 50841, 64071, 65961, 82656, 92106, 97776, 129906, 151011, 169911, 186606, 186921, 202041, 214956, 215271, 226611, 243306, 258426, 258741, 285201, 294651, 328671, 362376, 362691, 368361, 371826, 391041, 409626, 415611, 419076, 426951, 432621, 437976, 457191, 483651, 485541, 500661, 510111, 536256, 536571, 564921, 580041, 597051, 602406, 611856, 612171, 627291, 636426, 640206, 659421, 668871, 682101, 683991, 691551, 729351, 734706, 738801, 744156, 759276, 759591, 767151, 804951, 816291, 833301, 844641, 867006, 872676, 876456, 876771, 897561, 907011, 933156, 937251, 954261, 963711, 976941, 999306, 1014426, 1031751, 1043091, 1052541, 1056321, 1090341, 1096011, 1103571, 1109241, 1112706, 1122156, 1156176, 1156491, 1160271, 1171611, 1192401, 1226421, 1230201, 1241541, 1254456, 1256661, 1273356, 1277451, 1286901, 1294461, 1303911, 1307691, 1311156, 1320921, 1330371, 1341711, 1354626, 1360611, 1364076, 1364391, 1373841, 1377306, 1377621, 1381401, 1434006, 1439991, 1452906, 1458576, 1471806, 1477791, 1492911, 1502361, 1537956, 1540161, 1549611, 1553076, 1562526, 1568511, 1572291, 1581741, 1594656, 1600326, 1617651, 1628676, 1632456, 1638441, 1651671, 1674351, 1683801, 1685376, 1704591, 1726956, 1736406, 1748061, 1751526, 1770741, 1780191, 1787751, 1798776, 1808541, 1827126, 1897371, 1903041, 1915956, 1920051, 1925406, 1934856, 1959426, 1969191, 2001321, 2006676, 2014551, 2024001, 2025576, 2050461, 2063376, 2097711, 2114406, 2152521, 2154411, 2156301, 2157876, 2158191, 2163861]

set_option maxRecDepth 4096 in
private lemma col21_ok : checkRows21 orbitTable list21 [
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,13),(10,0,24),(11,0,35),(14,0,8),(15,0,8),(4,0,79),(5,0,71),(7,0,17),(8,0,14),(9,0,4),(16,0,2),(12,0,78),(6,0,48),(13,0,24),(17,0,12),(18,0,4),(19,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,11),(10,37,13),(11,12,33),(14,78,94),(15,60,78),(4,5,48),(5,21,58),(7,10,38),(8,13,44),(9,63,1),(16,50,64),(12,84,124),(6,108,113),(13,109,38),(17,104,5),(18,48,58),(19,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,9),(10,15,1),(11,14,57),(14,86,10),(15,65,88),(4,9,91),(5,22,109),(7,58,24),(8,51,21),(9,55,65),(16,42,51),(12,80,42),(6,120,6),(13,111,50),(17,33,68),(18,51,63),(19,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,5),(10,4,19),(11,18,40),(14,7,29),(15,75,105),(4,14,60),(5,25,69),(7,10,64),(8,58,44),(9,34,52),(16,13,33),(12,76,119),(6,11,49),(13,116,86),(17,20,70),(18,56,75),(19,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,11),(10,23,13),(11,24,9),(14,36,74),(15,93,15),(4,22,112),(5,30,127),(7,58,2),(8,6,21),(9,63,18),(16,35,64),(12,70,32),(6,52,1),(13,119,20),(17,121,72),(18,66,90),(19,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,3),(10,20,7),(11,19,3),(14,87,43),(15,66,125),(4,30,116),(5,12,101),(7,0,40),(8,42,14),(9,21,61),(16,55,21),(12,104,67),(6,121,39),(13,16,88),(17,48,23),(18,28,64),(19,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,5),(10,27,19),(11,30,15),(14,56,12),(15,106,48),(4,31,127),(5,34,7),(7,58,26),(8,48,21),(9,34,70),(16,68,33),(12,60,28),(6,80,66),(13,120,68),(17,38,7),(18,76,105),(19,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,11),(10,23,13),(11,24,9),(14,13,74),(15,79,30),(4,37,2),(5,15,110),(7,0,65),(8,19,14),(9,63,38),(16,18,64),(12,95,64),(6,20,103),(13,17,8),(17,93,88),(18,36,79),(19,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,7),(10,14,29),(11,28,55),(14,28,1),(15,89,50),(4,41,93),(5,19,70),(7,23,34),(8,27,38),(9,44,20),(16,65,44),(12,91,12),(6,40,18),(13,19,39),(17,79,89),(18,42,87),(19,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,7),(10,35,29),(11,41,29),(14,5,76),(15,4,103),(4,46,21),(5,36,20),(7,58,5),(8,3,21),(9,44,24),(16,59,44),(12,43,20),(6,8,64),(13,2,34),(17,125,13),(18,86,7),(19,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,3),(10,26,7),(11,45,13),(14,19,4),(15,16,120),(4,49,109),(5,38,107),(7,10,44),(8,9,44),(9,21,8),(16,36,21),(12,41,105),(6,26,104),(13,5,66),(17,111,15),(18,91,18),(19,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,13),(10,17,24),(11,49,61),(14,35,26),(15,27,13),(4,53,82),(5,40,67),(7,31,15),(8,17,67),(9,0,66),(16,8,2),(12,35,62),(6,50,19),(13,6,100),(17,99,16),(18,96,27),(19,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,11),(10,30,13),(11,51,20),(14,42,37),(15,32,24),(4,57,123),(5,42,117),(7,10,67),(8,53,44),(9,63,60),(16,69,64),(12,31,101),(6,59,36),(13,7,117),(17,29,82),(18,99,32),(19,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,9),(10,6,1),(11,53,44),(14,47,46),(15,35,34),(4,59,45),(5,43,33),(7,58,55),(8,24,21),(9,55,53),(16,52,51),(12,29,10),(6,70,58),(13,9,4),(17,84,18),(18,100,37),(19,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,5),(10,12,19),(11,43,54),(14,85,88),(15,121,122),(4,63,83),(5,26,44),(7,48,54),(8,54,60),(9,34,35),(16,31,33),(12,73,92),(6,118,54),(13,28,37),(17,27,95),(18,61,126),(19,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,1),(10,2,33),(11,47,36),(14,6,15),(15,6,18),(4,67,47),(5,31,11),(7,0,20),(8,65,14),(9,10,16),(16,5,12),(12,69,47),(6,9,94),(13,32,69),(17,9,97),(18,68,9),(19,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,3),(10,11,7),(11,58,52),(14,70,79),(15,52,69),(4,68,54),(5,46,35),(7,58,8),(8,1,21),(9,21,29),(16,15,21),(12,22,8),(6,97,122),(13,11,48),(17,127,83),(18,109,52),(19,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,1),(10,25,33),(11,60,11),(14,77,90),(15,58,77),(4,72,99),(5,48,82),(7,31,62),(8,39,67),(9,10,19),(16,3,12),(12,17,53),(6,106,14),(13,13,64),(17,56,21),(18,113,57),(19,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,13),(10,0,24),(11,0,35),(14,83,8),(15,64,85),(4,74,20),(5,49,5),(7,10,45),(8,8,44),(9,0,12),(16,60,2),(12,15,94),(6,117,30),(13,15,84),(17,117,85),(18,115,62),(19,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,3),(10,32,7),(11,8,25),(14,27,60),(15,86,1),(4,84,120),(5,53,99),(7,31,37),(8,61,67),(9,21,50),(16,70,21),(12,2,44),(6,37,7),(13,18,33),(17,17,24),(18,125,84),(19,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,1),(10,10,33),(11,10,50),(14,33,71),(15,92,12),(4,87,40),(5,56,18),(7,10,22),(8,29,44),(9,10,41),(16,53,12),(12,127,87),(6,47,27),(13,21,47),(17,75,90),(18,1,89),(19,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,9),(10,15,1),(11,14,57),(14,54,10),(15,104,44),(4,89,51),(5,59,24),(7,10,49),(8,7,44),(9,55,15),(16,17,51),(12,120,82),(6,77,91),(13,23,96),(17,120,28),(18,8,104),(19,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,7),(10,28,29),(11,16,17),(14,62,20),(15,110,54),(4,92,97),(5,61,65),(7,58,32),(8,43,21),(9,44,9),(16,4,44),(12,118,121),(6,87,110),(13,26,115),(17,47,91),(18,10,111),(19,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,5),(10,4,19),(11,18,40),(14,69,29),(15,114,67),(4,96,18),(5,64,114),(7,31,18),(8,11,67),(9,34,2),(16,61,33),(12,115,39),(6,95,5),(13,27,1),(17,106,30),(18,14,117),(19,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,13),(10,9,24),(11,22,48),(14,92,63),(15,124,95),(4,104,27),(5,68,125),(7,31,41),(8,57,67),(9,0,54),(16,23,2),(12,108,34),(6,125,69),(13,29,46),(17,22,96),(18,21,2),(19,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,7),(10,28,29),(11,16,17),(14,41,20),(15,98,71),(4,105,107),(5,47,50),(7,0,25),(8,59,14),(9,44,25),(16,58,44),(12,19,25),(6,57,85),(13,52,99),(17,19,107),(18,110,94),(19,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,5),(10,27,19),(11,30,15),(14,25,12),(15,21,127),(4,110,86),(5,73,41),(7,10,52),(8,4,44),(9,34,22),(16,43,33),(12,103,74),(6,35,23),(13,35,113),(17,123,98),(18,30,23),(19,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,3),(10,3,7),(11,32,38),(14,31,21),(15,25,9),(4,113,3),(5,75,88),(7,58,35),(8,40,21),(9,21,13),(16,28,21),(12,98,110),(6,45,42),(13,36,127),(17,51,32),(18,33,24),(19,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,7),(10,14,29),(11,28,55),(14,93,1),(15,126,5),(4,125,52),(5,54,115),(7,48,59),(8,49,60),(9,44,48),(16,41,44),(12,1,59),(6,126,100),(13,62,83),(17,37,45),(18,127,3),(19,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,9),(10,22,1),(11,39,7),(14,61,65),(15,47,53),(4,126,62),(5,77,16),(7,31,43),(8,55,67),(9,55,58),(16,48,51),(12,90,23),(6,86,127),(13,40,61),(17,26,34),(18,43,46),(19,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,5),(10,12,19),(11,43,54),(14,75,88),(15,56,74),(4,4,25),(5,81,105),(7,58,14),(8,66,21),(9,34,42),(16,24,33),(12,85,107),(6,105,38),(13,42,95),(17,8,36),(18,47,55),(19,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,1),(10,18,33),(11,34,1),(14,18,34),(15,14,36),(4,6,64),(5,57,126),(7,48,13),(8,25,60),(9,10,23),(16,1,12),(12,122,56),(6,25,34),(13,65,3),(17,81,112),(18,6,17),(19,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,3),(10,26,7),(11,45,13),(14,82,4),(15,63,83),(4,7,75),(5,83,23),(7,31,66),(8,33,67),(9,21,36),(16,10,21),(12,81,16),(6,114,62),(13,45,110),(17,67,102),(18,50,60),(19,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,11),(10,8,13),(11,37,46),(14,32,55),(15,26,59),(4,12,29),(5,62,80),(7,0,53),(8,35,14),(9,63,6),(16,47,64),(12,117,6),(6,46,78),(13,70,31),(17,65,114),(18,12,26),(19,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,9),(10,6,1),(11,53,44),(14,16,46),(15,81,117),(4,17,1),(5,87,72),(7,10,7),(8,47,44),(9,55,3),(16,29,51),(12,75,57),(6,24,17),(13,49,44),(17,40,103),(18,59,80),(19,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,5),(10,12,19),(11,43,54),(14,53,88),(15,41,87),(4,19,39),(5,66,89),(7,0,6),(8,10,14),(9,34,59),(16,7,33),(12,109,3),(6,76,12),(13,73,81),(17,110,50),(18,19,41),(19,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,3),(10,11,7),(11,58,52),(14,39,79),(15,97,22),(4,24,13),(5,90,79),(7,10,29),(8,22,44),(9,21,56),(16,63,21),(12,68,55),(6,55,79),(13,51,93),(17,87,39),(18,69,93),(19,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,1),(10,25,33),(11,60,11),(14,45,90),(15,99,31),(4,26,58),(5,93,3),(7,58,16),(8,62,21),(9,10,47),(16,49,12),(12,65,96),(6,65,98),(13,53,108),(17,14,108),(18,71,98),(19,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,13),(10,0,24),(11,0,35),(14,52,8),(15,101,42),(4,28,103),(5,94,39),(7,31,69),(8,32,67),(9,0,39),(16,39,2),(12,63,4),(6,75,119),(13,55,126),(17,71,41),(18,73,103),(19,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,9),(10,6,1),(11,53,44),(14,91,46),(15,70,3),(4,32,15),(5,74,55),(7,23,68),(8,63,38),(9,55,17),(16,14,51),(12,100,86),(6,124,115),(13,80,30),(17,11,119),(18,31,67),(19,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,11),(10,16,13),(11,2,59),(14,59,17),(15,109,51),(4,33,23),(5,98,86),(7,10,56),(8,69,44),(9,63,30),(16,25,64),(12,58,51),(6,84,13),(13,57,12),(17,1,109),(18,78,108),(19,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,5),(10,21,19),(11,6,4),(14,81,48),(15,119,82),(4,38,35),(5,100,96),(7,10,9),(8,45,44),(9,34,5),(16,56,33),(12,52,46),(6,111,74),(13,59,58),(17,44,43),(18,81,124),(19,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,13),(10,0,24),(11,0,35),(14,30,8),(15,91,57),(4,43,114),(5,78,32),(7,48,63),(8,46,60),(9,0,57),(16,20,2),(12,88,38),(6,43,88),(13,85,112),(17,42,55),(18,44,88),(19,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,1),(10,10,33),(11,10,50),(14,3,71),(15,2,100),(4,44,124),(5,104,51),(7,31,47),(8,52,67),(9,10,64),(16,30,12),(12,45,126),(6,4,116),(13,63,92),(17,31,46),(18,85,5),(19,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,9),(10,15,1),(11,14,57),(14,23,10),(15,17,123),(4,50,10),(5,106,63),(7,31,1),(8,28,67),(9,55,43),(16,66,51),(12,40,123),(6,31,51),(13,67,10),(17,77,113),(18,92,20),(19,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,3),(10,32,7),(11,8,25),(14,67,60),(15,113,102),(4,55,90),(5,84,4),(7,0,57),(8,30,14),(9,21,14),(16,27,21),(12,77,113),(6,93,67),(13,91,60),(17,74,124),(18,54,116),(19,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,5),(10,4,19),(11,18,40),(14,38,29),(15,29,20),(4,56,101),(5,111,28),(7,58,39),(8,37,21),(9,34,26),(16,40,33),(12,33,79),(6,53,89),(13,71,41),(17,59,115),(18,97,29),(19,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,1),(10,31,33),(11,21,23),(14,50,51),(15,39,40),(4,61,69),(5,112,122),(7,10,11),(8,41,44),(9,10,11),(16,11,12),(12,27,37),(6,73,3),(13,72,75),(17,49,116),(18,101,40),(19,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,11),(10,23,13),(11,24,9),(14,66,74),(15,49,62),(4,65,34),(5,116,76),(7,31,51),(8,50,67),(9,63,67),(16,57,64),(12,24,114),(6,92,44),(13,76,107),(17,35,118),(18,106,49),(19,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,7),(10,28,29),(11,16,17),(14,11,20),(15,7,23),(4,70,73),(5,91,97),(7,23,50),(8,12,38),(9,44,51),(16,37,44),(12,66,71),(6,16,41),(13,97,14),(17,105,60),(18,70,11),(19,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,9),(10,36,1),(11,26,31),(14,73,84),(15,55,73),(4,71,81),(5,118,1),(7,10,33),(8,18,44),(9,55,62),(16,45,51),(12,18,30),(6,102,68),(13,78,122),(17,94,52),(18,112,53),(19,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,3),(10,20,7),(11,19,3),(14,24,43),(15,19,45),(4,76,36),(5,95,52),(7,48,19),(8,20,60),(9,21,37),(16,9,21),(12,61,21),(6,33,82),(13,101,43),(17,92,62),(18,74,22),(19,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,5),(10,27,19),(11,30,15),(14,89,12),(15,68,90),(4,77,42),(5,120,85),(7,31,3),(8,26,67),(9,34,49),(16,19,33),(12,13,111),(6,123,107),(13,79,25),(17,80,53),(18,118,65),(19,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,1),(10,18,33),(11,34,1),(14,9,34),(15,76,108),(4,80,8),(5,123,45),(7,58,42),(8,36,21),(9,10,31),(16,67,12),(12,9,72),(6,15,21),(13,82,56),(17,64,54),(18,121,77),(19,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,7),(10,14,29),(11,28,55),(14,58,1),(15,46,96),(4,85,11),(5,102,29),(7,0,12),(8,5,14),(9,44,69),(16,16,44),(12,48,102),(6,83,60),(13,106,124),(17,122,4),(18,83,45),(19,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,11),(10,8,13),(11,37,46),(14,2,55),(15,72,11),(4,94,108),(5,108,2),(7,23,4),(8,56,38),(9,63,33),(16,22,64),(12,36,54),(6,2,32),(13,114,77),(17,25,69),(18,95,72),(19,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,13),(10,17,24),(11,49,61),(14,64,26),(15,112,61),(4,95,119),(5,6,27),(7,10,60),(8,64,44),(9,0,45),(16,32,2),(12,116,14),(6,90,61),(13,90,54),(17,10,57),(18,13,114),(19,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,9),(10,6,1),(11,53,44),(14,80,46),(15,118,80),(4,100,88),(5,8,119),(7,31,28),(8,2,67),(9,55,27),(16,6,51),(12,112,99),(6,109,99),(13,94,89),(17,126,58),(18,16,123),(19,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,5),(10,12,19),(11,43,54),(14,22,88),(15,84,43),(4,102,122),(5,113,9),(7,23,27),(8,34,38),(9,34,7),(16,54,33),(12,26,50),(6,29,96),(13,118,123),(17,66,6),(18,102,82),(19,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,1),(10,25,33),(11,60,11),(14,14,90),(15,10,115),(4,106,16),(5,10,37),(7,10,36),(8,15,44),(9,10,68),(16,26,12),(12,106,5),(6,22,56),(13,98,22),(17,101,61),(18,25,15),(19,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,9),(10,6,1),(11,53,44),(14,57,46),(15,107,94),(4,111,98),(5,121,103),(7,48,21),(8,16,60),(9,55,46),(16,62,51),(12,11,125),(6,81,72),(13,121,74),(17,100,76),(18,119,107),(19,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,5),(10,34,19),(11,56,27),(14,72,68),(15,116,111),(4,117,66),(5,124,60),(7,0,61),(8,23,14),(9,34,28),(16,38,33),(12,7,83),(6,101,112),(13,125,105),(17,86,78),(18,122,120),(19,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,7),(10,5,29),(11,5,42),(14,44,40),(15,33,28),(4,118,78),(5,14,92),(7,58,46),(8,31,21),(9,44,40),(16,46,44),(12,97,49),(6,63,10),(13,103,87),(17,73,63),(18,35,34),(19,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,5),(10,21,19),(11,6,4),(14,49,48),(15,38,37),(4,121,115),(5,17,13),(7,31,30),(8,68,67),(9,34,32),(16,34,33),(12,93,89),(6,71,28),(13,104,102),(17,3,2),(18,39,38),(19,0,64),(0,0,0)]
] = true := by decide +kernel

private lemma column21 : ∀ r ∈ list21,
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 :=
  checkRows21_sound orbitTable_ok col21_ok

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 9450 ∈ ([1701, 3276, 3591, 7056, 7371, 9261] : List ℕ)) :
    q % 198450 ∈ list21 ∨ q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([1701, 3276, 3591, 7056, 7371, 9261] : List ℕ), ∀ j : Fin 231,
      (r0 + 9450 * j.val) % 198450 ∈ list21 ∨ r0 + 9450 * j.val ∈ list22 ∨
      r0 + 9450 * j.val ∈ list23 ∨ r0 + 9450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 9450) hq ⟨(q / 9450) % 231, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 9450 + 9450 * (q / 9450 % 231) = q % 2182950 := by omega
  have h2 : (q % 9450 + 9450 * (q / 9450 % 231)) % 198450 = q % 198450 := by omega
  rwa [h2, h1] at h

private lemma split22 (r : ℕ) (h : r ∈ list22) : r ∈ list22a ∨ r ∈ list22b :=
  List.mem_append.mp h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([12726, 16506, 16821, 18711, 22176, 22491, 35721, 41076, 44856, 60291, 63756, 69426, 73206, 73521, 78876, 86751, 88641, 98091, 103761, 130221, 134001, 139356, 148806, 160461, 163926, 164241, 168021, 171801, 173691, 179361, 183141, 190701, 192591, 205506, 211176, 217161, 220626, 220941, 230391, 234171, 237951, 239526, 249291, 262206, 262521, 264411, 267876, 271656, 277326, 281106, 281421, 296541, 309771, 311661, 328356, 332451, 337806, 338121, 341901, 347256, 358911, 366471, 370251, 377811, 381591, 385371, 398601, 408051, 419391, 425061, 428841, 436401, 441756, 447741, 456876, 462861, 466326, 470421, 475776, 479556, 479871, 517356, 526806, 530901, 540351, 545706, 547911, 557361, 560826, 561141, 570276, 576261, 583506, 583821, 587601, 589491, 598941, 606501, 608076, 614061, 617526, 617841, 623511, 631071, 634851, 655326, 659106, 664776, 668556, 674226, 678006, 678321, 706671, 708561, 715806, 725571, 746361, 763371, 765261, 787941, 795501, 815976, 823851, 825741, 829521, 834876, 838656, 853776, 857556, 857871, 859761, 863226, 867321, 885906, 890001, 891576, 891891, 914256, 923706, 924021, 927801, 942606, 944811, 961821, 965601, 967176, 967491, 973161, 980721, 993951, 1003401, 1004976, 1010961, 1014741, 1022301, 1024191, 1027971, 1033326, 1056006, 1058211, 1065456] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ r ∈ ([1074906, 1075221, 1079001, 1084356, 1088451, 1090026, 1126251, 1131921, 1135701, 1141056, 1162161, 1164051, 1165941, 1175391, 1178856, 1179171, 1182951, 1184841, 1197756, 1207206, 1207521, 1209411, 1212876, 1250676, 1250991, 1254771, 1263906, 1264221, 1279341, 1288476, 1302021, 1330056, 1334151, 1351161, 1354941, 1358721, 1370061, 1383291, 1390851, 1392741, 1405971, 1407861, 1411326, 1411641, 1417311, 1424871, 1428651, 1430226, 1449441, 1453221, 1462356, 1468026, 1472121, 1475901, 1481256, 1486926, 1487241, 1500471, 1506141, 1509606, 1519056, 1519371, 1523151, 1557171, 1575756, 1579851, 1589301, 1591191, 1598751, 1604421, 1606311, 1609776, 1610091, 1615761, 1619541, 1623321, 1627101, 1651356, 1661121, 1666476, 1670256, 1670571, 1676241, 1685691, 1691361, 1698921, 1700811, 1751841, 1755621, 1757511, 1759401, 1760976, 1766961, 1774206, 1774521, 1793106, 1797201, 1802871, 1808226, 1816101, 1817991, 1821771, 1825551, 1830906, 1836891, 1846341, 1850121, 1852011, 1855476, 1859256, 1859571, 1864926, 1868706, 1869021, 1874691, 1878156, 1882251, 1883826, 1889811, 1906506, 1916271, 1925721, 1954071, 1959741, 1972656, 1972971, 1986201, 1988091, 1991556, 2001006, 2003211, 2006991, 2016441, 2029356, 2035341, 2044476, 2044791, 2048256, 2048571, 2053926, 2057706, 2058021, 2067156, 2067471, 2071251, 2073141, 2076606, 2080701, 2082276, 2082591, 2088261, 2101491, 2104956, 2123856, 2127951, 2133306, 2135511, 2144961, 2148741, 2171421, 2177091] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H3 : Prop :=
  ∀ r ∈ ([1701, 11151, 28161, 30051, 31941, 39501, 59976, 82971, 96201, 111321, 113211, 116991, 120456, 139671, 143451, 173376, 200151, 209601, 228501, 271971, 287091, 290556, 296226, 302211, 315441, 318906, 349461, 372141, 385056, 389151, 400491, 403956, 413406, 413721, 460656, 460971, 470106, 489006, 493101, 494676, 494991, 508221, 513891, 527121, 566811, 568701, 570591, 625401, 646191, 655641, 661311, 687456, 693126, 693441, 699111, 712341, 725256, 735021, 755811, 768726, 769041, 774711, 778491, 781956, 782271, 786051, 797391, 800856, 806526, 810306, 810621, 812511, 821961, 854091, 880551, 882441, 905121, 910791, 933471, 957726, 958041, 980406, 984501, 986391, 995841, 1008756, 1009071, 1020411, 1037106, 1052226, 1061676, 1065771, 1071126, 1080891, 1105461, 1122471, 1131606, 1143261, 1152711, 1165626, 1194291, 1201851, 1203426, 1213191, 1218861, 1220751, 1222641, 1231776, 1235556, 1260126, 1269576, 1273671, 1282806, 1288791, 1320606, 1324701, 1339506, 1362501, 1396206, 1400301, 1401876, 1405656, 1419201, 1421091, 1449126, 1455111, 1462671, 1485351, 1528506, 1528821, 1532601, 1553391, 1559061, 1560951, 1562841, 1576071, 1604106, 1647576, 1647891, 1653561, 1657026, 1660806, 1679706, 1708056, 1717506, 1717821, 1721601, 1727271, 1731051, 1738611, 1761291, 1778301, 1789641, 1802556, 1804761, 1814211, 1846026, 1849806, 1872801, 1884141, 1899261, 1929501, 1937061, 1946511, 1949976, 1950291, 1955961, 1957851, 1965411, 1976751, 1978641, 1995651, 1997226, 2012661, 2020221, 2095821, 2114721, 2118501, 2124171, 2148426, 2167641, 2171106, 2175201] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H4 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([3591, 7056, 50841, 64071, 65961, 82656, 92106, 97776, 129906, 151011, 169911, 186606, 186921, 202041, 214956, 215271, 226611, 243306, 258426, 258741, 285201, 294651, 328671, 362376, 362691, 368361, 371826, 391041, 409626, 415611, 419076, 426951, 432621, 437976, 457191, 483651, 485541, 500661, 510111, 536256, 536571, 564921, 580041, 597051, 602406, 611856, 612171, 627291, 636426, 640206, 659421, 668871, 682101, 683991, 691551, 729351, 734706, 738801, 744156, 759276, 759591, 767151, 804951, 816291, 833301, 844641, 867006, 872676, 876456, 876771, 897561, 907011, 933156, 937251, 954261, 963711, 976941, 999306, 1014426, 1031751, 1043091, 1052541, 1056321, 1090341, 1096011, 1103571, 1109241, 1112706, 1122156, 1156176, 1156491, 1160271, 1171611, 1192401, 1226421, 1230201, 1241541, 1254456, 1256661, 1273356, 1277451, 1286901, 1294461, 1303911, 1307691, 1311156, 1320921, 1330371, 1341711, 1354626, 1360611, 1364076, 1364391, 1373841, 1377306, 1377621, 1381401, 1434006, 1439991, 1452906, 1458576, 1471806, 1477791, 1492911, 1502361, 1537956, 1540161, 1549611, 1553076, 1562526, 1568511, 1572291, 1581741, 1594656, 1600326, 1617651, 1628676, 1632456, 1638441, 1651671, 1674351, 1683801, 1685376, 1704591, 1726956, 1736406, 1748061, 1751526, 1770741, 1780191, 1787751, 1798776, 1808541, 1827126, 1897371, 1903041, 1915956, 1920051, 1925406, 1934856, 1959426, 1969191, 2001321, 2006676, 2014551, 2024001, 2025576, 2050461, 2063376, 2097711, 2114406, 2152521, 2154411, 2156301, 2157876, 2158191, 2163861] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2705)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2705)).choose k) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro h22a h22b h23 hrem q hq
  have hq' : q % 9450 ∈ ([1701, 3276, 3591, 7056, 7371, 9261] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 2705) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h
  · exact witness _ 21 (by decide) (by omega) (lift21 q (column21 _ h))
  · rcases split22 _ h with ha | hb
    · exact witness _ 22 (by decide) (by omega) (lift22 q (h22a _ ha))
    · exact witness _ 22 (by decide) (by omega) (lift22 q (h22b _ hb))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
