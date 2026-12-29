import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
import Mathlib.Tactic

/- Column-21 shared-orbit binary long-division proof and column-22/23 reduction
   for OeisA249609 progression 3240*q + 2801 on 6 classes mod 9450.
   Unconditionally proves 63/126 mod-198450 lifts via column 21 inline, and reduces the rest to
   H1 (337 finite column-22 checks), H2 (162 finite column-23 checks), and H3 (194 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1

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
private def orb1 : Orbit := (20369349, 15913897, [
  (911,20216150,1), (2520,15913897,1)
])
private lemma orb1_ok : OrbitValid orb1 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (3564636075, 1805364328, [
  (911,1342092044,0), (2520,277663153,1), (3431,2360559494,1), (5040,2314598053,1), (5951,3379026944,0), (7560,786896878,1), 
  (8471,832858319,1), (10080,2823831778,1), (10991,1851325769,0), (12600,1296130603,0), (13511,2869793219,1), (15120,3333065503,1), 
  (16031,323624594,1), (17640,1805364328,0)
])
private lemma orb2_ok : OrbitValid orb2 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (19249034805, 17776141729, [
  (22680,9526555384,0), (45360,1276969039,1), (51311,7215605297,0), (68040,12276417499,1), (90720,4026831154,0), (113400,15026279614,0), 
  (136080,6776693269,1), (158760,17776141729,0)
])
private lemma orb3_ok : OrbitValid orb3 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (26723773125, 10530160622, [
  (833771,11708864581,0), (1344071,2037403831,1), (2194571,12642075706,0), (2874971,26470567831,0), (3385271,16799107081,0), (3895571,7127646331,0), 
  (5953500,25376701247,0), (6276971,15441709081,0), (6447071,12217888831,0), (7297571,22822560706,0), (7467671,19598740456,0), (8488271,255818956,1), 
  (8998571,17308131331,1), (9849071,1189030081,1), (10019171,24688982956,0), (10529471,15017522206,1), (11039771,5346061456,1), (11379971,25622194081,1), 
  (12400571,6279272581,1), (12570671,3055452331,1), (13080971,20107764706,0), (16482971,9078905956,1), (16653071,5855085706,0), (17503571,16459757581,1), 
  (17860500,1622236247,0), (18183971,3564476581,1), (18694271,20616788956,1), (19034471,14169148456,1), (20055071,21550000081,0), (20735471,8654719081,1), 
  (21756071,16035570706,0), (22606571,26640242581,1), (23797271,4073500831,1), (23814000,16468776872,1), (24307571,21125813206,1), (25158071,5006711956,0), 
  (25838471,18835204081,1), (26348771,9163743331,1), (26688971,2716102831,0), (26859071,26216055706,0), (27709571,10096954456,0), (28900271,14253985831,1), 
  (29240471,7806345331,0), (30431171,11963376706,1), (30941471,2291915956,1), (31791971,12896587831,0), (31962071,9672767581,1), (32982671,17053619206,1), 
  (35364071,25367681956,0), (35721000,19438084997,1), (36044471,12472400956,1), (36554771,2800940206,0), (38595971,17562643456,1), (40467071,8824393831,0), 
  (41147471,22652885956,0), (41657771,12981425206,0), (41674500,7560852497,1), (43698971,1019355331,0), (44549471,11624027206,1), (46250471,6109597831,1), 
  (47271071,13490449456,0), (48121571,24095121331,0), (48801971,11199840331,0), (49312271,1528379581,1), (50673071,2461590706,0), (52203971,170981581,1), 
  (52374071,23670934456,1), (53224571,7551833206,1), (53581500,10530160622,0)
])
private lemma orb4_ok : OrbitValid orb4 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (32662389375, 18735520322, [
  (113400,25890138947,1), (153371,10252014931,1), (172271,24457562056,1), (245700,28793462447,0), (266771,30160518931,0), (323471,7452381556,1), 
  (340200,7536986822,1), (436871,27360885556,1), (453600,14691605447,1), (455771,8904043306,0), (512471,18858295306,0), (529200,30348814322,0), 
  (550271,14607000181,1), (567000,21846224072,0), (606971,24561252181,1), (623700,9092338697,1), (720371,11807366806,0), (737100,16246957322,0), 
  (739271,26012913931,1), (756000,11995662197,1), (777071,21761618806,0), (812700,31904166197,0), (833771,31715870806,0), (850500,23401575947,1), 
  (890471,9007733431,0), (907200,10647690572,1), (1020600,17802309197,1), (1022771,10459395181,1), (1039500,13551014072,0), (1060571,6208100056,1), 
  (1079471,20413647181,1), (1096200,797128697,1), (1117271,16162352056,1), (1134000,24956927822,1), (1173971,26116604056,0), (1190700,12203042447,1), 
  (1247400,32111546447,1), (1287371,13362718681,0), (1323000,15106365947,0), (1344071,23316970681,1), (1379700,2352480572,1), (1417500,26512279697,0), 
  (1457471,10563085306,1), (1589771,12014747056,0), (1663200,3907832447,0), (1684271,17717703931,1), (1701000,28067631572,0), (1740971,27671955931,0), 
  (1873271,29123617681,1), (1890000,18217069697,1), (1929971,6415480306,1), (1946700,5463184322,0), (1984500,29622983447,1), (2041200,16869098072,0), 
  (2137871,32026941181,0), (2154600,24023716697,0), (2156771,13570098931,1), (2173500,19772421572,0), (2307971,29227307806,1), (2324700,18424449947,1), 
  (2421371,16473422431,0), (2438100,25579068572,1), (2551500,71297822,0), (2608200,19979801822,1), (2723771,15125450806,1), (2780471,25079702806,0), 
  (2874971,30782659681,0), (2891700,21535153697,0), (2948400,8781268322,1), (2988371,18028774306,0), (3005100,28689772322,1), (3007271,32234321431,1), 
  (3080700,11684591822,1), (3118500,3182001572,0), (3271871,2475255556,1), (3290771,16680802681,1), (3307500,25993829072,0), (3364200,13239943697,1), 
  (3385271,22383759556,0), (3402000,4737353447,0), (3441971,32338011556,1), (3574271,1127283931,1), (3725471,16784492806,1), (3742200,26201209322,0), 
  (3838871,4030607431,0), (3855600,693438572,1), (3931200,16350647447,0), (3952271,23939111431,1), (4082400,15002675822,1), (4197971,12636887806,1), 
  (4235771,8385592681,0), (4292471,18339844681,0), (4422600,3804142322,1), (4424771,19791506431,1), (4441500,32215236572,0), (4462571,15540211306,1), 
  (4481471,29745758431,1), (4498200,19461351197,0), (4519271,25494463306,1), (4536000,10958760947,1), (4575971,2786325931,0), (4689371,22694829931,1), 
  (4706100,5359494197,1), (4746071,32649081931,1), (4764971,14192239681,1), (4781700,21016703072,0), (4819500,12514112822,1), (4991771,21346858306,1), 
  (5008500,2663550947,0), (5086271,27049815181,1), (5103000,14069464697,0), (5256371,24250181806,1), (5348700,24127406822,1), (5426471,21450548431,1), 
  (5443200,2870931197,1), (5556600,10025549822,0), (5615471,194072806,0), (5632200,25682758697,0), (5726700,4426283072,0), (5783400,24334787072,0), 
  (5840100,11580901697,0), (5842271,7348691431,0), (5859000,7329606572,0), (5898971,17302943431,1), (5936771,13051648306,1), (5953500,18735520322,0)
])
private lemma orb5_ok : OrbitValid orb5 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (97987168125, 57709305583, [
  (323471,82841376509,1), (380171,40224735134,0), (493571,52978620509,0), (510300,74507105833,0), (737100,27535479208,0), (1020600,91304906083,0), 
  (1173971,31514764634,1), (1230671,86885291384,1), (1360800,69841050208,1), (1514171,69776420759,0), (1587600,22869423583,1), (1701000,48377194333,0), 
  (1740971,95284191509,1), (1871100,86638850458,0), (2024471,78175320884,0), (2041200,26913338458,0), (2081171,35558679509,1), (2194571,48312564884,1), 
  (2211300,65174994583,1), (2364671,18449808884,1), (2551500,43711138708,1), (2591471,43957579634,0), (2704871,56711465009,1), (3045071,94973121134,1), 
  (3215171,65110365134,1), (3555371,5384853134,1), (3572100,77306739208,1), (3725471,73509265259,0), (3782171,30892623884,0), (3912300,55842883333,1), 
  (4252500,34379027458,1), (4292471,39291524009,0), (4405871,52045409384,1), (4632671,77553180134,1), (4746071,90307065509,1), (4916171,60444309509,0), 
  (4989600,4205201083,1), (5273100,67974627958,0), (5426471,68843209634,1), (5483171,26226568259,0), (5670000,59264657458,1), (5953500,25046916208,1), 
  (5993471,34625468384,1), (6123600,63308572333,0), (6333671,72887124509,0), (6463800,41844716458,1), (6520500,54598601833,1), (7127471,64177154009,1), 
  (7297571,34314398009,0), (7314300,37178660833,0), (7371000,49932546208,0), (7467671,4451642009,0), (7541100,88194202333,1), (7654500,15714804958,1), 
  (7977971,12850542134,0), (7994700,92238117208,0), (8164800,32512605208,1), (8221500,45266490583,1), (8318171,51112198259,0), (8505000,11048749333,0), 
  (8544971,76619969009,1), (8675100,49310405458,0), (8885171,16894457009,1), (8998571,29648342384,1), (9015300,27846549583,1), (9168671,97772754509,0), 
  (9242100,78862091083,0), (9355500,6382693708,1), (9678971,8184486509,0), (9865800,23180493958,0), (9922500,35934379333,1), (10019171,46446142634,1), 
  (10092600,74196035458,1), (10206000,1716638083,0), (10376100,39978294208,0), (10529471,54845042759,0), (10586171,12228401384,0), (10773000,31268323708,1), 
  (10869671,93106698884,0), (10943100,69529979833,0), (11096471,20627301509,0), (11396700,73573894708,0), (11550071,71642843009,1), (11793600,64863924208,1), 
  (12077100,30646182958,1), (12400571,20316231134,0), (12570671,88440643259,1), (12644100,60197868583,1), (12757500,85705639333,1), (13080971,96839543384,0), 
  (13137671,54222902009,0), (13251071,66976787384,1), (13761371,75375687509,0), (13778100,21314071708,1), (13988171,2896290134,1), (14118300,97837383958,0), 
  (14175000,12604101208,1), (14345100,50865757333,1), (14458500,76373528083,0), (14611871,24049075634,0), (14798700,54909672208,0), (14838671,49556846384,0), 
  (14952071,62310731759,0), (15195600,46199701708,0), (15309000,71707472458,0), (15348971,57955746509,0), (15632471,40846875884,0), (15689171,96217402634,0), 
  (15876000,3271989958,0), (16046100,41533646083,1), (16159500,67041416833,0), (16199471,6629134634,0), (16329600,7315904833,0), (16482971,87507432134,1), 
  (16499700,45577560958,0), (16539671,44890790759,1), (16669800,83839217083,0), (16726500,96593102458,0), (16896600,36867590458,0), (17049971,53289690884,1), 
  (17180100,2649849208,0), (17333471,36180820259,1), (17503571,6318064259,0), (17673671,74442476384,1), (17747100,32201534833,1), (17860500,57709305583,0)
])
private lemma orb6_ok : OrbitValid orb6 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (115803016875, 70901031932, [
  (323471,14838009961,1), (510300,31197140432,0), (833771,110789081086,1), (1530900,67592374307,0), (1854371,71085189586,0), (2364671,51233243836,1), 
  (2551500,103987608182,0), (2874971,31381298086,0), (3061800,64283716682,1), (4082400,100678950557,1), (4405871,87628477711,0), (4916171,67776531961,1), 
  (5103000,21271167557,1), (5426471,47924586211,1), (5613300,97370292932,1), (6123600,57666401432,0), (6633900,17962509932,1), (6957371,104171765836,1), 
  (7467671,84319820086,1), (7654500,54357743807,1), (7977971,64467874336,0), (8164800,14653852307,1), (8488271,44615928586,1), (8675100,90752977682,1), 
  (9185400,51049086182,1), (9508871,4912037086,1), (10019171,100863108211,1), (10206000,87444320057,1), (10529471,81011162461,1), (10716300,47740428557,0), 
  (11039771,61159216711,1), (11736900,84135662432,0), (12060371,21455325211,0), (12570671,1603379461,1), (12757500,4727879432,0), (13267800,80827004807,1), 
  (13778100,41123113307,1), (14288400,1419221807,1), (14611871,37998613336,1), (15632471,114097738711,0), (15819300,113913581057,0), (16142771,94245792961,1), 
  (16329600,74209689557,1), (17163371,54541901461,0), (17673671,34689955711,0), (17860500,70901031932,0)
])
private lemma orb7_ok : OrbitValid orb7 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (115803016875, 102687802874, [
  (153371,82762879027,0), (170100,114819547499,1), (266771,9604782652,0), (493571,94894623652,1), (606971,21736527277,0), (833771,107026368277,1), 
  (850500,47543509124,1), (1003871,55190732152,1), (1173971,3355096027,0), (1474200,53425567124,1), (1684271,79454221402,0), (1871100,4530959999,1), 
  (2024471,91585966027,1), (2324700,114084290249,0), (2704871,46438402,0), (2721600,65189683124,0), (2818271,42691358902,0), (2835000,34676507249,0), 
  (2874971,64013819152,0), (3158471,54823103527,1), (3385271,24309927652,0), (3555371,88277308402,0), (3668771,15119212027,0), (3685500,95335230374,0), 
  (3725471,36441672277,1), (4025700,3795702749,0), (4252500,58572367874,1), (4519271,103350082027,0), (4575971,8869525402,1), (4592700,82835857124,0), 
  (4859471,115481826652,0), (4876200,64454425874,1), (5103000,3428074124,0), (5273100,15559818749,0), (5369771,75777935152,0), (5386500,100849659749,1), 
  (5426471,97100395402,0), (5726700,9310132124,0), (5783400,51955052624,0), (6106871,5560867777,1), (6293700,88350286499,0), (6447071,17692612402,0), 
  (6560471,60337532902,0), (7070771,20633641402,1), (7087500,106364089124,1), (7144200,33205992749,0), (7297571,105923482402,1), (7410971,32765386027,0), 
  (7484400,57469481999,1), (7654500,69601226624,1), (7807871,66219590902,1), (7824600,81732971249,1), (7921271,108864511402,0), (7938000,51219795374,1), 
  (7977971,14383954777,1), (7994700,93864715874,0), (8488271,90483080152,0), (8658371,38647444027,0), (8771771,81292364527,1), (9128700,20338990874,1), 
  (9185400,62983911374,0), (9508871,11075297152,1), (9695700,99379145249,1), (9962471,65851962277,0), (9979200,80997713999,1), (10035900,7839617624,1), 
  (10189271,35338786402,0), (10206000,19971362249,0), (10376100,32103106874,0), (10472771,26148070777,0), (10529471,47470531027,0), (10546200,44234851499,0), 
  (10812971,38279815402,0), (10829700,25853420249,0), (11039771,7766639527,1), (11056500,80630085374,0), (11226600,92761829999,0), (11323271,114378940777,0), 
  (11379971,19898384152,1), (11396700,104893574624,0), (11663471,10707668527,1), (11680200,86512143374,0), (11736900,13354046999,1), (11890271,95997509527,1), 
  (11907000,25485791624,1), (12060371,44161873402,0), (12077100,37617536249,0), (12173771,86806793902,0), (12190500,7104360374,0), (12247200,49749280874,1), 
  (12530700,31367849624,0), (12740771,68425362652,1), (12757500,86144514749,1), (13024271,59234647027,0), (13041000,67763083499,1), (13080971,80557107277,1), 
  (13381200,92026572749,1), (13591271,40853215777,1), (13608000,31000220999,0), (13761371,104820596527,1), (13874771,31662500152,1), (13891500,12618789749,0), 
  (13931471,52984960402,0), (13948200,55263710249,1), (14231700,36882278999,1), (14798700,119416499,1), (15082200,97541002124,1), (15309000,36514650374,1), 
  (15479100,48646394999,0), (15632471,113643683527,1), (15915971,104452967902,1), (16142771,73939792027,1), (16159500,97173373499,1), (16312871,22104155902,0), 
  (16329600,109305118124,1), (16426271,64749076402,0), (16653071,34235900527,0), (16783200,103055431499,1), (17010000,42029079749,1), (17180100,54160824374,0), 
  (17293500,23647648499,1), (17333471,58499389777,0), (17350200,66292568999,0), (17503571,6663753652,1), (17843771,18795498277,0), (17860500,102687802874,1)
])
private lemma orb8_ok : OrbitValid orb8 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (293961504375, 135586473101, [
  (1530900,152384273351,0), (2041200,255970708226,0), (2381400,227041163351,0), (2551500,65595638726,0), (3061800,169182073601,0), (4932900,157050328976,0), 
  (6633900,12402604601,0), (7654500,219575474351,0), (9185400,236373274601,0), (9695700,45998205101,0), (10035900,17068660226,1), (10206000,149584639976,1), 
  (10529471,170250097648,1), (13267800,183180240476,0), (13608000,154250695601,1), (15138900,171048495851,0), (15309000,9602971226,0), (15819300,113189406101,0), 
  (16159500,84259861226,1), (16482971,137587708273,1), (16839900,26400771476,0), (17350200,129987206351,1), (19391400,250371441476,0), (21262500,238239696851,0), 
  (21942900,180380607101,0), (22453200,283967041976,1), (22793400,255037497101,0), (22963500,93591972476,0), (23814000,168248862476,1), (25004700,213976207601,0), 
  (25344900,185046662726,0), (25515000,23601138101,0), (26365500,98258028101,0), (27556200,143985373226,0), (28389971,72262929523,0), (28917000,28267193726,0), 
  (29597400,264369608351,0), (30447900,45064993976,0), (31468500,252237863726,0), (32148900,194378773976,1), (32659200,4003704476,1), (33169500,107590139351,0), 
  (33679800,211176574226,0), (34343471,39600540148,1), (35210700,227974374476,0), (35550900,199044829601,0), (35721000,37599304976,1), (36231300,141185739851,1), 
  (37762200,157983540101,1), (38102400,129053995226,0), (38272500,261569974976,1), (39803400,278367775226,1), (40313700,87992705726,1), (40653900,59063160851,0), 
  (41674500,266236030601,1), (42354900,208376940851,1), (43375500,121588306226,0), (45416700,241972541351,1), (45756900,213042996476,1), (45927000,51597471851,1), 
  (46250471,268237265773,0), (46777500,126254361851,1), (47457900,68395272101,0), (48308400,143052162101,0), (50859900,73061327726,0), (51030000,205577307476,0), 
  (52203971,235574876398,1), (53411400,3070493351,1), (53581500,135586473101,1)
])
private lemma orb9_ok : OrbitValid orb9 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (881884513125, 398202654946, [
  (1344071,851407767083,0), (3895571,151499423333,1), (5936771,120703456208,1), (10529471,271883658458,1), (18183971,817812166583,1), (20735471,117903822833,1), 
  (21245771,330675959333,0), (22963500,146235651196,0), (25838471,481856161583,1), (26859071,25515921458,0), (28389971,663832330958,1), (33492971,145900156583,1), 
  (34513571,571444429583,1), (36044471,327876325958,0), (36554771,540648462458,0), (39616571,53512255208,1), (45927000,776153160571,1), (47271071,599440763333,1), 
  (49822571,781416932708,0), (54925571,263484758333,1), (56456471,19916654708,0), (57477071,445460927708,0), (59518271,414664960583,0), (65131571,109504922708,0), 
  (67172771,78708955583,0), (68890500,524186156821,1), (70234571,473457261458,1), (71765471,229889157833,0), (76358171,381069360083,1), (77889071,137501256458,0), 
  (79419971,775817665958,1), (88095071,865405933958,0), (89625971,621837830333,1), (90136271,834609966833,1), (91667171,591041863208,0), (91854000,272219153071,1), 
  (93198071,347473759583,1), (95749571,529449928958,0), (102383471,649834164083,0), (103404071,193493923958,1), (104934971,831810333458,0), (105445271,162697956833,0), 
  (110037971,313878159083,0), (113099771,708626464958,1), (114630671,465058361333,1), (114817500,20252149321,0), (116161571,221490257708,0), (117692471,859806667208,1), 
  (118713071,403466427083,0), (120243971,159898323458,1), (120754271,372670459958,0), (125346971,523850662208,1), (126367571,67510422083,0), (129939671,675030864458,0), 
  (131470571,431462760833,1), (133001471,187894657208,1), (134022071,613438930208,1), (135552971,369870826583,0), (136063271,582642963083,0), (137781000,650169658696,0), 
  (139125071,95506755833,1), (141676571,277482925208,0), (149331071,823411433333,1), (150861971,579843329708,1), (152903171,549047362583,0), (154434071,305479258958,0), 
  (155964971,61911155333,0), (158516471,243887324708,1), (159026771,456659461208,0), (160744500,398202654946,0)
])
private lemma orb10_ok : OrbitValid orb10 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1273833185625, 1069583779879, [
  (323471,254615366267,1), (510300,1105979013754,1), (1530900,1178769481504,0), (2041200,1215164715379,1), (2874971,982520043767,0), (4082400,86912465254,1), 
  (5103000,159702933004,0), (5426471,436591535642,1), (5613300,196098166879,1), (6633900,268888634629,0), (7144200,305283868504,0), (7654500,341679102379,0), 
  (7977971,1164496213142,0), (8164800,378074336254,0), (9185400,450864804004,1), (9695700,487260037879,1), (10206000,523655271754,1), (10529471,618567705017,1), 
  (11736900,632840973379,0), (12247200,669236207254,1), (12757500,705631441129,0), (13080971,72639196892,0), (14288400,814817142754,1), (14798700,851212376629,0), 
  (15309000,887607610504,0), (15632471,800543874392,1), (15819300,924002844379,0), (16839900,996793312129,1), (17350200,1033188546004,1), (17860500,1069583779879,1)
])
private lemma orb11_ok : OrbitValid orb11 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1273833185625, 448159037338, [
  (226800,55899294463,0), (323471,955738856624,1), (510300,520949505088,1), (663671,980002345874,1), (850500,569476483588,0), (1360800,642266951338,1), 
  (1530900,666530440588,1), (1570871,195482860124,0), (1854371,1064924558249,1), (1871100,715057419088,1), (1927800,298534186963,1), (2024471,1077056302874,0), 
  (2268000,347061165463,0), (2364671,1101319792124,1), (2381400,787847886838,1), (2421371,256141583249,0), (2551500,812111376088,1), (2591471,268273327874,1), 
  (2704871,1125583281374,1), (2721600,836374865338,1), (2778300,419851633213,0), (2874971,1137715025999,1), (3061800,884901843838,1), (3215171,1161978515249,0), 
  (3231900,909165333088,1), (3402000,933428822338,0), (3628800,541169079463,0), (3969000,589696057963,0), (4122371,377459029499,0), (4405871,1246900727624,0), 
  (4479300,662486525713,1), (4932900,1151800225588,0), (4972871,438117752624,1), (5086271,21594520499,0), (5103000,1176063714838,0), (5256371,33726265124,1), 
  (5329800,783803971963,0), (5613300,1248854182588,0), (5766671,70121498999,0), (5823371,498776475749,1), (5953500,23547975463,1), (5993471,510908220374,0), 
  (6106871,94384988249,1), (6123600,47811464713,1), (6180300,905121418213,0), (6276971,106516732874,1), (6617171,130780222124,0), (6673871,559435198874,0), 
  (6804000,144865421713,0), (6957371,155043711374,1), (7127471,167175455999,1), (7314300,217655889463,0), (7371000,1074965842963,0), (7484400,241919378713,0), 
  (7524371,620093921999,0), (7694471,632225666624,1), (7881300,1147756310713,0), (7977971,227834179124,1), (8164800,338973335713,0), (8221500,1196283289213,0), 
  (8318171,252097668374,1), (8374871,680752645124,1), (8488271,264229412999,1), (8731800,1269073756963,1), (9072000,43767549838,1), (9168671,312756391499,1), 
  (9225371,741411368249,0), (9355500,508817760463,0), (9508871,337019880749,1), (9582300,116558017588,0), (9922500,165084996088,0), (10019171,373415114624,1), 
  (10035900,605871717463,1), (10206000,630135206713,0), (10245971,814201835999,0), (10359371,397678603874,1), (10529471,409810348499,0), (10716300,702925674463,1), 
  (10773000,286402442338,0), (11209871,458337326999,1), (11283300,359192910088,1), (11566800,824243120713,1), (12060371,518996050124,0), (12230471,531127794749,0), 
  (12474000,529037334838,1), (12627371,984046260749,1), (12757500,994087545463,1), (12797471,996178005374,1), (12927600,1018351034713,0), (12984300,601827802588,0), 
  (13080971,591786517874,1), (13324500,650354781088,0), (13421171,616050007124,1), (13437900,1091141502463,1), (13477871,1044704983874,1), (13591271,628181751749,0), 
  (13647971,1056836728499,1), (13778100,1139668480963,0), (13834800,723145248838,1), (13931471,652445240999,0), (14118300,1188195459463,1), (14271671,676708730249,0), 
  (14441771,688840474874,1), (14458500,1236722437963,0), (14498471,1117495451624,0), (14611871,700972219499,0), (14781971,713103964124,0), (14968800,35679720088,1), 
  (15138900,59943209338,1), (15178871,1166022430124,0), (15309000,84206698588,0), (15632471,773762687249,1), (15819300,156997166338,0), (15972671,798026176499,1), 
  (15989400,181260655588,1), (16199471,1238812897874,1), (16386300,1087097587588,1), (16482971,834421410374,0), (16839900,302578101838,1), (16879871,13506690749,0), 
  (17010000,326841591088,1), (17049971,25638435374,1), (17690400,423895548088,0), (17730371,74165413874,1), (17843771,931475367374,1), (17860500,448159037338,1)
])
private lemma orb12_ok : OrbitValid orb12 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (3821499556875, 3783009202298, [
  (153371,3167481289954,1), (510300,1854061806923,0), (850500,1841930062298,0), (1530900,1817666573048,0), (1854371,1226402149954,1), (2364671,2172678230704,0), 
  (2704871,255862579954,0), (2874971,3118954311454,1), (3061800,3673823500673,0), (3725471,2148414741454,0), (3912300,1732744360673,1), (4082400,3637428266798,1), 
  (4405871,2136282996829,1), (4916171,3082559077579,1), (5256371,1165743426829,1), (5426471,207335601454,1), (6123600,3564637799048,0), (6463800,3552506054423,0), 
  (6633900,1635690403673,0), (7467671,170940367579,1), (7654500,1599295169798,0), (7807871,2075624273704,1), (8488271,2063492529079,0), (8505000,3479715586673,0), 
  (9015300,1550768191298,1), (10019171,1080821214454,0), (10206000,3419056863548,0), (10529471,2027097295204,0), (10716300,1490109468173,1), (11566800,3370529885048,1), 
  (11736900,1453714234298,0), (12060371,1044425980579,1), (12570671,1990702061329,1), (12757500,1417319000423,0), (12910871,73886410579,0), (13267800,3309871161923,1), 
  (13608000,3297739417298,1), (13931471,1966438572079,0), (14118300,1368792021923,1), (14288400,3273475928048,0), (15632471,25359432079,0), (15819300,1308133298798,0), 
  (16329600,3200685460298,0), (16482971,2876319418954,0), (16669800,3188553715673,0), (17163371,2864187674329,1), (18183971,935240278954,0), (18370800,3127894992548,0), 
  (18694271,1881516359704,1), (19221300,1186815852548,0), (20225171,898845045079,1), (20565371,2803528951204,0), (20735471,1845121125829,1), (21585971,874581555829,1), 
  (21942900,1089761895548,0), (22266371,862449811204,1), (22963500,1053366661673,1), (23473800,2945918823173,1), (23814000,2933787078548,0), (24137471,1784462402704,1), 
  (24324300,1004839683173,1), (24494400,2909523589298,1), (25328171,2718606738829,0), (25515000,2873128355423,0), (25838471,3664882819579,0), (26025300,944180960048,1), 
  (26688971,2694343249579,0), (26875800,2824601376923,1), (27369371,2682211504954,0), (27879671,3628487585704,0), (29240471,3604224096454,1), (29597400,2727547419923,0), 
  (30431171,716868875704,0), (30618000,2691152186048,1), (30771371,2621552781829,0), (31638600,2654756952173,0), (31978800,2642625207548,1), (33322871,3531433628704,0), 
  (33492971,2573025803329,1), (34020000,2569834739798,1), (34530300,640887344423,0), (35023871,1590354488704,1), (35534171,2536630569454,1), (35721000,2509176016673,1), 
  (35874371,619814918704,1), (36044471,3482906650204,0), (36554771,607683174079,0), (36571500,568096876673,0), (37251900,543833387423,0), (37575371,2500235335579,1), 
  (38272500,507438153548,1), (38425871,1529695765579,1), (38595971,571287940204,1), (39633300,458911175048,0), (40824000,2327199847298,0), (40977371,2439576612454,0), 
  (41147471,1481168787079,0), (41334300,398252451923,1), (41674500,386120707298,1), (41844600,2290804613423,1), (42354900,361857218048,0), (42678371,498497472454,1), 
  (43188671,1444773553204,0), (43375500,325461984173,1), (43528871,3349457459329,0), (44226000,2205882401048,0), (44396100,289066750298,0), (44736300,276935005673,0), 
  (44906400,2181618911798,1), (45927000,2145223677923,1), (46080371,437838749329,0), (46250471,3300930480829,1), (46760771,425707004704,0), (46777500,204144537923,0), 
  (47287800,2096696699423,0), (47781371,2318259166204,1), (48478500,143485814798,0), (48988800,2036037976298,1), (49652471,3240271757704,0), (50332871,3228140013079,0), 
  (51183371,2257600443079,0), (51353471,1299192617704,0), (51540300,34300113173,1), (51863771,2245468698454,1), (52203971,328653047704,0), (53581500,3783009202298,1)
])
private lemma orb13_ok : OrbitValid orb13 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (11464498670625, 10427952377569, [
  (1344071,3953243397512,0), (2041200,5478200570569,1), (5936771,9849271285262,0), (10529471,4280800502387,0), (12247200,3658438876819,1), (15309000,7698309836944,0), 
  (19714871,4608357607262,1), (20412000,6788428990069,0), (21432600,4313553086569,1), (22963500,601239231319,1), (24307571,10504385495012,0), (25004700,7115986094944,1), 
  (27556200,928796336194,0), (28900271,4935914712137,0), (33492971,10831942599887,1), (35721000,4058786449444,1), (36741600,1583910545944,1), (38272500,9336095361319,1), 
  (39803400,5623781506069,1), (40313700,4386343554319,0), (42678371,11159499704762,0), (43375500,8426214514444,1), (44396100,5951338610944,0), (47968200,8753771619319,0), 
  (50519700,2566581860569,0), (51863771,22558139012,0), (52050600,10318766675944,1), (53581500,6606452820694,1), (55622700,1656701013694,1), (56456471,5918586026762,0), 
  (58174200,6934009925569,1), (63277200,6024129078694,1), (65641871,6246143131637,0), (67359600,7589124135319,1), (68890500,3876810280069,1), (70234571,677672348762,0), 
  (70421400,164496424819,0), (70931700,10391557143694,1), (73483200,4204367384944,1), (74827271,6573700236512,0), (76545000,8244238345069,1), (81137700,8571795449944,0), 
  (84199500,1147167739444,0), (86240700,7661914603069,0), (88605371,1332786558512,0), (90323100,9226909659694,0), (91854000,5514595804444,1), (93895200,564843997444,0), 
  (96446700,5842152909319,1), (97790771,1660343663387,0), (97977600,2129839054069,0), (101039400,6169710014194,1), (101549700,4932272062444,1), (102383471,7556371551137,0), 
  (104611500,8972143022569,0), (105632100,6497267119069,0), (109204200,9299700127444,1), (111568871,7883928656012,0), (111755700,3112510368694,1), (112266000,1875072416944,1), 
  (113286600,10864695184069,0), (114817500,7152381328819,1), (116161571,2315457873137,1), (116348400,3440067473569,1), (116858700,2202629521819,0), (119410200,7479938433694,0), 
  (119920500,6242500481944,0), (120754271,8211485760887,1), (120941100,3767624578444,1), (124513200,6570057586819,0), (125346971,2643014978012,0), (127575000,10609928546944,0), 
  (130126500,4422738788194,0), (132167700,10937485651819,1), (137781000,8790166853194,0), (142373700,9117723958069,1), (142884000,7880286006319,0), (143717771,3298129187762,1), 
  (145435500,1693096247569,1), (146966400,9445281062944,1), (148310471,9194157075512,0), (150538500,783215400694,1), (157495871,9521714180387,1), (157682700,6388081417444,1), 
  (159213600,2675767562194,0), (160744500,10427952377569,1)
])
private lemma orb14_ok : OrbitValid orb14 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (11464498670625, 7727985963857, [
  (323471,8751732293611,1), (1020600,8128333536482,0), (4916171,6786389664361,0), (6123600,10130071399607,0), (7467671,4420699462486,1), (7654500,4998343423232,0), 
  (8998571,7587084809611,1), (10206000,266963019482,0), (10529471,10753470156736,0), (10716300,6199386141107,1), (12570671,11153817729361,1), (13778100,7400428858982,0), 
  (17860500,9001819149482,1), (18370800,3469743600482,0), (19901700,9802514294732,0), (20225171,4056747123736,0), (22776671,1691056921861,1), (23984100,11403904585232,1), 
  (25838471,8023827616111,1), (26025300,740101059857,0), (27879671,8424175188736,1), (29087100,1941143777732,1), (31638600,8674262044607,0), (31962071,9224870333986,1), 
  (33492971,926757010486,1), (33679800,9474957189857,1), (35210700,4343229213482,1), (36741600,10675999907732,0), (38085671,10425913051861,1), (38272500,5544271931357,0), 
  (43188671,5694532648111,1), (45927000,2814629390732,0), (46947600,3214976963357,1), (47271071,6495227793361,0), (48801971,9661613140486,1), (48988800,4015672108607,0), 
  (50332871,1363499816986,1), (50519700,10348442802857,0), (50843171,10061960713111,1), (54602100,485334422732,1), (54925571,10862655858361,0), (56133000,6818105116982,0), 
  (56643300,1286029567982,0), (58174200,7618800262232,1), (58497671,2964890107486,0), (59705100,2487072285857,1), (61049171,599199905611,1), (61559471,9297660801736,1), 
  (62256600,9220190552732,1), (62580071,3765585252736,1), (63787500,4088462576357,1), (64110971,6931970599861,0), (66152171,7332318172486,0), (68703671,4966627970611,1), 
  (68890500,6090200439482,0), (69213971,2200590196111,1), (71442000,1358820035732,0), (73483200,2159515180982,1), (73806671,235247566861,1), (76868471,6568018261111,1), 
  (77889071,1035942712111,1), (79419971,4202328059236,1), (79606800,4561600616732,1), (80950871,7368713406361,1), (81461171,4602675631861,1), (84012671,2236985429986,0), 
  (84522971,10935446326111,1), (87074471,8569756124236,1), (89115671,8970103696861,1), (91667171,6604413494986,1), (91854000,9365771488232,1), (92874600,9766119060857,1), 
  (94728971,1472685518611,1), (99508500,6636128947607,1), (99831971,8205803785486,0), (100529100,7036476520232,0), (100852571,2673728236486,0), (102060000,1904748543857,1), 
  (102383471,5840113583611,0), (102570300,7837171665482,0), (105632100,9038214383357,0), (106976171,3874770954361,0), (107163000,3906486406982,1), (107486471,1108733179861,0), 
  (108183600,4306833979607,0), (108507071,7041156301486,0), (111568871,1909428325111,0), (114817500,1176843866357,1), (115838100,1577191438982,1), (116161571,11408584366486,1), 
  (119733671,3510818615611,0), (120941100,3578929302107,1), (122285171,1145128413736,1), (122472000,9911699996357,0), (123492600,10312047568982,0), (123816071,4311513760861,1), 
  (125346971,7477899107986,1), (125533800,11112742714232,0), (126877871,10644284455111,0), (128595600,849286761482,0), (129939671,5512556478736,0), (131147100,7582405028357,1), 
  (131470571,8678941825861,0), (132678000,2450677051982,1), (133188300,8383100173607,0), (136250100,9584142891482,0), (137781000,4452414915107,0), (138104471,7113946769236,1), 
  (138801600,4852762487732,0), (140332500,11185533181982,0), (140655971,4748256567361,1), (140842800,5653457632982,0), (142697171,5148604139986,0), (145435500,1722772374482,0), 
  (146456100,2123119947107,0), (148310471,9115684632361,0), (151559100,4124857810232,0), (152903171,7150342003111,1), (153090000,10457628504482,1), (153413471,4384304228611,0), 
  (155641500,5726248100732,0), (155964971,2018614026736,0), (157495871,5184999373861,0), (158006171,2418961599361,0), (159213600,1395215269607,0), (160744500,7727985963857,0)
])
private lemma orb15_ok : OrbitValid orb15 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (11464498670625, 6851496299624, [
  (6633900,10054276880624,1), (10529471,7009266769402,0), (12247200,11000552961374,0), (12757500,664306540874,0), (21942900,9508348372499,0), (22963500,300354202124,1), 
  (26025300,7069867702874,0), (32148900,9144396033749,0), (33492971,3733695720652,0), (33679800,1064654113499,1), (35210700,4449410863874,1), (35721000,5577663113999,1), 
  (41334300,6523939194749,1), (44906400,2957206274999,1), (45927000,5213710775249,1), (47457900,8598467525624,0), (50519700,3903482355749,0), (52560900,8416491356249,1), 
  (53581500,10672995856499,0), (55112400,2593253936249,0), (56456471,458124671902,1), (58684500,10491019687124,0), (60215400,2411277766874,1), (61236000,4667782267124,0), 
  (62766900,8052539017499,1), (67869900,7870562848124,0), (68890500,10127067348374,1), (73483200,8816838928874,0), (75524400,1865349258749,1), (76545000,4121853758999,0), 
  (78075900,7506610509374,1), (79419971,8647052293777,1), (81137700,2811625339499,0), (84199500,9581138840249,0), (88792200,8270910420749,1), (90833400,1319420750624,1), 
  (96957000,3393949081499,1), (98487900,6778705831874,1), (99508500,9035210332124,0), (101039400,955468411874,0), (102383471,5371481245027,0), (104101200,7724981912624,1), 
  (104611500,8853234162749,0), (106142400,773492242499,1), (108693900,6414753493124,0), (112266000,2848020573374,1), (114817500,8489281823999,1), (116348400,409539903749,1), 
  (121451400,227563734374,1), (124002900,5868824984999,1), (125346971,2095910196277,1), (125533800,9253581735374,1), (127064700,1173839815124,0), (129105900,5686848815624,0), 
  (130126500,7943353315874,0), (131657400,11328110066249,1), (133188300,3248368145999,1), (134719200,6633124896374,0), (135229500,7761377146499,0), (136760400,11146133896874,0), 
  (137781000,1938139726499,1), (142884000,1756163557124,0), (144414900,5140920307499,1), (146966400,10782181558124,1), (148310471,10284837818152,1), (150028200,6087196388249,1), 
  (153090000,1392211218374,1), (157682700,81982798874,0), (158193000,1210235048999,0), (160744500,6851496299624,0)
])
private lemma orb16_ok : OrbitValid orb16 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (64965492466875, 36253357880708, [
  (323471,32646281021884,1), (340200,9854681576708,0), (1344071,58013759032759,0), (1684271,44814420880759,1), (3725471,30583884435634,1), (5103000,30066168121958,0), 
  (5426471,29552686142509,1), (5443200,3667491817958,1), (8488271,40689627708259,0), (10529471,26459091263134,1), (10546200,62445794526083,0), (12247200,60383397939833,0), 
  (13591271,37596032828884,1), (13608000,19754185190708,1), (14611871,62963510839759,1), (15309000,17691788604458,0), (15649200,56258604767333,0), (16329600,3461252159333,1), 
  (16653071,48732974394634,1), (16993271,35533636242634,1), (19034471,21303099797509,0), (20412000,11504598845708,1), (20735471,20271901504384,0), (22096271,32440041363259,0), 
  (22453200,48009018422333,1), (23797271,31408843070134,0), (23814000,7379805673208,0), (24137471,18209504918134,1), (24817871,56776321081009,0), (25855200,43884225249833,1), 
  (26535600,56052365108708,0), (26859071,42545784635884,1), (27199271,29346446483884,1), (27556200,41821828663583,1), (28900271,28315248190759,0), (30618000,64095711795083,1), 
  (30958200,37697035491083,1), (31638600,49865175349958,1), (34003271,25221653311384,0), (34343471,12022315159384,0), (34700400,7173566014583,1), (35023871,50589131322259,0), 
  (35721000,57908522036333,1), (36044471,10991116866259,0), (36061200,31509845732333,0), (36741600,43677985591208,0), (37405271,23159256725134,0), (39803400,986376255833,1), 
  (40126871,47495536442884,0), (40824000,51721332277583,1), (41147471,7897521986884,0), (41844600,37490795832458,1), (42168071,33264999997759,1), (42508271,20065661845759,0), 
  (42865200,23260259387333,1), (44226000,47596539105083,1), (44549471,5835125400634,1), (46250471,4803927107509,0), (46267200,19135466214833,1), (47968200,17073069628583,1), 
  (49329000,41409349346333,0), (51353471,1710332228134,0), (52050600,25116416314958,0), (52374071,27077810239009,1), (54432000,35222159587583,1), (54755471,64613428108759,1), 
  (55435871,38214751804759,1), (56133000,33159763001333,0), (56456471,63582229815634,0), (56473200,6761086697333,1), (57153600,18929226556208,0), (57817271,10784877207634,1), 
  (59518271,9753678914509,1), (59535000,29034969828833,0), (61236000,26972573242583,1), (61576200,573896938583,0), (62256600,12742036797458,1), (63277200,63476992819208,0), 
  (64621271,6660084035134,0), (64638000,22847780070083,0), (64961471,58426238350009,1), (65641871,32027562046009,0), (68023271,4597687448884,0), (68380200,57289803060458,1), 
  (70744871,28933967166634,1), (71765471,54301445177509,1), (72462600,367657279958,0), (73126271,1504092569509,1), (73483200,51102613301708,0), (74827271,472894276384,1), 
  (74844000,10473400552583,1), (75524400,22641540411458,0), (75847871,25840372287259,1), (76545000,8411003966333,1), (76868471,51207850298134,1), (76885200,46977820129208,0), 
  (78229271,63375990157009,0), (79930271,62344791863884,1), (79947000,4286210793833,1), (80627400,16454350652708,1), (83332271,60282395277634,1), (86053871,19653182528509,0), 
  (86751000,61002116915708,1), (87074471,45020660539384,1), (87091200,34603440611708,1), (87771600,46771580470583,1), (88435271,57188800398259,1), (88792200,32541044025458,0), 
  (90136271,56157602105134,1), (91854000,54814927156958,0), (93895200,26353854266708,1), (97297200,22229061094208,1), (98641271,51001610639509,0), (100682471,36771074194384,1), 
  (101039400,56671084084583,1), (101362871,10372397890384,0), (102060000,42440547639458,0), (102383471,35739875901259,0), (102400200,16041871335458,1), (103080600,28210011194333,0), 
  (103744271,47908015760134,1), (104101200,13979474749208,1), (105445271,46876817467009,1), (105785471,33677479315009,0), (106465871,7278803011009,1), (107163000,36253357880708,0)
])
private lemma orb17_ok : OrbitValid orb17 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (194896477400625, 193905082449992, [
  (323471,81613182489841,1), (1020600,164825290583867,1), (6123600,19426331253242,0), (7467671,77282149658716,0), (10529471,131110700559841,0), (12570671,102030908693716,1), 
  (16329600,118421367393242,1), (18370800,60261783660992,0), (22776671,151528426763716,1), (25515000,51599717998742,1), (25838471,10460500264216,0), (30941471,35209259299216,0), 
  (31638600,72017444202617,1), (31962071,118117602066466,1), (33679800,13857860470367,1), (36741600,121514962272617,0), (38085671,30878226468091,1), (45927000,54693312878117,1), 
  (46250471,109455536404216,1), (47271071,192363879171466,0), (48988800,162350414680367,1), (50332871,51295952671966,1), (58174200,95528765285867,0), (58497671,129873262608091,0), 
  (62580071,71713678875841,0), (68703671,179370780678091,0), (71442000,107284425827492,1), (73483200,49124842095242,0), (73806671,9223062312466,1), (77565600,127702152031367,1), 
  (77889071,145959955980841,0), (79606800,69542568299117,0), (80950871,4892029481341,1), (84012671,58720580382466,1), (87074471,112549131283591,1), (91854000,110378020706867,1), 
  (102383471,186795408388591,0), (104424671,157715616522466,0), (107163000,63974097516242,0), (108183600,34894305650117,1), (108507071,99556032790216,1), (111568871,153384583691341,0), 
  (117369000,162969133656242,1), (119733671,37065416226841,0), (122472000,17570174325617,1), (122795471,90893967127966,1), (123816071,173802309895216,1), (125533800,125227276127867,0), 
  (126877871,32734383395716,0), (128595600,37987900529492,1), (129939671,86562934296841,0), (135042671,111311693331841,0), (137781000,166062728535617,0), (138104471,165140244232966,0), 
  (140842800,78823352937242,1), (148310471,19741284902341,1), (153090000,119658805344992,0), (153413471,44490043937341,0), (154110600,90579013478867,1), (157495871,181226937605716,1), 
  (159213600,140076531548867,0), (168399000,73254882154367,1), (169419600,44175090288242,0), (169743071,6748186408966,0), (171460800,180911983956617,0), (174522600,93672608358242,0), 
  (180646200,114090334562117,0), (184728600,192667644498242,0), (186769800,134508060765992,0), (189831600,47268685167617,0), (193914000,125845995103742,1), (194237471,47583638816716,1), 
  (195955200,67686411371492,0), (196278671,18503846950591,1), (199017000,175343513173742,1), (200037600,146263721307617,0), (209223000,79442071913117,0), (209546471,121829915921716,0), 
  (211264200,21282488180867,1), (211587671,92750124055591,1), (214649471,146578674956716,1), (215346600,99859798116992,0), (215670071,34590540323341,0), (217387800,41700214384742,1), 
  (220449600,149357316186992,1), (221793671,142247642125591,0), (224532000,33038148722492,0), (224855471,1179715626091,0), (226896671,166996401160591,1), (229635000,82535666792492,0), 
  (240164471,75425992731091,0), (242205671,46346200864966,0), (245964600,7051951735742,1), (252411671,95843718934966,0), (255473471,149672269836091,1), (257514671,120592477969966,1), 
  (260253000,184624297811867,0), (261273600,155544505945742,0), (261597071,62432894237716,0), (263314800,97384922213492,1), (266376600,10145546615117,1), (267720671,170089996039966,0), 
  (270459000,88722856551242,1), (272823671,194838755074966,0), (275562000,138220374621242,0), (275885471,53770828575466,1), (276582600,109140582755117,0), (276906071,136679171342716,0), 
  (281685600,158638100825117,1), (283029671,49439795744341,0), (285768000,42318933360617,0), (286091471,103268346645466,0), (288132671,74188554779341,0), (291194471,128017105680466,1), 
  (292215071,16028971047091,1), (293932800,4577075832242,0), (296994600,112234177634492,0), (301400471,177514623750466,0), (303441671,148434831884341,1), (306180000,45412528239992,0), 
  (307200600,16332736373867,1), (312303600,65830254443867,0), (313647671,3035872553716,0), (316386000,144407564379992,0), (316709471,56864423454841,0), (321489000,193905082449992,0)
])
private lemma orb18_ok : OrbitValid orb18 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (194896477400625, 1, [
  (1344071,192541493946848,1), (10529471,8781958111973,1), (11550071,161605545153098,0), (16653071,146137570756223,1), (20735471,172742486718848,0), (28900271,31055841243473,1), 
  (44209271,179548395453473,1), (47271071,53329724374973,1), (56456471,64466665940723,1), (57477071,22393775581223,0), (59518271,133144472262848,1), (68703671,144281413828598,0), 
  (72786071,170886329791223,0), (84012671,97877490637973,0), (88095071,124482406600598,0), (90136271,40336625881598,0), (97280471,135619348166348,0), (102383471,120151373769473,0), 
  (103404071,78078483409973,0), (112589471,89215424975723,0), (117692471,73747450578848,1), (118713071,31674560219348,0), (127898471,42811501785098,1), (133001471,27343527388223,1), 
  (136063271,96021333710348,0), (139125071,164699140032473,1), (148310471,175836081598223,0), (149331071,133763191238723,1), (151372271,49617410519723,0), (163619471,129432158407598,1), 
  (164640071,87359268048098,0), (169743071,71891293651223,0), (173825471,98496209613848,0), (178928471,83028235216973,0), (179949071,40955344857473,0), (181990271,151706041539098,1), 
  (185052071,25487370460598,0), (189134471,52092286423223,0), (191175671,162842983104848,1), (197299271,105302118348473,1), (200361071,173979924670598,0), (206484671,116439059914223,1), 
  (209546471,185116866236348,0), (210567071,143043975876848,1), (219752471,154180917442598,0), (221793671,70035136723598,0), (225876071,96640052686223,1), (227917271,12494271967223,1), 
  (230979071,81172078289348,1), (240164471,92309019855098,0), (241185071,50236129495598,0), (250370471,61373071061348,1), (256494071,3832206304973,0), (270782471,194397650874473,0), 
  (273844271,68178979795973,1), (276906071,136856786118098,0), (286091471,147993727683848,1), (292215071,90452862927473,0), (296297471,117057778890098,0), (302421071,59516914133723,0), 
  (304462271,170267610815348,1), (307524071,44048939736848,0), (316709471,55185881302598,1), (321489000,1,1)
])
private lemma orb19_ok : OrbitValid orb19 := checkOrbit_sound (by decide +kernel)

private def orbitTable : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19]

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  valid_cons orb0_ok (valid_cons orb1_ok (valid_cons orb2_ok (valid_cons orb3_ok (valid_cons orb4_ok (valid_cons orb5_ok (valid_cons orb6_ok (valid_cons orb7_ok (valid_cons orb8_ok (valid_cons orb9_ok (valid_cons orb10_ok (valid_cons orb11_ok (valid_cons orb12_ok (valid_cons orb13_ok (valid_cons orb14_ok (valid_cons orb15_ok (valid_cons orb16_ok (valid_cons orb17_ok (valid_cons orb18_ok (valid_cons orb19_ok (fun _ h => nomatch h))))))))))))))))))))

set_option maxRecDepth 4096 in
private def list21 : List ℕ := [3249, 5139, 6399, 8919, 14589, 17739, 18369, 25929, 27189, 27819, 31599, 34749, 36639, 41049, 42939, 46089, 46719, 50499, 52389, 53649, 55539, 56169, 61839, 63729, 64989, 71289, 74439, 84519, 88299, 90189, 91449, 93339, 93969, 97749, 99639, 102789, 112869, 116649, 120429, 121689, 129249, 131139, 135549, 138699, 141219, 144999, 150039, 154449, 156339, 157599, 158229, 160119, 163899, 167049, 167679, 168939, 169569, 173349, 176499, 178389, 182799, 184689, 194139]
set_option maxRecDepth 4096 in
private def list22a : List ℕ := [7029, 8289, 12699, 15849, 16479, 33489, 37269, 44199, 59949, 63099, 65619, 69399, 73179, 78849, 80739, 83889, 100899, 101529, 103419, 107199, 109089, 110349, 112239, 118539, 119799, 122319, 126099, 129879, 131769, 137439, 140589, 146889, 148149, 148779, 186579, 192249, 195399, 197289, 197919, 206739, 211149, 223749, 235719, 242649, 243279, 252729, 258399, 261549, 264069, 267849, 281079, 282339, 290529, 301869, 320769, 324549, 335889, 339039, 349119, 375579, 384399, 386919, 393849, 396369, 405189, 412749, 413379, 419049, 420939, 422199, 441099, 441729, 456849, 459999, 466299, 469449, 471969, 475749, 477639, 478899, 480789, 497799, 505989, 509139, 515439, 519219, 522999, 526779, 528669, 534339, 536229, 537489, 547569, 562689, 572139, 575919, 582849, 585369, 592929, 594189, 594819, 602379, 608049, 611829, 617499, 649629, 658449, 660969, 664749, 667899, 668529, 670419, 674199, 687429, 696249, 696879, 707589, 713889, 717669, 725229, 735939, 742239, 743499, 746019, 761139, 770589, 774369, 781929, 783189, 783819, 787599, 790749, 791379, 802089, 809649, 810279, 815949, 817839, 819099, 829179, 837999, 848079, 859419, 863199, 866349, 872649, 875799, 877689, 885879, 900999, 916119, 925569, 940689, 944469, 953289, 959589, 982269, 989829, 991719, 1004949, 1016289, 1027629, 1029519, 1036449, 1046529, 1052199, 1067319, 1072989]
set_option maxRecDepth 4096 in
private def list22b : List ℕ := [1074249, 1076139, 1084329, 1093779, 1095669, 1102599, 1103229, 1104489, 1114569, 1129689, 1139139, 1142919, 1151739, 1178829, 1180719, 1184499, 1189539, 1190169, 1197729, 1203399, 1224189, 1235529, 1244979, 1250649, 1253799, 1256319, 1260099, 1263249, 1271439, 1272699, 1273329, 1274589, 1292229, 1301049, 1301679, 1316799, 1331289, 1337589, 1338849, 1341369, 1367829, 1369719, 1376649, 1377279, 1378539, 1379169, 1382949, 1386099, 1386729, 1387989, 1396179, 1405629, 1414449, 1422639, 1424529, 1433349, 1433979, 1443429, 1458549, 1462329, 1464219, 1471779, 1473039, 1492569, 1501389, 1508949, 1511469, 1517139, 1520919, 1526589, 1536039, 1539819, 1564389, 1568169, 1585179, 1594629, 1595889, 1600299, 1604079, 1621089, 1624869, 1631799, 1632429, 1641879, 1647549, 1653219, 1656999, 1660149, 1660779, 1662669, 1668339, 1669599, 1679679, 1691019, 1696689, 1697949, 1698579, 1706139, 1709919, 1713699, 1717479, 1725039, 1734489, 1735749, 1738269, 1773549, 1774179, 1776069, 1793079, 1794339, 1798749, 1801899, 1811349, 1821429, 1823319, 1830249, 1845999, 1851669, 1864899, 1866789, 1868049, 1868679, 1878129, 1893249, 1896399, 1904589, 1905849, 1912149, 1917819, 1925379, 1926639, 1934199, 1945539, 1961289, 1965069, 1973889, 1978299, 1981449, 1982079, 1992789, 2000349, 2008539, 2029329, 2038779, 2044449, 2047599, 2057049, 2057679, 2063349, 2065239, 2066499, 2085399, 2093589, 2094849, 2103039, 2104299, 2106819, 2112489, 2116269, 2121939, 2123829, 2125089, 2132649, 2133279, 2135169, 2159739, 2171079, 2180529, 2182419]
private def list22 : List ℕ := list22a ++ list22b
set_option maxRecDepth 4096 in
private def list23 : List ℕ := [22149, 35379, 72549, 75069, 92079, 110979, 127989, 139329, 150669, 159489, 165789, 177129, 185949, 187839, 188469, 214299, 277299, 305649, 307539, 326439, 328329, 337779, 346599, 347229, 357939, 373689, 385029, 390699, 432279, 434169, 470079, 479529, 504099, 507249, 507879, 524889, 543789, 545679, 584739, 589149, 592299, 603639, 611199, 620649, 628839, 632619, 640179, 655299, 676089, 677349, 702549, 706329, 721449, 727119, 734679, 754839, 781299, 827289, 853749, 876429, 894699, 897219, 904149, 906039, 931239, 934389, 969039, 980379, 989199, 991089, 999279, 1000539, 1008729, 1014399, 1055349, 1057869, 1065429, 1071099, 1099449, 1112049, 1124019, 1140399, 1141029, 1167489, 1171269, 1178199, 1187649, 1198989, 1206549, 1214739, 1215999, 1226079, 1227969, 1234899, 1265769, 1269549, 1291599, 1297899, 1309239, 1310499, 1320579, 1322469, 1328139, 1350189, 1365939, 1401849, 1413189, 1426419, 1452249, 1454769, 1461699, 1469889, 1500129, 1528479, 1537299, 1537929, 1548639, 1566279, 1576989, 1581399, 1586439, 1603449, 1622979, 1688499, 1689129, 1699839, 1707399, 1747089, 1753389, 1764729, 1766619, 1775439, 1779849, 1782999, 1784889, 1785519, 1802529, 1810089, 1819539, 1830879, 1840329, 1855449, 1859229, 1889469, 1897029, 1908369, 1914039, 1923489, 1934829, 1951839, 1971999, 1983339, 1983969, 2006649, 2019879, 2050119, 2053899, 2059569, 2087919, 2131389, 2172339, 2179899]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [24039, 25299, 44829, 54279, 81999, 82629, 175239, 179019, 196029, 205479, 214929, 220599, 222489, 231939, 233829, 270999, 271629, 273519, 279189, 280449, 299349, 299979, 308799, 309429, 310689, 316989, 318249, 330219, 345339, 364239, 377469, 386289, 394479, 395739, 403929, 409599, 430389, 451179, 462519, 488979, 498429, 500319, 516699, 545049, 556389, 574029, 583479, 619389, 630729, 639549, 677979, 679239, 698769, 704439, 705699, 715149, 723339, 732789, 744129, 772479, 792639, 793269, 800829, 806499, 831069, 838629, 856899, 866979, 868869, 874539, 895329, 902889, 904779, 912339, 913599, 919899, 921789, 923679, 933129, 941949, 942579, 970929, 972819, 979749, 981639, 986049, 1008099, 1017549, 1025739, 1037079, 1061649, 1064799, 1074879, 1093149, 1101339, 1110789, 1118349, 1120239, 1122129, 1131579, 1132839, 1158039, 1169379, 1180089, 1188279, 1207179, 1212849, 1263879, 1282779, 1294119, 1299789, 1302939, 1313019, 1318689, 1330029, 1339479, 1356489, 1388619, 1397439, 1404999, 1411299, 1449099, 1467999, 1471149, 1481229, 1490049, 1490679, 1496349, 1498239, 1499499, 1507689, 1515249, 1519029, 1529739, 1554939, 1575099, 1575729, 1577619, 1584549, 1587069, 1609749, 1611639, 1612899, 1650699, 1666449, 1670229, 1671489, 1694799, 1715589, 1719369, 1726929, 1728189, 1736379, 1762839, 1783629, 1808199, 1849149, 1858599, 1861119, 1869939, 1886949, 1887579, 1895139, 1898289, 1915929, 1932939, 1936719, 1963179, 1972629, 1974519, 1991529, 1997199, 2000979, 2009799, 2017989, 2021769, 2028699, 2067129, 2068389, 2076579, 2086029, 2091699, 2095479, 2096739, 2110599, 2114379, 2143989, 2150289, 2161629, 2163519, 2170449, 2172969, 2176749, 2181789]

set_option maxRecDepth 4096 in
private lemma col21_ok : checkRows21 orbitTable list21 [
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,13),(11,0,18),(7,0,29),(14,0,4),(15,0,9),(5,0,101),(6,0,76),(4,0,16),(9,0,13),(10,0,4),(16,0,2),(12,0,77),(8,0,71),(13,0,28),(17,0,10),(18,0,5),(19,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,11),(11,10,8),(7,2,44),(14,5,14),(15,4,17),(5,60,33),(6,85,79),(4,50,67),(9,37,61),(10,60,66),(16,56,65),(12,82,76),(8,80,67),(13,2,46),(17,60,79),(18,3,9),(19,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,5),(11,7,13),(7,35,40),(14,72,81),(15,51,67),(5,123,66),(6,58,81),(4,34,59),(9,39,67),(10,26,33),(16,22,32),(12,53,75),(8,95,111),(13,3,54),(17,56,81),(18,43,54),(19,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,7),(11,4,22),(7,4,34),(14,17,33),(15,14,34),(5,27,2),(6,4,83),(4,0,42),(9,45,13),(10,36,51),(16,28,41),(12,119,72),(8,115,62),(13,4,73),(17,46,82),(18,8,20),(19,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,1),(11,6,26),(7,9,39),(14,39,68),(15,28,66),(5,54,46),(6,6,87),(4,0,61),(9,21,13),(10,8,27),(16,64,9),(12,113,69),(8,106,57),(13,9,120),(17,89,13),(18,16,34),(19,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,7),(11,15,22),(7,41,5),(14,20,50),(15,76,124),(5,52,122),(6,67,91),(4,34,41),(9,64,67),(10,36,63),(16,14,41),(12,37,67),(8,65,101),(13,11,22),(17,11,83),(18,59,80),(19,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,11),(11,29,8),(7,10,27),(14,51,83),(15,36,86),(5,18,17),(6,50,92),(4,25,33),(9,26,35),(10,60,15),(16,35,65),(12,25,66),(8,12,51),(13,12,26),(17,77,15),(18,21,41),(19,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,3),(11,14,5),(7,16,3),(14,80,36),(15,58,123),(5,89,104),(6,16,100),(4,0,44),(9,43,13),(10,17,54),(16,57,21),(12,98,63),(8,83,42),(13,17,87),(17,48,19),(18,28,60),(19,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,11),(11,10,8),(7,2,44),(14,53,14),(15,102,45),(5,45,10),(6,110,102),(4,57,32),(9,46,20),(10,60,24),(16,23,65),(12,70,62),(8,97,88),(13,18,96),(17,45,20),(18,68,104),(19,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,1),(11,24,26),(7,17,19),(14,85,45),(15,63,7),(5,9,38),(6,96,103),(4,50,27),(9,10,61),(10,8,44),(16,42,9),(12,54,61),(8,34,40),(13,19,103),(17,106,85),(18,32,64),(19,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,11),(11,17,8),(7,20,8),(14,10,71),(15,71,25),(5,111,6),(6,21,107),(4,0,63),(9,17,13),(10,60,31),(16,15,65),(12,87,58),(8,68,37),(13,21,8),(17,94,86),(18,36,72),(19,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,3),(11,25,5),(7,7,21),(14,82,54),(15,121,84),(5,109,97),(6,78,112),(4,34,43),(9,62,67),(10,17,68),(16,43,21),(12,13,56),(8,36,73),(13,24,38),(17,14,21),(18,77,1),(19,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,1),(11,6,26),(7,9,39),(14,2,68),(15,2,91),(5,41,28),(6,37,116),(4,7,24),(9,27,44),(10,8,62),(16,29,9),(12,99,55),(8,118,70),(13,25,52),(17,76,88),(18,82,6),(19,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,1),(11,12,26),(7,28,1),(14,43,30),(15,94,73),(5,107,25),(6,68,122),(4,25,58),(9,4,35),(10,8,67),(16,24,9),(12,121,51),(8,99,25),(13,27,86),(17,117,23),(18,45,95),(19,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,13),(11,23,18),(7,30,18),(14,49,40),(15,100,82),(5,36,79),(6,27,124),(4,0,47),(9,40,13),(10,0,61),(16,8,2),(12,78,50),(8,46,21),(13,29,102),(17,55,90),(18,50,102),(19,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,5),(11,3,13),(7,15,33),(14,32,26),(15,23,16),(5,32,44),(6,84,2),(4,34,19),(9,11,67),(10,26,22),(16,36,32),(12,1,48),(8,14,59),(13,30,1),(17,105,24),(18,93,29),(19,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,9),(11,16,1),(7,32,6),(14,69,58),(15,112,103),(5,121,61),(6,70,3),(4,25,12),(9,49,35),(10,46,42),(16,58,51),(12,115,47),(8,87,15),(13,31,6),(17,38,93),(18,55,115),(19,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,5),(11,7,13),(7,35,40),(14,79,81),(15,119,122),(5,100,43),(6,111,7),(4,50,53),(9,57,61),(10,26,28),(16,30,32),(12,26,46),(8,119,13),(13,34,41),(17,22,95),(18,57,125),(19,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,3),(11,19,5),(7,36,11),(14,84,3),(15,125,5),(5,26,88),(6,75,10),(4,25,40),(9,23,35),(10,17,20),(16,16,21),(12,108,43),(8,72,11),(13,36,56),(17,84,26),(18,61,4),(19,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,11),(11,17,8),(7,20,8),(14,60,71),(15,42,56),(5,95,117),(6,47,13),(4,7,28),(9,24,44),(10,60,64),(16,59,65),(12,79,42),(8,89,48),(13,37,67),(17,80,28),(18,103,46),(19,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,9),(11,28,1),(7,22,26),(14,70,78),(15,49,65),(5,22,57),(6,5,17),(4,57,10),(9,65,20),(10,46,57),(16,44,51),(12,31,40),(8,38,44),(13,39,78),(17,8,97),(18,107,52),(19,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,13),(11,11,18),(7,38,45),(14,9,21),(15,10,24),(5,116,70),(6,117,18),(4,50,5),(9,30,61),(10,0,7),(16,66,2),(12,15,39),(8,109,8),(13,40,83),(17,71,29),(18,65,14),(19,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,7),(11,15,22),(7,41,5),(14,31,50),(15,22,54),(5,16,99),(6,121,25),(4,50,31),(9,7,61),(10,36,55),(16,25,41),(12,6,36),(8,104,125),(13,42,5),(17,111,98),(18,70,26),(19,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,5),(11,27,13),(7,43,23),(14,37,63),(15,27,64),(5,69,30),(6,82,26),(4,25,15),(9,48,35),(10,26,45),(16,10,32),(12,89,34),(8,49,124),(13,43,23),(17,41,32),(18,73,33),(19,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,13),(11,23,18),(7,30,18),(14,12,40),(15,72,113),(5,12,65),(6,53,29),(4,7,3),(9,50,44),(10,0,19),(16,49,2),(12,64,33),(8,60,35),(13,45,35),(17,37,33),(18,121,74),(19,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,11),(11,10,8),(7,2,44),(14,66,14),(15,46,101),(5,7,110),(6,44,36),(4,0,23),(9,63,13),(10,60,18),(16,31,65),(12,38,30),(8,123,112),(13,48,82),(17,12,35),(18,85,51),(19,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,3),(11,19,5),(7,36,11),(14,44,3),(15,95,31),(5,4,76),(6,98,40),(4,34,65),(9,31,67),(10,17,53),(16,60,21),(12,90,29),(8,91,23),(13,50,111),(17,70,101),(18,7,96),(19,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,11),(11,29,8),(7,10,27),(14,23,83),(15,80,41),(5,103,102),(6,9,49),(4,50,56),(9,53,61),(10,60,34),(16,11,65),(12,109,24),(8,52,100),(13,55,70),(17,31,102),(18,100,83),(19,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,7),(11,21,22),(7,13,14),(14,35,15),(15,88,62),(5,80,83),(6,54,55),(4,0,26),(9,60,13),(10,36,21),(16,61,41),(12,17,22),(8,93,96),(13,57,97),(17,16,104),(18,105,91),(19,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,5),(11,3,13),(7,15,33),(14,42,26),(15,92,70),(5,119,5),(6,14,59),(4,50,9),(9,25,61),(10,26,16),(16,45,32),(12,101,19),(8,41,92),(13,58,116),(17,78,39),(18,109,94),(19,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,13),(11,0,18),(7,0,29),(14,16,4),(15,13,120),(5,77,51),(6,109,61),(4,34,66),(9,29,67),(10,0,58),(16,12,2),(12,71,18),(8,54,5),(13,59,125),(17,74,40),(18,27,19),(19,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,11),(11,10,8),(7,2,44),(14,24,14),(15,18,3),(5,118,94),(6,73,63),(4,7,54),(9,68,44),(10,60,49),(16,1,65),(12,27,16),(8,10,3),(13,61,15),(17,2,107),(18,30,24),(19,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,1),(11,24,26),(7,17,19),(14,56,45),(15,105,90),(5,93,112),(6,57,64),(4,0,52),(9,34,13),(10,8,3),(16,17,9),(12,7,14),(8,77,86),(13,62,20),(17,63,42),(18,116,108),(19,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,11),(11,17,8),(7,20,8),(14,73,71),(15,114,111),(5,74,92),(6,99,69),(4,25,21),(9,42,35),(10,60,56),(16,67,65),(12,49,12),(8,113,79),(13,64,53),(17,50,44),(18,120,118),(19,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,9),(11,28,1),(7,22,26),(14,76,78),(15,117,118),(5,115,23),(6,62,72),(4,0,2),(9,9,13),(10,46,47),(16,50,51),(12,3,9),(8,63,75),(13,66,69),(17,108,109),(18,122,123),(19,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,1),(11,6,26),(7,9,39),(14,57,68),(15,40,53),(5,113,108),(6,119,77),(4,34,49),(9,54,67),(10,8,13),(16,5,9),(12,57,8),(8,32,116),(13,68,92),(17,30,47),(18,40,44),(19,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,9),(11,16,1),(7,32,6),(14,34,58),(15,26,61),(5,86,8),(6,30,86),(4,50,38),(9,2,61),(10,46,69),(16,33,51),(12,73,4),(8,2,58),(13,72,51),(17,120,49),(18,15,31),(19,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,5),(11,7,13),(7,35,40),(14,47,81),(15,32,79),(5,63,114),(6,74,90),(4,0,4),(9,8,13),(10,26,52),(16,6,32),(12,111,2),(8,33,55),(13,74,79),(17,110,51),(18,18,37),(19,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,1),(11,2,26),(7,37,31),(14,64,11),(15,44,99),(5,37,96),(6,115,93),(4,25,48),(9,14,35),(10,8,35),(16,52,9),(12,20,125),(8,66,47),(13,76,113),(17,100,53),(18,23,49),(19,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,9),(11,28,1),(7,22,26),(14,38,78),(15,89,21),(5,106,3),(6,88,95),(4,7,36),(9,16,44),(10,46,10),(16,18,51),(12,117,124),(8,82,94),(13,77,121),(17,96,54),(18,63,92),(19,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,1),(11,12,26),(7,28,1),(14,67,30),(15,110,60),(5,58,90),(6,51,106),(4,57,46),(9,33,20),(10,8,50),(16,37,9),(12,65,122),(8,24,81),(13,80,60),(17,65,57),(18,71,114),(19,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,13),(11,23,18),(7,30,18),(14,74,40),(15,115,69),(5,98,19),(6,11,108),(4,34,29),(9,3,67),(10,0,40),(16,26,2),(12,21,120),(8,107,78),(13,81,75),(17,119,113),(18,76,119),(19,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,13),(11,0,18),(7,0,29),(14,28,4),(15,83,52),(5,53,15),(6,42,114),(4,50,60),(9,47,61),(10,0,48),(16,19,2),(12,41,118),(8,85,29),(13,84,112),(17,43,58),(18,39,88),(19,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,5),(11,7,13),(7,35,40),(14,8,81),(15,8,108),(5,50,105),(6,97,120),(4,7,39),(9,15,44),(10,26,14),(16,46,32),(12,92,116),(8,45,64),(13,88,10),(17,99,114),(18,87,12),(19,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,7),(11,4,22),(7,4,34),(14,46,33),(15,98,77),(5,71,55),(6,46,123),(4,50,17),(9,22,61),(10,36,25),(16,53,41),(12,32,114),(8,69,22),(13,89,33),(17,87,116),(18,48,99),(19,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,3),(11,25,5),(7,7,21),(14,62,54),(15,107,97),(5,47,35),(6,89,1),(4,0,55),(9,28,13),(10,17,12),(16,27,21),(12,74,112),(8,108,19),(13,91,65),(17,75,118),(18,53,112),(19,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,7),(11,15,22),(7,41,5),(14,48,50),(15,33,39),(5,87,49),(6,104,8),(4,7,14),(9,38,44),(10,36,38),(16,38,41),(12,81,110),(8,26,53),(13,94,105),(17,59,121),(18,98,38),(19,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,7),(11,21,22),(7,13,14),(14,6,15),(15,6,19),(5,42,48),(6,12,15),(4,25,51),(9,12,35),(10,36,43),(16,34,41),(12,104,107),(8,7,9),(13,95,16),(17,103,62),(18,62,11),(19,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,5),(11,3,13),(7,15,33),(14,13,26),(15,12,29),(5,84,91),(6,94,20),(4,0,35),(9,52,13),(10,26,37),(16,20,32),(12,59,106),(8,90,6),(13,98,32),(17,34,123),(18,66,17),(19,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,13),(11,0,18),(7,0,29),(14,77,4),(15,57,75),(5,39,124),(6,71,22),(4,57,22),(9,55,20),(10,0,11),(16,62,2),(12,28,105),(8,102,43),(13,99,44),(17,27,124),(18,111,58),(19,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,3),(11,14,5),(7,16,3),(14,19,36),(15,15,37),(5,1,21),(6,56,23),(4,50,20),(9,18,61),(10,17,29),(16,7,21),(12,10,103),(8,39,4),(13,100,49),(17,92,64),(18,67,22),(19,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,1),(11,24,26),(7,17,19),(14,27,45),(15,20,50),(5,62,75),(6,19,24),(4,25,1),(9,58,35),(10,8,23),(16,68,9),(12,94,102),(8,120,1),(13,101,63),(17,18,125),(18,69,25),(19,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,11),(11,17,8),(7,20,8),(14,41,71),(15,30,68),(5,34,59),(6,60,28),(4,50,45),(9,66,61),(10,60,9),(16,39,65),(12,5,100),(8,27,122),(13,104,93),(17,6,1),(18,75,35),(19,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,3),(11,25,5),(7,7,21),(14,22,54),(15,78,1),(5,29,11),(6,118,32),(4,7,18),(9,36,44),(10,17,41),(16,69,21),(12,60,97),(8,121,31),(13,106,119),(17,61,66),(18,124,81),(19,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,7),(11,9,22),(7,24,42),(14,52,1),(15,38,87),(5,120,40),(6,101,33),(4,0,11),(9,5,13),(10,36,65),(16,13,41),(12,44,96),(8,61,117),(13,107,124),(17,115,3),(18,79,42),(19,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,1),(11,6,26),(7,9,39),(14,29,68),(15,85,11),(5,78,72),(6,80,34),(4,57,68),(9,6,20),(10,8,32),(16,54,9),(12,11,95),(8,74,28),(13,108,7),(17,112,4),(18,2,89),(19,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,5),(11,20,13),(7,25,12),(14,61,7),(15,43,96),(5,56,85),(6,65,35),(4,50,64),(9,41,61),(10,26,59),(16,3,32),(12,123,93),(8,16,114),(13,109,14),(17,52,67),(18,84,47),(19,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,1),(11,12,26),(7,28,1),(14,75,30),(15,55,116),(5,24,67),(6,105,39),(4,0,37),(9,51,13),(10,8,39),(16,47,9),(12,35,91),(8,50,110),(13,110,47),(17,36,69),(18,90,56),(19,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,7),(11,21,22),(7,13,14),(14,55,15),(15,104,48),(5,20,31),(6,41,43),(4,34,8),(9,19,67),(10,36,6),(16,4,41),(12,85,88),(8,18,20),(13,114,71),(17,91,5),(18,10,106),(19,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,5),(11,3,13),(7,15,33),(14,65,26),(15,109,59),(5,73,82),(6,125,45),(4,7,62),(9,59,44),(10,26,2),(16,63,32),(12,45,86),(8,105,17),(13,115,85),(17,17,72),(18,13,113),(19,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,5),(11,7,13),(7,35,40),(14,18,81),(15,74,35),(5,14,81),(6,31,48),(4,25,30),(9,32,35),(10,26,5),(16,55,32),(12,68,84),(8,76,103),(13,117,122),(17,68,7),(18,97,78),(19,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,3),(11,19,5),(7,36,11),(14,25,3),(15,81,47),(5,68,125),(6,113,52),(4,0,13),(9,1,13),(10,17,1),(16,40,21),(12,23,83),(8,30,98),(13,118,13),(17,122,73),(18,101,86),(19,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,7),(11,15,22),(7,41,5),(14,59,50),(15,106,93),(5,64,13),(6,38,66),(4,25,6),(9,56,35),(10,36,30),(16,48,41),(12,52,80),(8,56,84),(13,123,90),(17,25,9),(18,117,110),(19,0,62),(0,0,0)]
] = true := by decide +kernel

private lemma column21 : ∀ r ∈ list21,
    (Nat.digits 2 ((2 ^ (3240 * r + 2801)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 :=
  checkRows21_sound orbitTable_ok col21_ok

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 9450 ∈ ([3249, 5139, 6399, 7029, 8289, 8919] : List ℕ)) :
    q % 198450 ∈ list21 ∨ q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([3249, 5139, 6399, 7029, 8289, 8919] : List ℕ), ∀ j : Fin 231,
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
  ∀ r ∈ ([7029, 8289, 12699, 15849, 16479, 33489, 37269, 44199, 59949, 63099, 65619, 69399, 73179, 78849, 80739, 83889, 100899, 101529, 103419, 107199, 109089, 110349, 112239, 118539, 119799, 122319, 126099, 129879, 131769, 137439, 140589, 146889, 148149, 148779, 186579, 192249, 195399, 197289, 197919, 206739, 211149, 223749, 235719, 242649, 243279, 252729, 258399, 261549, 264069, 267849, 281079, 282339, 290529, 301869, 320769, 324549, 335889, 339039, 349119, 375579, 384399, 386919, 393849, 396369, 405189, 412749, 413379, 419049, 420939, 422199, 441099, 441729, 456849, 459999, 466299, 469449, 471969, 475749, 477639, 478899, 480789, 497799, 505989, 509139, 515439, 519219, 522999, 526779, 528669, 534339, 536229, 537489, 547569, 562689, 572139, 575919, 582849, 585369, 592929, 594189, 594819, 602379, 608049, 611829, 617499, 649629, 658449, 660969, 664749, 667899, 668529, 670419, 674199, 687429, 696249, 696879, 707589, 713889, 717669, 725229, 735939, 742239, 743499, 746019, 761139, 770589, 774369, 781929, 783189, 783819, 787599, 790749, 791379, 802089, 809649, 810279, 815949, 817839, 819099, 829179, 837999, 848079, 859419, 863199, 866349, 872649, 875799, 877689, 885879, 900999, 916119, 925569, 940689, 944469, 953289, 959589, 982269, 989829, 991719, 1004949, 1016289, 1027629, 1029519, 1036449, 1046529, 1052199, 1067319, 1072989] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2801)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ r ∈ ([1074249, 1076139, 1084329, 1093779, 1095669, 1102599, 1103229, 1104489, 1114569, 1129689, 1139139, 1142919, 1151739, 1178829, 1180719, 1184499, 1189539, 1190169, 1197729, 1203399, 1224189, 1235529, 1244979, 1250649, 1253799, 1256319, 1260099, 1263249, 1271439, 1272699, 1273329, 1274589, 1292229, 1301049, 1301679, 1316799, 1331289, 1337589, 1338849, 1341369, 1367829, 1369719, 1376649, 1377279, 1378539, 1379169, 1382949, 1386099, 1386729, 1387989, 1396179, 1405629, 1414449, 1422639, 1424529, 1433349, 1433979, 1443429, 1458549, 1462329, 1464219, 1471779, 1473039, 1492569, 1501389, 1508949, 1511469, 1517139, 1520919, 1526589, 1536039, 1539819, 1564389, 1568169, 1585179, 1594629, 1595889, 1600299, 1604079, 1621089, 1624869, 1631799, 1632429, 1641879, 1647549, 1653219, 1656999, 1660149, 1660779, 1662669, 1668339, 1669599, 1679679, 1691019, 1696689, 1697949, 1698579, 1706139, 1709919, 1713699, 1717479, 1725039, 1734489, 1735749, 1738269, 1773549, 1774179, 1776069, 1793079, 1794339, 1798749, 1801899, 1811349, 1821429, 1823319, 1830249, 1845999, 1851669, 1864899, 1866789, 1868049, 1868679, 1878129, 1893249, 1896399, 1904589, 1905849, 1912149, 1917819, 1925379, 1926639, 1934199, 1945539, 1961289, 1965069, 1973889, 1978299, 1981449, 1982079, 1992789, 2000349, 2008539, 2029329, 2038779, 2044449, 2047599, 2057049, 2057679, 2063349, 2065239, 2066499, 2085399, 2093589, 2094849, 2103039, 2104299, 2106819, 2112489, 2116269, 2121939, 2123829, 2125089, 2132649, 2133279, 2135169, 2159739, 2171079, 2180529, 2182419] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2801)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H3 : Prop :=
  ∀ r ∈ ([22149, 35379, 72549, 75069, 92079, 110979, 127989, 139329, 150669, 159489, 165789, 177129, 185949, 187839, 188469, 214299, 277299, 305649, 307539, 326439, 328329, 337779, 346599, 347229, 357939, 373689, 385029, 390699, 432279, 434169, 470079, 479529, 504099, 507249, 507879, 524889, 543789, 545679, 584739, 589149, 592299, 603639, 611199, 620649, 628839, 632619, 640179, 655299, 676089, 677349, 702549, 706329, 721449, 727119, 734679, 754839, 781299, 827289, 853749, 876429, 894699, 897219, 904149, 906039, 931239, 934389, 969039, 980379, 989199, 991089, 999279, 1000539, 1008729, 1014399, 1055349, 1057869, 1065429, 1071099, 1099449, 1112049, 1124019, 1140399, 1141029, 1167489, 1171269, 1178199, 1187649, 1198989, 1206549, 1214739, 1215999, 1226079, 1227969, 1234899, 1265769, 1269549, 1291599, 1297899, 1309239, 1310499, 1320579, 1322469, 1328139, 1350189, 1365939, 1401849, 1413189, 1426419, 1452249, 1454769, 1461699, 1469889, 1500129, 1528479, 1537299, 1537929, 1548639, 1566279, 1576989, 1581399, 1586439, 1603449, 1622979, 1688499, 1689129, 1699839, 1707399, 1747089, 1753389, 1764729, 1766619, 1775439, 1779849, 1782999, 1784889, 1785519, 1802529, 1810089, 1819539, 1830879, 1840329, 1855449, 1859229, 1889469, 1897029, 1908369, 1914039, 1923489, 1934829, 1951839, 1971999, 1983339, 1983969, 2006649, 2019879, 2050119, 2053899, 2059569, 2087919, 2131389, 2172339, 2179899] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2801)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H4 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([24039, 25299, 44829, 54279, 81999, 82629, 175239, 179019, 196029, 205479, 214929, 220599, 222489, 231939, 233829, 270999, 271629, 273519, 279189, 280449, 299349, 299979, 308799, 309429, 310689, 316989, 318249, 330219, 345339, 364239, 377469, 386289, 394479, 395739, 403929, 409599, 430389, 451179, 462519, 488979, 498429, 500319, 516699, 545049, 556389, 574029, 583479, 619389, 630729, 639549, 677979, 679239, 698769, 704439, 705699, 715149, 723339, 732789, 744129, 772479, 792639, 793269, 800829, 806499, 831069, 838629, 856899, 866979, 868869, 874539, 895329, 902889, 904779, 912339, 913599, 919899, 921789, 923679, 933129, 941949, 942579, 970929, 972819, 979749, 981639, 986049, 1008099, 1017549, 1025739, 1037079, 1061649, 1064799, 1074879, 1093149, 1101339, 1110789, 1118349, 1120239, 1122129, 1131579, 1132839, 1158039, 1169379, 1180089, 1188279, 1207179, 1212849, 1263879, 1282779, 1294119, 1299789, 1302939, 1313019, 1318689, 1330029, 1339479, 1356489, 1388619, 1397439, 1404999, 1411299, 1449099, 1467999, 1471149, 1481229, 1490049, 1490679, 1496349, 1498239, 1499499, 1507689, 1515249, 1519029, 1529739, 1554939, 1575099, 1575729, 1577619, 1584549, 1587069, 1609749, 1611639, 1612899, 1650699, 1666449, 1670229, 1671489, 1694799, 1715589, 1719369, 1726929, 1728189, 1736379, 1762839, 1783629, 1808199, 1849149, 1858599, 1861119, 1869939, 1886949, 1887579, 1895139, 1898289, 1915929, 1932939, 1936719, 1963179, 1972629, 1974519, 1991529, 1997199, 2000979, 2009799, 2017989, 2021769, 2028699, 2067129, 2068389, 2076579, 2086029, 2091699, 2095479, 2096739, 2110599, 2114379, 2143989, 2150289, 2161629, 2163519, 2170449, 2172969, 2176749, 2181789] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2801)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2801)).choose k) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro h22a h22b h23 hrem q _ hq
  have hq' : q % 9450 ∈ ([3249, 5139, 6399, 7029, 8289, 8919] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 2801) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h
  · exact witness _ 21 (by decide) (by omega) (lift21 q (column21 _ h))
  · rcases split22 _ h with ha | hb
    · exact witness _ 22 (by decide) (by omega) (lift22 q (h22a _ ha))
    · exact witness _ 22 (by decide) (by omega) (lift22 q (h22b _ hb))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
