import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

/- Column-21 shared-orbit binary long-division proof and column-22/23 reduction
   for OeisA249609 progression 3240*q + 2705 on 6 classes mod 9450.
   Unconditionally proves 61/126 mod-198450 lifts via column 21 inline, and reduces the rest to
   H1 (352 finite column-22 checks), H2 (193 finite column-23 checks), and H3 (170 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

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
private def orb2 : Orbit := (10693908225, 8155358149, [
  (95,9525435707,1), (2520,3572254624,0), (2615,1886929832,1), (5040,9683059324,1), (5135,4942332182,1), (7560,5099955799,1), 
  (7655,7997734532,0), (10080,516852274,0), (10175,359228657,1), (12600,6627656974,1), (12695,3414631007,1), (15120,2044553449,0), 
  (15215,6470033357,0), (17640,8155358149,0)
])
private lemma orb2_ok : OrbitValid orb2 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (19249034805, 13925318389, [
  (22680,5675732044,1), (45360,16675180504,0), (68040,8425594159,1), (90720,176007814,1), (93335,6768259307,0), (113400,11175456274,1), 
  (136080,2925869929,0), (158760,13925318389,0)
])
private lemma orb3_ok : OrbitValid orb3 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (97987168125, 61477936271, [
  (94500,88437368771,0), (510300,11084535521,1), (751055,38313226453,1), (850500,10151324396,0), (1091255,86840204953,1), (1285200,36177545771,0), 
  (1360800,57745091771,0), (1431455,37380015328,0), (1601555,61643504578,1), (1701000,56811880646,1), (1795500,83771313146,1), (1871100,7351691021,1), 
  (1941755,12183314953,0), (2111855,36446804203,0), (2135700,82838102021,1), (2206355,17264131078,0), (2211300,6418479896,1), (2452055,84973782703,1), 
  (2646000,32444701271,1), (2721600,54012247271,0), (2891700,4552057646,0), (2962355,59777082328,0), (3397055,89121387703,0), (3572100,2685635396,0), 
  (3907355,63924687328,0), (3912300,1752424271,1), (4247555,14464497703,0), (4252500,819213146,0), (4347000,27778645646,1), (4493255,82174149328,1), 
  (4592700,97873170146,0), (5003555,56977448953,0), (5197500,74439201896,1), (5343755,7517259328,0), (5537700,73505990771,0), (5613300,95073536771,0), 
  (5948555,61125053953,0), (6123600,44680136021,0), (6293700,93207114521,1), (6458855,35928353578,0), (6463800,43746924896,0), (6704555,5650837078,0), 
  (6898500,69773146271,1), (6974100,91340692271,0), (7044755,54177815578,0), (7144200,41880502646,0), (7214855,78441304828,1), (7309355,59258631703,0), 
  (7384955,4717625953,0), (7649555,9798442078,1), (7749000,18446534396,0), (7824600,40014080396,0), (7895255,77508093703,1), (8159855,82588909828,1), 
  (8164800,39080869271,0), (8500055,33128720203,1), (8505000,38147658146,1), (8599500,65107090646,1), (8845200,37214447021,1), (8915855,27114692953,0), 
  (9015300,85741425521,1), (9085955,51378182203,1), (9355500,84808214396,0), (9596255,26181481828,0), (9695700,83875003271,0), (9766355,50444971078,0), 
  (10201055,79789276453,0), (10206000,33481602521,1), (10640700,59507823896,1), (10786955,51570328,1), (10957055,24315059578,1), (11051555,5132386453,1), 
  (11297255,72842038078,0), (11467355,97105527328,0), (11566800,29748758021,1), (11637455,23381848453,0), (11902055,28462664578,1), (12147755,96172316203,1), 
  (12247200,27882335771,0), (12317855,22448637328,1), (12341700,54841768271,1), (12417300,76409314271,0), (12752555,51792942703,1), (12927600,26015913521,1), 
  (13168355,45778915453,1), (13192200,3515156396,0), (13262855,26596242328,0), (13338455,70042404703,1), (13702500,51108923771,1), (13778100,72676469771,1), 
  (13848755,44845704328,1), (13948200,23216280146,1), (14018855,69109193578,0), (14118300,71743258646,0), (14553000,97769480021,0), (14628600,21349857896,0), 
  (14699255,68175982453,1), (14798700,69876836396,1), (14869355,92439471703,1), (14893200,96836268896,0), (15039455,18715792828,1), (15309000,19483435646,1), 
  (15403500,46442868146,0), (15649200,18550224521,0), (15889955,42046070953,0), (16060055,66309560203,0), (16154555,47126887078,0), (16159500,66143991896,0), 
  (16499700,65210780771,1), (16570355,41112859828,0), (16594200,92170213271,0), (16664855,21930186703,0), (16669800,15750591146,1), (16910555,89639838328,1), 
  (17250755,40179648703,1), (17350200,13884168896,1), (17420855,64443137953,1), (17515355,45260464828,0), (17590955,88706627203,1), (17761055,14982948328,1), 
  (17855555,93787443328,0), (17860500,61477936271,1)
])
private lemma orb4_ok : OrbitValid orb4 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (97987168125, 8679268478, [
  (680400,96401114228,0), (756000,29935744103,1), (850500,69337991603,1), (1091255,1778971204,1), (1261355,37240993954,0), (1360800,86135791853,1), 
  (1507055,23139136954,0), (1601555,10177871329,1), (1941755,81101916829,1), (2111855,18576771454,0), (2627100,26202899603,0), (3061800,11478901853,1), 
  (3231900,82402947353,1), (3307500,15937577228,1), (3472655,8311449079,1), (3572100,28276702103,0), (3812855,79235494579,0), (3912300,72137624978,1), 
  (4058555,65133637579,0), (4082400,45074502353,1), (4158000,76596300353,1), (4252500,18011379728,1), (4323155,87634394704,1), (4422600,88935425228,0), 
  (4493255,25109249329,0), (4909055,46469415079,1), (5003555,33508149454,0), (5103000,78670102853,1), (5173655,68970172204,0), (5343755,6445026829,0), 
  (5783400,68404780478,0), (5854055,14843926954,1), (5859000,1939410353,0), (6123600,14278535228,1), (6194255,85767972454,1), (6364355,23242827079,0), 
  (6463800,58139458103,0), (6950255,80065015579,1), (6974100,74937258353,1), (7214855,4578604579,1), (7314300,20811013103,0), (7654500,64671935978,0), 
  (7725155,12977504704,1), (7800755,61400793079,0), (7824600,37608813353,0), (8065355,83901550204,0), (8334900,54406613603,1), (8405555,56838427579,0), 
  (8575655,92300450329,1), (8580600,58865288978,1), (8651255,42736570579,1), (8675100,280368353,1), (8745755,29775304954,1), (8915855,65237327704,1), 
  (9185400,17078168603,1), (9261000,48599966603,1), (9355500,88002214103,0), (9426155,73636227829,0), (9431100,21536843978,1), (9501755,24072348079,0), 
  (9596255,11111082454,1), (9766355,46573105204,0), (9865800,6812846228,1), (10012055,32471248204,0), (10035900,77736891728,0), (10281600,82195567103,1), 
  (10376100,23610646478,0), (10446755,90434028079,1), (10716300,67471569353,0), (10862555,13807025704,1), (10886400,40408446728,0), (10962000,71930244728,1), 
  (11056500,13345324103,1), (11202755,84731071204,1), (11226600,84269369603,0), (11297255,71769805579,1), (11467355,9244660204,1), (11713055,93129971329,0), 
  (11736900,3080001728,0), (11807555,80168705704,1), (11812500,34601799728,1), (11982600,7538677103,0), (12077100,46940924603,0), (12147755,53105583079,1), 
  (12417300,90801847478,0), (12563555,74465748829,0), (12903755,47402626204,1), (13437900,26410279853,0), (13513500,57932077853,1), (13608000,97334325353,1), 
  (13683600,30868955228,1), (13778100,70271202728,0), (13848755,15777138079,0), (14018855,51239160829,0), (14264555,37137303829,1), (14364000,20603632853,1), 
  (14529155,59638060954,1), (15115055,18473081329,0), (15138900,49740557978,0), (15209555,5511815704,0), (15214500,81262355978,1), (15379655,40973838454,1), 
  (15455255,89397126829,1), (15719855,13910715829,0), (15819300,39475235603,1), (15965555,97796026954,0), (15989400,12412112978,0), (16060055,84834761329,0), 
  (16230155,22309615954,1), (16235100,16870788353,0), (16305755,70732904329,0), (16329600,56273035853,0), (16400255,57771638704,1), (16570355,93233661454,1), 
  (16816055,79131804454,1), (16910555,66170538829,1), (17010000,46007713478,0), (17085600,77529511478,1), (17180100,18944590853,0), (17761055,47506316329,0), 
  (17766000,67264189103,1), (17860500,8679268478,0)
])
private lemma orb5_ok : OrbitValid orb5 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (141537020625, 34768598576, [
  (13955,47727630943,1), (32855,30203999818,1), (37800,106211094701,0), (51755,12680368693,0), (56700,71163832451,0), (127355,84122864818,1), 
  (170100,2417279576,1), (184055,31551971443,0), (189000,108907037951,0), (202955,14028340318,1), (226800,38812513451,0), (245700,3765251201,1), 
  (316355,50423574193,0), (321300,5113222826,0), (335255,32899943068,1), (340200,111602981201,1), (378000,41508456701,0), (391955,121866070318,0), 
  (410855,104342439193,0), (429755,86818808068,1), (505355,16724283568,0), (510300,79251662201,0), (548100,9157137701,1), (567000,115646896076,0), 
  (599855,70643148568,0), (604800,45552371576,0), (618755,53119517443,0), (623700,10505109326,0), (656555,18072255193,0), (694355,124562013568,0), 
  (713255,107038382443,0), (737100,83295577076,0), (756000,48248314826,1), (812700,84643548701,0), (831600,49596286451,0), (850500,14549024201,1), 
  (883355,90862722943,0), (888300,85991520326,1), (902255,73339091818,1), (977855,3244567318,1), (982800,52292229701,0), (1001700,17244967451,1), 
  (1053455,74687063443,1), (1091255,39639801193,1), (1115100,90035435201,1), (1171800,126430669076,0), (1185755,93558666193,1), (1190700,91383406826,1), 
  (1209600,56336144576,0), (1223555,58511403943,1), (1228500,21288882326,0), (1242455,40987772818,1), (1261355,23464141693,1), (1285200,57684116201,1), 
  (1318055,112430268943,1), (1355855,77383006693,0), (1374755,59859375568,0), (1379700,23984825576,1), (1412555,24812113318,1), (1431455,7288482193,1), 
  (1455300,25332797201,0), (1469255,113778240568,0), (1474200,131822555576,1), (1493100,96775293326,1), (1507055,78730978318,1), (1525955,61207347193,1), 
  (1549800,133170527201,1), (1587600,63076002701,1), (1601555,132649843318,0), (1644300,99471236576,0), (1696055,45031687693,1), (1714955,27508056568,0), 
  (1738800,65771945951,1), (1752755,133997814943,0), (1757700,30724683701,0), (1776600,137214442076,0), (1795500,102167179826,1), (1828355,63903290443,0), 
  (1890000,68467889201,0), (1903955,135345786568,1), (1941755,100298524318,1), (1946700,104863123076,1), (1979555,65251262068,1), (1984500,34768598576,0)
])
private lemma orb6_ok : OrbitValid orb6 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (141537020625, 101118757451, [
  (127355,140887447693,0), (316355,107188157068,0), (321300,71463381701,0), (378000,107858615576,1), (410855,19570001443,1), (415800,37764091076,1), 
  (510300,4064800451,0), (543155,38441604193,0), (599855,127407731443,0), (604800,111902530451,0), (694355,39789575818,1), (788855,93708440818,1), 
  (793800,44503949201,0), (883355,6090285193,0), (921155,112580043568,0), (945000,47199892451,0), (982800,118642388576,1), (1015655,24961887943,0), 
  (1039500,13500601826,1), (1134000,121338331826,1), (1228500,87639041201,1), (1261355,80228724568,1), (1266300,17544516701,1), (1299155,45181462318,1), 
  (1360800,125382246701,1), (1417500,20240459951,1), (1450355,46529433943,0), (1488155,11482171693,0), (1549800,57983665451,1), (1644300,24284374826,1), 
  (1771655,31701746068,0), (1828355,120667873318,1), (1866155,85620611068,1), (1890000,134818048076,0), (1922855,33049717693,0), (1927800,64723523576,0), 
  (1960655,139539476068,0), (1984500,101118757451,0)
])
private lemma orb7_ok : OrbitValid orb7 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (293961504375, 8700559267, [
  (70655,253089341831,0), (2111855,121506573206,1), (3132455,202695941081,0), (5683955,258688608581,1), (6704555,45916472081,0), (9993155,274864268081,0), 
  (10276655,183098507456,0), (10786955,76712439206,0), (11524055,249667567706,1), (12828155,239091174956,1), (13338455,132705106706,0), (14075555,11698730831,1), 
  (14359055,213894474581,1), (15379655,1122338081,1), (15876000,215562358642,1), (16627055,67691398331,0), (16910555,269887142081,1), (17420855,163501073831,1), 
  (17860500,204674895517,1), (17931155,57115005581,0), (18441455,244690441706,0), (19462055,31918305206,0), (19972355,219493741331,1), (20199155,204873433706,0), 
  (20482655,113107673081,0), (21730055,179676733331,0), (22523855,275486408831,1), (22750655,260866101206,1), (23544455,62714272331,1), (24281555,235669400831,1), 
  (24565055,143903640206,0), (25585655,225093008081,1), (26095955,118706939831,1), (27116555,199896307706,1), (28647455,174699607331,0), (29384555,53693231456,1), 
  (30178355,149502906956,0), (30405155,134882599331,0), (31936055,109685898956,1), (32729855,205495574456,1), (33240155,99109506206,0), (33736500,117575190517,0), 
  (33750455,286684942331,1), (35281355,261488241956,0), (35508155,246867934331,1), (35721000,106687727392,1), (35791655,155102173706,1), (37039055,221671233956,0), 
  (40611155,64891764956,0), (40894655,267087508706,1), (41404955,160701440456,1), (42425555,241890808331,1), (43162655,120884432456,1), (43446155,29118671831,1), 
  (44693555,95687732081,1), (44977055,3921971456,1), (46507955,272686775456,0), (47245055,151680399581,0), (47528555,59914638956,1), (48265655,232869767456,0), 
  (48549155,141104006831,0), (49059455,34717938581,1), (49796555,207673067081,0), (50590355,9521238206,1), (51597000,19588022392,1), (53141855,65513905706,0), 
  (53581500,8700559267,0)
])
private lemma orb8_ok : OrbitValid orb8 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (293961504375, 72102267911, [
  (1530900,88900068161,0), (1601555,182590652098,1), (2041200,192486503036,0), (3572100,209284303286,0), (4649400,3355715036,0), (5670000,210528584786,0), 
  (6123600,139293468911,0), (7200900,227326385036,1), (8675100,69302634536,0), (9185400,172889069411,1), (10206000,86100434786,0), (11226600,293273304536,0), 
  (11524055,291465283348,0), (11736900,102898235036,0), (12757500,16109600411,1), (13324500,556081661,0), (13778100,223282470161,0), (15876000,224526751661,0), 
  (17350200,66503001161,1), (18881100,83300801411,1), (19391400,186887236286,0), (19462055,84603483973,0), (19901700,290473671161,1), (20412000,100098601661,0), 
  (21942900,116896401911,1), (22453200,220482836786,0), (24494400,46905567536,1), (26535600,167289802661,0), (29384555,193478115223,1), (30618000,114096768536,1), 
  (31185000,98543249786,0), (31638600,27308133911,1), (32148900,130894568786,1), (32715900,115341050036,0), (33736500,28552415411,1), (34190100,251278803911,0), 
  (34700400,60903734411,1), (35267400,45350215661,0), (36288000,252523085411,1), (37251900,284874404411,0), (37322555,280577820223,1), (37762200,94499334911,1), 
  (37818900,269320885661,0), (38839500,182532251036,0), (39803400,214883570036,1), (40313700,24508500536,0), (40370400,199330051286,1), (40824000,128094935411,1), 
  (41844600,41306300786,1), (42354900,144892735661,0), (42865200,248479170536,1), (43375500,58104101036,0), (43942500,42550582286,1), (44396100,265276970786,0), 
  (45473400,59348382536,1), (45927000,282074771036,0), (46494000,266521252286,0), (47245055,95490947098,0), (47457900,4911066911,0), (48478500,212083936661,1), 
  (49045500,196530417911,0), (49499100,125295302036,1), (50519700,38506667411,0), (50576400,213328218161,0), (51597000,126539583536,0), (53071200,262477337411,0), 
  (53581500,72102267911,1)
])
private lemma orb9_ok : OrbitValid orb9 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (881884513125, 545874289546, [
  (5854055,257260461653,1), (7214855,530691321278,0), (10276655,43555114028,1), (13508555,803188969778,1), (15309000,83934782671,1), (19462055,345915518528,1), 
  (20992955,102347414903,1), (22523855,740663824403,1), (22963500,293907285796,1), (27286655,374845063403,1), (28817555,131276959778,0), (33240155,799456125278,0), 
  (36472055,677205467903,0), (37832855,68751814403,1), (38272500,713852292046,0), (42595655,584817566528,0), (43956455,858248426153,1), (45487355,614680322528,0), 
  (45927000,41940282046,0), (48549155,127544115278,1), (50080055,765860524778,0), (51781055,5293457903,0), (56203655,673472623403,1), (57734555,429904519778,1), 
  (57904655,794790069653,1), (60796355,824652825653,1), (61236000,461885288296,1), (63858155,337516618403,1), (65389055,93948514778,0), (65559155,458834064653,1), 
  (66919955,732264924278,0), (67090055,215265961028,0), (68890500,671857791421,0), (73213655,122878059653,1), (74574455,396308919278,1), (74744555,761194469153,1), 
  (76105355,152740815653,1), (80698055,303921017903,1), (80868155,668806567778,1), (82399055,425238464153,1), (83759855,698669323778,1), (84199500,209918284546,0), 
  (86821655,211533116528,0), (89883455,606281422403,1), (91854000,419890787671,0), (96007055,513893521028,1), (97537955,270325417403,0), (99068855,26757313778,1), 
  (102130655,421505619653,1), (103661555,177937516028,1), (107163000,839835793921,0), (109785155,85549614653,0), (112846955,480297920528,1), (114377855,236729816903,1), 
  (114817500,167923783921,1), (117439655,631478122778,0), (118970555,387910019153,0), (120671555,509227465403,1), (125094155,295522117778,1), (126795155,416839564028,0), 
  (128155955,690270423653,1), (130126500,587868790171,0), (132748655,841450625903,1), (135810455,354314418653,1), (135980555,719199968528,1), (137781000,797841293296,0), 
  (143464955,18358413653,1), (148057655,169538615903,0), (151119455,564286921778,1), (151289555,47287958528,0), (153090000,335901786421,0), (157243055,471899020403,1), 
  (157413155,836784570278,0), (158773955,228330916778,1), (160744500,545874289546,0)
])
private lemma orb10_ok : OrbitValid orb10 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1273833185625, 61709734519, [
  (850500,546979519519,1), (1020600,134500202269,1), (1530900,170895436144,0), (1601555,289748316392,1), (2041200,207290670019,0), (2551500,243685903894,1), 
  (3402000,728955688894,0), (3572100,316476371644,0), (4082400,352871605519,1), (4153055,1017652993892,1), (4932900,838141390519,1), (5103000,425662073269,0), 
  (5953500,910931858269,0), (6123600,498452541019,1), (6633900,534847774894,0), (6704555,471724485767,1), (7144200,571243008769,0), (7484400,1020117559894,1), 
  (7654500,607638242644,0), (8505000,1092908027644,0), (8675100,680428710394,0), (9185400,716823944269,0), (9256055,1199629163267,0), (9695700,753219178144,0), 
  (10035900,1202093729269,0), (11056500,1051011394,1), (11226600,862404879769,1), (11736900,898800113644,0), (11807555,653700655142,0), (12247200,935195347519,1), 
  (12587400,110236713019,0), (12757500,971590581394,1), (13608000,183027180769,1), (13778100,1044381049144,0), (14288400,1080776283019,1), (14359055,107772147017,1), 
  (15138900,292212882394,1), (15309000,1153566750769,0), (16159500,365003350144,1), (16329600,1226357218519,1), (16839900,1262752452394,1), (16910555,835676824517,1), 
  (17350200,25314500644,0), (17690400,474189051769,1), (17860500,61709734519,1)
])
private lemma orb11_ok : OrbitValid orb11 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1273833185625, 555591538717, [
  (70655,150308880056,0), (510300,118848732217,0), (580955,1205770662431,0), (751055,708369132806,1), (1091255,987399259181,1), (1530900,519196304842,0), 
  (1601555,769027855931,1), (2041200,82453498342,1), (2281955,53254923056,0), (2551500,919543877467,1), (2622155,332285049431,0), (3061800,482801070967,0), 
  (3132455,113913646181,1), (3302555,890345302181,1), (3642755,1169375428556,1), (4082400,883148643592,0), (4153055,951004025306,1), (4592700,446405837092,1), 
  (4833455,235231092431,0), (5103000,9663030592,0), (5173655,514261218806,0), (5613300,846753409717,0), (5683955,295889815556,1), (5854055,1072321471556,1), 
  (6704555,1132980194681,1), (7144200,810358175842,1), (7384955,417207261806,0), (7654500,373615369342,1), (7725155,696237388181,0), (8164800,1210705748467,0), 
  (8235455,477865984931,1), (8405555,1254297640931,1), (8745755,259494581681,0), (9185400,337220135467,0), (9256055,41123178431,1), (9695700,1174310514592,0), 
  (10206000,737567708092,1), (10276655,878213557556,1), (10716300,300824901592,0), (10786955,659842154306,0), (10957055,162440624681,1), (11297255,441470751056,0), 
  (11736900,701172474217,0), (12247200,264429667717,1), (12487955,781159600556,1), (12757500,1101520046842,0), (12828155,1060189726931,1), (13267800,664777240342,0), 
  (13338455,841818323681,1), (13508555,344416794056,0), (13848755,623446920431,0), (14288400,1065124812967,0), (14359055,405075517181,0), (14798700,628382006467,0), 
  (15039455,963135769931,0), (15309000,191639199967,0), (15379655,1242165896306,0), (15819300,1028729579092,1), (15889955,1023794493056,1), (16060055,526392963431,1), 
  (16910555,587051686556,0), (17350200,992334345217,0), (17590955,1145111939306,1), (17860500,555591538717,1)
])
private lemma orb12_ok : OrbitValid orb12 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (1273833185625, 1023029450273, [
  (189000,1097167889648,0), (240755,1041474430639,1), (510300,1095819918023,1), (940055,902633353264,0), (1039500,793874274023,1), (1190700,343651751273,1), 
  (1360800,792526302398,0), (1431455,701785581139,1), (1601555,289306263889,0), (1620455,526549269889,0), (1701000,416442219023,1), (1771655,1150660132264,1), 
  (1790555,114069952639,0), (2211300,489232686773,1), (2400300,563371126148,1), (2452055,774576048889,0), (2551500,113148603398,1), (2740500,187287042773,0), 
  (3061800,185939071148,1), (3132455,398491965514,1), (3231900,634813622273,0), (3302555,1259845833889,1), (3472655,847366516639,1), (3491555,1084609522639,1), 
  (3591000,1157826612773,1), (3642755,434887199389,1), (3742200,707604090023,0), (3912300,1156478641148,1), (4082400,331520006648,1), (4323155,58803116014,0), 
  (4342055,296046122014,0), (4932900,28226391023,1), (5022455,1193795224264,1), (5292000,551239381523,0), (5443200,101016858773,1), (5613300,549891409898,0), 
  (5683955,580468134889,0), (5802300,624029849273,1), (5872955,405231823639,1), (6142500,247945765898,0), (6293700,1071556428773,1), (6534455,1065737919889,1), 
  (6652800,320736233648,1), (6874655,240779285389,0), (6893555,478022291389,1), (7044755,1102133153764,1), (7654500,841053280898,1), (7725155,726049070389,1), 
  (7843500,915191720273,1), (8164800,913843748648,0), (8235455,762444304264,1), (8405555,349964987014,1), (8505000,537759665273,0), (8594555,174728675764,0), 
  (8745755,798839538139,0), (8845200,161675581898,1), (9015300,610550133023,0), (9085955,1247714089264,0), (9204300,684688572398,1), (9355500,234466049648,1), 
  (9426155,422755454764,1), (9596255,10276137514,1), (9695700,1132215151898,1), (10035900,756131068523,1), (10125455,283914377389,1), (10276655,908025239764,0), 
  (10295555,1145268245764,1), (10395000,5310873398,1), (10716300,3962901773,1), (10786955,944420473639,0), (10886400,452837452898,0), (10905300,78101341148,0), 
  (11146055,356704845139,1), (11245500,975850443398,1), (11396700,525627920648,0), (11566800,974502471773,0), (11736900,149543837273,1), (11807555,1017210941389,1), 
  (11826455,1254453947389,0), (11977655,604731624139,0), (11996555,841974630139,0), (12096000,672556827773,1), (12147755,192252306889,0), (12247200,222334305023,1), 
  (12606300,745347295523,0), (12658055,228647540764,0), (12676955,465890546764,1), (12847055,53411229514,1), (12998255,677522091889,0), (13267800,367915240523,0), 
  (13338455,1126396643014,0), (13456800,442053679898,1), (13527455,951160331764,1), (13608000,1265664342773,1), (13948200,889580259398,1), (14188955,337833242389,0), 
  (14288400,513496176023,0), (14359055,1199187110764,1), (14377955,162596931139,1), (14529155,786707793514,1), (14968800,1035161194898,1), (15039455,823103027389,0), 
  (15138900,210202560398,1), (15157800,1109299634273,0), (15379655,1271977578514,1), (15549755,859498261264,0), (15649200,282993028148,0), (15889955,34539626764,0), 
  (15989400,1180742130398,0), (16060055,895893495139,1), (16159500,355783495898,0), (16230155,483414177889,1), (16249055,720657183889,1), (16400255,70934860639,1), 
  (16499700,1253532598148,0), (17010000,52489880273,0), (17080655,968683962889,0), (17199000,126628319648,1), (17350200,950238982523,1), (17590955,1005079196764,0), 
  (17761055,592599879514,0), (17860500,1023029450273,1)
])
private lemma orb13_ok : OrbitValid orb13 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (3821499556875, 3389571674633, [
  (70655,2162130187744,1), (1077300,1865015766758,1), (1318055,2352194186869,0), (2041200,3316781206883,0), (2551500,1387833811508,0), (2622155,3072011034619,0), 
  (3118500,1792225299008,0), (3132455,196787558494,1), (3642755,1143063639244,1), (3869555,3262075033744,1), (4082400,3243990739133,0), (4153055,2089339719994,1), 
  (5670000,3611986992758,0), (6180300,1683039597383,0), (7725155,1070273171494,1), (8235455,2016549252244,1), (8745755,2962825332994,0), (9185400,3062014569758,0), 
  (9256055,87601856869,0), (9695700,1133067174383,1), (10503455,277665855994,1), (10716300,1096671940508,1), (10773000,3430010823383,1), (11283300,1501063428008,0), 
  (11297255,51206622994,0), (11524055,2170218017494,0), (11736900,1060276706633,1), (12247200,2952828868133,1), (12757500,1023881472758,0), (13267800,2916433634258,0), 
  (13324500,1428272960258,0), (13338455,14811389119,0), (14359055,1907363550619,0), (15309000,2843643166508,0), (15379655,3799915712119,0), (15606455,2097427549744,0), 
  (15876000,3248034654008,1), (16627055,168480154369,1), (17350200,2770852698758,0), (17931155,888297002119,0), (18157955,3007308396619,1), (18370800,2734457464883,1), 
  (18937800,3138848952383,0), (18951755,2780849163619,1), (19391400,2698062231008,1), (19462055,3727125244369,0), (20482655,1798177848994,1), (20709455,95689686619,0), 
  (20922300,732719601758,1), (20992955,2744453929744,1), (21489300,1137111089258,1), (21503255,3690730010494,0), (21730055,1988241848119,1), (21942900,696324367883,1), 
  (22013555,815506534369,0), (22963500,659929134008,0), (23034155,2708058695869,1), (23260955,1005570533494,1), (23473800,2552481295508,0), (23530500,1064320621508,0), 
  (23544455,3654334776619,1), (24281555,2898122694994,0), (24565055,1725387381244,0), (25004700,587138666258,0), (26025300,550743432383,0), (26082000,2884082315258,0), 
  (26833055,3808003541869,0), (27556200,2406900360008,0), (28066500,477952964633,0), (28647455,1652596913494,1), (29157755,2598872994244,0), (29384555,896384831869,0), 
  (29597400,2334109892258,0), (30107700,405162496883,1), (30688655,1616201679619,1), (31128300,368767263008,0), (31198955,2562477760369,1), (31695300,773158750508,1), 
  (31709255,3508753841119,0), (32148900,332372029133,1), (32659200,2224924190633,1), (33169500,295976795258,0), (33679800,2188528956758,0), (33736500,700368282758,0), 
  (35210700,223186327508,1), (35791655,3435963373369,0), (36231300,186791093633,1), (36288000,2520129976508,0), (36301955,560739897244,1), (36812255,1507015977994,0), 
  (37251900,150395859758,1), (38343155,524344663369,1), (38569955,2643356057869,1), (39590555,714408662494,1), (39874055,3363172905619,1), (40313700,41210158133,1), 
  (40824000,1933762319633,0), (41334300,4814924258,0), (41391000,2338153807133,0), (43956455,3290382437869,1), (45416700,3680733545633,0), (45997655,3253987203994,0), 
  (46507955,378763727869,0), (47018255,1325039808619,0), (47245055,3444051203119,0), (47457900,3607943077883,0), (47968200,1678995682508,1), (48549155,342368493994,1), 
  (48775955,2461379888494,0), (48988800,1642600448633,0), (49059455,1288644574744,1), (49555800,2046991936133,0), (49796555,532432493119,0), (50080055,3181196736244,0), 
  (51030000,1569809980883,0), (51327455,3371260735369,0), (51540300,3462362142383,0), (51597000,1974201468383,1), (51610955,2198525421619,1), (52107300,45254073008,1), 
  (52631555,269578026244,0), (53581500,3389571674633,1)
])
private lemma orb14_ok : OrbitValid orb14 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (11464498670625, 913175328064, [
  (1091255,4454371078202,1), (3061800,4953046288189,1), (4592700,1240732432939,1), (5683955,10350398965952,1), (5953500,1762397451814,0), (13778100,1895846642689,0), 
  (14869355,10677956070827,1), (15309000,9648031458064,0), (18370800,2223403747564,0), (19462055,5109485287952,0), (19901700,9975588562939,0), (24054755,11005513175702,0), 
  (25855200,10824810686689,0), (26025300,6590831812564,0), (27556200,2878517957314,1), (28647455,5437042392827,1), (28917000,3400182976189,1), (30618000,6918388917439,1), 
  (33509700,3727740081064,1), (37832855,5764599497702,1), (41334300,3861189271939,1), (42425555,196128714827,1), (44396100,7901060232064,1), (45927000,4188746376814,1), 
  (47018255,6092156602577,1), (48988800,8228617336939,0), (50519700,4516303481689,0), (51610955,523685819702,0), (59535000,9405396565564,1), (59705100,5171417691439,1), 
  (60796355,851242924577,0), (61236000,1459103836189,1), (64127700,9732953670439,1), (65389055,6747270812327,0), (65828700,1786660941064,1), (67189500,2308325959939,1), 
  (67359600,9538845756439,0), (68890500,5826531901189,0), (69981755,1178800029452,1), (71952300,9866402861314,0), (74574455,7074827917202,1), (74844000,6675754024939,1), 
  (79606800,2769332255689,0), (81137700,10521517071064,0), (82498500,11043182089939,0), (83759855,7402385022077,1), (88352555,1833914239202,0), (90323100,11176631280814,0), 
  (92945255,7729942126952,0), (94915800,39689715064,0), (96446700,7791874530439,0), (97807500,8313539549314,0), (97977600,4079560675189,1), (99508500,367246819939,0), 
  (104101200,694803924814,1), (106723355,2489028448952,1), (110054700,1544026048564,0), (111316055,8385056336702,0), (111755700,5062231989814,1), (113116500,5583897008689,0), 
  (115908755,2816585553827,0), (117709200,5911454113564,1), (117879300,1677475239439,0), (119410200,9429660054814,1), (120501455,8712613441577,1), (120941100,5717346199564,0), 
  (125363700,10278882178564,1), (125533800,6044903304439,1), (128595600,10084774264564,0), (129686855,9040170546452,0), (133018200,3181811572939,1), (133188300,10412331369439,1), 
  (134279555,3471699763577,1), (136080000,7221682533064,0), (138872255,9367727651327,0), (140842800,3315260763814,0), (142373700,11067445579189,0), (143734500,124611927439,1), 
  (143904600,7355131723939,0), (145435500,3642817868689,0), (148327200,452169032314,1), (152650355,4126813973327,1), (153090000,8010245933689,0), (157243055,10022841861077,1), 
  (157682700,8337803038564,1), (159043500,8859468057439,0), (160744500,913175328064,1)
])
private lemma orb15_ok : OrbitValid orb15 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (11464498670625, 9695621891387, [
  (1091255,8478594786241,1), (1530900,4563893915012,0), (2622155,180481462741,0), (4153055,3346866809866,0), (5273100,2210335457762,1), (6804000,8543106152012,1), 
  (7654500,6965979350762,1), (9185400,1834251374387,1), (9596255,8235959893741,1), (11807555,7714294874866,1), (12658055,3104231917366,0), (13778100,9368064786512,1), 
  (14458500,5813463611387,0), (15309000,4236336810137,0), (16400255,5748952245616,0), (17250755,1138889288116,1), (19462055,617224269241,1), (22113000,3083821070762,1), 
  (22523855,6949994963491,0), (22963500,1506694269512,1), (24054755,10116380310616,1), (24494400,7839464963762,0), (28236600,5485906506512,1), (29767500,354178530137,0), 
  (30618000,10241550399512,1), (33240155,6185695052116,1), (33679800,11442593117387,0), (34771055,9352080399241,0), (35891100,2756263965887,0), (37832855,4220352422866,0), 
  (39363755,7386737769991,0), (39803400,2380179882512,0), (43276055,9109445506741,0), (45076500,6359392119512,0), (45487355,8587780487866,1), (47018255,289667164366,1), 
  (47457900,11115036012512,1), (47868755,7144102877491,1), (48988800,5983308036137,0), (50080055,6622437858616,1), (50930555,2012374901116,0), (52050600,7184350754012,1), 
  (52731000,3629749578887,1), (58585055,6379802966116,1), (59705100,4454708213387,0), (60796355,5858137947241,1), (62766900,5655750931262,0), (63858155,726409970866,1), 
  (64297800,524022954887,0), (65389055,3892795317991,0), (66239555,10747231031116,1), (66509100,3302192474012,1), (68040000,9634963168262,1), (68450855,10225566012241,1), 
  (69981755,1927452688741,1), (70421400,2926108390637,0), (71952300,9258879084887,1), (76545000,5328193826387,0), (79167155,9461266100866,0), (80698055,1163152777366,0), 
  (81548555,8017588490491,0), (82668600,7730279262137,0), (83349000,4175678087012,1), (85290755,10662308818741,0), (86821655,2364195495241,0), (87261300,3799594003637,0), 
  (88352555,5530580842366,1), (90323100,5000636721512,1), (91003500,1446035546387,0), (91414355,398852865991,0), (93384900,6201679439387,0), (93795755,10419673926241,0), 
  (96857555,5287945949866,1), (99068855,4766280930991,0), (100599755,7932666278116,0), (101039400,3472036898762,1), (101450255,3322603320616,1), (102570300,9804807593012,1), 
  (105632100,11005850310887,1), (109104755,7690031385616,1), (109785155,4001981019616,0), (110224800,7075165052387,0), (112436100,9853334571512,0), (113286600,8276207770262,1), 
  (114377855,2036638390366,0), (114817500,3144479793887,1), (115908755,5203023737491,0), (116348400,9477250488137,1), (116759255,592960779991,0), (117439655,8369409084616,1), 
  (118970555,71295761116,0), (119821055,6925731474241,1), (120090600,7123692030887,0), (120941100,5546565229637,0), (121621500,1991964054512,0), (123563255,9570451802491,1), 
  (125533800,1615879971137,0), (127475555,11293159539241,1), (127745100,4394049490262,1), (128595600,2816922689012,1), (130126500,9149693383262,1), (131217755,2473381196866,1), 
  (132068255,9327816909991,0), (136250100,87280148387,0), (136930500,7997177643887,1), (137341355,3674423914741,0), (138872255,6840809261866,1), (139311900,1288322866262,1), 
  (140403155,10007194608991,0), (140842800,7621093560512,1), (142784555,8563516998616,0), (144995855,8041851979741,0), (146966400,10023178996262,0), (148057655,2910124003366,1), 
  (150439055,1466446392991,0), (150708600,7669620539012,1), (151559100,6092493737762,0), (152650355,944781374116,0), (153090000,960765761387,0), (159213600,3362851197137,1), 
  (160304855,5312209439116,0), (160744500,9695621891387,0)
])
private lemma orb16_ok : OrbitValid orb16 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (11464498670625, 5335716455864, [
  (5953500,3212661146489,0), (7484400,6597417896864,1), (7654500,10795001537114,1), (9185400,2715259616864,1), (11807555,7444072477102,0), (15138900,592204307489,1), 
  (15309000,4789787947739,1), (19462055,10173715017727,1), (19901700,3479559528239,0), (21432600,6864316278614,0), (24494400,2169331108739,1), (27556200,8938844609489,1), 
  (30447900,46275799364,1), (32148900,7628616189989,0), (34771055,4168501428352,1), (35210700,2933631020114,1), (36741600,6318387770489,0), (38272500,9703144520864,1), 
  (42425555,6898143968977,0), (44396100,313174181114,0), (45756900,10964845961864,1), (47457900,7082687681864,0), (51880500,1574875622114,1), (52050600,5772459262364,1), 
  (55112400,1077474092489,0), (57734555,892930379602,0), (59535000,7034160703364,1), (65389055,3622572920227,1), (67189500,1028947113989,1), (67359600,5226530754239,1), 
  (68720400,4413703864364,0), (76374900,9872988945614,1), (76545000,2606073915239,0), (78075900,5990830665614,1), (80698055,9081858001477,1), (81137700,1295845495739,1), 
  (82668600,4680602246114,0), (84199500,8065358996489,0), (88352555,347001871477,1), (88792200,6755130576989,0), (90153000,5942303687114,0), (90323100,10139887327364,1), 
  (91854000,2060145407114,1), (93384900,5444902157489,0), (96446700,749916987614,0), (101039400,10904187238739,0), (103661555,5806286952727,1), (105462000,5396375178989,0), 
  (105632100,9593958819239,1), (106992900,8781131929364,1), (108693900,4898973649364,0), (111316055,8535929493352,1), (113116500,10855660260239,0), (113286600,3588745229864,1), 
  (116348400,10358258730614,1), (119410200,5663273560739,1), (124002900,4353045141239,0), (126625055,2530715903977,0), (127064700,11122558641989,1), (128425500,10309731752114,0), 
  (134279555,5260358444602,1), (134719200,5117345052614,1), (136080000,4304518162739,1), (136250100,8502101802989,0), (137781000,422359882739,1), (143904600,2496888213614,0), 
  (145435500,5881644963989,1), (149588555,10719643525852,1), (151389000,3758589654614,0), (152919900,7143346404989,0), (154620900,3261188124989,0), (157243055,1984787395852,0), 
  (159043500,9217874735864,0), (159213600,1950959705489,1), (160744500,5335716455864,1)
])
private lemma orb17_ok : OrbitValid orb17 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (64965492466875, 7943429899373, [
  (907200,38604392481623,1), (1020600,58678385921123,1), (1091255,61079998605064,1), (2111855,21481984149064,1), (2678855,50011803592189,0), (3132455,46849462159939,1), 
  (3969000,60878275613123,1), (4720055,35781267147064,0), (6010200,32417202722873,0), (6123600,52491196162373,1), (6194255,57986403725689,0), (7214855,18388389269689,0), 
  (7781855,46918208712814,0), (8164800,24030123272123,0), (9072000,54691085854373,0), (10206000,60534542848748,1), (11297255,54892808846314,1), (12247200,32073469958498,0), 
  (12884855,43824613833439,1), (13338455,40662272401189,0), (14926055,29594077388314,0), (15309000,54347353089998,0), (17420855,12201199510939,1), (18370800,11655743754623,0), 
  (19462055,62936155532689,1), (20412000,48160163331248,1), (21432600,33929626886123,0), (21503255,48705619087564,0), (22453200,19699090440998,1), (23090855,37637424074689,1), 
  (23473800,5468553995873,1), (23544455,34475082642439,1), (25132055,23406887629564,1), (25515000,41972973572498,1), (26535600,27742437127373,0), (27556200,13511900682248,0), 
  (28647455,31381487763064,0), (31638600,21555247368623,1), (31709255,42518429328814,1), (32659200,7324710923498,0), (32729855,2920414872814,1), (33296855,31450234315939,0), 
  (34771055,53655370894564,0), (35338055,17219697870814,1), (36812255,39424834449439,0), (37762200,1137521164748,0), (37832855,64792312460314,0), (38782800,51872477186498,0), 
  (38853455,25194298004314,1), (39690000,17567947301873,0), (42865200,59915823872873,0), (42935855,61698717580939,0), (43885800,45685287427748,1), (44793000,11380757543123,0), 
  (45927000,17224214537498,0), (47018255,33237644690689,0), (49059455,19007108245564,1), (52121255,30144049811314,0), (53141855,55511527822189,0), (53708855,19075854798439,1), 
  (54091800,33310907910248,1), (57040200,35510797602248,0), (58174200,41354254596623,0), (60102000,57784680733748,1), (60286055,38187396497689,1), (60853055,1751723473939,1), 
  (62143200,29323607843498,1), (62256600,49397601282998,1), (63277200,35167064837873,1), (65956055,63623621061439,1), (66339000,57440947969373,1), (67359600,43210411524248,0), 
  (67430255,20863265173189,1), (68380200,28979875079123,1), (68450855,46230743184064,1), (69400800,14749338633998,0), (70492055,32000206738939,0), (71059055,60530026182064,1), 
  (72462600,37023221765498,1), (74120855,6701475280939,0), (75411000,39223111457498,1), (75595055,28906611859564,0), (77452200,10762038567248,1), (79606800,2374959116498,0), 
  (80514000,33035921698748,0), (81265055,54342836423314,1), (81648000,38879378693123,1), (82739255,11582480535064,0), (83689200,10418305802873,0), (83759855,36949958545939,1), 
  (84709800,61153261824623,0), (84780455,62317436556814,0), (85617000,26848731939998,1), (85801055,22719422100814,1), (86751000,32692188934373,0), (87658200,63353151516623,0), 
  (88792200,4231116044123,1), (89812800,54966072065873,0), (90720000,20661542181248,0), (91471055,48155646664564,1), (93965855,30762768787189,0), (94915800,48778882307123,1), 
  (94986455,56130246798064,0), (96007055,16532232342064,0), (96574055,45062051785189,1), (97864200,50978771999123,1), (98048255,2301695896939,0), (99068855,27669173907814,0), 
  (100018800,42591692548373,0), (100926000,8287162663748,1), (101110055,13438637462689,0), (102967200,44791582240373,1), (103080600,64865575679873,0), (103151255,64173593484439,1), 
  (104101200,50635039234748,1), (104171855,24575579028439,1), (104738855,53105398471564,1), (105192455,49943057039314,1), (106029000,2099972904998,1), (106213055,10345042583314,1), 
  (106780055,38874862026439,1), (107163000,7943429899373,1)
])
private lemma orb18_ok : OrbitValid orb18 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (194896477400625, 60016048767497, [
  (1091255,599202197596,1), (2452055,111143659220596,1), (2721600,47435429591372,1), (4153055,54427753098721,1), (9185400,188090876773622,1), (11907000,175510257597497,0), 
  (15309000,13612125576872,1), (16400255,74845479302596,1), (17761055,185389936325596,0), (19462055,128674030203721,0), (22523855,182502581104846,1), (24494400,141686953582997,1), 
  (30618000,162104679786872,0), (33679800,74865304188497,0), (34771055,8023829908096,0), (37832855,61852380809221,1), (39803400,95283030392372,1), (42525000,82702411216247,1), 
  (45317255,85157462233846,1), (47018255,28441556111971,1), (48379055,138986013134971,1), (48988800,28461380997872,1), (50080055,82270107013096,1), (52050600,136118482800122,0), 
  (57834000,36298488025622,0), (63957600,56716214229497,1), (64297800,176953935207872,1), (65389055,156516384118096,0), (68450855,15448457618596,0), (70421400,2475184011122,1), 
  (76545000,22892910214997,0), (78997055,92582089944346,0), (80698055,35866183822471,1), (82668600,43310636418872,1), (86821655,143523285624721,1), (88452000,138387119044997,1), 
  (94306055,166828367049346,1), (99068855,163941011828596,1), (101039400,104563815030497,1), (103761000,91983195854372,0), (110224800,37742165635997,1), (113286600,145399267438247,0), 
  (114377855,43290811532971,1), (116348400,58159891839872,1), (117439655,97119362434096,0), (119070000,45579272663747,0), (123563255,9879986835721,1), (125533800,186234719845997,1), 
  (128595600,98995344247622,0), (137171255,140842170062596,0), (138872255,84126263940721,0), (140842800,139830796655372,1), (144995855,191783365742971,0), (146966400,160248522859247,1), 
  (148057655,50715439243471,0), (152480255,20191969766971,1), (153090000,180666249063122,0), (155542055,74020520668096,0), (155811600,168085629886997,1), (159213600,6187497866372,0), 
  (160304855,71133165447346,0), (162275400,113844599668622,1), (163366655,124961716348471,0), (167789255,94438246871971,1), (168399000,134262325872497,1), (172552055,91550891651221,1), 
  (174522600,154680052076372,0), (183708000,87858402681872,0), (184799255,111968617855096,0), (186160055,27616597477471,1), (186429600,75277783505747,0), (193984655,78557793157846,0), 
  (200108255,186214894960096,1), (201738600,28873860315122,0), (206231855,98975519361721,0), (208202400,169529307497372,0), (210924000,156948688321247,1), (213716255,122280600786346,1), 
  (220449600,15468282504497,0), (221540855,173221796466721,1), (223511400,123125384306747,1), (224602655,32153869967221,0), (226233000,110544765130622,1), (230726255,139810971769471,0), 
  (232356600,130962491334497,1), (232696800,56303734912247,0), (239911655,106400147072221,0), (241542000,64140841939997,0), (244334255,75876677595721,0), (246035255,19160771473846,0), 
  (247396055,129705228496846,0), (248005800,9899811721622,1), (249097055,72989322374971,0), (251067600,117556913523872,0), (252158855,126817873276096,1), (254129400,30317537925497,1), 
  (261344255,93407048578846,0), (262705055,9055028201221,0), (262974600,38154644953247,0), (263314800,158392365931622,0), (266376600,71152990333247,0), (270529655,59996223881596,1), 
  (275562000,4331340938747,1), (276653255,167653325683846,1), (278014055,83301305306221,0), (279715055,26585399184346,1), (281685600,24749067142622,1), (287469000,119825549768747,1), 
  (290261255,103719031510096,1), (290871000,152823895148747,1), (291962255,47003125388221,0), (293323055,157547582411221,1), (296994600,173241621352622,1), (298085855,154660227190471,1), 
  (300056400,86002245754247,1), (301147655,13592300690971,0), (305570255,177965308615096,0), (308901600,93839352781997,0), (312303600,126837698161997,0), (313394855,34010026894846,0), 
  (318087000,27017703387497,1), (321489000,60016048767497,1)
])
private lemma orb19_ok : OrbitValid orb19 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (194896477400625, 1, [
  (10276655,131732795832593,0), (19462055,142869737398343,1), (27286655,80172881176343,0), (28647455,154006678964093,0), (34771055,96465814207718,0), (42595655,33768957985718,1), 
  (43956455,107602755773468,0), (50080055,50061891017093,1), (51781055,44905899551468,0), (53141855,118739697339218,1), (59265455,61198832582843,1), (67090055,193398453761468,0), 
  (68450855,72335774148593,0), (71512655,141013580470718,0), (73213655,135857589005093,0), (82399055,146994530570843,0), (83759855,25931850957968,1), (89883455,163287463602218,1), 
  (96007055,105746598845843,1), (102130655,48205734089468,0), (103831655,43049742623843,1), (120501455,70479617220968,0), (128326055,7782760998968,1), (129686855,81616558786718,0), 
  (132748655,150294365108843,0), (135810455,24075694030343,0), (144995855,35212635596093,1), (148057655,103890441918218,0), (149758655,98734450452593,1), (158944055,109871392018343,0), 
  (160304855,183705189806093,0), (165067655,52330527261968,0), (166428455,126164325049718,1), (172552055,68623460293343,1), (174253055,63467468827718,1), (178675655,11082595536968,1), 
  (181737455,79760401859093,1), (187861055,22219537102718,1), (193984655,159575149746968,1), (203170055,170712091312718,0), (204871055,165556099847093,0), (220180055,119152176656468,0), 
  (226303655,61611311900093,0), (227664455,135445109687843,0), (239911655,20363380175093,0), (242973455,89041186497218,0), (250798055,26344330275218,0), (252158855,100178128062968,1), 
  (266107055,174836884485218,1), (267467855,53774204872343,0), (270529655,122452011194468,0), (273591455,191129817516593,1), (281416055,128432961294593,1), (282776855,7370281681718,1), 
  (285838655,76048088003843,1), (295024055,87185029569593,1), (301147655,29644164813218,0), (310333055,40781106378968,0), (316456655,178136719023218,1), (318157655,172980727557593,0), 
  (319518455,51918047944718,0), (321489000,1,1)
])
private lemma orb20_ok : OrbitValid orb20 := checkOrbit_sound (by decide +kernel)

private def orbitTable : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19, orb20]

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  valid_cons orb0_ok (valid_cons orb1_ok (valid_cons orb2_ok (valid_cons orb3_ok (valid_cons orb4_ok (valid_cons orb5_ok (valid_cons orb6_ok (valid_cons orb7_ok (valid_cons orb8_ok (valid_cons orb9_ok (valid_cons orb10_ok (valid_cons orb11_ok (valid_cons orb12_ok (valid_cons orb13_ok (valid_cons orb14_ok (valid_cons orb15_ok (valid_cons orb16_ok (valid_cons orb17_ok (valid_cons orb18_ok (valid_cons orb19_ok (valid_cons orb20_ok (fun _ h => nomatch h)))))))))))))))))))))

set_option maxRecDepth 4096 in
private def list21 : List ℕ := [6006, 8421, 13566, 15456, 15981, 21126, 25431, 40026, 41916, 45696, 46221, 49476, 51366, 53256, 53781, 55146, 62706, 63231, 70266, 74046, 77826, 82131, 83496, 87276, 91056, 92946, 98616, 102396, 108066, 109956, 112371, 115626, 117516, 119931, 121296, 121821, 125076, 126966, 128856, 130746, 131271, 136416, 138831, 140196, 143976, 148281, 150171, 155316, 157206, 159096, 167181, 169071, 174216, 176631, 181776, 183666, 186081, 187446, 195006, 196896, 197421]
set_option maxRecDepth 4096 in
private def list22a : List ℕ := [4116, 6531, 24906, 27321, 32466, 34881, 36246, 55671, 60816, 64596, 65121, 79716, 84021, 91581, 93471, 96726, 102921, 106176, 110481, 111846, 119406, 134526, 138306, 145866, 147756, 149646, 157731, 159621, 164766, 168546, 177996, 185556, 195531, 202566, 206346, 216321, 221466, 223356, 225246, 225771, 229026, 230916, 232806, 234696, 235221, 242781, 257376, 259266, 271131, 273021, 278166, 280056, 291921, 295176, 301371, 304626, 308931, 317856, 339171, 356181, 361326, 365106, 366996, 376446, 384006, 389676, 393981, 401016, 403431, 404796, 414771, 421806, 424221, 427476, 433146, 440706, 441231, 455826, 461496, 465276, 469581, 471471, 478506, 480921, 486066, 488481, 490371, 493626, 497931, 503076, 508746, 531426, 537621, 542766, 544656, 550326, 554631, 561666, 565446, 573006, 575421, 599466, 603246, 613221, 622146, 625926, 629706, 631596, 639681, 656166, 663726, 668031, 675066, 676956, 679371, 688821, 692076, 698271, 701526, 707196, 724731, 733656, 743106, 744996, 760116, 762006, 763896, 767676, 773346, 773871, 780906, 783321, 797916, 800331, 811671, 818706, 820596, 821121, 828156, 828681, 830046, 830571, 837606, 852726, 854616, 858396, 858921, 866481, 868371, 873516, 882966, 885381, 890526, 896721, 928326, 932106, 939666, 941556, 953421, 956676, 958566, 960456, 966126, 971796, 985026, 989331, 996366, 1000146, 1017156, 1019046, 1019571, 1024716, 1027131, 1029021, 1036581, 1047921]
set_option maxRecDepth 4096 in
private def list22b : List ℕ := [1051176, 1060626, 1064406, 1066821, 1071966, 1076271, 1081416, 1083831, 1085721, 1088976, 1093281, 1104096, 1121631, 1126776, 1138116, 1141896, 1151871, 1160796, 1170246, 1170771, 1177806, 1183476, 1185366, 1192926, 1198596, 1202376, 1208571, 1213716, 1217496, 1225056, 1249626, 1251516, 1255296, 1263381, 1270416, 1284171, 1291206, 1310106, 1329006, 1331421, 1336566, 1344126, 1348431, 1350321, 1353576, 1355466, 1357356, 1359246, 1366806, 1368696, 1383816, 1393266, 1407021, 1414056, 1419726, 1424031, 1425396, 1425921, 1448076, 1453746, 1454271, 1457526, 1461831, 1463721, 1468866, 1480731, 1495326, 1499631, 1500996, 1508556, 1518531, 1542576, 1552026, 1553916, 1557696, 1561476, 1565256, 1567671, 1574706, 1580376, 1595496, 1599276, 1605471, 1610616, 1612506, 1614396, 1623846, 1624371, 1631931, 1643271, 1646526, 1655976, 1662171, 1667316, 1671621, 1676766, 1679181, 1684326, 1688631, 1698081, 1707006, 1716981, 1728321, 1735356, 1737246, 1741026, 1747221, 1752366, 1759926, 1765596, 1775571, 1780716, 1790166, 1792581, 1793946, 1797726, 1809066, 1810956, 1813371, 1818516, 1820406, 1822296, 1822821, 1841721, 1846866, 1850646, 1854426, 1858206, 1860621, 1865766, 1867656, 1877631, 1879521, 1920576, 1926771, 1933806, 1935696, 1939476, 1943781, 1952706, 1962156, 1981581, 1986726, 1988616, 1991031, 1996176, 2002371, 2007516, 2011296, 2011821, 2015076, 2018856, 2028831, 2043426, 2049096, 2052876, 2056656, 2057181, 2059071, 2064216, 2066106, 2068521, 2077971, 2081226, 2085531, 2090676, 2122806, 2125221, 2130366, 2137926, 2147376, 2153046, 2156826, 2172471, 2175726, 2177616]
private def list22 : List ℕ := list22a ++ list22b
set_option maxRecDepth 4096 in
private def list23 : List ℕ := [2226, 11676, 23016, 26796, 36771, 44331, 72681, 81606, 89166, 129381, 162876, 178521, 187971, 191226, 200676, 204981, 233331, 242256, 263046, 263571, 266826, 287616, 290031, 298956, 299481, 310296, 327831, 332976, 336756, 344316, 346206, 351876, 374556, 376971, 408576, 419916, 423696, 431256, 431781, 433671, 469056, 497406, 535206, 546546, 556521, 559776, 563556, 582456, 584871, 588126, 590016, 592431, 597576, 601881, 607026, 622671, 630231, 654276, 659946, 667506, 684516, 696381, 736071, 741216, 753081, 771456, 790881, 862176, 877821, 894306, 894831, 899976, 904281, 905646, 923181, 934521, 943446, 947226, 962346, 972321, 979356, 998781, 1003926, 1009596, 1010121, 1022826, 1026606, 1028496, 1036056, 1056846, 1064931, 1073856, 1130556, 1145676, 1149981, 1155126, 1157016, 1158906, 1187781, 1194816, 1197231, 1225581, 1227471, 1234506, 1235031, 1255821, 1262856, 1265271, 1274721, 1279866, 1287426, 1291731, 1293621, 1296876, 1301181, 1302546, 1320081, 1340346, 1369221, 1381926, 1391376, 1395681, 1397046, 1412166, 1415946, 1421616, 1432956, 1433481, 1470756, 1473171, 1478316, 1482621, 1485876, 1489656, 1492071, 1523676, 1548771, 1555806, 1577121, 1584681, 1604946, 1614921, 1618176, 1620066, 1622481, 1631406, 1652196, 1652721, 1660281, 1688106, 1722126, 1745331, 1750476, 1756146, 1763706, 1773156, 1778826, 1788276, 1803396, 1803921, 1812846, 1829856, 1844976, 1851171, 1870071, 1882776, 1887081, 1888971, 1892226, 1915431, 1924356, 1931916, 1945671, 1950816, 1954596, 1958376, 1964571, 1971606, 1974021, 1977276, 1979166, 1992396, 2019381, 2045316, 2073666, 2076081, 2096346, 2132256, 2134146, 2144121, 2160606, 2162496, 2170056]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [7896, 17346, 17871, 30576, 34356, 43806, 58926, 68376, 72156, 74571, 100506, 101031, 140721, 153426, 166656, 172326, 176106, 193116, 210126, 215796, 254121, 270606, 282471, 348096, 358071, 363216, 370776, 386421, 391566, 399126, 414246, 429366, 452571, 457716, 462021, 476616, 499821, 507381, 516306, 526281, 569226, 574896, 612696, 618366, 620256, 627816, 632121, 639156, 651021, 660471, 669921, 686931, 695856, 705831, 714756, 729876, 748776, 754971, 758226, 786576, 788466, 796026, 801696, 805476, 811146, 816816, 824376, 826266, 838131, 849471, 865956, 875406, 887271, 913206, 951531, 969906, 981771, 986916, 994476, 1015266, 1053066, 1057371, 1092756, 1095171, 1098426, 1102731, 1111656, 1132971, 1140006, 1164576, 1168356, 1180221, 1208046, 1215606, 1218021, 1221276, 1223166, 1226946, 1246371, 1259076, 1272306, 1282281, 1325226, 1338456, 1363026, 1376256, 1378671, 1386231, 1400826, 1406496, 1416471, 1423506, 1444821, 1449966, 1461306, 1490181, 1527456, 1529871, 1535016, 1536906, 1538796, 1546881, 1567146, 1582266, 1589826, 1591716, 1594131, 1621956, 1648416, 1659756, 1669206, 1681071, 1690521, 1693776, 1699446, 1725906, 1733466, 1754256, 1766121, 1783131, 1816626, 1820931, 1830381, 1858731, 1875216, 1886556, 1896531, 1897896, 1905456, 1948926, 1964046, 2001846, 2009406, 2016966, 2020746, 2021271, 2028306, 2040171, 2049621, 2085006, 2087421, 2094981, 2103906, 2113881, 2119026, 2142231, 2149266, 2151156, 2163021, 2180031]

set_option maxRecDepth 4096 in
private lemma col21_ok : checkRows21 orbitTable list21 [
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,5),(11,0,4),(12,0,7),(15,0,10),(16,0,17),(4,0,9),(5,0,8),(8,0,22),(9,0,22),(10,0,6),(17,0,8),(13,0,9),(6,0,69),(14,0,46),(18,0,25),(19,0,10),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,5),(2,12,11),(11,18,42),(12,22,55),(15,19,31),(16,116,16),(4,81,25),(5,118,51),(8,15,53),(9,43,13),(10,5,16),(17,2,15),(13,92,33),(7,0,28),(14,51,109),(18,112,30),(19,71,78),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,5),(2,12,11),(11,21,42),(12,8,38),(15,26,49),(16,22,54),(4,7,64),(5,1,54),(8,46,33),(9,12,2),(10,33,53),(17,20,39),(13,115,44),(6,26,39),(14,4,102),(18,91,28),(19,12,29),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,5),(2,8,9),(11,38,29),(12,10,61),(15,32,58),(16,25,60),(4,10,106),(5,3,100),(8,19,13),(9,48,41),(10,19,46),(17,7,28),(13,111,86),(6,33,50),(14,5,121),(18,34,82),(19,13,33),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,3),(11,39,36),(12,28,24),(15,45,73),(16,13,51),(4,89,77),(5,121,106),(8,65,63),(9,61,58),(10,42,65),(17,23,47),(13,82,67),(7,10,12),(14,60,53),(18,85,33),(19,77,98),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,3),(11,43,36),(12,16,5),(15,53,4),(16,39,90),(4,20,119),(5,6,109),(8,19,40),(9,26,41),(10,66,18),(17,40,72),(13,103,83),(6,49,10),(14,11,44),(18,68,32),(19,22,45),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,5),(2,4,7),(11,33,16),(12,37,14),(15,78,34),(16,34,98),(4,103,56),(5,2,78),(8,15,55),(9,39,13),(10,62,22),(17,29,68),(13,68,24),(7,25,5),(14,66,3),(18,119,86),(19,88,2),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,5),(2,12,11),(11,30,42),(12,34,51),(15,30,16),(16,82,59),(4,38,70),(5,12,43),(8,0,27),(9,63,22),(10,33,14),(17,56,39),(13,77,114),(6,32,60),(14,18,79),(18,10,37),(19,41,87),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,5),(2,8,9),(11,2,29),(12,36,11),(15,40,25),(16,88,70),(4,41,115),(5,13,94),(8,46,8),(9,28,2),(10,19,7),(17,42,28),(13,75,30),(6,38,74),(14,20,92),(18,61,88),(19,44,95),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,5),(11,35,4),(12,39,59),(15,51,46),(16,100,87),(4,46,80),(5,16,53),(8,0,50),(9,33,22),(10,0,68),(17,14,8),(13,69,108),(6,48,19),(14,22,119),(18,51,90),(19,49,104),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,13),(11,37,10),(12,58,19),(15,62,56),(16,83,77),(4,6,54),(5,11,60),(8,42,28),(9,47,29),(10,15,10),(17,31,26),(13,43,93),(7,19,37),(14,78,48),(18,106,42),(19,118,50),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,1),(11,24,23),(12,43,42),(15,66,65),(16,110,109),(4,52,49),(5,18,15),(8,19,18),(9,42,41),(10,55,54),(17,62,61),(13,64,62),(6,64,43),(14,27,25),(18,38,92),(19,52,116),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,13),(11,40,10),(12,44,1),(15,72,75),(16,113,118),(4,55,91),(5,20,62),(8,0,4),(9,17,22),(10,45,47),(17,49,52),(13,63,105),(6,70,57),(14,28,40),(18,84,39),(19,54,120),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,5),(2,12,11),(11,12,42),(12,46,25),(15,80,84),(16,119,4),(4,57,18),(5,22,108),(8,46,59),(9,52,2),(10,33,38),(17,33,39),(13,60,22),(6,77,71),(14,29,63),(18,26,94),(19,57,4),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,5),(11,13,4),(12,0,50),(15,5,10),(16,105,115),(4,19,107),(5,14,115),(8,15,36),(9,65,13),(10,51,58),(17,53,58),(13,34,4),(7,30,22),(14,84,105),(18,81,44),(19,6,70),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,5),(2,8,9),(11,28,29),(12,48,49),(15,85,7),(16,120,15),(4,59,60),(5,24,25),(8,19,47),(9,21,41),(10,19,28),(17,22,28),(13,57,58),(6,82,2),(14,30,77),(18,74,41),(19,60,8),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,1),(11,6,23),(12,56,17),(15,24,47),(16,20,50),(4,68,114),(5,28,80),(8,0,52),(9,30,22),(10,55,72),(17,43,61),(13,47,98),(6,24,55),(14,34,12),(18,55,43),(19,68,28),(20,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,5),(2,8,9),(11,7,29),(12,10,41),(15,36,58),(16,6,41),(4,29,83),(5,21,86),(8,42,30),(9,44,29),(10,71,13),(17,60,5),(13,25,81),(7,6,14),(14,88,67),(18,110,100),(19,18,91),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,5),(2,4,7),(11,27,16),(12,62,47),(15,50,1),(16,37,85),(4,75,45),(5,31,5),(8,46,62),(9,49,2),(10,9,44),(17,64,19),(13,41,12),(6,46,27),(14,39,75),(18,31,45),(19,76,43),(20,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,3),(11,15,36),(12,2,31),(15,64,20),(16,45,107),(4,79,14),(5,34,93),(8,0,32),(9,59,22),(10,66,23),(17,34,72),(13,36,91),(6,63,53),(14,42,100),(18,18,47),(19,79,51),(20,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,13),(11,5,10),(12,6,15),(15,79,41),(16,57,3),(4,84,101),(5,37,49),(8,19,2),(9,66,41),(10,45,8),(17,9,52),(13,32,46),(6,76,80),(14,45,9),(18,2,49),(19,86,63),(20,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,3),(11,39,36),(12,28,24),(15,17,73),(16,53,11),(4,51,37),(5,33,19),(8,15,12),(9,16,13),(10,42,11),(17,73,47),(13,1,113),(7,36,1),(14,99,94),(18,54,105),(19,40,21),(20,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,5),(2,4,7),(11,9,16),(12,12,23),(15,11,70),(16,68,31),(4,92,110),(5,39,61),(8,19,25),(9,37,41),(10,9,63),(17,44,19),(13,28,42),(6,12,37),(14,49,61),(18,46,101),(19,94,73),(20,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,3),(11,43,36),(12,16,5),(15,23,4),(16,78,48),(4,96,76),(5,41,23),(8,46,64),(9,46,2),(10,66,48),(17,16,72),(13,21,2),(6,23,66),(14,54,90),(18,35,103),(19,100,82),(20,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,13),(11,32,10),(12,20,53),(15,38,22),(16,86,67),(4,102,42),(5,42,116),(8,0,34),(9,56,22),(10,45,29),(17,65,52),(13,17,78),(6,36,8),(14,56,114),(18,22,104),(19,103,93),(20,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,5),(2,12,11),(11,3,42),(12,22,13),(15,44,31),(16,94,75),(4,104,85),(5,45,30),(8,46,14),(9,25,2),(10,33,20),(17,51,39),(13,14,120),(6,42,21),(14,59,8),(18,69,52),(19,107,97),(20,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,5),(11,8,4),(12,26,21),(15,63,61),(16,108,106),(4,113,97),(5,47,36),(8,46,43),(9,4,2),(10,0,74),(17,10,8),(13,6,117),(6,61,62),(14,64,57),(18,109,107),(19,115,114),(20,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,1),(11,41,23),(12,30,3),(15,77,82),(16,117,1),(4,116,66),(5,52,4),(8,0,7),(9,10,22),(10,55,59),(17,57,61),(13,3,70),(6,75,6),(14,65,89),(18,97,108),(19,119,1),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,5),(2,8,9),(11,2,29),(12,36,11),(15,9,25),(16,8,30),(4,2,73),(5,55,10),(8,0,35),(9,54,22),(10,19,35),(17,17,28),(13,119,66),(6,11,44),(14,68,6),(18,24,56),(19,5,16),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,5),(2,4,7),(11,19,16),(12,37,35),(15,18,34),(16,14,40),(4,4,120),(5,57,48),(8,46,17),(9,24,2),(10,9,24),(17,3,19),(13,116,110),(6,17,59),(14,69,19),(18,71,111),(19,7,23),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,13),(11,37,10),(12,58,19),(15,33,56),(16,5,38),(4,86,16),(5,50,103),(8,65,49),(9,5,58),(10,15,39),(17,6,26),(13,85,10),(7,4,24),(14,112,93),(18,67,117),(19,74,89),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,1),(11,24,23),(12,43,42),(15,37,65),(16,27,65),(4,12,8),(5,63,58),(8,46,44),(9,3,2),(10,55,2),(17,36,61),(13,109,106),(6,35,18),(14,73,71),(18,113,57),(19,14,35),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,13),(11,40,10),(12,44,1),(15,43,75),(16,32,74),(4,17,53),(5,65,104),(8,19,29),(9,32,41),(10,45,69),(17,24,52),(13,107,23),(6,41,31),(14,74,86),(18,53,114),(19,17,38),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,5),(11,13,4),(12,0,50),(15,60,10),(16,24,73),(4,95,67),(5,56,26),(8,42,58),(9,18,29),(10,51,4),(17,27,58),(13,74,45),(7,17,9),(14,118,26),(18,50,121),(19,83,112),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,5),(2,8,9),(11,28,29),(12,48,49),(15,55,7),(16,42,96),(4,21,22),(5,67,68),(8,46,1),(9,40,2),(10,19,56),(17,71,28),(13,101,102),(6,54,56),(14,76,111),(18,40,116),(19,24,47),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,3),(11,31,36),(12,2,9),(15,67,20),(16,29,80),(4,100,112),(5,59,74),(8,15,45),(9,55,13),(10,42,73),(17,13,47),(13,72,87),(7,20,15),(14,120,41),(18,96,60),(19,85,117),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,5),(11,17,4),(12,52,33),(15,69,28),(16,49,114),(4,24,105),(5,69,29),(8,0,37),(9,51,22),(10,0,41),(17,45,8),(13,97,55),(6,68,1),(14,80,17),(18,27,118),(19,27,55),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,3),(11,34,36),(12,54,57),(15,76,39),(16,56,121),(4,26,30),(5,71,77),(8,46,21),(9,20,2),(10,66,31),(17,30,72),(13,95,100),(6,73,15),(14,81,35),(18,76,58),(19,30,61),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,1),(11,6,23),(12,56,17),(15,83,47),(16,58,10),(4,28,71),(5,73,120),(8,19,5),(9,60,41),(10,55,21),(17,18,61),(13,94,16),(6,79,29),(14,82,55),(18,16,120),(19,31,66),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,13),(11,22,10),(12,58,40),(15,3,56),(16,62,21),(4,31,117),(5,75,35),(8,0,61),(9,27,22),(10,45,12),(17,4,52),(13,90,51),(6,5,40),(14,83,70),(18,63,59),(19,34,69),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,5),(2,4,7),(11,25,16),(12,12,63),(15,13,70),(16,52,9),(4,111,87),(5,66,38),(8,42,38),(9,34,29),(10,62,34),(17,21,68),(13,59,39),(7,34,8),(14,2,116),(18,9,5),(19,99,19),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,5),(2,4,7),(11,27,16),(12,62,47),(15,21,1),(16,76,46),(4,36,5),(5,79,40),(8,0,11),(9,7,22),(10,9,67),(17,37,19),(13,84,48),(6,22,81),(14,85,108),(18,102,3),(19,39,80),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,13),(11,1,10),(12,20,32),(15,42,22),(16,69,44),(4,1,23),(5,72,95),(8,15,48),(9,53,13),(10,15,1),(17,41,26),(13,49,73),(7,7,32),(14,7,62),(18,99,8),(19,108,37),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,3),(11,15,36),(12,2,31),(15,35,20),(16,84,64),(4,39,93),(5,83,9),(8,19,54),(9,14,41),(10,66,52),(17,11,72),(13,76,8),(6,34,25),(14,87,16),(18,89,4),(19,42,90),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,13),(11,5,10),(12,6,15),(15,48,41),(16,97,81),(4,44,62),(5,85,97),(8,46,23),(9,19,2),(10,45,37),(17,59,52),(13,71,89),(6,45,52),(14,91,52),(18,79,6),(19,48,102),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,3),(11,39,36),(12,28,24),(15,74,73),(16,95,92),(4,11,121),(5,81,64),(8,42,39),(9,31,29),(10,42,40),(17,48,47),(13,40,31),(7,23,27),(14,13,10),(18,15,66),(19,121,58),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,1),(11,11,23),(12,30,45),(15,81,82),(16,99,103),(4,15,40),(5,82,111),(8,15,24),(9,8,13),(10,27,30),(17,32,35),(13,38,65),(7,26,31),(14,14,21),(18,62,13),(19,3,64),(20,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,1),(11,14,23),(12,18,29),(15,2,12),(16,2,19),(4,61,78),(5,88,114),(8,46,3),(9,36,2),(10,55,64),(17,54,61),(13,56,80),(6,3,47),(14,96,15),(18,48,11),(19,62,11),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,13),(11,32,10),(12,20,53),(15,8,22),(16,7,28),(4,63,3),(5,90,27),(8,19,56),(9,11,41),(10,45,57),(17,38,52),(13,53,121),(6,9,65),(14,97,33),(18,95,65),(19,65,15),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,5),(2,12,11),(11,3,42),(12,22,13),(15,15,31),(16,12,36),(4,65,47),(5,92,76),(8,0,41),(9,45,22),(10,33,49),(17,25,39),(13,50,37),(6,16,78),(14,98,50),(18,36,12),(19,67,20),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,5),(2,12,11),(11,26,42),(12,46,4),(15,52,84),(16,18,61),(4,33,72),(5,89,7),(8,15,26),(9,6,13),(10,5,36),(17,63,15),(13,18,54),(7,13,11),(14,23,38),(18,64,70),(19,25,105),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,5),(2,8,9),(11,44,29),(12,48,27),(15,57,7),(16,23,72),(4,35,118),(5,91,44),(8,65,6),(9,38,58),(10,71,25),(17,50,5),(13,15,99),(7,16,18),(14,24,58),(18,1,19),(19,26,109),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,5),(2,8,9),(11,2,29),(12,36,11),(15,68,25),(16,47,112),(4,82,34),(5,99,46),(8,19,57),(9,9,41),(10,19,61),(17,66,28),(13,35,112),(6,67,20),(14,101,47),(18,98,17),(19,81,53),(20,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,1),(11,20,23),(12,56,60),(15,86,47),(16,43,111),(4,43,50),(5,96,98),(8,42,16),(9,57,29),(10,27,70),(17,69,35),(13,5,13),(7,29,2),(14,31,113),(18,93,21),(19,36,9),(20,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,1),(11,24,23),(12,43,42),(15,6,65),(16,66,26),(4,90,88),(5,105,102),(8,0,66),(9,23,22),(10,55,26),(17,12,61),(13,29,26),(6,7,72),(14,106,104),(18,72,20),(19,92,72),(20,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,13),(11,40,10),(12,44,1),(15,14,75),(16,71,35),(4,94,13),(5,107,17),(8,46,51),(9,62,2),(10,45,17),(17,74,52),(13,27,61),(6,14,4),(14,107,1),(18,14,73),(19,96,75),(20,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,5),(11,13,4),(12,0,50),(15,29,10),(16,63,33),(4,58,27),(5,101,70),(8,65,9),(9,35,58),(10,51,32),(17,1,58),(13,118,88),(7,3,35),(14,37,72),(18,7,78),(19,46,32),(20,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,5),(2,8,9),(11,28,29),(12,48,49),(15,27,7),(16,79,55),(4,98,99),(5,112,113),(8,0,20),(9,1,22),(10,19,3),(17,46,28),(13,19,20),(6,28,30),(14,110,32),(18,115,75),(19,101,84),(20,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,1),(11,6,23),(12,56,17),(15,54,47),(16,101,91),(4,108,32),(5,117,32),(8,46,31),(9,15,2),(10,55,50),(17,67,61),(13,11,52),(6,51,83),(14,115,95),(18,87,77),(19,110,106),(20,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,13),(11,22,10),(12,58,40),(15,59,56),(16,104,102),(4,109,74),(5,119,84),(8,19,10),(9,50,41),(10,45,43),(17,55,52),(13,7,96),(6,58,13),(14,117,103),(18,29,23),(19,113,111),(20,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,5),(2,4,7),(11,25,16),(12,12,63),(15,71,70),(16,93,89),(4,69,48),(5,110,87),(8,65,60),(9,64,58),(10,62,60),(17,70,68),(13,104,79),(7,21,33),(14,43,36),(18,83,80),(19,59,56),(20,0,60),(0,0,0)]
] = true := by decide +kernel

private lemma column21 : ∀ r ∈ list21,
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 :=
  checkRows21_sound orbitTable_ok col21_ok

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 9450 ∈ ([2226, 4116, 6006, 6531, 7896, 8421] : List ℕ)) :
    q % 198450 ∈ list21 ∨ q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([2226, 4116, 6006, 6531, 7896, 8421] : List ℕ), ∀ j : Fin 231,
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
  ∀ r ∈ ([4116, 6531, 24906, 27321, 32466, 34881, 36246, 55671, 60816, 64596, 65121, 79716, 84021, 91581, 93471, 96726, 102921, 106176, 110481, 111846, 119406, 134526, 138306, 145866, 147756, 149646, 157731, 159621, 164766, 168546, 177996, 185556, 195531, 202566, 206346, 216321, 221466, 223356, 225246, 225771, 229026, 230916, 232806, 234696, 235221, 242781, 257376, 259266, 271131, 273021, 278166, 280056, 291921, 295176, 301371, 304626, 308931, 317856, 339171, 356181, 361326, 365106, 366996, 376446, 384006, 389676, 393981, 401016, 403431, 404796, 414771, 421806, 424221, 427476, 433146, 440706, 441231, 455826, 461496, 465276, 469581, 471471, 478506, 480921, 486066, 488481, 490371, 493626, 497931, 503076, 508746, 531426, 537621, 542766, 544656, 550326, 554631, 561666, 565446, 573006, 575421, 599466, 603246, 613221, 622146, 625926, 629706, 631596, 639681, 656166, 663726, 668031, 675066, 676956, 679371, 688821, 692076, 698271, 701526, 707196, 724731, 733656, 743106, 744996, 760116, 762006, 763896, 767676, 773346, 773871, 780906, 783321, 797916, 800331, 811671, 818706, 820596, 821121, 828156, 828681, 830046, 830571, 837606, 852726, 854616, 858396, 858921, 866481, 868371, 873516, 882966, 885381, 890526, 896721, 928326, 932106, 939666, 941556, 953421, 956676, 958566, 960456, 966126, 971796, 985026, 989331, 996366, 1000146, 1017156, 1019046, 1019571, 1024716, 1027131, 1029021, 1036581, 1047921] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ r ∈ ([1051176, 1060626, 1064406, 1066821, 1071966, 1076271, 1081416, 1083831, 1085721, 1088976, 1093281, 1104096, 1121631, 1126776, 1138116, 1141896, 1151871, 1160796, 1170246, 1170771, 1177806, 1183476, 1185366, 1192926, 1198596, 1202376, 1208571, 1213716, 1217496, 1225056, 1249626, 1251516, 1255296, 1263381, 1270416, 1284171, 1291206, 1310106, 1329006, 1331421, 1336566, 1344126, 1348431, 1350321, 1353576, 1355466, 1357356, 1359246, 1366806, 1368696, 1383816, 1393266, 1407021, 1414056, 1419726, 1424031, 1425396, 1425921, 1448076, 1453746, 1454271, 1457526, 1461831, 1463721, 1468866, 1480731, 1495326, 1499631, 1500996, 1508556, 1518531, 1542576, 1552026, 1553916, 1557696, 1561476, 1565256, 1567671, 1574706, 1580376, 1595496, 1599276, 1605471, 1610616, 1612506, 1614396, 1623846, 1624371, 1631931, 1643271, 1646526, 1655976, 1662171, 1667316, 1671621, 1676766, 1679181, 1684326, 1688631, 1698081, 1707006, 1716981, 1728321, 1735356, 1737246, 1741026, 1747221, 1752366, 1759926, 1765596, 1775571, 1780716, 1790166, 1792581, 1793946, 1797726, 1809066, 1810956, 1813371, 1818516, 1820406, 1822296, 1822821, 1841721, 1846866, 1850646, 1854426, 1858206, 1860621, 1865766, 1867656, 1877631, 1879521, 1920576, 1926771, 1933806, 1935696, 1939476, 1943781, 1952706, 1962156, 1981581, 1986726, 1988616, 1991031, 1996176, 2002371, 2007516, 2011296, 2011821, 2015076, 2018856, 2028831, 2043426, 2049096, 2052876, 2056656, 2057181, 2059071, 2064216, 2066106, 2068521, 2077971, 2081226, 2085531, 2090676, 2122806, 2125221, 2130366, 2137926, 2147376, 2153046, 2156826, 2172471, 2175726, 2177616] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H3 : Prop :=
  ∀ r ∈ ([2226, 11676, 23016, 26796, 36771, 44331, 72681, 81606, 89166, 129381, 162876, 178521, 187971, 191226, 200676, 204981, 233331, 242256, 263046, 263571, 266826, 287616, 290031, 298956, 299481, 310296, 327831, 332976, 336756, 344316, 346206, 351876, 374556, 376971, 408576, 419916, 423696, 431256, 431781, 433671, 469056, 497406, 535206, 546546, 556521, 559776, 563556, 582456, 584871, 588126, 590016, 592431, 597576, 601881, 607026, 622671, 630231, 654276, 659946, 667506, 684516, 696381, 736071, 741216, 753081, 771456, 790881, 862176, 877821, 894306, 894831, 899976, 904281, 905646, 923181, 934521, 943446, 947226, 962346, 972321, 979356, 998781, 1003926, 1009596, 1010121, 1022826, 1026606, 1028496, 1036056, 1056846, 1064931, 1073856, 1130556, 1145676, 1149981, 1155126, 1157016, 1158906, 1187781, 1194816, 1197231, 1225581, 1227471, 1234506, 1235031, 1255821, 1262856, 1265271, 1274721, 1279866, 1287426, 1291731, 1293621, 1296876, 1301181, 1302546, 1320081, 1340346, 1369221, 1381926, 1391376, 1395681, 1397046, 1412166, 1415946, 1421616, 1432956, 1433481, 1470756, 1473171, 1478316, 1482621, 1485876, 1489656, 1492071, 1523676, 1548771, 1555806, 1577121, 1584681, 1604946, 1614921, 1618176, 1620066, 1622481, 1631406, 1652196, 1652721, 1660281, 1688106, 1722126, 1745331, 1750476, 1756146, 1763706, 1773156, 1778826, 1788276, 1803396, 1803921, 1812846, 1829856, 1844976, 1851171, 1870071, 1882776, 1887081, 1888971, 1892226, 1915431, 1924356, 1931916, 1945671, 1950816, 1954596, 1958376, 1964571, 1971606, 1974021, 1977276, 1979166, 1992396, 2019381, 2045316, 2073666, 2076081, 2096346, 2132256, 2134146, 2144121, 2160606, 2162496, 2170056] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H4 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([7896, 17346, 17871, 30576, 34356, 43806, 58926, 68376, 72156, 74571, 100506, 101031, 140721, 153426, 166656, 172326, 176106, 193116, 210126, 215796, 254121, 270606, 282471, 348096, 358071, 363216, 370776, 386421, 391566, 399126, 414246, 429366, 452571, 457716, 462021, 476616, 499821, 507381, 516306, 526281, 569226, 574896, 612696, 618366, 620256, 627816, 632121, 639156, 651021, 660471, 669921, 686931, 695856, 705831, 714756, 729876, 748776, 754971, 758226, 786576, 788466, 796026, 801696, 805476, 811146, 816816, 824376, 826266, 838131, 849471, 865956, 875406, 887271, 913206, 951531, 969906, 981771, 986916, 994476, 1015266, 1053066, 1057371, 1092756, 1095171, 1098426, 1102731, 1111656, 1132971, 1140006, 1164576, 1168356, 1180221, 1208046, 1215606, 1218021, 1221276, 1223166, 1226946, 1246371, 1259076, 1272306, 1282281, 1325226, 1338456, 1363026, 1376256, 1378671, 1386231, 1400826, 1406496, 1416471, 1423506, 1444821, 1449966, 1461306, 1490181, 1527456, 1529871, 1535016, 1536906, 1538796, 1546881, 1567146, 1582266, 1589826, 1591716, 1594131, 1621956, 1648416, 1659756, 1669206, 1681071, 1690521, 1693776, 1699446, 1725906, 1733466, 1754256, 1766121, 1783131, 1816626, 1820931, 1830381, 1858731, 1875216, 1886556, 1896531, 1897896, 1905456, 1948926, 1964046, 2001846, 2009406, 2016966, 2020746, 2021271, 2028306, 2040171, 2049621, 2085006, 2087421, 2094981, 2103906, 2113881, 2119026, 2142231, 2149266, 2151156, 2163021, 2180031] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2705)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2705)).choose k) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h22a h22b h23 hrem q hq
  have hq' : q % 9450 ∈ ([2226, 4116, 6006, 6531, 7896, 8421] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 2705) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h
  · exact witness _ 21 (by decide) (by omega) (lift21 q (column21 _ h))
  · rcases split22 _ h with ha | hb
    · exact witness _ 22 (by decide) (by omega) (lift22 q (h22a _ ha))
    · exact witness _ 22 (by decide) (by omega) (lift22 q (h22b _ hb))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
