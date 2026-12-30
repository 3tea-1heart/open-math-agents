import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
import Mathlib.Tactic

/- Column-21 shared-orbit binary long-division proof and column-22/23 reduction
   for OeisA249609 progression 3240*q + 2801 on 10 classes mod 9450.
   Unconditionally proves 103/210 mod-198450 lifts via column 21 inline, and reduces the rest to
   H1 (0 finite column-22 checks), H2 (0 finite column-23 checks), and H3 (0 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1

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
  (1440,15913897,0), (2351,20216150,1), (2520,4274269,1)
])
private lemma orb1_ok : OrbitValid orb1 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (3564636075, 1005139903, [
  (360,1296130603,1), (1271,2869793219,0), (2351,760110644,1), (2520,3042074803,1), (2880,3333065503,0), (3791,323624594,0), 
  (4871,1778578094,1), (5040,1514373628,1), (5400,1805364328,1), (6311,1342092044,1), (7391,2797045544,1), (7560,3551308528,1), 
  (7920,277663153,0), (8831,2360559494,0), (9911,250876919,1), (10080,2023607353,0), (10440,2314598053,0), (11351,3379026944,1), 
  (12431,1269344369,0), (12600,495906178,1), (12960,786896878,0), (13871,832858319,0), (14951,2287811819,1), (15120,2532841078,0), 
  (15480,2823831778,0), (16391,1851325769,1), (17471,3306279269,0), (17640,1005139903,0)
])
private lemma orb2_ok : OrbitValid orb2 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (19249034805, 884131594, [
  (6480,15026279614,0), (22680,11883580054,0), (29160,6776693269,1), (45360,3633993709,1), (51840,17776141729,0), (57791,15465191642,1), 
  (68040,14633442169,1), (74520,9526555384,0), (90720,6383855824,1), (97200,1276969039,1), (103151,7215605297,0), (113400,17383304284,1), 
  (119880,12276417499,1), (136080,9133717939,1), (142560,4026831154,0), (158760,884131594,0)
])
private lemma orb3_ok : OrbitValid orb3 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (26723773125, 22775021747, [
  (216551,23293610131,0), (455771,8664145456,0), (1476371,16044997081,0), (1747451,21003001006,1), (2257751,11331540256,0), (2427851,8107720006,0), 
  (2768051,1660079506,0), (3007271,13754387956,1), (3517571,4082927206,1), (4027871,21135239581,1), (4298951,26093243506,1), (4469051,22869423256,0), 
  (4809251,16421782756,1), (4979351,13197962506,0), (5048471,1792318081,1), (5953500,10897789247,1), (6069071,9173169706,1), (6850451,4459712881,0), 
  (7530851,18288205006,0), (7871051,11840564506,1), (10151471,11972803081,1), (10422551,16930807006,1), (11172071,19353654706,0), (11613251,21087838381,0), 
  (12123551,11416377631,0), (12633851,1744916881,0), (12702971,17063045581,1), (13683600,17788469372,1), (14164751,26178080881,0), (14504951,19730440381,1), 
  (15015251,10058979631,1), (15185351,6835159381,0), (15254471,22153288081,0), (15525551,387518881,1), (16716251,4544550256,0), (16785371,19862678956,1), 
  (17566751,15149222131,0), (17736851,11925401881,0), (17860500,13867097372,0), (18077051,5477761381,0), (19607951,3187152256,0), (20118251,20239464631,1), 
  (20288351,17015644381,0), (20628551,10568003881,0), (20867771,22662312331,1), (22329551,5053574506,1), (22669751,25329707131,1), (22839851,22105886881,1), 
  (22908971,10700242456,1), (23814000,1989864872,0), (24439871,8409633331,0), (24710951,13367637256,0), (25460471,15790484956,1), (25731551,20748488881,0), 
  (26481071,23171336581,1), (26991371,13499875831,0), (27262451,18457879756,1), (27432551,15234059506,0), (28011971,20880727456,0), (28283051,25838731381,0), 
  (28522271,11209266706,1), (29984051,20324302006,0), (30324251,13876661506,1), (30494351,10652841256,0), (30563471,25970969956,0), (31073771,16299509206,0), 
  (31544100,8880544997,0), (31584071,6628048456,0), (32025251,8362232131,1), (32365451,1914591631,1), (32535551,25414544506,0), (32875751,18966904006,0), 
  (33045851,15743083756,0), (33386051,9295443256,1), (33625271,21389751706,0), (34576751,13452474631,0), (35721000,4959172997,1), (35937551,14385685756,1), 
  (37128251,18542717131,1), (37197371,7137072706,0), (37978751,2423615881,1), (38489051,19475928256,1), (38728271,4846463581,0), (39238571,21898775956,0), 
  (39748871,12227315206,0), (40019951,17185319131,1), (40190051,13961498881,1), (40530251,7513858381,1), (41279771,9936706081,0), (41674500,19805713622,1), 
  (42571451,22275561631,0), (43081751,12604100881,1), (43251851,9380280631,0), (43831271,15026948581,0), (44341571,5355487831,0), (44782751,7089671506,1), 
  (45122951,642031006,0), (45633251,17694343381,1), (46143551,8022882631,1), (46382771,20117191081,0), (46893071,10445730331,1), (47674451,5732273506,1), 
  (47844551,2508453256,1), (48423971,8155121206,0), (48695051,13113125131,1), (49404600,26696393747,0), (49444571,15535972831,1), (50396051,7598695756,0), 
  (51485771,3573902956,0), (53287751,6241297756,1), (53457851,3017477506,1), (53581500,22775021747,0)
])
private lemma orb4_ok : OrbitValid orb4 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (32662389375, 7456009772, [
  (8651,8134761331,0), (122051,28043265331,1), (132300,10359333272,1), (216551,1083832831,0), (235451,15289379956,1), (245700,17513951897,0), 
  (302400,4760066522,0), (396900,16165980272,0), (405551,12489746581,1), (500051,18192703456,0), (510300,23320598897,1), (567000,10566713522,0), 
  (575651,9690113206,1), (613451,5438818081,0), (699300,13470037022,0), (726851,25347322081,1), (783551,2639184706,1), (802451,16844731831,0), 
  (812700,20624655647,0), (850500,12122065397,0), (869400,7870770272,1), (963900,19276684022,1), (982800,15025388897,1), (1085951,1291213081,0), 
  (1096200,22180007522,1), (1142651,11245465081,1), (1152900,9426122147,0), (1247400,20832035897,1), (1256051,31153969081,0), (1417500,15232769147,0), 
  (1463951,24103040581,1), (1530900,22387387772,1), (1539551,15600450331,1), (1549800,18136092647,1), (1644300,29542006397,1), (1652951,2846564956,1), 
  (1719900,12536825897,1), (1823051,46931581,1), (1833300,19691444522,0), (1860851,28458025831,0), (1936451,19955435581,0), (1993151,29909687581,1), 
  (2106551,17155802206,0), (2144351,12904507081,0), (2211300,32652710147,0), (2219951,4401916831,0), (2230200,28401415022,1), (2276651,14356168831,1), 
  (2286900,15647529647,0), (2314451,10104873706,0), (2381400,27053443397,0), (2400300,22802148272,1), (2484551,7305240331,1), (2513700,29956766897,0), 
  (2560151,31465039456,1), (2570400,17202881522,1), (2597951,27213744331,1), (2673551,18711154081,1), (2768051,24414110956,0), (2786951,5957268706,1), 
  (2835000,23009528522,1), (2853900,18758233397,1), (2948400,30164147147,1), (2957051,3157635331,0), (2967300,25912852022,0), (2994851,31568729581,1), 
  (3051551,8860592206,0), (3070451,23066139331,1), (3080700,405081272,0), (3118500,24564880397,1), (3250800,27468203897,0), (3278351,16015210831,0), 
  (3345300,6211728272,1), (3364200,1960433147,0), (3402000,26120232272,1), (3410651,17466872581,1), (3420900,21868937147,0), (3448451,13215577456,1), 
  (3561851,461692081,1), (3628800,7767080147,1), (3637451,24621491206,0), (3685500,27675584147,1), (3694151,1913353831,1), (3704400,23424289022,0), 
  (3807551,21821857831,1), (3817800,30578907647,0), (3845351,17570562706,1), (3920951,9067972456,0), (3931200,5071136897,0), (3969000,29230936022,1), 
  (3977651,19022224456,0), (4091051,6268339081,0), (4128851,2017043956,1), (4261151,3468705706,1), (4271400,26534992772,0), (4298951,31879799956,1), 
  (4365900,5278517147,0), (4374551,23377209706,1), (4479300,12433135772,0), (4487951,10623324331,0), (4498200,8181840647,1), (4536000,32341639772,0), 
  (4554900,28090344647,0), (4582451,16326281206,0), (4658051,7823690956,0), (4668300,2582573897,1), (4695851,3572395831,0), (4762800,13988487647,1), 
  (4771451,27732194956,0), (4781700,9737192522,1), (4838400,29645696522,1), (4865951,772762456,0), (4932900,8389220897,1), (4951800,4137925772,1), 
  (4979351,20681266456,1), (5065200,11292544397,1), (5103000,2789954147,0), (5111651,22132928206,0), (5121900,31201048397,0), (5262851,5127747706,1), 
  (5319551,15081999706,1), (5432951,2328114331,0), (5499900,11499924647,0), (5518800,7248629522,1), (5546351,22236618331,0), (5621951,13734028081,0), 
  (5670000,5900657897,1), (5678651,23688280081,0), (5688900,1649362772,1), (5792051,10934394706,0), (5802300,8803981397,1), (5905451,30842898706,1), 
  (5915700,15958600022,1), (5953500,7456009772,0)
])
private lemma orb5_ok : OrbitValid orb5 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (32662389375, 7283522072, [
  (96671,30863307556,1), (170100,1684255322,1), (283500,8838873947,0), (396900,15993492572,1), (453600,3239607197,0), (493571,2555903431,0), 
  (567000,10394225822,1), (606971,22464407431,0), (777071,19664774056,1), (850500,11949577697,0), (890471,6910888681,1), (907200,31858081697,0), 
  (963900,19104196322,0), (1020600,6350310947,0), (1060571,4111255306,0), (1247400,20659548197,0), (1304100,7905662822,0), (1400771,31174377931,1), 
  (1530900,22214900072,1), (1627571,5666607181,1), (1684271,15620859181,0), (1740971,25575111181,0), (1967771,67340431,0), (2041200,5417099822,0), 
  (2081171,19975844431,0), (2097900,25325603822,1), (2154600,12571718447,1), (2251271,17176211056,0), (2268000,19726337072,0), (2364671,4422325681,0), 
  (2381400,26880955697,0), (2438100,14127070322,1), (2478071,24330829681,0), (2551500,21281688947,0), (2648171,21531196306,1), (2835000,22837040822,0), 
  (2891700,10083155447,0), (3045071,25886181556,0), (3101771,3178044181,1), (3118500,24392392697,0), (3158471,13132296181,0), (3215171,23086548181,0), 
  (3288600,18793125947,1), (3385271,20286914806,0), (3441971,30241166806,1), (3498671,7533029431,1), (3668771,4733396056,0), (3685500,27503096447,1), 
  (3742200,14749211072,1), (3782171,24641900056,0), (3855600,21903829697,0), (4065671,9088381306,1), (4235771,6288747931,0), (4365900,5106029447,1), 
  (4592700,19415266697,0), (4632671,10643733181,0), (4746071,30552237181,0), (4819500,1062114572,1), (4916171,27752603806,0), (4932900,8216733197,1), 
  (5142971,2244833056,1), (5159700,22525970447,0), (5199671,12199085056,1), (5216400,9772085072,1), (5313071,32107589056,0), (5369771,9399451681,1), 
  (5386500,4172818322,0), (5426471,19353703681,1), (5596571,16554070306,0), (5726700,25636674197,1), (5840100,128903447,0), (5953500,7283522072,1)
])
private lemma orb6_ok : OrbitValid orb6 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (97987168125, 29200446358, [
  (197291,7424092259,0), (273251,56406319784,1), (367391,75548504384,0), (556751,39297449159,1), (726851,9434693159,0), (737100,97013788108,1), 
  (783551,64805219909,1), (850500,24534390733,1), (907200,37288276108,1), (1047791,54084648509,1), (1177920,58677080083,1), (1190700,3070534858,1), 
  (1217891,24221892509,1), (1247400,15824420233,0), (1407251,85958005409,0), (1577351,56095249409,0), (1587600,92347732483,0), (1634051,13478608034,0), 
  (1688220,75474880333,0), (1701000,19868335108,0), (1757700,32622220483,0), (1858320,15749368333,1), (1974251,51740264159,1), (2028420,54011024458,1), 
  (2068391,70882448759,1), (2097900,11158364608,0), (2198520,92272680583,0), (2238491,41019692759,0), (2408591,11156936759,1), (2427851,4768637534,0), 
  (2438100,87681676858,0), (2538720,70808824708,0), (2551500,15202279483,0), (2654651,30276408284,0), (2748791,49418592884,1), (2824751,413652284,0), 
  (2948400,6492308983,0), (3088991,87680249009,1), (3231900,70261735858,0), (3288600,83015621233,0), (3389220,66142769083,0), (3402000,10536223858,0), 
  (3458700,23290109233,1), (3505151,76936964534,1), (3559320,6417257083,1), (3742200,87059536108,1), (3798900,1826253358,0), (3939491,36353637134,1), 
  (3958751,29965337909,0), (4082400,65595680233,0), (4128851,102581909,1), (4185551,55473108659,0), (4252500,5870168233,1), (4355651,25610352659,0), 
  (4409820,1751201458,1), (4525751,93734764784,1), (4579920,40012857583,1), (4619891,14889781259,0), (4639151,8501482034,0), (4649400,95147365858,1), 
  (4979351,46763138159,0), (5090220,56810657833,0), (5159700,13957997983,1), (5376251,42408152909,1), (5430420,35346801958,1), (5443200,77727424858,0), 
  (5489651,55162038284,1), (5499900,90481310233,0), (5600520,73608458083,0), (5640491,31687581509,1), (5783400,56263568983,1), (5829851,93423694409,0), 
  (5840100,69017454358,1), (5886551,50807053034,1), (5940720,52144602208,0), (6010200,9291942358,1), (6150791,40086481634,1), (6226751,89068709159,0), 
  (6340151,3835426409,1), (6350400,85815254608,1), (6451020,68942402458,0), (6510251,71959838534,0), (6661091,48485381759,1), (6680351,42097082534,0), 
  (6737051,97467609284,1), (6791220,47478546583,1), (6804000,89859169483,1), (6860700,4625886733,0), (6907151,67604853284,1), (6961320,85740202708,0), 
  (7131420,26014690708,0), (7144200,68395313608,1), (7200900,81149198983,1), (7360751,20633226659,0), (7511591,95145938009,1), (7654500,85193113858,1), 
  (7711200,97946999233,0), (7757651,16278241409,0), (7811820,81074147083,0), (7927751,84402653534,0), (8051400,76483143358,1), (8152020,59610291208,0), 
  (8191991,73682082134,1), (8211251,67293782909,0), (8438051,92801553659,0), (8561700,93280943608,1), (8608151,62938797659,0), (8778251,33076041659,1), 
  (9002520,54944235583,0), (9185400,37599346483,1), (9342720,33480379708,0), (9412200,88614887983,0), (9458651,11612185784,0), (9695700,54397146733,0), 
  (9752400,67151032108,0), (9853020,50278179958,0), (9892991,69016026509,0), (9912251,62627727284,1), (10082351,32764971284,1), (10139051,88135498034,1), 
  (10193220,28814324083,0), (10479251,28409986034,1), (10573391,47552170634,1), (10602900,62484976483,1), (10943100,41021120608,1), (11113200,79282776733,1), 
  (11159651,6946130159,1), (11329751,75070542284,1), (11383920,2684412583,0), (11396700,45065035483,0), (11423891,94212726884,0), (11793600,36355064983,0), 
  (11907000,61862835733,1), (12010151,53606686409,1), (12104291,72748871009,1), (12274391,42886115009,1), (12587400,18935123983,1), (12614591,81147771134,0), 
  (12644100,31689009358,0), (12690551,32142830534,1), (12954791,21422259134,0), (13030751,70404486659,1), (13084920,91339469458,0), (13097700,35732924233,0), 
  (13144151,83158372034,0), (13154400,48486809608,0), (13314251,53295616034,0), (13465091,29821159259,0), (13484351,23432860034,1), (13494600,27022953733,0), 
  (13541051,78803386784,1), (13664700,65284609858,1), (13805291,68082815384,1), (13881251,19077874784,1), (13975391,38220059384,1), (14288400,9603012733,1), 
  (14334851,70093416284,0), (14345100,22356898108,1), (14391551,27476774909,1), (14458500,47864668858,1), (14515200,60618554233,1), (14561651,95601187034,1), 
  (14655791,16756203509,1), (14825891,84880615634,1), (14956020,22281846208,1), (14995991,55017859634,0), (15195600,17690842483,1), (15296220,817990333,1), 
  (15309000,43198613233,0), (15365700,55952498608,0), (15412151,44274575159,0), (15636420,77341302583,0), (15676391,33554003759,1), (15695651,27165704534,1), 
  (15705900,34488642733,1), (15806520,17615790583,1), (15865751,95290116659,1), (16146720,94139102833,0), (16159500,38532557608,0), (16262651,90935131409,0), 
  (16316820,34413590833,0), (16432751,61072375409,0), (16486920,72675246958,1), (16499700,17068701733,1), (16526891,80214560009,0), (16546151,73826260784,1), 
  (16696991,50351804009,0), (16867091,20489048009,1), (16886351,14100748784,1), (16943051,69471275534,1), (16997220,89473047208,1), (17066700,46620387358,0), 
  (17113151,39608519534,0), (17167320,29747535208,1), (17207291,58750704134,1), (17283251,9745763534,0), (17350200,12402646108,0), (17396651,22499648909,1), 
  (17507520,8283679333,0), (17547491,97012360259,0), (17690400,88925958358,0), (17717591,67149604259,1), (17736851,60761305034,1), (17747100,3692675608,0), 
  (17793551,18144663659,1), (17860500,29200446358,0)
])
private lemma orb7_ok : OrbitValid orb7 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (115803016875, 105783736607, [
  (150660,111707809307,0), (660960,72003917807,0), (700931,32851812586,1), (896951,73385494411,1), (1211231,12999866836,1), (1407251,53533548661,1), 
  (1721531,108950937961,0), (2041200,62771187482,1), (2191860,68695260182,0), (2427851,13829657161,0), (2551500,23067295982,1), (2702160,28991368682,1), 
  (2938151,109780728286,1), (3061800,99166421357,1), (3212460,105090494057,0), (3448451,89928782536,1), (3572100,59462529857,1), (3722760,65386602557,0), 
  (3958751,70076836786,0), (4273031,9691209211,0), (4592700,95857763732,1), (4743360,101781836432,0), (4783331,105642280336,1), (4979351,30372945286,1), 
  (5103000,56153872232,1), (5489651,10520999536,1), (5613300,16449980732,0), (5803931,65938388836,0), (5999951,106472070661,1), (6123600,92549106107,0), 
  (6274260,98473178807,1), (6314231,46086443086,1), (6510251,86620124911,0), (6824531,26234497336,1), (7144200,13141323107,1), (7294860,19065395807,1), 
  (7334831,6382551586,1), (7654500,89240448482,0), (7805160,95164521182,0), (8041151,27064287661,0), (8164800,49536556982,0), (8315460,55460629682,0), 
  (8355431,82481676961,0), (8551451,7212341911,0), (8675100,9832665482,0), (8865731,62629731211,1), (9061751,103163413036,1), (9376031,42777785461,0), 
  (9695700,46227899357,1), (9846360,52151972057,0), (10082351,63459521536,0), (10206000,6524007857,1), (10356660,12448080557,1), (10592651,43607575786,1), 
  (10716300,82623133232,1), (10866960,88547205932,0), (10906931,99024965086,0), (11102951,23755630036,1), (11226600,42919241732,1), (11377260,48843314432,0), 
  (11417231,79173019336,1), (11927531,59321073586,1), (12247200,79314475607,0), (12397860,85238548307,1), (12437831,39469127836,1), (12633851,80002809661,1), 
  (12757500,39610584107,0), (13144151,60150863911,1), (13267800,115709709482,1), (13654451,40298918161,1), (13778100,76005817982,1), (13928760,81929890682,1), 
  (14164751,20446972411,1), (14479031,75864361711,1), (14798700,112401051857,0), (14949360,2522107682,1), (14989331,56012415961,1), (15185351,96546097786,0), 
  (15459660,78621233057,0), (15695651,76694152036,0), (15819300,32993268857,0), (15969960,38917341557,0), (16009931,16308524461,0), (16205951,56842206286,0), 
  (16329600,109092394232,0), (16480260,115016466932,0), (16520231,112259595586,0), (16716251,36990260536,0), (17030531,92407649836,1), (17350200,29684611232,1), 
  (17500860,35608683932,0), (17540831,72555704086,1), (17736851,113089385911,0), (17860500,105783736607,0)
])
private lemma orb8_ok : OrbitValid orb8 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (115803016875, 39294623024, [
  (46451,18578422327,0), (113400,8781447149,1), (424811,98734300402,0), (500051,73355087452,0), (850500,99953346149,1), (1275311,71162153527,0), 
  (1350551,45782940577,0), (1405440,112572928124,0), (1520651,109750321327,0), (1530900,32677307774,0), (1615511,83293898152,0), (1701000,44809052399,0), 
  (1747451,79237145452,0), (1915740,33165145124,0), (1955711,95425642777,0), (2030951,70046429827,1), (2085840,45296889749,0), (2125811,43590006652,1), 
  (2295911,107557387402,0), (2324700,50691110399,1), (2371151,82178174452,0), (2381400,93336030899,1), (2494800,62822855024,1), (2597951,51664998577,0), 
  (2664900,74954599649,0), (2881451,42474282952,0), (3106440,2284340624,0), (3146411,79985240527,0), (3175200,111349833524,0), (3221651,54606027577,0), 
  (3278351,75928487827,1), (3316511,28149604402,0), (3402000,50323481774,0), (3446640,26547829874,0), (3448451,24092851702,0), (3515400,19810305899,1), 
  (3616740,38679574499,0), (3618551,88060232452,1), (3786840,50811319124,1), (3902051,78869516827,1), (3996911,52413093652,1), (4025700,56205539774,1), 
  (4128851,48356340952,1), (4167011,577457527,1), (4195800,68337284399,1), (4365900,80469029024,0), (4467240,99338297624,0), (4469051,60488085577,0), 
  (4507211,12709202152,0), (4582451,103133006077,0), (4677311,76676582902,1), (4752551,51297369952,1), (4979351,20784194077,0), (5017511,88808327527,1), 
  (5046300,13192990649,1), (5147640,32062259249,0), (5216400,25324735274,0), (5317740,44194003874,0), (5319551,32915938702,0), (5357711,100940072152,1), 
  (5432951,75560859202,0), (5487840,56325748499,0), (5527811,49104436027,0), (5613300,92233145024,1), (5697911,113071816777,1), (5726700,61719969149,1), 
  (5773151,87692603827,0), (5829851,109015064077,0), (5896800,73851713774,0), (5953500,693617399,1), (5999951,57179427952,0), (6066900,85983458399,0), 
  (6168240,104852726999,0), (6453551,111956093077,1), (6463800,37088851274,0), (6548411,85499669902,0), (6577200,6575675399,1), (6633900,49220595899,0), 
  (6747300,18707420024,1), (6848640,37576688624,1), (7133951,20416565452,1), (7228811,109763159152,0), (7304051,84383946202,1), (7358940,73971922499,1), 
  (7398911,57927523027,1), (7474151,32548310077,1), (7484400,109879319024,1), (7530851,53870770327,1), (7569011,6091886902,0), (7597800,79366143149,1), 
  (7654500,6208046774,0), (7869240,110367156374,1), (7984451,108647435452,0), (8154551,56811799327,0), (8164800,42603280649,1), (8249411,30355376152,1), 
  (8278200,12090104774,1), (8334900,54735025274,0), (8381351,26298623452,1), (8419511,94322756902,0), (8448300,24221849399,1), (8551451,90266004202,0), 
  (8618400,36353594024,1), (8759711,106454501527,1), (8889840,67354607249,0), (9005051,29239652452,1), (9059940,79486351874,0), (9175151,93207033202,0), 
  (9231851,114529493452,1), (9270011,66750610027,0), (9355500,11722476149,0), (9401951,62693857327,1), (9468900,97012317149,0), (9610211,78882354652,0), 
  (9685451,53503141702,0), (9740340,12210313499,1), (9865800,48117710024,0), (9910440,24342058124,0), (9950411,91014099277,1), (10025651,65634886327,0), 
  (10035900,60249454649,0), (10082351,86957346577,0), (10120511,39178463152,1), (10149300,29736278774,0), (10206000,72381199274,0), (10250640,48605547374,0), 
  (10319400,41868023399,1), (10420740,60737291999,1), (10422551,99089091202,1), (10535951,25930994827,0), (10716300,108776433149,1), (10800911,63441952402,0), 
  (10829700,78263257274,1), (10932851,59385199702,1), (11056500,17236905524,1), (11101140,109264270499,1), (11169900,102526746524,1), (11271240,5592998249,1), 
  (11273051,71516944327,1), (11386451,114161864827,0), (11556551,62326228702,0), (11611440,29856487499,0), (11651411,35869805527,0), (11680200,23118963524,0), 
  (11726651,10490592577,0), (11953451,95780433577,0), (12123551,43944797452,1), (12331811,60133294777,0), (12407051,34754081827,0), (12417300,114290862524,0), 
  (12530700,83777686649,1), (12587400,10619590274,0), (12757500,22751334899,0), (12802140,114778699874,1), (12972240,11107427624,1), (13087451,59017571077,1), 
  (13142340,23239172249,0), (13257551,7181934952,0), (13437900,71278313399,1), (13484351,92471775952,1), (13551300,40765137524,0), (13721400,52896882149,1), 
  (13937951,31445424202,0), (13992840,83897895374,0), (14032811,4989001027,1), (14118300,4002275024,0), (14231700,89292116024,1), (14278151,43577168827,0), 
  (14288400,16134019649,1), (14334851,64899629077,1), (14401800,101423860649,1), (14503140,4490112374,1), (14504951,13063992952,1), (14571900,113555605274,1), 
  (14673240,16621856999,1), (14675051,77031373702,0), (14713211,29252490277,1), (14843340,28753601624,0), (15082200,34147822274,1), (15128651,16005021952,1), 
  (15252300,46279566899,0), (15422400,58411311524,0), (15563711,1680343402,0), (15638951,92104147327,1), (15932700,94806545399,0), (15979151,104235891952,1), 
  (16074011,77779468777,1), (16102800,106938290024,0), (16159500,33780193649,1), (16204140,10004541749,0), (16272900,3267017774,1), (16374240,22136286374,1), 
  (16489451,64532000452,0), (16584311,38075577277,0), (16659551,12696364327,0), (16714440,46399775624,1), (16829651,76663745077,1), (17010000,94438916774,1), 
  (17054640,70663264874,0), (17339951,36959853577,1), (17394840,94926754124,1), (17510051,100927234327,1), (17604911,74470811152,0), (17736851,70414058452,1), 
  (17803800,112452719399,1), (17860500,39294623024,1)
])
private lemma orb9_ok : OrbitValid orb9 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (293961504375, 291361629176, [
  (510300,100986559676,1), (1360800,175643449676,1), (1499580,200703871601,0), (2381400,88854815051,0), (2520180,113915236976,1), (3540780,27126602351,1), 
  (4422600,209239050176,1), (4932900,18863980676,0), (4979351,69774366523,0), (5071680,43924402601,1), (5103000,151379960426,0), (6463800,35661780926,1), 
  (7484400,242834650676,1), (7623180,267895072601,1), (8643780,181106437976,1), (8675100,288561995801,1), (9015300,259632450926,1), (9154080,284692872851,1), 
  (9525600,69257381426,1), (10035900,172843816301,1), (10206000,11398291676,0), (10716300,114984726551,1), (10724951,152104325773,0), (10932851,37111977148,1), 
  (11195280,111115603601,0), (11226600,218571161426,0), (11705580,214702038476,1), (12077100,293228051426,1), (12587400,102852981926,1), (13236480,231499838726,0), 
  (13267800,44993892176,0), (13778100,148580327051,0), (14118300,119650782176,0), (14257080,144711204101,0), (14628600,223237217051,1), (15138900,32862147551,1), 
  (15309000,165378127301,0), (15787980,161509004351,1), (16298280,265095439226,1), (16669800,49659947801,1), (17860500,95387292926,1), (18339480,91518169976,0), 
  (18370800,198973727801,1), (19731600,83255548301,0), (20241900,186841983176,1), (20412000,25396458551,0), (20890980,21527335601,1), (21401280,125113770476,0), 
  (21432600,232569328301,0), (22839851,265748702773,1), (22932180,141911570726,0), (23984100,162578493926,1), (24324300,133648949051,1), (25344900,46860314426,1), 
  (25515000,179376294176,0), (26025300,282962729051,0), (27896400,270830984426,0), (28545480,105516336851,1), (28576800,212971894676,1), (28585451,54117157648,0), 
  (28793351,233086313398,1), (29566080,18727702226,1), (29937600,97253715176,0), (30447900,200840150051,0), (31096980,35525502476,0), (31607280,139111937351,1), 
  (31978800,217637950301,1), (32489100,27262880801,0), (33138180,155909737601,1), (33169500,263365295426,1), (33648480,259496172476,1), (34530300,147647115926,1), 
  (34669080,172707537851,1), (35040600,251233550801,0), (36231300,2999391551,0), (36710280,293091772976,1), (37081800,77656281551,0), (37220580,102716703476,1), 
  (37592100,181242716426,1), (38241180,15928068851,1), (38272500,123383626676,1), (38751480,119514503726,0), (39261780,223100938601,1), (39633300,7665447176,1), 
  (40700351,167761534648,0), (40824000,53392792301,1), (41813280,153110104226,0), (41844600,260565662051,1), (42184800,231636117176,0), (42695100,41261047676,0), 
  (43375500,277363462301,1), (43885800,86988392801,1), (44364780,83119269851,1), (44396100,190574827676,1), (44736300,161645282801,0), (45756900,74856648176,1), 
  (45927000,207372627926,0), (46405980,203503504976,0), (46437300,16997558426,1), (46445951,250091493898,0), (46653851,135099145273,0), (47426580,116714870351,0), 
  (47798100,195240883301,0), (49467780,237099105476,0), (49839300,21663614051,0), (49978080,46724035976,0), (50349600,125250048926,0), (50859900,228836483801,0), 
  (52390800,245634284051,0), (52901100,55259214551,0), (53550180,183906071351,0), (53581500,291361629176,1)
])
private lemma orb10_ok : OrbitValid orb10 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (881884513125, 407801397946, [
  (1917551,792962087483,1), (4469051,93053743733,0), (4979351,305825880233,0), (5507471,408443553083,0), (7038371,164875449458,0), (9572051,457006082483,0), 
  (10100171,559623755333,0), (12123551,638982251858,0), (12611700,90242983696,0), (12633851,851754388358,1), (14692871,710803957583,1), (16716251,790162454108,0), 
  (19285571,861984159833,1), (19778051,303026246858,1), (20816471,618416056208,1), (21308951,59458143233,0), (21819251,272230279733,1), (22963500,155834394196,1), 
  (24370751,454206449108,0), (25409171,769596258458,0), (26940071,526028154833,1), (27432551,848954754983,1), (35087051,512998749983,0), (35575200,720160493071,1), 
  (36125471,828388559333,1), (36617951,269430646358,0), (37128251,482202782858,1), (39679751,664178952233,1), (43251851,389814881483,0), (45927000,785751903571,0), 
  (47334251,328222947233,1), (47844551,540995083733,1), (50396051,722971253108,1), (50906351,53858876483,0), (51926951,479403149483,0), (54988751,874151455358,0), 
  (55499051,205039078733,1), (57558071,64088647958,1), (58050551,387015248108,0), (58538700,468193489321,1), (58560851,599787384608,1), (59088971,702405057458,0), 
  (60091751,356219280983,0), (60619871,458836953833,1), (62643251,538195450358,1), (63153551,750967586858,0), (65705051,51059243108,0), (66215351,263831379608,1), 
  (67235951,689375652608,0), (68274371,122880948833,0), (68890500,533784899821,0), (71336171,517629254708,0), (72867071,274061151083,1), (73359551,596987751233,1), 
  (73869851,809759887733,0), (75400751,566191784108,1), (77952251,748167953483,1), (78990671,181673249708,1), (81014051,261031746233,1), (81502200,216226485571,0), 
  (81524351,473803882733,0), (82544951,17463642608,0), (83055251,230235779108,0), (85606751,412211948483,0), (86117051,624984084983,1), (86645171,727601757833,1), 
  (90199451,563392150733,1), (91237871,878781960083,0), (91854000,281817896071,0), (93261251,76255943483,0), (96833351,683776385858,1), (97853951,227436145733,1), 
  (98364251,440208282233,1), (98892371,542825955083,0), (101426051,834956588108,1), (101954171,55689747833,1), (103977551,135048244358,1), (104465700,846143994946,1), 
  (104487851,347820380858,1), (105508451,773364653858,1), (106546871,206869950083,1), (109080551,499000583108,0), (111139571,358050152333,1), (113673251,650180785358,1), 
  (114817500,29850892321,1), (116224751,832156954733,1), (117263171,265662250958,0), (119286551,345020747483,0), (120817451,101452643858,0), (121855871,416842453208,0), 
  (124917671,811590759083,0), (126448571,568022655458,1), (126941051,9064742483,1), (127429200,594176991196,0), (127451351,221836878983,1), (127979471,324454551833,1), 
  (128471951,647381151983,0), (129510371,80886448208,0), (131533751,160244944733,0), (134103071,232066650458,0), (134595551,554993250608,0), (135105851,767765387108,1), 
  (137164871,626814956333,1), (137781000,659768401696,1), (141757571,777995158583,1), (144819371,290858951333,1), (146842751,370217447858,1), (149412071,442039153583,1), 
  (150392700,342209987446,1), (150942971,198471049958,0), (151435451,521397650108,1), (154497251,34261442858,0), (155007551,247033579358,0), (155535671,349651252208,0), 
  (158597471,744399558083,0), (159089951,185441645108,1), (160744500,407801397946,0)
])
private lemma orb11_ok : OrbitValid orb11 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1273833185625, 578074811929, [
  (200880,321459528004,0), (240851,436591535642,0), (510300,614470045804,0), (711180,357854761879,0), (1020600,650865279679,0), (1530900,687260513554,0), 
  (2427851,1060509830642,1), (2792351,1164496213142,1), (3061800,796446215179,0), (3262680,539830931254,1), (3572100,832841449054,1), (3772980,576226165129,1), 
  (4082400,869236682929,0), (4793580,649016632879,0), (4979351,514581322517,1), (5103000,942027150679,1), (5303880,685411866754,0), (5343851,618567705017,0), 
  (5613300,978422384554,0), (5814180,721807100629,0), (6123600,1014817618429,1), (6324480,758202334504,0), (7345080,830992802254,1), (7530851,1242486000017,1), 
  (7654500,1124003320054,1), (7855380,867388036129,1), (7895351,72639196892,1), (8164800,1160398553929,1), (8365680,903783270004,1), (8675100,1196793787804,1), 
  (9185400,1233189021679,1), (9896580,1012968971629,1), (10082351,696557491892,1), (10206000,32146303804,0), (10406880,1049364205504,0), (10446851,800543874392,0), 
  (10716300,68541537679,1), (10917180,1085759439379,0), (11226600,104936771554,0), (11427480,1122154673254,1), (11736900,141332005429,1), (12633851,150628983767,1), 
  (12757500,214122473179,1), (12998351,254615366267,1), (13468680,1267735608754,1), (13778100,286912940929,1), (13978980,30297657004,1), (14288400,323308174804,1), 
  (14999580,103088124754,1), (15185351,878533661267,0), (15309000,396098642554,0), (15509880,139483358629,1), (15549851,982520043767,0), (15819300,432493876429,1), 
  (16020180,175878592504,1), (16329600,468889110304,0), (16530480,212273826379,0), (16839900,505284344179,1), (17551080,285064294129,1), (17736851,332605153142,0), 
  (17860500,578074811929,1)
])
private lemma orb12_ok : OrbitValid orb12 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (1273833185625, 853397821288, [
  (56700,436874589163,1), (226800,461138078413,0), (271260,1194036669838,1), (273251,402608328674,1), (311231,317698954124,0), (340200,901924799788,0), 
  (481331,329830698749,0), (726851,10348585799,1), (821531,354094187999,1), (896951,22480330424,0), (953651,451135307174,0), (1020600,998978756788,1), 
  (1077300,582455524663,1), (1123751,463267051799,1), (1291860,65784419713,1), (1331831,390489421874,0), (1463951,487530541049,1), (1501931,402621166499,0), 
  (1587600,655245992413,0), (1672031,414752911124,1), (1757700,679509481663,0), (1804151,511794030299,1), (1927800,703772970913,0), (1972260,162838376713,1), 
  (2427851,131666032049,1), (2438100,776563438663,0), (2522531,475411634249,1), (2551500,1217350160038,0), (2608200,800826927913,0), (2721600,1241613649288,0), 
  (2778300,825090417163,1), (2822760,284155822963,0), (2862731,499675123499,0), (3164951,608847987299,0), (3402000,64834420663,0), (3458700,922144374163,0), 
  (3503160,381209779963,0), (3505151,633111476549,0), (3572100,89097909913,0), (3673260,405473269213,1), (3713231,560333846624,0), (3788651,228719989049,1), 
  (3843360,429736758463,0), (4015451,669506710424,0), (4053431,584597335874,0), (4128851,252983478299,0), (4139100,1019198331163,1), (4252500,186151866913,1), 
  (4298951,265115222924,0), (4309200,1043461820413,1), (4353660,502527226213,0), (4355651,693770199674,1), (4479300,1067725309663,0), (4525751,705901944299,0), 
  (4733831,633124314374,0), (4863960,575317693963,1), (4979351,313642201424,0), (4989600,1140515777413,0), (5103000,307469313163,1), (5149451,325773946049,1), 
  (5204160,623844672463,1), (5206151,754428922799,1), (5376251,766560667424,0), (5489651,350037435299,1), (5544360,672371650963,1), (5714460,696635140213,1), 
  (5716451,790824156674,0), (6054660,745162118713,1), (6056651,815087645924,1), (6180300,36527016538,0), (6224760,769425607963,0), (6264731,742310015999,0), 
  (6293700,477313737913,0), (6394860,793689097213,0), (6434831,754441760624,1), (6564960,817952586463,1), (6604931,766573505249,0), (6680351,434959647674,0), 
  (6690600,109317484288,0), (6775031,778705249874,1), (6804000,550104205663,0), (6974100,574367694913,0), (7075260,890743054213,0), (7077251,887878113674,0), 
  (7144200,598631184163,1), (7190651,471354881549,1), (7245360,915006543463,1), (7285331,815100483749,0), (7530851,495618370799,1), (7541100,230634930538,1), 
  (7625531,839363972999,1), (7700951,507750115424,1), (7711200,254898419788,0), (7757651,936405092174,0), (7925760,1012060500463,1), (7927751,948536836799,1), 
  (7965731,863627462249,1), (8095860,1036323989713,0), (8135831,875759206874,1), (8267951,972800326049,1), (8305931,887890951499,0), (8391600,351952376788,0), 
  (8476031,900022696124,0), (8551451,568408838549,0), (8776260,1133377946713,0), (9116460,1181904925213,0), (9118451,1033459049174,0), (9231851,616935817049,1), 
  (9326531,960681419249,1), (9355500,914056544413,0), (9412200,497533312288,0), (9458651,1057722538424,0), (9525600,938320033663,0), (9628751,1069854283049,1), 
  (9695700,962583522913,1), (9742151,653331050924,0), (9796860,5125696588,1), (9836831,997076653124,0), (10006931,1009208397749,0), (10092600,594587269288,1), 
  (10262700,618850758538,1), (10376100,1059637479913,1), (10546200,1083900969163,1), (10687331,1057735376249,1), (10817460,150706632088,1), (10819451,1154776495424,0), 
  (10943100,715904715538,0), (11027531,1081998865499,0), (11056500,1156691436913,1), (11113200,740168204788,0), (11157660,199233610588,1), (11159651,1179039984674,0), 
  (11283300,764431694038,1), (11329751,1191171729299,1), (11396700,1205218415413,1), (11443151,774648497174,0), (11667960,272024078338,0), (11669951,1215435218549,0), 
  (11793600,837222161788,0), (11907000,4175697538,1), (12010151,1239698707799,0), (12133800,885749140288,1), (12180251,1251830452424,1), (12293651,835307220299,1), 
  (12520451,2260756049,1), (12644100,958539608038,1), (12757500,125493143788,0), (12814200,982803097288,0), (12858660,441868503088,1), (12927600,149756633038,1), 
  (12984300,1007066586538,1), (13030751,38655989924,0), (13144151,895965943424,0), (13198860,490395481588,0), (13408931,1251843290249,1), (13484351,920229432674,0), 
  (13494600,1079857054288,0), (13654451,932361177299,1), (13711151,87182968424,1), (13919231,14405338499,1), (14221451,123578202299,1), (14334851,980888155799,0), 
  (14345100,1201174500538,0), (14429531,50800572374,1), (14458500,368128036288,0), (14515200,1225437989788,0), (14685300,1249701479038,1), (14769731,75064061624,0), 
  (14899860,733030374088,1), (15069960,757293863338,1), (15071951,184236925424,0), (15185351,1041546878924,0), (15365700,72922250413,1), (15412151,208500414674,1), 
  (15479100,513708971788,0), (15580260,830084331088,0), (15582251,220632159299,1), (15620231,135722784749,0), (15695651,1077942112799,0), (15920460,878611309588,0), 
  (16035851,1102205602049,1), (16130531,172118018624,1), (16159500,610762928788,0), (16216200,194239696663,1), (16260660,927138288088,1), (16262651,269159137799,1), 
  (16329600,635026418038,0), (16386300,218503185913,1), (16432751,281290882424,0), (16600860,975665266588,1), (16640831,208513252499,1), (16772951,305554371674,1), 
  (16810931,220644997124,1), (16886351,1162864325174,0), (16896600,291293653663,1), (17056451,1174996069799,1), (17113151,329817860924,1), (17236800,339820632163,1), 
  (17321231,257040230999,1), (17350200,780607353538,0), (17396651,1199259559049,1), (17451360,1096982712838,0), (17621460,1121246202088,1), (17623451,366213094799,0), 
  (17831531,293435464874,1), (17860500,853397821288,1)
])
private lemma orb13_ok : OrbitValid orb13 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (3821499556875, 478437506873, [
  (56160,3436580494673,1), (1076760,3400185260798,1), (1237151,3725079381004,1), (1360800,429910528373,0), (1627031,1589006517079,1), (1871100,2322462689873,1), 
  (2041200,405647039123,1), (2137331,2535282597829,0), (2427851,837724160254,1), (2551500,2298199200623,0), (2607660,1434842631548,0), (2891700,2286067455998,1), 
  (2938151,1784000241004,0), (3117960,3327394793048,1), (3448451,2730276321754,0), (3572100,2261803966748,1), (3628260,1398447397673,1), (3788651,813460671004,0), 
  (4138560,3290999559173,0), (4298951,1759736751754,1), (4422600,320724826748,0), (4688831,3445163444704,1), (4979351,1747605007129,0), (5443200,284329592873,1), 
  (5999951,3640157168629,0), (7654500,2116223031248,0), (7750631,1479820815454,1), (8041151,3603761934754,1), (8731260,1216471228298,1), (8891651,2633222364754,0), 
  (9525600,138748657373,0), (10082351,3567366700879,1), (10546200,102353423498,0), (10772460,1143680760548,1), (11566800,65958189623,1), (11793060,1107285526673,0), 
  (11833031,1407030347704,1), (11953451,667879735504,0), (12077100,1958510351123,0), (12247200,41694700373,0), (12463751,1614155816254,1), (12633851,655747990879,1), 
  (12757500,1934246861873,1), (12853631,3299582509204,1), (13994651,631484501629,1), (14118300,1885719883373,0), (14344560,2927047220423,1), (15185351,1565628837754,0), 
  (15365160,2890651986548,0), (15405131,387963799204,0), (15649200,3741876810998,0), (15695651,2511904918504,1), (16205951,3458180999254,0), (16329600,3717613321748,0), 
  (16425731,2280515960704,1), (16546151,1541365348504,1), (17180100,1776534181748,1), (17350200,3681218087873,0), (17860500,1752270692498,1), (17916660,888914123423,1), 
  (18200700,1740138947873,1), (18426960,2781466284923,0), (18937260,852518889548,0), (18977231,3190396807579,1), (19221300,1703743713998,1), (19487531,315173331454,0), 
  (19607951,3397522276129,1), (19731600,3596295875498,0), (19997831,1261449412204,0), (20118251,522298800004,1), (20412000,3572032386248,0), (20468160,2708675817173,0), 
  (20798651,510167055379,1), (21432600,3535637152373,1), (21488760,2672280583298,1), (21649151,3361127042254,1), (21772800,3523505407748,0), (21999060,743333187923,0), 
  (22159451,485903566129,0), (22283100,1594558012373,1), (22549331,2171330259079,0), (22669751,1432179646879,1), (22839851,473771821504,0), (22963500,1570294523123,1), 
  (23019660,706937954048,0), (23059631,3117606339829,1), (23303700,1558162778498,1), (24550560,2563094881673,1), (24590531,2134935025204,0), (25221251,2342060493754,1), 
  (25515000,3390056216873,0), (25611131,205987629829,1), (25855200,3377924472248,0), (25901651,2329928749129,1), (26081460,597752252423,1), (26411951,3276204829879,0), 
  (26591760,2490304413923,1), (26631731,2098539791329,1), (26752151,1359389179129,1), (27142031,3044815872079,0), (27262451,2305665259879,1), (27386100,1412581842998,0), 
  (27556200,3317265749123,1), (27772751,3251941340629,0), (28066500,1388318353748,1), (28122660,524961784673,1), (29087100,1351923119873,0), (29183231,3008420638204,0), 
  (29303651,2269270026004,0), (29427300,1339791375248,0), (29653560,2381118712298,0), (29813951,3215546106754,1), (30203831,1079473242829,1), (30324251,340322630629,1), 
  (30958200,3195948302873,0), (31514951,1274466966754,1), (31638600,3171684813623,0), (31855151,3179150872879,1), (31978800,3159553068998,1), (32205060,379380849173,0), 
  (32365451,303927396754,0), (32489100,1230605673623,0), (32755331,1989354089704,0), (33225660,342985615298,0), (33265631,2935630170454,0), (33509700,1194210439748,0), 
  (33556151,1238071732879,1), (34190100,1169946950498,1), (34286231,1006682775079,1), (34530300,1157815205873,1), (34756560,2199142542923,1), (34916951,1213808243629,0), 
  (35040600,3050367367373,1), (35306831,2899234936579,0), (35597351,1201676499004,1), (35817131,24011460454,0), (36061200,3013972133498,1), (36287460,233799913673,1), 
  (37468451,2123689090504,0), (37978751,3069965171254,0), (38148851,2111557345879,1), (38659151,3057833426629,1), (39293100,987970781123,0), (39509651,2087293856629,1), 
  (39633300,975839036498,0), (40019951,3033569937379,0), (40143600,2868391197998,0), (40409831,897497073454,0), (40530251,158346461254,0), (40824000,2844127708748,0), 
  (41164200,2831995964123,0), (41210651,146214716629,1), (41720951,1092490797379,1), (41940731,3736325315704,1), (42451031,861101839579,0), (42571451,121951227379,1), 
  (42865200,2771337240998,1), (42961331,1807377920329,1), (43081751,1068227308129,1), (43431660,3800532833423,0), (43471631,2753654001079,0), (43715700,830258100998,1), 
  (44452260,3764137599548,0), (44492231,824706605704,0), (44612651,85555993504,0), (44736300,793862867123,1), (45002531,1770982686454,1), (45122951,1031832074254,1), 
  (45246600,2686415028623,1), (45416700,769599377873,1), (45512831,2717258767204,1), (45633251,1978108155004,0), (45803351,1019700329629,0), (45927000,2662151539373,1), 
  (46493460,3691347131798,1), (46947600,2625756305498,1), (47003760,1762399736423,0), (47164151,995436840379,0), (47287800,2613624560873,1), (47554031,2680863533329,1), 
  (47674451,1941712921129,1), (48184751,2887989001879,1), (48354851,1929581176504,0), (48478500,660413676248,1), (48534660,3618556664048,1), (48574631,751916137954,0), 
  (49715651,1905317687254,0), (50349600,2504438859248,0), (50736251,3797869848754,1), (50906351,2839462023379,1), (51086160,1616818800923,1), (51370200,2468043625373,0), 
  (51416651,3785738104129,0), (51596460,3509370962423,0), (51926951,910514628004,0), (52050600,2443780136123,1), (52106760,1580423567048,1), (52267151,2815198534129,0), 
  (52390800,2431648391498,0), (52617060,3472975728548,1), (52657031,679125670204,1), (52901100,502700996123,1), (53071200,2407384902248,1), (53167331,1625401750954,1), 
  (53457851,3749342870254,0), (53581500,478437506873,1)
])
private lemma orb14_ok : OrbitValid orb14 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (11464498670625, 8156196541219, [
  (386651,9437485210562,0), (510300,6918758589469,1), (1530900,4443882685969,0), (2198340,6901658606569,0), (4979351,3869014427687,1), (5260140,10941529566694,1), 
  (6791040,7229215711444,1), (7654500,1059125935594,0), (8164800,11286186654469,0), (8872211,2097086469887,0), (9572051,9765042315437,1), (9695700,7573872799219,0), 
  (12914640,3844458961069,1), (13464911,7993114357637,0), (14288400,7901429904094,0), (14445540,132145105819,1), (15309000,5426554000594,0), (15819300,4189116048844,0), 
  (16839900,1714240145344,0), (18057611,2424643574762,0), (18370800,9466424960719,0), (18757451,10092599420312,1), (20569140,8211887026069,1), (22650311,8320671462512,0), 
  (22963500,9793982065594,1), (23473800,8556544113844,1), (27942851,10420156525187,1), (29597400,5171787363469,0), (30618000,2696911459969,1), (31128300,1459473508219,0), 
  (31835711,8648228567387,0), (32148900,10449096275344,0), (32535551,4851685742312,0), (34347240,9194558340694,1), (36428411,3079757784512,0), (37251900,9539215428469,0), 
  (37409040,1769930630194,0), (38272500,7064339524969,1), (38782800,5826901573219,0), (41021111,8975785672262,0), (42001740,2097487735069,1), (43532640,9849672550444,1), 
  (45063540,6137358695194,0), (45613811,3407314889387,1), (46313651,11075270734937,0), (46437300,10194329638219,0), (48988800,4007139879469,1), (50906351,5506799952062,1), 
  (51187140,2752601944819,1), (52560900,6809572887844,0), (54091800,3097259032594,0), (54799211,3734871994262,1), (55112400,622383129094,1), (55499051,11402827839812,1), 
  (55622700,10849443847969,0), (57310740,10832343865069,0), (58841640,7120030009819,0), (59391911,9630899882012,0), (60372540,3407716154569,1), (61236000,8702125049344,1), 
  (61746300,7464687097594,1), (63277200,3752373242344,1), (64297800,1277497338844,1), (64684451,265886274062,0), (67869900,4079930347219,1), (68577311,9958456986887,0), 
  (68890500,1605054443719,0), (69277151,6161914161812,0), (70421400,9357239259094,0), (70931700,8119801307344,1), (74150640,4390387469194,0), (75524400,8447358412219,0), 
  (77055300,4735044556969,0), (78462551,6489471266687,0), (78586200,1022730701719,0), (78743340,4717944574069,1), (80274240,1005630718819,0), (81805140,8757815534194,0), 
  (83178900,1350287806594,0), (84709800,9102472621969,1), (85730400,6627596718469,0), (86240700,5390158766719,1), (86397840,9085372639069,0), (86948111,10613571196637,0), 
  (87647951,6817028371562,1), (89459640,1660744928569,1), (90833400,5717715871594,1), (91540811,5045100413762,1), (92240651,1248557588687,1), (93895200,9757586831719,0), 
  (94915800,7282710928219,1), (96833351,7144585476437,1), (98487900,10085143936594,0), (98645040,2315859138319,1), (100726211,5372657518637,0), (101426051,1576114693562,1), 
  (105318911,11268685406387,0), (106142400,2988073330969,0), (107163000,513197427469,0), (107673300,10740258146344,1), (109361340,10723158163444,0), (110611451,1903671798437,0), 
  (110892240,7010844308194,1), (112423140,3298530452944,0), (113954040,11050715268319,0), (114504311,131743840637,0), (115204151,7799699686187,0), (116348400,1168311637219,1), 
  (116858700,11395372356094,0), (118546740,11378272373194,1), (119796851,2231228903312,1), (120077640,7665958517944,0), (121451400,258430790344,0), (124002900,5535739702219,1), 
  (124389551,8127256791062,1), (124513200,4298301750469,0), (124670340,7993515622819,1), (125533800,1823425846969,1), (130126500,2150982951844,0), (130636800,913545000094,1), 
  (132167700,8665729815469,1), (132324840,896445017194,0), (132875111,786858050387,1), (133188300,6190853911969,1), (133574951,8454813895937,1), (133855740,8648629832569,1), 
  (136917540,1224002122069,0), (137467811,6682885938137,1), (137781000,6518411016844,1), (138167651,2886343113062,0), (139311900,2806097161594,1), (139822200,1568659209844,1), 
  (141510240,1551559226944,0), (142760351,8782371000812,0), (144414900,1896216314719,0), (144572040,5591430187069,1), (145435500,10885839081844,0), (146653211,7010443043012,0), 
  (147353051,3213900217937,1), (147476700,5936087274844,1), (148497300,3461211371344,0), (149164740,5918987291944,1), (151245911,1441972260137,0), (152069400,6263644379719,0), 
  (155288340,2534230541569,0), (155838611,7338000147887,1), (156538451,3541457322812,1), (159723900,10631072444719,1), (160431311,1769529365012,1), (160744500,8156196541219,1)
])
private lemma orb15_ok : OrbitValid orb15 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (11464498670625, 2348077154582, [
  (2885220,1205151270482,0), (3435491,3624048232111,1), (3958751,10541684557711,0), (4082400,3949467445082,1), (4416120,7537921964732,1), (4979351,5009609008711,1), 
  (5489651,2243571234211,1), (6510251,8175994355836,0), (7020551,5409956581336,0), (7144200,5150510162957,0), (7654500,11082933284582,1), (9008820,3607236706232,0), 
  (9185400,5951205308207,0), (11089991,7991476297111,1), (11736900,1219824904457,1), (12633851,9377037073711,0), (13144151,6610999299211,1), (14151791,2859748320736,0), 
  (14675051,9777384646336,0), (14798700,2420867622332,0), (15132420,6009322141982,1), (15309000,8353290743957,1), (15682691,6026133667861,0), (16663320,877594165607,0), 
  (19267751,7812042017086,1), (19391400,9954681034457,0), (19725120,2078636883482,1), (20288351,2279966468086,1), (21806291,7227176385736,1), (21819251,5446351815211,0), 
  (22329551,2680314040711,0), (23337191,10393561732861,1), (23350151,8612737162336,1), (24494400,491920226957,0), (25848720,4480722319232,0), (26922251,714971411461,0), 
  (27045900,7225038493832,1), (27556200,1692962944832,0), (27942851,6647394533086,1), (28453151,3881356758586,0), (29460791,130105780111,1), (29984051,7047742105711,1), 
  (30441420,550037060732,0), (30618000,2894005662707,1), (31638600,3294353235332,1), (31972320,6882807754982,1), (32148900,9226776356957,1), (34576751,5082399476461,0), 
  (35210700,10427819074832,0), (35597351,11014822598086,1), (36107651,8248784823586,0), (37128251,2716709274586,1), (37638551,11415170170711,1), (37762200,5696438671082,1), 
  (39293100,564710694707,0), (41157720,10485935908607,1), (42231251,9449827541461,1), (42354900,1765753412582,1), (42688620,5354207932232,0), (42865200,7698176534207,0), 
  (43238891,5698576562986,0), (43251851,3917751992461,1), (45293051,4318099565086,1), (45416700,2966796130457,0), (46300691,566848586611,1), (46947600,9299566824707,0), 
  (47281320,1423522673732,0), (47457900,3767491275707,1), (49885751,2352756935836,1), (50343120,2624565391607,0), (50893391,10066004627986,1), (52424291,1767891304486,0), 
  (53071200,237153589832,1), (53581500,6169576711457,0), (53955191,4934276651611,1), (53968151,3153452081086,0), (57540251,6720185000836,1), (58174200,2238891452957,1), 
  (59071151,9886570347961,1), (60078791,6135319369486,1), (60091751,4354494798961,0), (60725700,8972009719832,1), (61059420,1095965568857,1), (62256600,3840281743457,0), 
  (62590320,7428736263107,0), (62766900,9772704865082,0), (65318400,5041324461332,0), (65652120,8629778980982,1), (66202391,7336362087361,0), (66215351,5555537516836,0), 
  (67733291,10502747434486,0), (68256551,5955885089461,1), (68713920,9830821698857,1), (68890500,710291630207,0), (69264191,2204634110986,0), (69277151,423809540461,1), 
  (69911100,1110639202832,1), (70244820,4699093722482,0), (72849251,3990542460211,1), (73869851,9922965581836,0), (75400751,1624852258336,1), (75911051,10323313154461,1), 
  (76034700,3512724638582,0), (79430220,8302221876107,1), (80627400,11046538050707,0), (80961120,3170493899732,0), (81137700,5514462501707,1), (82034651,59857201711,1), 
  (83042291,7773104893861,0), (83565551,3226242548836,0), (84199500,6715505219582,0), (85220100,7115852792207,0), (87634991,5807762264611,0), (88281900,8316895510082,0), 
  (88792200,2784819961082,0), (89165891,8974147611736,0), (90696791,676034288236,1), (90709751,10359708388336,0), (91220051,7593670613836,0), (91854000,3985862678957,0), 
  (94739220,2842936794857,0), (95289491,10175190329611,0), (95812751,5628327984586,0), (95936400,5587252969457,0), (96270120,9175707489107,1), (96446700,55177420457,1), 
  (98351291,5043462353236,0), (98874551,496600008211,0), (98998200,6788295687332,0), (99331920,10376750206982,0), (99508500,1256220138332,0), (99895151,6429023129836,0), 
  (102393720,113294254232,0), (103467251,9995756049586,1), (103590900,2857610428832,1), (106652700,4058653146707,1), (106986420,7647107666357,0), (107536691,1112777094736,0), 
  (108183600,10391423840957,1), (108517320,2515379689982,1), (111121751,2898685443961,1), (111245400,127967888207,1), (112142351,8831108565586,1), (112652651,6065070791086,1), 
  (114307200,1329010606082,1), (114640920,4917465125732,0), (114817500,7261433727707,1), (115838100,7661781300332,1), (117702720,6118507843607,0), (118252991,348477183361,0), 
  (118899900,8862824018207,1), (119783891,3514862530486,0), (120307151,10432498856086,1), (121314791,6681247877611,1), (121327751,4900423307086,1), (121838051,2134385532586,1), 
  (121961700,10063866736082,1), (122845691,9847633224736,0), (123492600,4932138759707,1), (123826320,8520593279357,0), (126430751,169042903336,0), (126888120,9721635997232,0), 
  (127438391,7882290595486,1), (127961651,3335428250461,1), (128969291,11048675942611,1), (128982251,9267851372086,1), (129616200,7334224195457,1), (130513151,969738048586,1), 
  (133561991,9083333313361,0), (134208900,3403538936957,0), (135105851,10468894089961,1), (135616151,7702856315461,0), (137604420,8193036174482,1), (138167651,5337166113586,0), 
  (138801600,10937352349082,1), (139135320,3061308198107,0), (141216491,1986262707736,1), (141739751,8903899033336,0), (142197120,4262350915982,0), (142373700,6606319517957,1), 
  (142747391,5152648054861,0), (142760351,3371823484336,1), (143270651,605785709836,0), (144291251,6538208831461,0), (145435500,7807362235832,1), (145809191,20920078486,1), 
  (146456100,8207709808457,0), (146966400,2675634259457,0), (149394251,1806828427711,0), (149851620,1532708375357,1), (150028200,3876676977332,0), (150401891,9520076119861,0), 
  (150414851,7739251549336,1), (150925151,4973213774836,0), (152579700,10609795244207,1), (153090000,5077719695207,1), (153463691,4388348143486,0), (153476651,2607523572961,1), 
  (154110600,5478067267832,1), (154620900,11410490389457,0), (157506120,10267564505357,1), (158056391,2423005514236,0), (158579651,9340641839836,0), (160234200,7880152703582,1), 
  (160567920,4108552607,0), (160744500,2348077154582,0)
])
private lemma orb16_ok : OrbitValid orb16 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (11464498670625, 5723937292049, [
  (200880,235651564124,0), (510300,6852189542174,1), (1731780,3620408314499,0), (2282051,1368005518777,1), (4979351,8444278847902,0), (7654500,11183222373299,0), 
  (7855380,5694936645374,0), (10716300,6488237203424,1), (11226600,7616489453549,1), (12448080,4384708225874,0), (14288400,2921504283674,1), (15309000,5178008783924,0), 
  (15509880,11154221726624,1), (15819300,6306261034049,0), (18881100,1611275864174,1), (23164380,5149008137249,1), (23473800,301047444674,0), (24695280,8533764887624,0), 
  (25245551,9556933140652,0), (26226180,454022967374,0), (26535600,7070560945424,1), (27757080,3838779717749,1), (27942851,5168707799152,1), (29087100,1247323525424,1), 
  (29597400,2375575775549,0), (33679800,11401593776549,0), (34190100,1065347356049,1), (36741600,6706608606674,0), (37251900,7834860856799,1), (38473380,4603079629124,0), 
  (38782800,11219617607174,1), (44396100,701395017299,0), (45927000,4086151767674,1), (46127880,10062364710374,0), (46437300,5214404017799,1), (48209051,6281362091902,1), 
  (50906351,1893136750402,0), (52560900,7288932348674,0), (53782380,4057151120999,1), (56643300,4850451679049,0), (61746300,4668475509674,1), (62967780,1436694281999,1), 
  (64297800,10309736760299,0), (64808100,11437989010424,0), (67869900,6743003840549,1), (69400800,10127760590924,1), (70622280,6895979363249,1), (71172551,3005791043152,1), 
  (72462600,5432775421049,0), (73684080,2200994193374,1), (73869851,10082064372277,1), (76545000,2994294751424,1), (76745880,8970507694124,1), (79807680,4275522524249,1), 
  (80117100,10892060502299,1), (84199500,8453579832674,0), (87261300,3758594662799,1), (87462180,9734807605499,1), (88993080,1655065685249,1), (90833400,191861743049,1), 
  (92364300,3576618493424,1), (94136051,11194718665027,0), (95116680,3729594016124,1), (96647580,7114350766499,0), (96833351,6806493323527,1), (98487900,5651146824299,1), 
  (100018800,9035903574674,1), (102771180,9188879097374,1), (103080600,4340918404799,1), (105632100,9982179655424,1), (106142400,11110431905549,1), (107163000,1902437735174,0), 
  (107673300,3030689985299,0), (110224800,8671951235924,0), (110735100,9800203486049,0), (114817500,7361722816424,1), (116549280,5258193838874,0), (117099551,7919147616277,0), 
  (117879300,2666737646549,1), (118389600,3794989896674,1), (119611080,563208668999,0), (119796851,3530922274777,1), (122472000,1356509227049,1), (122982300,2484761477174,1), 
  (124203780,10717478920124,0), (125533800,8126022727799,1), (125734680,2637736999874,1), (126044100,9254274977924,0), (127265580,6022493750249,1), (128595600,3431037557924,1), 
  (129105900,4559289808049,0), (130126500,6815794308299,1), (130327380,1327508580374,1), (130636800,7944046558424,0), (133389180,8097022081124,0), (134920080,17280160874,1), 
  (136250100,8890322639174,1), (136760400,10018574889299,1), (137781000,810580718924,0), (137981880,6786793661624,0), (140063051,4643576567527,0), (140842800,7580094219674,0), 
  (141043680,2091808491749,1), (141353100,8708346469799,0), (142760351,255351226027,0), (143904600,2885109049799,0), (144414900,4013361299924,0), (145636380,781580072249,1), 
  (145945800,7398118050299,1), (149007600,2703132880424,0), (150229080,10935850323374,1), (152069400,9472646381174,0), (153090000,264652210799,1), (153600300,1392904460924,1), 
  (154821780,9625621903874,0), (156352680,1545879983624,1), (160744500,5723937292049,0)
])
private lemma orb17_ok : OrbitValid orb17 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (64965492466875, 60340185820883, [
  (1360800,19710973071758,1), (1633511,55836784858384,0), (2103840,49911006385208,1), (2381400,5480436626633,0), (2654111,16238770402384,1), (4298951,31204567598734,0), 
  (4979351,4805891294734,0), (5443200,27754319758133,0), (6340151,16974031153609,1), (6463800,13523783313008,1), (7020551,55540847316484,1), (7206840,43723816626458,0), 
  (7484400,64258739334758,0), (7757111,13145175523009,1), (8227440,29493280181333,0), (9248040,15262743736208,0), (9401951,28110972719359,0), (9798311,63880131544759,0), 
  (10422551,53478450730234,1), (10818911,24282117088759,0), (11289240,51767163312833,1), (11566800,7336593554258,1), (12309840,37536626867708,0), (14288400,56009152989758,0), 
  (14504951,25017377839984,0), (15309000,41778616544633,1), (15525551,50384855850859,1), (15649200,15379940240633,0), (16392240,45579973554083,1), (16546151,10786841394859,0), 
  (16942511,46556000220259,0), (17226551,49353657557734,0), (17690400,51884359817258,0), (17963111,6957985764259,1), (18370800,64052499676133,1), (18433440,17118900663833,0), 
  (19391400,49821963231008,1), (19454040,2888364218708,0), (20412000,35591426785883,1), (20628551,47291260971484,1), (21024911,18094927330009,0), (21308951,20892584667484,0), 
  (21772800,59927706503633,1), (22045511,43462405340884,0), (22329551,46260062678359,0), (22515840,25162247350208,0), (22793400,45697170058508,0), (23473800,57865309917383,1), 
  (23536440,10931710905083,1), (24710951,18830188081234,0), (25107311,54599346906634,0), (25391351,57397004244109,1), (25515000,29404237027133,1), (26411951,17798989788109,0), 
  (26598240,33205594036583,1), (26752151,4599651636109,1), (27148511,40368810461509,0), (27896400,39509980299758,0), (28639440,4744521146333,1), (30494351,54303409364734,0), 
  (30618000,23217047268383,1), (30834551,41104071212734,1), (31230911,11907737571259,0), (31978800,47553326986133,0), (32251511,37275215582134,0), (32535551,40072872919609,1), 
  (32999400,33322790541008,0), (34700400,31260393954758,1), (35313311,48412157147884,0), (35937551,38010476333359,1), (36617951,11611800029359,1), (36958151,63377954344234,0), 
  (37081800,41366137227383,0), (38102400,27135600782258,0), (39866040,43105097650583,0), (40019951,9549403443109,1), (40824000,10842667750883,1), (41040551,34916881453984,0), 
  (42184800,35178947468633,0), (42457511,31088025823384,1), (42927840,413488315208,1), (43205400,20948411023508,0), (43478111,56455503834259,1), (43948440,51148444336958,1), 
  (45122951,6455808563734,1), (45519311,42224967389134,1), (45803351,45022624726609,0), (46143551,31823286574609,0), (46267200,43222294155008,0), (47287800,28991757709883,0), 
  (47560511,27994430944009,0), (47844551,30792088281484,1), (49051440,44961254578208,0), (50009400,12698824678508,0), (50225951,3362213684359,1), (50622311,39131372509759,0), 
  (50906351,41929029847234,1), (51370200,37035104396258,1), (51642911,64498850520634,0), (51926951,2331015391234,0), (52267151,54097169706109,0), (52663511,24900836064634,1), 
  (53133840,53004601264583,0), (53684111,50268314075509,1), (54154440,38774064819458,0), (55112400,6511634919758,0), (55328951,268618804984,0), (55725311,36037777630384,0), 
  (56133000,57246590941508,1), (56349551,25636096815859,1), (56473200,30847914637508,0), (56745911,61405255641259,0), (57029951,64202912978734,0), (57216240,61047947950958,0), 
  (57370151,51003574826734,1), (58050551,24604898522734,0), (58514400,2386841747258,0), (59194800,14554981606133,0), (59257440,32586875060708,1), (60431951,62140516392484,1), 
  (61112351,35741840088484,1), (61452551,22542501936484,1), (62132951,61109318099359,0), (62319240,54860758192208,1), (63339840,40630221747083,1), (64297800,8367791847383,1), 
  (66215351,32648245209109,0), (66339000,44872211424008,0), (66679200,18473535120008,0), (66951911,55218065882509,0), (67422240,48673568433458,0), (67699800,4242998674883,0), 
  (67972511,15620051426509,1), (68442840,34443031988333,1), (70421400,52915558110383,0), (70484040,5981959098083,1), (70637951,55953326633734,1), (71034311,26756992992259,0), 
  (71318351,29554650329734,0), (71442000,38685021665258,0), (72679151,41722790188609,0), (73075511,12526456547134,0), (73823400,48790764937883,1), (74096111,37893934558009,1), 
  (75587040,64760261806208,0), (75740951,52859731754359,1), (76421351,26461055450359,1), (76545000,32497831906508,1), (76761551,13261717298359,1), (76885200,6099155602508,1), 
  (77157911,49030876123759,0), (77782151,38629195309234,1), (77905800,56834111624258,1), (78648840,22068652470833,0), (78926400,42603575179133,1), (79199111,34800339678634,1), 
  (79606800,54771715038008,0), (80627400,40541178592883,1), (80690040,58573072047458,1), (80843951,49766136874984,1), (81524351,23367460570984,1), (81864551,10168122418984,0), 
  (81988200,64877458310633,1), (82260911,45937281244384,0), (82731240,30111999157208,1), (83008800,50646921865508,0), (84709800,48584525279258,1), (85730400,34353988834133,0), 
  (85793040,52385882288708,1), (85946951,46672541995609,0), (86627351,20273865691609,0), (86751000,20123452389008,0), (87091200,58690268551883,1), (87363911,42843686365009,0), 
  (87647951,45641343702484,1), (87988151,32442005550484,0), (88111800,44459732106758,1), (89132400,30229195661633,1), (89812800,42397335520508,0), (91049951,43578947116234,0), 
  (92070551,3980932660234,1), (92194200,52503078793133,1), (92750951,42547748823109,0), (92937240,17737619639708,1), (93091151,29348410671109,0), (93957840,3507083194583,0), 
  (94235400,24042005902883,0), (96957000,7749072871508,0), (97297200,46315889034383,0), (97853951,39454153943734,1), (98040240,11550429880958,1), (98194151,26254815791734,0), 
  (98317800,32085352589258,1), (99611111,22425960161134,0), (100081440,48054849457583,1), (102276551,62759235368359,1), (102400200,40128699275633,0), (103297151,23161220912359,1), 
  (103693511,58930379737759,0), (103977551,61728037075234,1), (104163840,56098196143958,0), (104441400,11667626385383,0), (104714111,19332365281759,1), (106142400,9605229799133,1), 
  (107039351,7899486174109,1), (107163000,60340185820883,0)
])
private lemma orb18_ok : OrbitValid orb18 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (194896477400625, 171377819166467, [
  (1020600,142298027300342,0), (3958751,110439594203941,0), (4082400,55058651701967,0), (4979351,193347936971191,0), (5096520,65761507890992,1), (7144200,162715753504217,1), 
  (9185400,104556169771967,1), (11220120,86179234094867,0), (13144151,77028769506691,0), (14281920,193836335897117,1), (14832191,45864974994841,1), (15309000,124973895975842,0), 
  (16329600,95894104109717,0), (17893991,99693525895966,1), (19267751,184685871308941,1), (20288351,72697736675566,0), (22453200,116311830313592,0), (23350151,126526287576691,1), 
  (24017591,12454150297591,1), (24494400,58152246581342,1), (26529120,39775310904242,1), (27556200,165809348383592,0), (28453151,151275046611691,0), (29590920,147432412706492,1), 
  (30141191,120111252099841,0), (30618000,78569972785217,1), (31638600,49490180919092,0), (32652720,60193037108117,0), (33202991,173939803000966,0), (34576751,64035671013316,1), 
  (35597351,146944013780566,0), (42865200,119405425192967,1), (43762151,30624846316066,1), (44899920,101028489515867,0), (46947600,3086257728467,1), (51573791,107118153606466,0), 
  (53071200,23503983932342,0), (53968151,80122364386066,1), (54635591,160946704507591,0), (58174200,73001502002342,0), (59071151,104871123421066,0), (60091751,187779466188316,1), 
  (60208920,54624566325242,1), (63270720,162281668127492,1), (65318400,64339436340092,0), (66215351,100540090589941,1), (66332520,75042292529117,1), (68256551,71460298723816,0), 
  (68380200,171996538142342,0), (69277151,154368641491066,1), (72456120,95460018732992,1), (75400751,67129265892691,0), (78579720,115877744936867,0), (80503751,91878024927691,1), 
  (80627400,17935513149467,1), (81641520,28638369338492,0), (82191791,60714230415841,0), (83565551,145706575828816,0), (85253591,114542781316966,0), (87765120,49056095542367,0), 
  (88792200,175090133021717,0), (89689151,58467200230441,1), (90709751,141375542997691,1), (90826920,156713197344617,0), (91377191,27303405718591,0), (91854000,87850757423342,0), 
  (92874600,58770965557217,0), (95812751,166124302032691,0), (95936400,166428067359467,1), (97500791,134960507520841,0), (98874551,25056375533191,1), (98998200,79188691761092,0), 
  (99895151,107964718300441,1), (103074120,2652172351742,1), (106135920,110309274153992,0), (106686191,101549682823591,0), (109747991,155378233724716,1), (111121751,45474101737066,1), 
  (112142351,128382444504316,1), (114307200,32784768570467,0), (121327751,94971619807066,0), (121444920,63905350963367,0), (121995191,175795959928591,0), (123492600,160859596576592,0), 
  (124506720,171562452765617,0), (126430751,119720378842066,0), (127568520,84323077167242,0), (128118791,88556584330216,0), (129492551,173548929743191,1), (129616200,181277322780467,0), 
  (130513151,61560795109816,0), (133692120,104740803371117,0), (135616151,86309554144816,1), (138801600,114455673385967,1), (139815720,125158529574992,1), (140365991,108974310534091,0), 
  (141863400,27216297787592,0), (142760351,81978521313691,1), (144801551,52898729447566,0), (146489591,21734934935716,0), (146966400,76713815857592,1), (150028200,184370917659842,0), 
  (153090000,97131542061467,1), (155124720,78754606384367,0), (157048751,73316455651441,1), (157172400,175708851997592,1), (160234200,88469476399217,1), (166234151,39905630954191,0), 
  (167254751,122813973721441,1), (167371920,119590058792117,1), (167922191,8741836442341,0), (168399000,50727618870842,1), (169419600,21647827004717,0), (170983991,62570387343466,0), 
  (172481400,129304928806967,1), (173378351,35574598123066,0), (175419551,6494806256941,1), (175543200,42065553208592,1), (177107591,170227489145716,0), (181543151,114151908059191,0), 
  (182563751,2163773425816,0), (185742720,180843237403742,0), (187790400,82901005616342,1), (188687351,109820875228066,1), (192416591,49577288850091,1), (192893400,132398523686342,0), 
  (194928120,114021588009242,1), (195955200,45159148087967,0), (196852151,188398185164191,0), (197872751,76410050530816,0), (200037600,123736458024092,1), (202975751,101158809565816,1), 
  (203996351,184067152333066,0), (204113520,47199938614742,1), (206161200,144154184227967,1), (207725591,123823565955091,0), (208202400,85994600495717,0), (212161151,67747984868566,1), 
  (213849191,36584190356716,0), (214326000,106412326699592,1), (218284751,175405086670816,1), (218408400,184989636635717,0), (219422520,796015424117,1), (219972791,144241292158966,1), 
  (221346551,34337160171316,1), (221470200,97750261037342,0), (223034591,3173365659466,1), (223511400,39590677305092,1), (227470151,141994261973566,0), (229635000,60008403508967,1), 
  (231669720,41631467831867,0), (232219991,164659018362841,1), (233593751,54754886375191,1), (233717400,138585713445092,0), (234614351,137663229142441,0), (236655551,108583437276316,0), 
  (241882200,100843855916717,1), (242779151,21344061677941,1), (244467191,185076744566716,0), (244944000,13604480318342,0), (245964600,179421165852842,1), (247528991,44008818067216,0), 
  (248902751,129001163480191,0), (251964551,182829714381316,1), (252088200,4942414656092,1), (253652591,151665919869466,0), (257191200,54439932726092,1), (260253000,162097034528342,0), 
  (261273600,133017242662217,0), (262287720,143720098851242,0), (264211751,8350963184566,0), (265899791,172083646073341,0), (267397200,153434968866092,0), (273397151,169836615887941,1), 
  (274534920,184555551258992,0), (275085191,138672821376091,1), (275562000,115693111337717,1), (276582600,86613319471592,1), (278146991,192501372277216,0), (279644400,194270421273842,1), 
  (282582551,136425791190691,0), (289726751,132094758359566,0), (289843920,138151628068367,0), (294953400,147866498083217,0), (295850351,44855382761191,0), (296517791,125679722882716,0), 
  (297891551,15775590895066,1), (298912151,98683933662316,1), (299579591,179508273783841,0), (302091120,178987080476117,0), (303118200,110124640554842,0), (305035751,11444558063941,1), 
  (305152920,91747704877742,0), (306180000,22885264956467,1), (308764991,146097449086591,0), (310138751,36193317098941,0), (310262400,101462574892592,0), (311159351,119101659866191,0), 
  (311276520,112165431081617,0), (313200551,90021868000066,1), (313324200,14223199294217,1), (314221151,172930210767316,0), (314888591,58858073488216,0), (315365400,150960092962592,1), 
  (317400120,132583157285492,1), (321489000,171377819166467,0)
])
private lemma orb19_ok : OrbitValid orb19 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (194896477400625, 1, [
  (4979351,85373474763623,0), (9735671,19850153124848,1), (12123551,180656197048373,0), (14164751,96510416329373,1), (20288351,38969551572998,0), (21308951,191793138614123,0), 
  (25044671,168342707334848,1), (27432551,134252273857748,1), (28106471,42124036256348,1), (29473751,50106493138748,1), (31168271,110801842578473,0), (32535551,118784299460873,0), 
  (35597351,187462105782998,0), (36617951,145389215423498,1), (37291871,53260977822098,1), (39679751,19170544344998,0), (43415471,190616590466348,0), (46477271,64397919387848,1), 
  (47844551,72380376270248,0), (52600871,6857054631473,1), (54988751,167663098554998,1), (55662671,75534860953598,1), (58050551,41444427476498,0), (63153551,25976453079623,0), 
  (67235951,52581369042248,1), (67909871,155349608841473,0), (70297751,121259175364373,0), (70971671,29130937762973,0), (73359551,189936981686498,1), (85606751,74855252173748,0), 
  (86280671,177623491972973,0), (89342471,51404820894473,1), (92404271,120082627216598,0), (93771551,128065084098998,1), (96833351,1846413020498,0), (97853951,154670000061623,0), 
  (98527871,62541762460223,0), (103977551,97129135305248,1), (104651471,5000897703848,0), (116224751,176943883193123,1), (119286551,50725212114623,0), (119960471,153493451913848,1), 
  (131533751,130539960002498,1), (132207671,38411722401098,1), (143780951,15458230489748,0), (149904551,152813843133998,1), (150578471,60685605532598,1), (151945751,68668062414998,1), 
  (155007551,137345868737123,0), (158069351,11127197658623,0), (159089951,163950784699748,1), (159763871,71822547098348,1), (165213551,106409919943373,1), (168949271,82959488664098,0), 
  (173378351,159619751868623,0), (174398951,117546861509123,1), (177460751,186224667831248,1), (184258271,36555565473473,1), (192769751,139820744640623,1), (196505471,116370313361348,0), 
  (197872751,124352770243748,1), (200934551,193030576565873,0), (208078751,93416821449998,0), (211140551,162094627772123,1), (213181751,77948847053123,1), (219305351,20407982296748,1), 
  (220325951,173231569337873,1), (223387751,47012898259373,0), (226449551,115690704581498,1), (227123471,23562466980098,0), (228490751,31544923862498,1), (234614351,168900536506748,0), 
  (235634951,126827646147248,1), (239370671,103377214867973,1), (241758551,69286781390873,1), (246861551,53818806993998,0), (249923351,122496613316123,1), (250943951,80423722956623,1), 
  (254679671,56973291677348,0), (262170551,7414883803373,0), (265232351,76092690125498,1), (266252951,34019799765998,1), (266926871,136788039565223,1), (269988671,10569368486723,0), 
  (272376551,171375412410248,1), (276112271,147924981130973,0), (280541351,29688766934873,0), (282235871,90384116374598,0), (284623751,56293682897498,1), (287685551,124971489219623,0), 
  (291421271,101521057940348,0), (297544871,43980193183973,0), (299932751,9889759706873,1), (300606671,112657999506098,0), (308097551,63099591632123,0), (311159351,131777397954248,0), 
  (312179951,89704507594748,0), (312853871,192472747393973,0), (315241751,158382313916873,0), (315915671,66254076315473,0), (318303551,32163642838373,0), (318977471,134931882637598,0), 
  (320344751,142914339519998,0), (321489000,1,1)
])
private lemma orb20_ok : OrbitValid orb20 := checkOrbit_sound (by decide +kernel)

private def orbitTable : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19, orb20]

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  valid_cons orb0_ok (valid_cons orb1_ok (valid_cons orb2_ok (valid_cons orb3_ok (valid_cons orb4_ok (valid_cons orb5_ok (valid_cons orb6_ok (valid_cons orb7_ok (valid_cons orb8_ok (valid_cons orb9_ok (valid_cons orb10_ok (valid_cons orb11_ok (valid_cons orb12_ok (valid_cons orb13_ok (valid_cons orb14_ok (valid_cons orb15_ok (valid_cons orb16_ok (valid_cons orb17_ok (valid_cons orb18_ok (valid_cons orb19_ok (valid_cons orb20_ok (fun _ h => nomatch h)))))))))))))))))))))

set_option maxRecDepth 4096 in
private def list21 : List ℕ := [1536, 3004, 6576, 8466, 8674, 9096, 10986, 12246, 14344, 14766, 16234, 17916, 21696, 21904, 27574, 29886, 36816, 37024, 40596, 40804, 44376, 46266, 46474, 46896, 48786, 52144, 53826, 59496, 62016, 65166, 65796, 67686, 68946, 72726, 74616, 77136, 78604, 80916, 82176, 82384, 84066, 86586, 87846, 89944, 91834, 96036, 97296, 97504, 102966, 103596, 105486, 106954, 108844, 109266, 110526, 110734, 112624, 116196, 116404, 118716, 119976, 120184, 121866, 125646, 125854, 127744, 128166, 129426, 129634, 131316, 131524, 135096, 147066, 148326, 148534, 150216, 152736, 153996, 156094, 159874, 160296, 163446, 167226, 169116, 169324, 169746, 171636, 173104, 175416, 176676, 181086, 182554, 184444, 186334, 188016, 191796, 192004, 194316, 195576, 195784, 197466, 197674, 198096]
set_option maxRecDepth 4096 in
private def listSurvA : List ℕ := [2796, 4894, 5316, 6784, 12454, 16026, 18124, 18546, 20436, 23794, 24216, 25476, 25684, 27366, 27996, 31146, 31354, 33244, 33666, 34926, 35134, 37446, 39336, 42694, 43116, 44584, 50046, 50254, 52566, 54034, 55716, 55924, 56346, 58236, 59704, 61594, 63276, 63484, 65374, 69154, 71044, 71466, 72934, 74824, 75246, 78396, 80494, 84274, 84696, 88054, 90366, 91626, 93516]
set_option maxRecDepth 4096 in
private def listSurvB : List ℕ := [93724, 94146, 99394, 99816, 101076, 101284, 103174, 106746, 112416, 113046, 114936, 118294, 122074, 122496, 124386, 131946, 133836, 135304, 137194, 137616, 138876, 139084, 140766, 140974, 141396, 143286, 144546, 144754, 146644, 150424, 150846, 154204, 156516, 157776, 157984, 159666, 162186, 163654, 165544, 165966, 167434, 172896, 174994, 176884, 178566, 178774, 179196, 182346, 184866, 186126, 188224, 188646, 190536, 193894]

set_option maxRecDepth 4096 in
private lemma col21_ok : checkRows21 orbitTable list21 [
  [(0,0,0),(0,0,1),(1,0,2),(3,0,6),(2,0,7),(12,0,15),(8,0,24),(15,0,5),(16,0,6),(5,0,115),(7,0,61),(4,0,14),(10,0,9),(11,0,3),(17,0,5),(13,0,57),(9,0,53),(14,0,23),(18,0,7),(19,0,4),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,5,11),(2,9,6),(12,45,18),(8,22,74),(15,78,88),(16,106,117),(6,0,50),(7,75,173),(4,67,89),(10,76,100),(11,94,103),(17,13,19),(13,98,205),(9,175,76),(14,85,123),(18,23,44),(19,34,39),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,2,6),(2,16,15),(12,41,50),(8,69,88),(15,132,1),(16,97,119),(5,47,128),(7,31,74),(4,16,57),(10,13,61),(11,30,49),(17,25,37),(13,13,54),(9,77,120),(14,4,82),(18,182,9),(19,84,99),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,9,6),(2,8,11),(12,3,33),(8,71,26),(15,144,22),(16,103,134),(5,103,46),(7,161,78),(4,90,34),(10,77,24),(11,18,33),(17,2,23),(13,146,52),(9,2,115),(14,6,109),(18,67,120),(19,90,105),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,10,11),(2,13,22),(12,52,27),(8,31,87),(15,110,138),(16,130,163),(6,14,65),(7,81,187),(4,67,17),(10,42,100),(11,40,66),(17,59,78),(13,83,199),(9,157,63),(14,88,201),(18,93,151),(19,44,65),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,12,6),(2,24,19),(12,30,7),(8,8,70),(15,47,74),(16,34,76),(5,73,67),(7,137,79),(4,77,24),(10,26,85),(11,51,73),(17,32,51),(13,123,49),(9,117,38),(14,7,116),(18,167,11),(19,20,38),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,2,6),(2,16,15),(12,51,50),(8,11,10),(15,60,92),(16,44,90),(5,127,125),(7,87,84),(4,39,111),(10,86,50),(11,30,61),(17,12,37),(13,48,46),(9,33,31),(14,10,141),(18,53,121),(19,26,46),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,7,6),(2,20,3),(12,46,60),(8,75,4),(15,18,54),(16,114,164),(5,71,29),(7,37,89),(4,16,98),(10,90,61),(11,104,12),(17,69,105),(13,1,44),(9,55,106),(14,12,156),(18,43,122),(19,97,120),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,15,11),(2,17,10),(12,59,36),(8,39,3),(15,145,40),(16,149,2),(6,24,11),(7,90,202),(4,67,51),(10,111,100),(11,109,25),(17,3,36),(13,68,193),(9,142,49),(14,95,64),(18,169,51),(19,56,88),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,0,6),(2,0,7),(12,37,15),(8,17,80),(15,81,125),(16,60,118),(5,97,104),(7,144,94),(4,77,62),(10,99,85),(11,0,32),(17,79,5),(13,113,42),(9,98,24),(14,16,193),(18,24,123),(19,32,63),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,5,11),(2,9,6),(12,22,18),(8,42,37),(15,7,58),(16,160,23),(6,54,44),(7,11,1),(4,28,27),(10,62,60),(11,94,13),(17,95,19),(13,203,191),(9,56,44),(14,97,92),(18,55,156),(19,60,96),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,12,6),(2,24,19),(12,54,7),(8,85,13),(15,50,102),(16,136,3),(5,95,60),(7,43,100),(4,16,22),(10,53,61),(11,51,93),(17,14,51),(13,195,38),(9,36,93),(14,21,30),(18,117,17),(19,107,141),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,9,6),(2,8,11),(12,39,33),(8,90,84),(15,73,139),(16,151,40),(5,65,38),(7,115,107),(4,50,88),(10,63,101),(11,18,70),(17,80,23),(13,50,34),(9,101,83),(14,24,79),(18,90,19),(19,115,158),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,10,11),(2,13,22),(12,29,27),(8,50,48),(15,42,106),(16,179,72),(6,67,59),(7,19,13),(4,28,66),(10,25,60),(11,40,98),(17,34,78),(13,190,182),(9,37,28),(14,106,171),(18,125,57),(19,75,119),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,15,11),(2,17,10),(12,35,36),(8,60,61),(15,77,10),(16,205,116),(6,5,6),(7,27,28),(4,28,107),(10,98,60),(11,109,58),(17,81,36),(13,176,178),(9,17,18),(14,111,37),(18,195,164),(19,85,139),(20,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,7,6),(2,20,3),(12,34,60),(8,38,78),(15,25,111),(16,120,39),(5,117,16),(7,33,119),(4,0,93),(10,37,9),(11,104,55),(17,33,105),(13,147,25),(9,125,204),(14,26,190),(18,148,127),(19,66,124),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,0,6),(2,0,7),(12,37,15),(8,17,80),(15,15,125),(16,10,161),(5,84,88),(7,192,128),(4,90,1),(10,109,24),(11,0,88),(17,35,5),(13,90,22),(9,127,50),(14,31,76),(18,4,25),(19,146,15),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,1,11),(2,5,18),(12,26,8),(8,72,46),(15,133,95),(16,43,192),(6,2,15),(7,109,48),(4,67,95),(10,71,100),(11,24,114),(17,96,62),(13,24,168),(9,62,3),(14,120,167),(18,36,63),(19,104,176),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,14,6),(2,12,27),(12,21,42),(8,21,58),(15,39,11),(16,26,194),(5,52,64),(7,68,134),(4,16,63),(10,7,61),(11,85,64),(17,110,82),(13,148,17),(9,181,40),(14,33,132),(18,193,27),(19,154,33),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,15,11),(2,17,10),(12,10,36),(8,76,20),(15,6,128),(16,59,18),(6,58,1),(7,168,58),(4,106,45),(10,83,23),(11,109,90),(17,53,36),(13,87,164),(9,128,203),(14,124,22),(18,12,65),(19,110,189),(20,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,12,6),(2,24,19),(12,6,7),(8,27,33),(15,62,45),(16,45,19),(5,25,42),(7,132,140),(4,50,18),(10,20,101),(11,51,35),(17,60,51),(13,2,14),(9,20,30),(14,35,182),(18,173,30),(19,161,48),(20,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,2,6),(2,16,15),(12,28,50),(8,30,68),(15,72,64),(16,54,36),(5,77,100),(7,76,142),(4,16,105),(10,84,61),(11,30,23),(17,41,37),(13,139,11),(9,162,26),(14,39,3),(18,58,137),(19,165,54),(20,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,3,11),(2,21,26),(12,17,44),(8,86,32),(15,41,31),(16,83,71),(6,71,20),(7,176,70),(4,106,84),(10,47,23),(11,60,52),(17,111,101),(13,71,160),(9,105,194),(14,131,89),(18,84,174),(19,122,11),(20,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,4,6),(2,4,23),(12,56,24),(8,63,16),(15,124,115),(16,188,174),(5,45,121),(7,50,145),(4,0,96),(10,32,9),(11,69,63),(17,70,65),(13,115,10),(9,64,176),(14,40,15),(18,157,32),(19,101,188),(20,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,12,6),(2,24,19),(12,16,7),(8,67,51),(15,137,134),(16,196,193),(5,102,40),(7,179,149),(4,77,73),(10,91,85),(11,51,48),(17,52,51),(13,35,8),(9,198,170),(14,43,32),(18,39,139),(19,103,198),(20,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,8,11),(2,25,14),(12,23,53),(8,1,43),(15,76,84),(16,104,113),(6,12,41),(7,181,83),(4,106,10),(10,5,23),(11,9,15),(17,42,48),(13,61,155),(9,84,183),(14,138,164),(18,159,69),(19,134,36),(20,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,14,6),(2,12,27),(12,58,42),(8,41,19),(15,116,130),(16,84,102),(5,19,55),(7,6,159),(4,90,4),(10,108,24),(11,85,97),(17,71,82),(13,53,4),(9,66,9),(14,46,104),(18,8,141),(19,178,89),(20,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,2,6),(2,16,15),(12,5,50),(8,49,29),(15,2,33),(16,105,144),(5,39,92),(7,14,171),(4,90,42),(10,68,24),(11,30,57),(17,15,37),(13,36,204),(9,45,4),(14,51,181),(18,79,40),(19,184,108),(20,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,12,6),(2,24,19),(12,54,7),(8,85,13),(15,69,102),(16,49,101),(5,63,31),(7,130,177),(4,39,12),(10,75,50),(11,51,82),(17,26,51),(13,150,201),(9,87,146),(14,54,13),(18,68,42),(19,128,52),(20,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,7,6),(2,20,3),(12,9,60),(8,59,40),(15,36,85),(16,129,189),(5,62,126),(7,21,182),(4,90,82),(10,33,24),(11,104,22),(17,61,105),(13,26,197),(9,25,200),(14,57,45),(18,155,146),(19,201,132),(20,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,9,6),(2,8,11),(12,39,33),(8,90,84),(15,91,139),(16,68,132),(5,35,10),(7,201,186),(4,77,76),(10,88,85),(11,18,56),(17,97,23),(13,6,196),(9,150,139),(14,58,53),(18,48,45),(19,137,73),(20,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,0,6),(2,0,7),(12,0,15),(8,0,24),(15,99,5),(16,74,143),(5,90,66),(7,133,189),(4,39,48),(10,41,50),(11,0,41),(17,72,5),(13,140,194),(9,70,134),(14,59,83),(18,140,147),(19,140,79),(20,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,4,6),(2,4,23),(12,56,24),(8,63,16),(15,61,115),(16,142,17),(5,34,105),(7,101,193),(4,16,31),(10,44,61),(11,69,112),(17,27,65),(13,93,192),(9,90,195),(14,61,101),(18,132,149),(19,3,149),(20,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,2,6),(2,16,15),(12,41,50),(8,69,88),(15,82,1),(16,159,53),(5,6,83),(7,158,205),(4,50,97),(10,54,101),(11,30,89),(17,98,37),(13,151,189),(9,151,186),(14,65,149),(18,111,152),(19,13,164),(20,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,9,6),(2,8,11),(12,3,33),(8,71,26),(15,93,22),(16,167,69),(5,56,5),(7,106,2),(4,16,74),(10,2,61),(11,18,77),(17,73,23),(13,79,186),(9,72,184),(14,68,178),(18,202,50),(19,17,171),(20,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,2,6),(2,16,15),(12,51,50),(8,11,10),(15,8,92),(16,111,16),(5,82,79),(7,8,5),(4,77,38),(10,11,85),(11,30,102),(17,83,37),(13,183,181),(9,111,109),(14,71,9),(18,188,52),(19,160,116),(20,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,8,11),(2,25,14),(12,38,53),(8,36,62),(15,86,24),(16,5,127),(6,48,30),(7,86,131),(4,28,2),(10,87,60),(11,9,81),(17,100,48),(13,74,128),(9,73,132),(14,160,113),(18,3,80),(19,183,147),(20,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,0,6),(2,0,7),(12,37,15),(8,17,80),(15,32,125),(16,126,52),(5,51,57),(7,92,15),(4,0,103),(10,22,9),(11,0,75),(17,43,5),(13,39,179),(9,169,102),(14,74,52),(18,168,54),(19,167,130),(20,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,4,6),(2,4,23),(12,31,24),(8,81,73),(15,140,89),(16,199,128),(5,133,94),(7,40,18),(4,90,86),(10,29,24),(11,69,26),(17,112,65),(13,198,177),(9,185,168),(14,77,70),(18,163,56),(19,35,200),(20,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,5,11),(2,9,6),(12,22,18),(8,42,37),(15,105,58),(16,24,158),(6,31,18),(7,143,135),(4,67,65),(10,102,100),(11,94,53),(17,54,19),(13,137,124),(9,136,123),(14,163,161),(18,191,83),(19,190,162),(20,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,12,6),(2,24,19),(12,54,7),(8,85,13),(15,148,102),(16,204,141),(5,49,18),(7,170,23),(4,50,60),(10,89,101),(11,51,14),(17,84,51),(13,127,174),(9,113,163),(14,80,99),(18,47,160),(19,37,2),(20,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,4,6),(2,4,23),(12,43,24),(8,25,93),(15,67,27),(16,147,100),(5,75,93),(7,96,30),(4,0,26),(10,97,9),(11,69,34),(17,99,65),(13,28,172),(9,153,88),(14,84,135),(18,26,161),(19,177,155),(20,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,9,6),(2,8,11),(12,39,33),(8,90,84),(15,26,139),(16,15,172),(5,23,130),(7,47,34),(4,90,13),(10,103,24),(11,18,107),(17,44,23),(13,184,171),(9,171,158),(14,87,146),(18,22,162),(19,45,23),(20,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,1,11),(2,5,18),(12,49,8),(8,53,83),(15,4,123),(16,56,14),(6,70,68),(7,99,148),(4,28,80),(10,10,60),(11,24,4),(17,85,62),(13,51,119),(9,27,104),(14,175,55),(18,145,86),(19,5,186),(20,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,8,11),(2,25,14),(12,12,53),(8,56,23),(15,16,143),(16,67,32),(6,26,23),(7,24,153),(4,106,53),(10,73,23),(11,9,108),(17,63,48),(13,180,118),(9,172,100),(14,177,86),(18,29,194),(19,8,195),(20,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,7,6),(2,20,3),(12,34,60),(8,38,78),(15,119,111),(16,185,171),(5,70,107),(7,160,51),(4,39,19),(10,70,50),(11,104,95),(17,113,105),(13,81,162),(9,189,68),(14,91,48),(18,77,60),(19,194,185),(20,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,12,6),(2,24,19),(12,30,7),(8,8,70),(15,80,74),(16,58,51),(5,15,9),(7,124,54),(4,16,110),(10,74,61),(11,51,45),(17,55,51),(13,29,161),(9,205,141),(14,93,67),(18,73,62),(19,69,62),(20,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,13,11),(2,1,2),(12,20,2),(8,64,34),(15,49,44),(16,88,80),(6,40,46),(7,32,164),(4,106,94),(10,39,23),(11,78,74),(17,7,4),(13,169,109),(9,155,85),(14,185,158),(18,103,91),(19,24,19),(20,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,0,6),(2,0,7),(12,37,15),(8,17,80),(15,113,125),(16,82,99),(5,37,41),(7,126,64),(4,16,40),(10,40,61),(11,0,8),(17,114,5),(13,19,159),(9,191,130),(14,102,144),(18,143,170),(19,80,86),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,2,6),(2,16,15),(12,5,50),(8,49,29),(15,21,33),(16,13,33),(5,11,59),(7,110,67),(4,0,29),(10,94,9),(11,30,43),(17,28,37),(13,200,158),(9,95,48),(14,103,153),(18,35,66),(19,7,18),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,9,6),(2,8,11),(12,25,33),(8,52,66),(15,29,48),(16,22,50),(5,61,120),(7,42,72),(4,77,6),(10,46,85),(11,18,29),(17,6,23),(13,129,156),(9,12,43),(14,105,183),(18,128,171),(19,12,31),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,15,11),(2,17,10),(12,10,36),(8,76,20),(15,104,128),(16,125,154),(6,36,52),(7,111,185),(4,28,83),(10,6,60),(11,109,11),(17,16,36),(13,15,103),(9,192,65),(14,191,81),(18,154,199),(19,43,59),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,5,11),(2,9,6),(12,32,18),(8,79,57),(15,117,146),(16,133,169),(6,62,8),(7,45,188),(4,106,56),(10,69,23),(11,94,115),(17,115,19),(13,149,101),(9,118,60),(14,194,108),(18,38,96),(19,47,70),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,7,6),(2,20,3),(12,9,60),(8,59,40),(15,53,85),(16,38,81),(5,32,96),(7,114,82),(4,0,71),(10,56,9),(11,104,6),(17,74,105),(13,187,153),(9,78,35),(14,107,28),(18,106,175),(19,22,42),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,12,6),(2,24,19),(12,6,7),(8,27,33),(15,12,45),(16,112,156),(5,116,1),(7,73,85),(4,90,52),(10,57,24),(11,51,80),(17,29,51),(13,142,152),(9,97,108),(14,110,41),(18,98,176),(19,94,117),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,13,11),(2,1,2),(12,57,2),(8,82,92),(15,127,14),(16,140,186),(6,19,39),(7,172,195),(4,67,33),(10,18,100),(11,78,105),(17,87,4),(13,76,99),(9,34,54),(14,197,136),(18,131,203),(19,51,77),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,3,11),(2,21,26),(12,17,44),(8,86,32),(15,142,31),(16,146,202),(6,51,69),(7,116,200),(4,28,9),(10,82,60),(11,60,91),(17,64,101),(13,3,97),(9,178,51),(14,200,155),(18,15,99),(19,53,83),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,0,6),(2,0,7),(12,11,15),(8,35,44),(15,46,96),(16,135,203),(5,3,33),(7,80,98),(4,90,92),(10,19,24),(11,0,36),(17,75,5),(13,130,145),(9,79,94),(14,115,121),(18,177,70),(19,106,138),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,1,11),(2,5,18),(12,4,8),(8,91,7),(15,13,66),(16,162,29),(6,34,56),(7,178,3),(4,67,75),(10,93,100),(11,24,68),(17,30,62),(13,65,91),(9,14,41),(14,1,8),(18,201,102),(19,64,100),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,9,6),(2,8,11),(12,3,33),(8,71,26),(15,108,22),(16,78,155),(5,28,112),(7,184,104),(4,39,58),(10,31,50),(11,18,65),(17,86,23),(13,30,144),(9,121,13),(14,117,152),(18,158,71),(19,40,81),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,14,6),(2,12,27),(12,58,42),(8,41,19),(15,70,130),(16,148,31),(5,110,13),(7,139,105),(4,16,41),(10,36,61),(11,85,16),(17,38,82),(13,188,143),(9,144,86),(14,119,172),(18,150,72),(19,113,156),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,15,11),(2,17,10),(12,47,36),(8,2,77),(15,37,97),(16,176,65),(6,16,47),(7,57,10),(4,106,21),(10,106,23),(11,109,38),(17,103,36),(13,125,88),(9,80,32),(14,2,50),(18,184,104),(19,74,114),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,4,6),(2,4,23),(12,19,24),(8,45,54),(15,79,147),(16,157,48),(5,27,68),(7,88,108),(4,90,20),(10,95,24),(11,69,2),(17,17,65),(13,120,141),(9,57,81),(14,122,198),(18,33,180),(19,118,163),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,2,6),(2,16,15),(12,5,50),(8,49,29),(15,100,33),(16,170,79),(5,131,43),(7,146,113),(4,16,81),(10,107,61),(11,30,99),(17,88,37),(13,173,138),(9,124,74),(14,126,38),(18,10,181),(19,123,174),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,3,11),(2,21,26),(12,55,44),(8,9,89),(15,71,149),(16,201,109),(6,29,63),(7,62,25),(4,106,61),(10,66,23),(11,60,5),(17,39,101),(13,117,80),(9,58,19),(14,11,134),(18,46,2),(19,82,136),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,10,11),(2,13,22),(12,14,27),(8,12,28),(15,83,20),(16,1,122),(6,55,22),(7,194,29),(4,67,36),(10,14,100),(11,40,110),(17,18,78),(13,37,77),(9,196,15),(14,14,154),(18,136,108),(19,87,144),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,12,6),(2,24,19),(12,54,7),(8,85,13),(15,19,102),(16,115,30),(5,22,122),(7,66,118),(4,77,46),(10,1,85),(11,51,1),(17,102,51),(13,82,136),(9,159,1),(14,128,73),(18,204,183),(19,61,121),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,0,6),(2,0,7),(12,48,15),(8,55,6),(15,121,68),(16,187,110),(5,101,26),(7,17,120),(4,50,30),(10,4,101),(11,0,72),(17,45,5),(13,31,134),(9,179,67),(14,130,90),(18,197,185),(19,131,187),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,1,11),(2,5,18),(12,40,8),(8,15,65),(15,94,35),(16,12,138),(6,13,53),(7,129,35),(4,28,15),(10,78,60),(11,24,100),(17,116,62),(13,170,75),(9,126,11),(14,17,186),(18,21,5),(19,92,152),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,7,6),(2,20,3),(12,9,60),(8,59,40),(15,135,85),(16,195,123),(5,21,81),(7,152,122),(4,16,7),(10,67,61),(11,104,59),(17,31,105),(13,163,132),(9,103,61),(14,133,118),(18,82,76),(19,135,196),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,8,11),(2,25,14),(12,1,53),(8,18,5),(15,103,52),(16,21,152),(6,43,9),(7,69,38),(4,106,101),(10,30,23),(11,9,87),(17,89,48),(13,105,72),(9,39,6),(14,19,5),(18,119,112),(19,95,159),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,4,6),(2,4,23),(12,56,24),(8,63,16),(15,9,115),(16,4,153),(5,124,58),(7,26,127),(4,50,72),(10,79,101),(11,69,31),(17,104,65),(13,21,126),(9,161,52),(14,137,168),(18,64,78),(19,142,9),(20,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,0,6),(2,0,7),(12,37,15),(8,17,80),(15,131,125),(16,191,184),(5,8,14),(7,12,147),(4,39,25),(10,59,50),(11,0,113),(17,8,5),(13,175,116),(9,22,173),(14,143,127),(18,94,190),(19,102,192),(20,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,4,6),(2,4,23),(12,31,24),(8,81,73),(15,90,89),(16,66,63),(5,89,48),(7,167,151),(4,16,11),(10,64,61),(11,69,67),(17,66,65),(13,133,114),(9,42,21),(14,145,140),(18,89,192),(19,169,71),(20,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,5,11),(2,9,6),(12,22,18),(8,42,37),(15,59,58),(16,98,95),(6,4,66),(7,91,77),(4,106,104),(10,27,23),(11,94,92),(17,20,19),(13,66,55),(9,199,187),(14,29,27),(18,124,14),(19,127,29),(20,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,12,6),(2,24,19),(12,54,7),(8,85,13),(15,98,102),(16,73,77),(5,7,109),(7,112,154),(4,90,99),(10,12,24),(11,51,54),(17,46,51),(13,58,112),(9,182,16),(14,147,165),(18,187,85),(19,173,78),(20,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,4,6),(2,4,23),(12,43,24),(8,25,93),(15,17,27),(16,11,28),(5,30,44),(7,20,157),(4,39,64),(10,21,50),(11,69,79),(17,56,65),(13,165,108),(9,5,160),(14,150,205),(18,172,87),(19,112,16),(20,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,9,6),(2,8,11),(12,39,33),(8,90,84),(15,120,139),(16,87,108),(5,114,85),(7,175,162),(4,16,47),(10,28,61),(11,18,28),(17,9,23),(13,121,107),(9,23,7),(14,151,20),(18,166,88),(19,180,93),(20,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,1,11),(2,5,18),(12,49,8),(8,53,83),(15,101,123),(16,121,150),(6,49,45),(7,22,95),(4,67,3),(10,51,100),(11,24,42),(17,47,62),(13,185,45),(9,107,177),(14,34,129),(18,75,18),(19,143,57),(20,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,15,11),(2,17,10),(12,35,36),(8,60,61),(15,126,10),(16,137,181),(6,32,33),(7,102,103),(4,106,68),(10,58,23),(11,109,20),(17,10,36),(13,40,41),(9,164,165),(14,36,180),(18,59,20),(19,151,76),(20,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,0,6),(2,0,7),(12,11,15),(8,35,44),(15,63,96),(16,47,96),(5,108,4),(7,156,174),(4,0,79),(10,49,9),(11,0,27),(17,90,5),(13,85,104),(9,131,147),(14,157,96),(18,126,92),(19,126,50),(20,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,12,6),(2,24,19),(12,30,7),(8,8,70),(15,30,74),(16,124,183),(5,106,98),(7,60,180),(4,50,37),(10,110,101),(11,51,86),(17,21,51),(13,166,100),(9,69,202),(14,162,139),(18,1,196),(19,197,129),(20,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,9,6),(2,8,11),(12,13,33),(8,14,47),(15,55,107),(16,139,9),(5,74,76),(7,125,190),(4,90,102),(10,8,24),(11,18,62),(17,91,23),(13,23,96),(9,133,197),(14,166,189),(18,189,198),(19,1,145),(20,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,0,6),(2,0,7),(12,37,15),(8,17,80),(15,65,125),(16,145,25),(5,129,132),(7,63,196),(4,50,78),(10,72,101),(11,0,47),(17,67,5),(13,157,94),(9,46,193),(14,169,18),(18,74,95),(19,6,153),(20,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,1,11),(2,5,18),(12,26,8),(8,72,46),(15,34,95),(16,173,61),(6,27,38),(7,165,117),(4,28,55),(10,38,60),(11,24,76),(17,22,62),(13,95,33),(9,201,148),(14,47,100),(18,105,130),(19,170,111),(20,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,2,6),(2,16,15),(12,5,50),(8,49,29),(15,118,33),(16,86,168),(5,99,17),(7,39,198),(4,39,69),(10,16,50),(11,30,84),(17,106,37),(13,135,92),(9,166,129),(14,170,25),(18,179,200),(19,148,91),(20,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,9,6),(2,8,11),(12,25,33),(8,52,66),(15,129,48),(16,94,182),(5,20,72),(7,169,203),(4,0,43),(10,81,9),(11,18,71),(17,76,23),(13,59,89),(9,91,122),(14,174,42),(18,61,97),(19,150,98),(20,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,15,11),(2,17,10),(12,10,36),(8,76,20),(15,57,128),(16,190,91),(6,10,25),(7,41,123),(4,67,8),(10,48,100),(11,109,50),(17,93,36),(13,154,27),(9,47,143),(14,49,148),(18,81,133),(19,175,125),(20,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,7,6),(2,20,3),(12,9,60),(8,59,40),(15,3,85),(16,107,8),(5,123,50),(7,46,4),(4,39,108),(10,92,50),(11,104,46),(17,40,105),(13,122,86),(9,152,112),(14,176,94),(18,37,100),(19,157,109),(20,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,12,6),(2,24,19),(12,6,7),(8,27,33),(15,109,45),(16,175,92),(5,69,91),(7,204,7),(4,16,91),(10,96,61),(11,51,116),(17,107,51),(13,70,84),(9,167,180),(14,179,114),(18,28,101),(19,27,181),(20,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,12,6),(2,24,19),(12,16,7),(8,67,51),(15,38,134),(16,131,62),(5,12,87),(7,53,16),(4,39,32),(10,55,50),(11,51,10),(17,92,51),(13,110,78),(9,135,99),(14,184,173),(18,109,205),(19,168,133),(20,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,1,11),(2,5,18),(12,4,8),(8,91,7),(15,112,66),(16,27,165),(6,7,35),(7,121,136),(4,106,109),(10,15,23),(11,24,106),(17,108,62),(13,202,20),(9,92,119),(14,60,69),(18,134,31),(19,193,166),(20,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,8,11),(2,25,14),(12,23,53),(8,1,43),(15,122,84),(16,35,177),(6,37,61),(7,55,138),(4,67,85),(10,80,100),(11,9,96),(17,77,48),(13,131,18),(9,8,114),(14,62,98),(18,16,138),(19,199,172),(20,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,15,11),(2,17,10),(12,47,36),(8,2,77),(15,136,97),(16,46,197),(6,64,21),(7,183,141),(4,28,59),(10,34,60),(11,109,83),(17,58,36),(13,56,16),(9,154,110),(14,63,125),(18,114,34),(19,205,179),(20,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,4,6),(2,4,23),(12,19,24),(8,45,54),(15,28,147),(16,20,178),(5,119,24),(7,9,36),(4,16,54),(10,17,61),(11,69,39),(17,94,65),(13,47,69),(9,137,156),(14,188,56),(18,178,107),(19,49,30),(20,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,2,6),(2,16,15),(12,5,50),(8,49,29),(15,51,33),(16,37,7),(5,86,2),(7,93,44),(4,50,5),(10,35,101),(11,30,19),(17,49,37),(13,111,67),(9,188,149),(14,192,112),(18,153,110),(19,55,41),(20,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,3,11),(2,21,26),(12,55,44),(8,9,89),(15,23,149),(16,70,41),(6,3,42),(7,191,155),(4,28,100),(10,104,60),(11,60,44),(17,1,101),(13,43,9),(9,138,96),(14,72,204),(18,186,142),(19,10,203),(20,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,12,6),(2,24,19),(12,54,7),(8,85,13),(15,114,102),(16,180,166),(5,113,78),(7,197,49),(4,0,87),(10,43,9),(11,51,37),(17,57,51),(13,12,64),(9,10,71),(14,196,142),(18,135,113),(19,191,182),(20,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,0,6),(2,0,7),(12,48,15),(8,55,6),(15,75,68),(16,55,42),(5,54,118),(7,150,52),(4,90,70),(10,45,24),(11,0,111),(17,11,5),(13,167,63),(9,29,145),(14,199,159),(18,129,115),(19,67,58),(20,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,1,11),(2,5,18),(12,40,8),(8,15,65),(15,43,35),(16,85,75),(6,60,28),(7,65,163),(4,67,49),(10,3,100),(11,24,21),(17,68,62),(13,106,7),(9,190,89),(14,75,44),(18,165,144),(19,21,14),(20,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,7,6),(2,20,3),(12,9,60),(8,59,40),(15,87,85),(16,64,57),(5,111,36),(7,97,56),(4,50,44),(10,105,101),(11,104,101),(17,109,105),(13,102,62),(9,174,140),(14,202,187),(18,13,6),(19,72,68),(20,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(3,8,11),(2,25,14),(12,1,53),(8,18,5),(15,56,52),(16,93,89),(6,17,57),(7,199,166),(4,28,23),(10,65,60),(11,9,7),(17,50,48),(13,32,5),(9,116,82),(14,78,66),(18,49,41),(19,28,25),(20,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(3,9,6),(2,8,11),(12,39,33),(8,90,84),(15,141,139),(16,200,198),(5,80,53),(7,71,59),(4,39,35),(10,52,50),(11,18,17),(17,24,23),(13,73,60),(9,75,59),(14,203,195),(18,118,116),(19,204,202),(20,0,103),(0,0,0)]
] = true := by decide +kernel

private lemma column21 : ∀ r ∈ list21,
    (Nat.digits 2 ((2 ^ (3240 * r + 2801)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 :=
  checkRows21_sound orbitTable_ok col21_ok

set_option maxRecDepth 4096 in
private lemma route21 (q : ℕ) (hq : q % 9450 ∈ ([1536, 2796, 3004, 4894, 5316, 6576, 6784, 8466, 8674, 9096] : List ℕ)) :
    q % 198450 ∈ list21 ∨ q % 198450 ∈ listSurvA ∨ q % 198450 ∈ listSurvB := by
  have hfin : ∀ r0 ∈ ([1536, 2796, 3004, 4894, 5316, 6576, 6784, 8466, 8674, 9096] : List ℕ), ∀ j : Fin 21,
      r0 + 9450 * j.val ∈ list21 ∨ r0 + 9450 * j.val ∈ listSurvA ∨ r0 + 9450 * j.val ∈ listSurvB := by decide +kernel
  have h := hfin (q % 9450) hq ⟨(q / 9450) % 21, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 9450 + 9450 * (q / 9450 % 21) = q % 198450 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ q : ℕ, q % 198450 ∈ ([2796, 4894, 5316, 6784, 12454, 16026, 18124, 18546, 20436, 23794, 24216, 25476, 25684, 27366, 27996, 31146, 31354, 33244, 33666, 34926, 35134, 37446, 39336, 42694, 43116, 44584, 50046, 50254, 52566, 54034, 55716, 55924, 56346, 58236, 59704, 61594, 63276, 63484, 65374, 69154, 71044, 71466, 72934, 74824, 75246, 78396, 80494, 84274, 84696, 88054, 90366, 91626, 93516] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2801)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2801)).choose k) = true

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ q : ℕ, q % 198450 ∈ ([93724, 94146, 99394, 99816, 101076, 101284, 103174, 106746, 112416, 113046, 114936, 118294, 122074, 122496, 124386, 131946, 133836, 135304, 137194, 137616, 138876, 139084, 140766, 140974, 141396, 143286, 144546, 144754, 146644, 150424, 150846, 154204, 156516, 157776, 157984, 159666, 162186, 163654, 165544, 165966, 167434, 172896, 174994, 176884, 178566, 178774, 179196, 182346, 184866, 186126, 188224, 188646, 190536, 193894] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2801)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2801)).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro hA hB q _ hq
  have hq' : q % 9450 ∈ ([1536, 2796, 3004, 4894, 5316, 6576, 6784, 8466, 8674, 9096] : List ℕ) := hq
  have bound : 21 ≤ 2 ^ (3240 * q + 2801) :=
    le_trans (by decide : 21 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route21 q hq' with h | h | h
  · exact witness _ 21 (by decide) (by omega) (lift21 q (column21 _ h))
  · exact hA q h
  · exact hB q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
