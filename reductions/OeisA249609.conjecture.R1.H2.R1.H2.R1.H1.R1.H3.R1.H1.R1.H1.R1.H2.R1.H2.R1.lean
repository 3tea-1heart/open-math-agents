import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

/- Column-21 shared-orbit binary long-division proof and column-22/23 reduction
   for OeisA249609 progression 3240*q + 2705 on 4 classes mod 9450.
   Unconditionally proves 44/84 mod-198450 lifts via column 21 inline, and reduces the rest to
   H1 (201 finite column-22 checks), H2 (124 finite column-23 checks), and H3 (115 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1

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
private def orb4 : Orbit := (97987168125, 36695996396, [
  (70655,10524272953,1), (240755,34787762203,0), (410855,59051251453,1), (510300,84289763771,0), (680400,34829574146,0), (732155,72219897328,0), 
  (850500,83356552646,0), (1261355,82381529578,1), (1701000,32029940771,1), (1771655,57184829203,1), (2111855,7724639578,1), (2362500,24771632021,0), 
  (2433155,20893285453,1), (2551500,78690497021,0), (2792255,6791428453,1), (3213000,71432188271,0), (3231900,76824074771,0), (3402000,27363885146,0), 
  (3472655,5858217328,0), (3642755,30121706578,1), (3812855,54385195828,0), (4082400,25497462896,0), (4663355,77715473953,1), (4762800,23631040646,0), 
  (5173655,52518773578,1), (5513855,3058583953,0), (5783400,20831407271,1), (6024155,75849051703,0), (6194255,2125372828,1), (6463800,18964985021,1), 
  (6874655,1192161703,0), (7214855,49719140203,0), (7314300,65625541271,1), (7465500,10773465146,1), (7484400,16165351646,0), (7654500,64692330146,0), 
  (8316000,57434021396,1), (8386655,86218064203,0), (8575655,47852717953,1), (8745755,72116207203,0), (8915855,96379696453,1), (9015300,60959485646,1), 
  (9166500,6107409521,0), (9596255,95446485328,1), (10017000,52767965771,1), (10276655,94513274203,1), (10446755,20789595328,0), (10616855,45053084578,1), 
  (10716300,56293430021,0), (10867500,1441353896,0), (10938155,58221730453,1), (11056500,55360218896,1), (11297255,44119873453,1), (11566800,4966818146,0), 
  (11907000,4033607021,1), (11977655,43186662328,0), (12417300,51627374396,1), (12587400,2167184771,1), (12639155,6895118578,1), (13168355,17056750828,1), 
  (13267800,300762521,1), (13419000,43435854521,1), (13437900,48827741021,1), (13489655,30225396703,0), (13608000,97354719521,0), (14018855,40387028953,1), 
  (14118300,46961318771,0), (14458500,46028107646,1), (14529155,15190328578,1), (14869355,63717307078,0), (14968800,93621875021,0), (15190655,76885952953,0), 
  (15309000,92688663896,0), (15379655,38520606703,0), (15819300,42295263146,0), (15989400,90822241646,1), (16159500,41362052021,0), (16230155,61850884828,1), 
  (16400255,86114374078,1), (16891655,25559341078,0), (17010000,88022608271,1), (17080655,85181162953,1), (17420855,35720973328,0), (17520300,37629207521,1), 
  (17671500,80764299521,0), (17690400,86156186021,1), (17742155,48889619203,1), (17860500,36695996396,1)
])
private lemma orb4_ok : OrbitValid orb4 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (97987168125, 8575578353, [
  (189000,87380073353,0), (340200,52436501228,0), (580955,9659420704,0), (751055,45121443454,0), (850500,69234301478,1), (921155,80583466204,0), 
  (1039500,50051628353,0), (1431455,88982366329,1), (1701000,31905856478,0), (2041200,75766779353,1), (2281955,70318143829,0), (2381400,21640534103,0), 
  (2622155,43255021204,1), (2740500,73381906478,1), (2891700,38438334353,1), (3132455,51653921329,1), (3231900,82299257228,0), (3302555,87115944079,1), 
  (3472655,24590798704,1), (3661655,96655435579,0), (3742200,1109889353,1), (3982955,32989698829,1), (4153055,68451721579,1), (4833455,14325476329,0), 
  (5173655,85249521829,1), (5362655,59326990579,1), (5683955,93648421954,0), (5783400,68301090353,0), (5953500,41237967728,0), (6024155,66585299329,0), 
  (6142500,22055294603,0), (6213155,40662768079,1), (6293700,85098890603,1), (6633900,30972645353,1), (6804000,3909522728,1), (7484400,91631368478,1), 
  (7555055,91781999704,0), (7654500,64568245853,0), (7725155,29256854329,0), (7994700,10442000603,1), (8505000,27239800853,0), (8694000,8057127728,1), 
  (8845200,71100723728,1), (9185400,16974478478,1), (9256055,54453554704,0), (9355500,87898523978,1), (9426155,89915577454,0), (9544500,68715850853,0), 
  (9936455,327309454,0), (10206000,50570078978,0), (10276655,71251354954,0), (10395000,31387405853,1), (10465655,45328823704,0), (10546200,94431001853,1), 
  (10957055,17125109704,0), (11127155,52587132454,1), (11977655,33922909954,0), (12487955,42321810079,1), (12587400,63635034728,1), (12757500,36571912103,0), 
  (12828155,15258687454,1), (13017155,87323324329,0), (13437900,26306589728,0), (13508555,59119610329,0), (13797000,78047962103,1), (13867655,68659101829,1), 
  (14188955,4993365079,1), (14288400,86965312853,0), (14458500,59902190228,1), (14529155,75917410579,1), (15039455,84316310704,1), (15138900,49636867853,1), 
  (15498000,3391072103,1), (15568655,31330656829,1), (15649200,66434668103,0), (15889955,65652088204,1), (15989400,12308422853,1), (16060055,3126942829,0), 
  (16159500,83232468353,1), (16419155,12666434329,1), (16740455,46987865704,0), (16839900,72967145978,1), (16910555,82449888454,1), (17010000,45904023353,0), 
  (17080655,19924743079,1), (17269655,91989379954,0), (17690400,35638700978,0), (17860500,8575578353,0)
])
private lemma orb5_ok : OrbitValid orb5 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (141537020625, 59181862451, [
  (18900,24134600201,1), (32855,18821128318,1), (37800,130624358576,0), (70655,125310886693,1), (94500,25482571826,0), (127355,72739993318,1), 
  (132300,96925067951,1), (146255,55216362193,1), (226800,63225777326,1), (259655,91611596068,1), (302400,64573748951,0), (316355,39040702693,1), 
  (321300,29526486701,1), (335255,21517071568,0), (378000,65921720576,1), (448655,57912305443,1), (472500,32222429951,1), (505355,5341412068,0), 
  (585900,105012897701,0), (618755,41736645943,1), (694355,113179142068,1), (699300,36266344826,0), (713255,95655510943,1), (732155,78131879818,0), 
  (756000,72661578701,0), (793800,2567054201,0), (826655,132050744818,1), (850500,38962288076,0), (888300,110404784201,0), (921155,44432589193,1), 
  (945000,5262997451,0), (977855,133398716443,0), (996755,115875085318,1), (1015655,98351454193,1), (1072355,45780560818,0), (1077300,43006202951,1), 
  (1110155,10733298568,1), (1134000,79401436826,0), (1152900,44354174576,1), (1166855,99699425818,1), (1171800,9306912326,1), (1228500,45702146201,1), 
  (1266300,117144642326,0), (1280255,136094659693,0), (1299155,118571028568,1), (1323000,12002855576,0), (1341900,118492613951,1), (1374755,48476504068,0), 
  (1417500,119840585576,0), (1436400,84793323326,0), (1450355,119919000193,1), (1469255,102395369068,0), (1488155,84871737943,0), (1512000,86141294951,0), 
  (1544855,32300844568,1), (1549800,16046770451,1), (1563755,14777213443,1), (1606500,52442004326,0), (1625400,17394742076,1), (1639355,86219709568,0), 
  (1677155,51172447318,1), (1733855,140138574568,0), (1771655,105091312318,1), (1814400,91533181451,0), (1833300,56485919201,0), (1866155,17473156693,0), 
  (1908900,57833890826,1), (1922855,106439283943,1), (1927800,22786628576,1), (1984500,59181862451,0)
])
private lemma orb6_ok : OrbitValid orb6 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (141537020625, 120589458701, [
  (70655,108835677943,1), (94500,86890168076,0), (165155,21217522318,1), (189000,53190877451,1), (354155,129055252318,0), (567000,59930735576,1), 
  (945000,66670593701,0), (1015655,81876245443,1), (1134000,140809033076,1), (1299155,102095819818,0), (1417500,39711161201,0), (1488155,68396529193,1), 
  (1512000,6011870576,1), (1582655,122315394193,0), (1771655,88616103568,0), (1795500,46451019326,1), (1960655,54916812943,1), (1984500,120589458701,0)
])
private lemma orb7_ok : OrbitValid orb7 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (293961504375, 161125043017, [
  (921155,151991469956,1), (3472655,207984137456,1), (3969000,139350116767,0), (6024155,263976804956,1), (8575655,26007968081,1), (11127155,82000635581,0), 
  (11694155,192430618706,1), (12658055,56803935206,0), (13168355,244379371331,1), (13678655,137993303081,0), (14245655,248423286206,0), (15209555,112796602706,0), 
  (16230155,193985970581,0), (17860500,63137874892,0), (18271355,62403201956,0), (20312555,224781937706,0), (21333155,12009801206,1), (21829500,41362948642,0), 
  (21900155,122439784331,0), (22864055,280774605206,0), (23374355,174388536956,0), (23884655,68002468706,0), (25415555,42805768331,0), (25925855,230381204456,1), 
  (27967055,98798435831,0), (30518555,154791103331,0), (33070055,210783770831,0), (33580355,104397702581,1), (34090655,291973138706,0), (34657655,108441617456,0), 
  (35621555,266776438331,0), (35721000,259112211142,1), (36131855,160390370081,1), (39690000,237337284892,0), (40724555,84800268956,1), (41234855,272375705081,0), 
  (42312155,276419619956,0), (44863655,38450783081,0), (45827555,196785603956,0), (46848155,277974971831,1), (47415155,94443450581,0), (48379055,252778271456,1), 
  (48889355,146392203206,1), (49399655,40006134956,1), (49966655,150436118081,1), (51440855,202384870706,0), (51951155,95998802456,0), (52518155,206428785581,0), 
  (53482055,70802102081,1), (53581500,161125043017,0)
])
private lemma orb8_ok : OrbitValid orb8 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (293961504375, 193108643786, [
  (1488155,215253041473,1), (3472655,237027967723,1), (5103000,53126975036,1), (5613300,156713409911,0), (7654500,277097645036,0), (8164800,86722575536,0), 
  (8675100,190309010411,0), (9072000,238213848161,0), (12757500,137115976286,0), (13267800,240702411161,1), (16329600,274298011661,1), (16726500,28241345036,0), 
  (17860500,291095811911,1), (19278000,252212015036,0), (19348655,117265873348,1), (20412000,221104977536,0), (20922300,30729908036,0), (21333155,139040799598,0), 
  (21432600,134316342911,0), (22963500,151114143161,0), (23473800,254700578036,0), (23984100,64325508536,1), (24381000,112230346286,0), (25515000,81123308786,1), 
  (26535600,288296178536,1), (26932500,42239511911,0), (28066500,11132474411,1), (29087100,218305344161,0), (29484000,266210181911,0), (33169500,165112310036,1), 
  (33679800,268698744911,0), (34190100,78323675411,1), (36741600,8332841036,1), (37209155,19278705223,0), (38782800,128717076161,0), (39193655,41053631473,0), 
  (39293100,232303511036,0), (40824000,249101311286,1), (41844600,162312676661,1), (42241500,210217514411,1), (43885800,282696911786,0), (44396100,92321842286,1), 
  (45927000,109119642536,0), (46947600,22331007911,0), (47344500,70235845661,1), (49499100,246301677911,1), (49896000,245011286,0), (51030000,263099478161,1), 
  (51540300,72724408661,0), (53581500,193108643786,1)
])
private lemma orb9_ok : OrbitValid orb9 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (881884513125, 377896287046, [
  (70655,113545948403,0), (3472655,356180840903,0), (5003555,112612737278,0), (7725155,659474456528,0), (11127155,20224835903,1), (15309000,797841293296,1), 
  (15719855,171405038153,0), (18781655,566153344028,0), (20312555,322585240403,1), (22963500,125929283296,0), (23034155,869446959653,0), (23374355,717333546278,0), 
  (26436155,230197339028,0), (27967055,868513748528,1), (30688655,533490954653,1), (35621555,532557743528,0), (38272500,545874289546,1), (38683355,45421536278,1), 
  (41745155,440169842153,1), (43276055,196601738528,0), (45927000,755846792671,1), (45997655,743463457778,1), (49399655,104213837153,1), (53652155,407507452778,0), 
  (57054155,650142345278,1), (58585055,406574241653,1), (61236000,293907285796,0), (61646855,801322547528,0), (66239555,70618236653,0), (68890500,503879788921,0), 
  (73894055,616546744778,0), (80017655,524158843403,1), (84199500,41940282046,1), (84610355,675339045653,0), (87672155,188202838403,1), (89203055,826519247903,1), 
  (91854000,251912785171,0), (91924655,491496454028,0), (92264855,339383040653,1), (104512055,154607237903,1), (112166555,700535746028,0), (114817500,881830294546,1), 
  (115228355,213399538778,1), (118290155,608147844653,0), (119821055,364579741028,0), (122882855,759328046903,0), (125944655,272191839653,1), (130126500,419890787671,1), 
  (130197155,575485455278,1), (130537355,423372041903,1), (133599155,818120347778,0), (137781000,629863290796,1), (145506155,785457958403,1), (150439055,784524747278,1), 
  (153090000,167923783921,0), (156562655,692136845903,0), (160744500,377896287046,0)
])
private lemma orb10_ok : OrbitValid orb10 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1273833185625, 595506498019, [
  (510300,631901731894,1), (850500,1080776283019,0), (921155,107772147017,0), (1020600,668296965769,1), (2551500,777482667394,1), (3061800,813877901269,0), 
  (3402000,1262752452394,0), (3472655,835676824517,0), (3572100,850273135144,0), (5103000,959458836769,1), (5613300,995854070644,1), (6024155,289748316392,1), 
  (6123600,1032249304519,0), (7654500,1141435006144,1), (8164800,1177830240019,0), (8505000,352871605519,1), (8575655,1017652993892,1), (8675100,1214225473894,1), 
  (10206000,49577989894,0), (11056500,534847774894,0), (11127155,471724485767,1), (11226600,122368457644,0), (12757500,231554159269,1), (13267800,267949393144,0), 
  (13608000,716823944269,0), (13678655,1199629163267,0), (13778100,304344627019,0), (15309000,413530328644,1), (16159500,898800113644,0), (16230155,653700655142,0), 
  (16329600,486320796394,0), (17860500,595506498019,1)
])
private lemma orb11_ok : OrbitValid orb11 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1273833185625, 846753409717, [
  (70655,295889815556,1), (921155,356548538681,0), (1020600,1247100982342,0), (1941755,1193638917806,0), (2041200,373615369342,1), (2551500,1210705748467,0), 
  (2622155,477865984931,1), (3472655,538524708056,1), (3982955,320153304806,0), (4493255,101781901556,0), (4592700,737567708092,1), (5103000,300824901592,0), 
  (5173655,659842154306,0), (6024155,720500877431,1), (6123600,701172474217,0), (6534455,502129474181,1), (7044755,283758070931,0), (7144200,1101520046842,0), 
  (7654500,664777240342,0), (7725155,841818323681,1), (8575655,902477046806,1), (8675100,1065124812967,0), (9085955,684105643556,1), (9596255,465734240306,1), 
  (9695700,191639199967,0), (10206000,1028729579092,1), (10276655,1023794493056,1), (11127155,1084453216181,1), (11226600,155243966092,1), (11637455,866081812931,1), 
  (12147755,647710409681,1), (12247200,555591538717,1), (12757500,118848732217,1), (12828155,1205770662431,1), (13678655,1266429385556,1), (13778100,519196304842,1), 
  (14699255,829686579056,0), (14798700,919543877467,0), (15309000,482801070967,1), (16230155,174572369306,0), (16740455,1230034151681,1), (17250755,1011662748431,0), 
  (17350200,9663030592,1), (17860500,846753409717,1)
])
private lemma orb12_ok : OrbitValid orb12 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (1273833185625, 1102559776148, [
  (70655,432191256139,0), (170100,277601141648,0), (240755,19711938889,0), (340200,726475692773,1), (543155,1267933663639,1), (580955,468586490014,1), 
  (850500,799266160523,0), (1393655,479370263014,1), (1431455,953856275014,0), (1701000,495972544898,1), (1871100,944847096023,0), (2041200,119888461523,1), 
  (2173500,44402050523,0), (2244155,964640048014,1), (2551500,192678929273,0), (2622155,614167425514,1), (2792255,201688108264,1), (2891700,1090428031523,0), 
  (3132455,650562659389,0), (3402000,1163218499273,0), (3472655,1099437210514,0), (3642755,686957893264,0), (3742200,787134415898,0), (3945155,661346432389,1), 
  (4252500,859924883648,0), (4422600,34966249148,0), (4493255,1172227678264,0), (4592700,483840800273,0), (4833455,347269043764,1), (5273100,1005505819148,0), 
  (5443200,180547184648,1), (5683955,832538828764,0), (5953500,253337652398,1), (6194255,868934062639,1), (6293700,1151086754648,1), (6426000,1075600343648,1), 
  (6496655,843322601764,0), (6804000,1223877222398,1), (6874655,492849979264,0), (7044755,80370662014,1), (7144200,847793139023,0), (7347155,54759201139,0), 
  (7384955,529245213139,1), (7725155,978119764264,0), (7895255,565640447014,0), (8575655,189556363639,0), (8845200,241205907773,1), (8977500,165719496773,1), 
  (9426155,674826148639,0), (9828000,1136259066773,0), (9898655,236735370514,0), (10206000,10702759898,1), (10276655,1160095933639,1), (10376100,459577311023,0), 
  (10546200,908451862148,1), (10678500,832965451148,1), (11127155,371532533014,0), (11297255,1232886401389,1), (11396700,605158246523,0), (11529000,529671835523,1), 
  (11599655,1207274940514,1), (12077100,1126823265398,0), (12147755,444323000764,0), (12379500,226378219898,1), (12487955,893197551889,1), (12828155,68238917389,0), 
  (12998255,929592785764,1), (13097700,1272404200898,1), (13678655,553508702389,1), (13778100,520236034148,1), (13848755,141029385139,0), (14458500,1041901053023,0), 
  (14529155,1038778487389,1), (14628600,216942418523,1), (14699255,626299170139,0), (15001655,600687709264,1), (15039455,1075173721264,1), (15309000,738607437398,1), 
  (15549755,1111568955139,1), (16159500,435313821773,1), (16632000,1257576513023,1), (17010000,132020206148,1), (17080655,1220754656764,0), (17180100,580894757273,0), 
  (17350200,1029769308398,1), (17482500,954282897398,0), (17590955,1257149890639,0), (17860500,1102559776148,1)
])
private lemma orb13_ok : OrbitValid orb13 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (3821499556875, 1844796192383, [
  (921155,419202876619,0), (1020600,1808400958508,1), (2551500,3664557886133,0), (3472655,1329083723494,1), (4493255,3221635884994,1), (5103000,1662820023008,0), 
  (6123600,1626424789133,1), (6520500,2673798741758,1), (6591155,3714993499744,0), (7144200,1590029555258,0), (8675100,3446186482883,1), (9072000,672060878633,1), 
  (9085955,273621941119,1), (9142655,803374789744,1), (9695700,3409791249008,1), (11226600,1444448619758,1), (12147755,2129778868744,0), (13678655,1147107554119,1), 
  (14175000,490084709258,1), (14699255,3039659715619,0), (16230155,2056988400994,0), (16740455,3003264481744,1), (16797155,3533017330369,0), (17250755,128041005619,1), 
  (17350200,1226077216508,1), (17860500,3118629378008,1), (18781655,2966869247869,1), (18881100,3082234144133,0), (19901700,3045838910258,1), (20412000,1116891514883,1), 
  (21333155,55250537869,1), (21900155,1531279467244,1), (22353755,1947802699369,1), (22453200,1044101047133,1), (22963500,2936653208633,0), (23884655,965131384744,1), 
  (23984100,2900257974758,1), (24381000,126132370508,1), (24394955,1911407465494,1), (24905255,2857683546244,1), (25515000,934915345508,1), (26436155,1875012231619,0), 
  (26535600,898520111633,0), (26946455,2821288312369,1), (27456755,3767564393119,0), (27556200,862124877758,1), (28066500,2754677039258,0), (29497955,3731169159244,1), 
  (30618000,752939176133,1), (31539155,3694773925369,0), (31638600,716543942258,1), (32035500,1763917894883,0), (32106155,1349303297869,1), (34090655,783155215369,1), 
  (34587000,3583679588633,0), (34600955,1729431296119,1), (36642155,1693036062244,1), (37138500,1581941725508,1), (37662755,3585588223744,0), (37762200,498172539008,1), 
  (38272500,2390724700508,1), (39703955,3549192989869,1), (40214255,673969513744,1), (40313700,2317934232758,1), (42255455,637574279869,1), (42312155,1167327128494,1), 
  (42765755,1583850360619,1), (42865200,316196369633,1), (43375500,2208748531133,0), (44296655,601179045994,0), (44863655,2077207975369,1), (45317255,2493731207494,1), 
  (45416700,2135958063383,0), (46848155,1511059892869,1), (46947600,170615434133,0), (47344500,1217989386758,0), (47358455,2457335973619,1), (47415155,2987088822244,1), 
  (47868755,3403612054369,0), (47968200,134220200258,1), (48478500,2026772361758,1), (50420255,491993344369,0), (50519700,1953981894008,1), (51030000,25034498633,0), 
  (52447500,1036013217383,1), (52518155,985350959119,0), (53071200,3773743587758,1), (53581500,1844796192383,1)
])
private lemma orb14_ok : OrbitValid orb14 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (11464498670625, 7124628576064, [
  (1530900,3412314720814,1), (3061800,11164499536189,1), (3472655,851242924577,1), (7654500,27557970439,0), (8065355,6747270812327,1), (10716300,4067428930564,1), 
  (11056500,7063969852939,0), (17250755,7074827917202,0), (18370800,8434856995564,1), (18711000,11431397917939,0), (24494400,5050100245189,0), (26025300,1337786389939,1), 
  (26365500,4334327312314,0), (26436155,7402385022077,0), (30618000,1665343494814,1), (31028855,1833914239202,1), (38272500,6032771559814,1), (40214255,2161471344077,0), 
  (47457900,6687885769564,1), (49399655,2489028448952,0), (53992355,8385056336702,1), (56643300,7342999979314,0), (56983500,10339540901689,0), (61236000,7670557084189,1), 
  (63177755,8712613441577,0), (64297800,245929373689,0), (68890500,573486478564,0), (71952300,4613357438689,0), (72363155,9040170546452,1), (76545000,4940914543564,0), 
  (76955855,3471699763577,0), (86141255,3799256868452,0), (87261300,1883714898064,1), (87601500,4880255820439,0), (91854000,2211272002939,1), (93384900,9963456818314,1), 
  (94915800,6251142963064,0), (95326655,4126813973327,0), (99508500,6578700067939,0), (99919355,10022841861077,0), (102570300,10618571028064,1), (102910500,2150613279814,1), 
  (107163000,10946128132939,1), (108693900,7233814277689,1), (114817500,3849057527314,1), (116348400,136743672064,0), (118290155,10677956070827,1), (122472000,8216485592314,1), 
  (122882855,5109485287952,0), (125533800,791857881814,1), (125874000,3788398804189,0), (130126500,1119414986689,1), (131657400,8871599802064,0), (133528500,8155826869189,1), 
  (141253655,5764599497702,1), (145846355,196128714827,1), (146966400,6141957261439,0), (148497300,2429643406189,0), (154620900,10509385326439,1), (155031755,523685819702,0), 
  (156151800,6797071471189,0), (156492000,9793612393564,0), (160744500,7124628576064,1)
])
private lemma orb15_ok : OrbitValid orb15 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (11464498670625, 875843549012, [
  (1530900,7208614243262,1), (1701000,9186088617137,0), (1771655,2291405027491,1), (3472655,4535777783116,0), (5003555,7702163130241,1), (6534455,10868548477366,1), 
  (9185400,4478971702637,1), (11127155,8903205848116,1), (12247200,5680014420512,0), (14188955,3771477871741,0), (15309000,6881057138387,0), (17010000,3726803535887,1), 
  (17080655,11026261157491,0), (21843455,8138905936741,0), (24664500,997160995262,0), (27967055,9339948654616,1), (29497955,1041835331116,0), (30618000,1421772057137,1), 
  (32148900,7754542751387,0), (34090655,10540991372491,0), (38272500,10156628187137,1), (39973500,7002374584637,1), (40044155,1199548011241,0), (41745155,3443920766866,0), 
  (45927000,7426985646512,1), (47457900,2295257670137,1), (47698655,5566976076241,0), (50930555,10977734178991,1), (53581500,4697343105887,1), (58174200,766657847387,1), 
  (60115955,7047048920491,1), (61236000,1967700565262,1), (62766900,8300471259512,1), (62937000,10277945633387,1), (64708655,5081706291241,1), (65828700,9501513977387,1), 
  (67770455,11414476985491,0), (70662155,7204761600616,0), (72363155,9449134356241,1), (73483200,6771871436762,1), (75424955,4317406379866,1), (78075900,2841186178262,1), 
  (80017655,2352063750616,0), (81137700,4042228896137,0), (84199500,5243271614012,1), (85730400,111543637637,0), (85971155,4475119059991,1), (90733955,1587763839241,1), 
  (93384900,8846399767637,1), (93625655,8842547124991,1), (95326655,11086919880616,1), (96857555,2788806557116,1), (98388455,5955191904241,1), (99508500,11248485203387,1), 
  (101280155,1745476519366,1), (102981155,3989849274991,0), (104101200,7317799944887,0), (106042955,10322619969241,1), (108693900,3387114686387,0), (110635655,8357277339991,1), 
  (112166555,59164016491,0), (114817500,5789200122137,0), (116348400,657472145762,0), (116518500,2634946519637,0), (118290155,1260206734366,0), (119821055,4426592081491,1), 
  (124002900,9392328275762,1), (125944655,5627634799366,0), (127064700,10593370993637,0), (129006455,495906822991,1), (130126500,329915040887,0), (131657400,6662685735137,0), 
  (131827500,8640160109012,0), (131898155,7750690108741,0), (133599155,9995062864366,1), (134719200,7863728453012,1), (135130055,1696949540866,0), (137781000,9064771170887,1), 
  (139482000,5910517568387,1), (145435500,6335128630262,1), (147136500,3180875027762,1), (150439055,10431805670866,0), (151969955,2133692347366,1), (154620900,9938256783887,0), 
  (157682700,11139299501762,1), (158093555,3334735065241,0), (159624455,6501120412366,1), (160744500,875843549012,0)
])
private lemma orb16_ok : OrbitValid orb16 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (11464498670625, 5748195773114, [
  (3061800,1053210603239,1), (3402000,9448377883739,0), (3472655,7990000985227,0), (6123600,7822724103989,1), (7654500,11207480854364,0), (11056500,3443164294364,0), 
  (13778100,1817510514614,0), (15309000,5202267264989,1), (18781655,1984787395852,0), (22963500,10661552346239,0), (26436155,4714429936477,0), (29087100,1271582006489,0), 
  (30618000,4656338756864,0), (36741600,6730867087739,1), (41745155,10173715017727,0), (48988800,10879923749489,1), (49329000,7810592359364,0), (49399655,1438858887727,1), 
  (56643300,4874710160114,1), (56983500,1805378769989,1), (64638000,7264663851239,1), (64708655,6898143968977,1), (68890500,9023766821864,0), (72292500,1259450261864,1), 
  (72363155,9627786509602,1), (75014100,11098295152739,1), (79606800,9788066733239,0), (79947000,6718735343114,0), (87672155,3622572920227,0), (90323100,10552366644614,1), 
  (94915800,9242138225114,1), (95326655,6352215460852,0), (97977600,4547153055239,0), (99508500,7931909805614,0), (102570300,3236924635739,0), (102910500,167593245614,1), 
  (107163000,1926696216239,1), (113286600,4001224547114,1), (118290155,3076644412102,0), (122472000,1380767708114,1), (125533800,8150281208864,0), (128595600,3455296038989,1), 
  (130126500,6840052789364,1), (133188300,2145067619489,1), (133599155,8535929493352,0), (136250100,8914581120239,0), (137781000,834839199989,0), (141183000,4535021310614,0), 
  (141253655,11265572033977,1), (143904600,2909367530864,1), (145435500,6294124281239,1), (148497300,1599139111364,0), (151559100,8368652612114,1), (153090000,288910691864,0), 
  (156562655,5260358444602,0), (159213600,2363439022739,1), (160744500,5748195773114,1)
])
private lemma orb17_ok : OrbitValid orb17 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (64965492466875, 39979323539123, [
  (410855,38531129262064,0), (3472655,49668070827814,1), (4082400,48022670225498,0), (4493255,10070056371814,0), (5103000,33792133780373,0), (8164800,56066016911873,0), 
  (8575655,46574475948439,0), (9596255,6976461492439,0), (10616855,32343939503314,0), (12474000,39291858010373,1), (13267800,49878827153123,1), (14699255,3882866613064,0), 
  (15309000,21417754262873,1), (17577000,33104668251623,0), (17647655,48293139770314,1), (18370800,43691637394373,1), (19391400,29461100949248,1), (20822855,26156749744564,0), 
  (22680000,26917478492873,0), (22750655,45199544890939,0), (23473800,37504447635623,1), (23884655,37293691310314,1), (25515000,9043374745373,1), (25925855,23063154865189,0), 
  (28576800,31317257876873,1), (28987655,34200096430939,1), (29597400,17086721431748,0), (30008255,59567574441814,1), (31028855,19969559985814,1), (32886000,14543098975373,0), 
  (32956655,39012355132189,1), (33679800,25130068118123,0), (34090655,31106501551564,1), (35111255,56473979562439,1), (37989000,8355909216623,0), (38059655,35918760252814,1), 
  (38782800,18942878359373,0), (39803400,4712341914248,1), (40824000,55447297935998,0), (41234855,13782370227064,0), (46337855,10688775347689,0), (48265655,29731570494064,1), 
  (48988800,6568498841873,0), (50420255,47193194924314,1), (51030000,43072918418498,0), (51440855,7595180468314,1), (53298000,54759832407248,1), (53368655,26637975614689,0), 
  (54091800,381309083123,0), (54502655,18732122034064,1), (56133000,36885728659748,1), (56543855,4501585588939,1), (59194800,59159611791248,0), (59605655,15638527154689,1), 
  (60215400,44929075346123,0), (61236000,30698538900998,0), (63574655,20450785855939,1), (64297800,52972422032498,1), (65318400,38741885587373,0), (65729255,37912410286189,1), 
  (66339000,24511349142248,1), (66749855,63279888297064,0), (71442000,18324159383498,0), (73780655,14263596097189,0), (74503800,40598042514998,1), (74914655,6357742516564,1), 
  (75935255,31725220527439,1), (76955855,57092698538314,1), (78813000,23823883613498,1), (80017655,3264147637189,1), (80627400,20180316311123,0), (81038255,28631625648064,1), 
  (81648000,5949779865998,1), (83916000,17636693854748,1), (85120655,170552757814,0), (89812800,22036473238748,1), (90833400,7805936793623,0), (91854000,58540892815373,0), 
  (94122000,5262314337248,0), (95326655,58948855465939,1), (95936400,1618747034873,0), (96957000,52353703056623,1), (97367855,44718319020814,1), (99295655,63761114167189,0), 
  (100429655,55855260586564,1), (102470855,41624724141439,1), (105532655,52761665707189,0), (107163000,39979323539123,1)
])
private lemma orb18_ok : OrbitValid orb18 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (194896477400625, 147461664024497, [
  (3472655,107843824682596,1), (6534455,161672375583721,1), (9185400,80640014629997,1), (12247200,188297116432247,1), (15309000,101057740833872,0), (21843455,41022175288096,1), 
  (22183655,68658289543846,1), (27967055,148679277090346,0), (30618000,54653817643247,0), (34090655,61439901491971,1), (45927000,8249894452622,1), (58174200,49085346860372,1), 
  (61236000,156742448662622,1), (64708655,15035978301346,1), (67770455,68864529202471,0), (68040000,27842662021997,0), (73483200,2681423669747,1), (80017655,89282255406346,0), 
  (85730400,43516876077497,1), (95326655,163528532511346,0), (98388455,22460606011846,1), (104101200,104770054689122,1), (110635655,42878332215721,1), (113967000,83527369850747,0), 
  (116348400,145605507096872,0), (119821055,9467507518471,0), (125944655,117124609320721,1), (129006455,170953160221846,0), (129276000,37123446660122,1), (129346655,3692797076971,1), 
  (131657400,99201583906247,1), (134719200,11962208307872,1), (135130055,83713784623471,0), (137781000,119619310110122,0), (150439055,157960061728471,0), (159624455,124549237031221,1), 
  (159964655,152185351286971,1), (162275400,6393737524997,1), (165748055,37309861432846,0), (171871655,144966963235096,1), (174933455,3899036735596,1), (175273655,31535150991346,0), 
  (190242455,78145313840596,0), (190582655,105781428096346,1), (192893400,108482368544372,0), (199017000,128900094748247,0), (202489655,98563040044471,1), (205821000,308107622,0), 
  (208202400,62078445353747,0), (211675055,65152215347221,0), (214326000,82496171557622,1), (220860455,31741390649971,0), (221130000,148492862317622,1), (221200655,59377504905721,0), 
  (223511400,15674522163122,1), (226573200,123331623965372,1), (233107655,52159116853846,0), (236169455,105987667754971,0), (236439000,102088939126997,1), (238820400,164167076373122,1), 
  (241882200,76927700774747,0), (244944000,184584802576997,0), (251478455,180233944859971,1), (251748000,55685015936372,0), (251818655,12973581715096,1), (254129400,117763153182497,0), 
  (257602055,92994569261596,1), (260253000,138180879386372,0), (263725655,5755193663221,1), (266787455,59583744564346,0), (267057000,9281092745747,0), (267127655,87219858820096,0), 
  (269438400,71359229991872,1), (272911055,167240846366596,1), (275562000,91776956195747,0), (279034655,80001470768221,0), (284747400,24955306801247,0), (287809200,132612408603497,1), 
  (290871000,45373033005122,0), (294343655,154247747873221,1), (297745655,40815935629471,0), (306180000,193865587215122,0), (312714455,87426098478721,1), (312984000,64965800574497,0), 
  (315365400,127043937820622,1), (318427200,39804562222247,1), (318838055,186722880346,1), (321489000,147461664024497,1)
])
private lemma orb19_ok : OrbitValid orb19 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (194896477400625, 1, [
  (410855,83678955372968,0), (3472655,152356761695093,0), (12658055,163493703260843,0), (15719855,37275032182343,1), (18781655,105952838504468,0), (30688655,69860898245093,0), 
  (34090655,59548915313843,1), (49399655,13144992123218,1), (61646855,92959740011093,1), (64708655,161637546333218,1), (76955855,46555816820468,0), (89203055,126370564708343,1), 
  (107233655,32737759692593,1), (107573855,148644447839843,1), (119821055,33562718327093,0), (135130055,182055272537093,0), (138191855,55836601458593,1), (141253655,124514407780718,0), 
  (153160655,88422467521343,0), (165748055,89247426155843,0), (168469655,42018544330718,1), (196366055,191336057175218,0), (202489655,133795192418843,0), (211675055,144932133984593,1), 
  (217798655,87391269228218,1), (226984055,98528210793968,0), (230045855,167206017116093,0), (242293055,52124287603343,1), (245014655,4895405778218,0), (245354855,120802093925468,1), 
  (248416655,189479900247593,1), (257602055,5720364412718,1), (260323655,153387959988218,1), (263725655,143075977056968,0), (272911055,154212918622718,0), (275632655,106984036797593,1), 
  (279034655,96672053866343,0), (288220055,107808995432093,1), (290941655,60580113606968,1), (291281855,176486801754218,0), (294343655,50268130675718,0), (306250655,14176190416343,1), 
  (309652655,3864207485093,0), (318838055,15001149050843,0), (321489000,1,1)
])
private lemma orb20_ok : OrbitValid orb20 := checkOrbit_sound (by decide +kernel)

private def orbitTable : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19, orb20]

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  valid_cons orb0_ok (valid_cons orb1_ok (valid_cons orb2_ok (valid_cons orb3_ok (valid_cons orb4_ok (valid_cons orb5_ok (valid_cons orb6_ok (valid_cons orb7_ok (valid_cons orb8_ok (valid_cons orb9_ok (valid_cons orb10_ok (valid_cons orb11_ok (valid_cons orb12_ok (valid_cons orb13_ok (valid_cons orb14_ok (valid_cons orb15_ok (valid_cons orb16_ok (valid_cons orb17_ok (valid_cons orb18_ok (valid_cons orb19_ok (valid_cons orb20_ok (fun _ h => nomatch h)))))))))))))))))))))

set_option maxRecDepth 4096 in
private def list21 : List ℕ := [1071, 4851, 10521, 19971, 23751, 27531, 33096, 33201, 36981, 42651, 51996, 65331, 67221, 71001, 74781, 76671, 80346, 84231, 86121, 89796, 89901, 95571, 99351, 103131, 105021, 108696, 114471, 118251, 140931, 142821, 146496, 150381, 159831, 161721, 169281, 174846, 174951, 178731, 180621, 184296, 188181, 190071, 193746, 197631]
set_option maxRecDepth 4096 in
private def list22a : List ℕ := [8631, 14196, 38871, 46431, 52101, 55881, 61446, 61551, 80451, 99246, 108801, 123921, 127596, 131481, 133371, 137151, 146601, 165396, 212751, 216531, 237321, 240996, 244881, 256221, 260001, 292131, 307251, 320481, 322371, 326151, 345051, 350721, 354396, 354501, 363951, 369621, 382851, 411201, 452781, 454671, 458346, 458451, 490581, 496146, 505701, 509481, 515046, 520821, 524496, 528381, 533946, 543501, 549171, 552951, 562401, 568071, 581301, 609546, 618996, 634221, 656796, 675801, 694596, 704151, 717381, 719271, 722946, 728721, 732501, 760746, 760851, 789201, 798546, 802431, 807996, 808101, 811881, 817446, 840231, 845901, 851571, 864696, 874251, 887481, 906381, 921396, 927171, 930951, 959196, 959301, 1000881, 1021671, 1034796, 1040571, 1053696, 1053801, 1072701, 1085931, 1091496, 1104831]
set_option maxRecDepth 4096 in
private def list22b : List ℕ := [1110396, 1114281, 1119846, 1119951, 1123731, 1129401, 1138851, 1144521, 1148196, 1157646, 1176651, 1199331, 1204896, 1214346, 1220121, 1233246, 1237131, 1242801, 1246581, 1252146, 1289946, 1299501, 1312731, 1322181, 1327746, 1327851, 1361871, 1375101, 1393896, 1403346, 1407231, 1431696, 1441251, 1450596, 1460046, 1469601, 1497951, 1511181, 1516746, 1516851, 1520631, 1541421, 1554651, 1583001, 1596231, 1601796, 1601901, 1611246, 1617021, 1626471, 1634031, 1639701, 1643481, 1649046, 1649151, 1705746, 1715301, 1719081, 1724751, 1734201, 1739871, 1743651, 1800246, 1800351, 1809696, 1815471, 1828596, 1838151, 1841931, 1843821, 1847496, 1856946, 1885296, 1894851, 1898631, 1904196, 1932651, 1957221, 1993131, 1998801, 2002581, 2008146, 2013921, 2023371, 2027046, 2032821, 2036601, 2042271, 2046051, 2064951, 2083746, 2106531, 2112201, 2115981, 2121546, 2131101, 2136771, 2140446, 2149896, 2150001, 2178351]
private def list22 : List ℕ := list22a ++ list22b
set_option maxRecDepth 4096 in
private def list23 : List ℕ := [48321, 57771, 93681, 118146, 122031, 127701, 137046, 155946, 156051, 165501, 171171, 184401, 207081, 222096, 254331, 259896, 269346, 316596, 329931, 331821, 335496, 335601, 401646, 439446, 445221, 518931, 524601, 534051, 552846, 590751, 600096, 603981, 613431, 651231, 707931, 713496, 751296, 751401, 766521, 779751, 823221, 832671, 836346, 842121, 855246, 855351, 893046, 911946, 915831, 925281, 940401, 946071, 987651, 996996, 1006446, 1010331, 1015896, 1031121, 1101051, 1116171, 1163421, 1186101, 1195446, 1205001, 1229571, 1239021, 1248471, 1261596, 1271151, 1284381, 1308846, 1318296, 1337301, 1342971, 1397781, 1412796, 1435581, 1445031, 1446921, 1450701, 1482831, 1522521, 1526196, 1526301, 1535751, 1545201, 1554546, 1573551, 1592346, 1605681, 1630146, 1645371, 1658496, 1668051, 1681281, 1696401, 1709631, 1711521, 1715196, 1720971, 1724646, 1758771, 1781451, 1794681, 1804131, 1832481, 1847601, 1879731, 1908081, 1913646, 1919421, 1942101, 1951446, 1951551, 1989246, 1998696, 2040381, 2045946, 2055396, 2093301, 2097081, 2112096, 2117871, 2140551]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [4746, 14301, 18081, 23646, 29421, 42546, 70896, 112581, 152271, 193851, 203196, 212646, 227871, 246771, 250551, 278901, 297696, 311031, 326046, 363846, 392301, 405531, 411096, 414981, 420546, 426321, 435771, 443331, 449001, 467796, 477351, 530271, 562296, 609651, 624771, 637896, 641781, 643671, 647451, 653121, 656901, 666246, 689031, 723051, 726831, 732396, 741951, 747621, 849681, 902601, 917721, 921501, 930846, 949746, 949851, 964971, 978201, 1006551, 1038681, 1044351, 1048131, 1050021, 1063146, 1125621, 1129296, 1148301, 1157751, 1208781, 1252251, 1303281, 1314621, 1318401, 1324071, 1346646, 1346751, 1356096, 1356201, 1384551, 1403451, 1418571, 1428021, 1437471, 1488396, 1501731, 1507296, 1513071, 1545096, 1560321, 1635921, 1686846, 1700181, 1743546, 1752996, 1753101, 1772001, 1790796, 1824921, 1834371, 1866501, 1909971, 1913751, 1917531, 1923096, 1923201, 1938321, 1941996, 1970451, 1979901, 2030931, 2078181, 2102646, 2108421, 2121651, 2155671, 2168901]

set_option maxRecDepth 4096 in
private lemma col21_ok : checkRows21 orbitTable list21 [
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,13),(11,0,8),(12,0,8),(15,0,3),(16,0,4),(4,0,19),(5,0,19),(8,0,2),(9,0,2),(10,0,2),(17,0,3),(13,0,21),(6,0,53),(14,0,4),(18,0,2),(19,0,1),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,9),(11,24,21),(12,3,41),(15,11,18),(16,9,16),(4,5,79),(5,2,78),(8,14,28),(9,4,18),(10,42,50),(17,35,39),(13,84,77),(6,11,8),(14,2,22),(18,81,4),(19,4,8),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,3),(11,28,26),(12,6,2),(15,24,38),(16,18,35),(4,9,1),(5,5,85),(8,14,47),(9,38,18),(10,21,32),(17,8,18),(13,80,73),(6,25,37),(14,3,57),(18,23,54),(19,9,14),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,7),(11,23,12),(12,12,40),(15,48,14),(16,32,68),(4,18,69),(5,9,61),(8,32,40),(9,27,36),(10,37,56),(17,13,32),(13,72,44),(6,54,24),(14,6,21),(18,45,7),(19,13,27),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,3),(11,15,26),(12,15,30),(15,57,25),(16,40,82),(4,22,44),(5,10,37),(8,0,21),(9,31,2),(10,21,46),(17,44,18),(13,70,9),(6,64,48),(14,7,48),(18,38,8),(19,17,35),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,13),(11,9,8),(12,18,17),(15,6,40),(16,46,10),(4,24,23),(5,12,11),(8,14,49),(9,37,18),(10,0,36),(17,26,3),(13,68,67),(6,7,2),(14,10,67),(18,25,9),(19,19,41),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,11),(11,29,30),(12,19,20),(15,7,47),(16,79,47),(4,85,87),(5,65,66),(8,18,19),(9,14,15),(10,33,15),(17,48,29),(13,13,14),(7,0,1),(14,76,78),(18,30,31),(19,16,42),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,7),(11,11,12),(12,22,23),(15,19,60),(16,57,28),(4,27,29),(5,15,18),(8,14,15),(9,17,18),(10,37,18),(17,52,32),(13,62,65),(6,19,33),(14,11,13),(18,59,60),(19,22,50),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,3),(11,4,26),(12,25,10),(15,28,16),(16,63,41),(4,30,8),(5,17,76),(8,32,42),(9,25,36),(10,21,3),(17,30,18),(13,59,34),(6,29,60),(14,15,33),(18,49,62),(19,25,58),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,11),(11,6,30),(12,29,16),(15,44,32),(16,76,61),(4,35,15),(5,21,83),(8,32,9),(9,6,36),(10,52,43),(17,1,49),(13,54,32),(6,47,20),(14,16,65),(18,77,12),(19,32,74),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,5),(11,20,3),(12,33,7),(15,54,55),(16,22,27),(4,16,51),(5,73,26),(8,3,7),(9,45,1),(10,6,11),(17,6,9),(13,81,37),(7,13,10),(14,85,9),(18,74,36),(19,29,81),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,1),(11,22,17),(12,43,37),(15,37,56),(16,26,53),(4,54,41),(5,28,16),(8,32,27),(9,39,36),(10,10,31),(17,46,11),(13,35,22),(6,41,18),(14,25,20),(18,21,18),(19,49,21),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,13),(11,0,8),(12,0,8),(15,43,3),(16,29,60),(4,55,74),(5,29,47),(8,14,17),(9,13,18),(10,0,25),(17,37,3),(13,33,49),(6,46,27),(14,26,31),(18,63,66),(19,51,23),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,9),(11,24,21),(12,3,41),(15,53,18),(16,36,77),(4,58,47),(5,33,23),(8,32,46),(9,21,36),(10,42,12),(17,16,39),(13,30,19),(6,59,52),(14,28,56),(18,55,67),(19,56,33),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,5),(11,18,3),(12,5,31),(15,61,31),(16,42,87),(4,61,26),(5,34,81),(8,0,25),(9,28,2),(10,30,54),(17,53,25),(13,28,75),(6,69,6),(14,29,79),(18,43,68),(19,60,36),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,3),(11,28,26),(12,6,2),(15,4,38),(16,45,8),(4,65,56),(5,35,25),(8,32,13),(9,3,36),(10,21,51),(17,40,18),(13,25,16),(6,5,16),(14,30,1),(18,82,22),(19,62,40),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,3),(11,7,26),(12,6,34),(15,62,38),(16,73,38),(4,37,6),(5,1,53),(8,3,45),(9,8,1),(10,55,38),(17,20,55),(13,60,24),(7,16,3),(14,8,86),(18,47,84),(19,53,37),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,9),(11,13,21),(12,11,24),(15,22,5),(16,59,31),(4,71,11),(5,36,58),(8,14,20),(9,11,18),(10,42,29),(17,4,39),(13,18,45),(6,22,62),(14,34,45),(18,65,24),(19,73,52),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,7),(11,23,12),(12,12,40),(15,27,14),(16,62,39),(4,73,39),(5,38,6),(8,0,6),(9,43,2),(10,37,23),(17,47,32),(13,15,69),(6,28,4),(14,35,54),(18,13,70),(19,75,57),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,7),(11,2,12),(12,12,27),(15,23,14),(16,2,74),(4,45,72),(5,7,32),(8,18,38),(9,47,15),(10,17,4),(17,24,15),(13,50,76),(7,6,15),(14,12,53),(18,69,42),(19,64,54),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,3),(11,15,26),(12,15,30),(15,36,25),(16,69,52),(4,76,20),(5,40,64),(8,14,36),(9,49,18),(10,21,7),(17,27,18),(13,11,43),(6,39,23),(14,37,77),(18,3,72),(19,78,67),(20,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,11),(11,19,30),(12,19,35),(15,52,47),(16,80,75),(4,81,25),(5,41,70),(8,14,4),(9,30,18),(10,52,47),(17,54,49),(13,7,39),(6,58,61),(14,41,18),(18,39,26),(19,82,80),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,7),(11,11,12),(12,22,23),(15,59,60),(16,85,86),(4,86,2),(5,43,45),(8,32,33),(9,35,36),(10,37,39),(17,31,32),(13,2,6),(6,67,14),(14,43,44),(18,27,28),(19,86,87),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,3),(11,4,26),(12,25,10),(15,9,16),(16,7,14),(4,4,60),(5,44,22),(8,0,8),(9,42,2),(10,21,26),(17,14,18),(13,85,63),(6,9,32),(14,46,63),(18,16,29),(19,3,6),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,1),(11,14,17),(12,26,28),(15,15,20),(16,11,20),(4,7,10),(5,46,51),(8,32,1),(9,16,36),(10,10,19),(17,5,11),(13,82,1),(6,15,45),(14,47,74),(18,61,75),(19,5,10),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,1),(11,25,17),(12,26,13),(15,10,20),(16,34,50),(4,62,38),(5,14,74),(8,3,30),(9,23,1),(10,48,1),(17,36,45),(13,36,8),(7,2,8),(14,19,71),(18,19,48),(19,84,7),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,5),(11,10,3),(12,33,21),(15,35,55),(16,25,51),(4,14,78),(5,50,30),(8,0,44),(9,5,2),(10,30,44),(17,10,25),(13,78,57),(6,38,30),(14,49,42),(18,78,33),(19,11,20),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,1),(11,1,17),(12,36,9),(15,46,8),(16,30,66),(4,17,53),(5,54,4),(8,14,24),(9,10,18),(10,10,34),(17,41,11),(13,74,29),(6,50,57),(14,51,62),(18,71,34),(19,12,26),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,5),(11,18,3),(12,5,31),(15,41,31),(16,72,58),(4,33,83),(5,59,24),(8,14,39),(9,44,18),(10,30,20),(17,33,25),(13,55,17),(6,43,51),(14,60,17),(18,11,40),(19,31,70),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,3),(11,28,26),(12,6,2),(15,45,38),(16,78,65),(4,36,28),(5,60,56),(8,0,29),(9,20,2),(10,21,13),(17,23,18),(13,52,46),(6,49,63),(14,61,27),(18,56,80),(19,34,76),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,3),(11,7,26),(12,6,34),(15,42,38),(16,15,13),(4,12,59),(5,31,80),(8,18,11),(9,26,15),(10,55,53),(17,2,55),(13,86,51),(7,9,12),(14,38,23),(18,14,57),(19,24,72),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,9),(11,13,21),(12,11,24),(15,2,5),(16,1,6),(4,42,66),(5,63,3),(8,32,35),(9,32,36),(10,42,45),(17,38,39),(13,47,71),(6,3,35),(14,64,72),(18,37,83),(19,38,2),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,13),(11,9,8),(12,18,17),(15,26,40),(16,19,37),(4,49,48),(5,68,67),(8,0,31),(9,19,2),(10,0,16),(17,42,3),(13,41,40),(6,26,21),(14,68,40),(18,58,41),(19,45,15),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,11),(11,19,30),(12,19,35),(15,30,47),(16,21,43),(4,52,82),(5,69,13),(8,32,22),(9,48,36),(10,52,8),(17,34,49),(13,38,66),(6,31,34),(14,69,50),(18,5,85),(19,46,18),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,3),(11,4,26),(12,25,10),(15,50,16),(16,33,70),(4,57,32),(5,72,49),(8,14,26),(9,7,18),(10,21,41),(17,50,18),(13,31,3),(6,56,12),(14,73,5),(18,76,86),(19,55,28),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,1),(11,25,17),(12,26,13),(15,51,20),(16,64,23),(4,34,13),(5,42,20),(8,18,48),(9,40,15),(10,48,24),(17,17,45),(13,64,42),(7,11,5),(14,52,14),(18,79,15),(19,48,30),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,11),(11,6,30),(12,29,16),(15,1,32),(16,44,5),(4,63,40),(5,75,55),(8,14,43),(9,41,18),(10,52,28),(17,19,49),(13,26,87),(6,1,44),(14,75,39),(18,17,44),(19,61,39),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,7),(11,31,12),(12,32,4),(15,12,49),(16,49,17),(4,67,21),(5,77,27),(8,32,23),(9,46,36),(10,37,14),(17,56,32),(13,23,58),(6,13,68),(14,80,59),(18,6,46),(19,66,43),(20,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,5),(11,10,3),(12,33,21),(15,17,55),(16,54,24),(4,68,46),(5,79,57),(8,14,10),(9,24,18),(10,30,5),(17,43,25),(13,20,83),(6,17,10),(14,81,70),(18,51,87),(19,68,47),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,5),(11,20,3),(12,33,7),(15,13,55),(16,81,55),(4,43,80),(5,48,86),(8,34,41),(9,29,34),(10,6,49),(17,21,9),(13,56,5),(7,4,17),(14,55,66),(18,10,64),(19,59,44),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,11),(11,27,30),(12,38,42),(15,33,21),(16,67,48),(4,75,3),(5,82,8),(8,0,16),(9,33,2),(10,52,40),(17,7,49),(13,12,27),(6,36,55),(14,83,24),(18,32,1),(19,77,63),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,9),(11,5,21),(12,39,14),(15,39,29),(16,71,56),(4,77,31),(5,84,39),(8,32,5),(9,9,36),(10,42,35),(17,51,39),(13,10,53),(6,42,66),(14,84,36),(18,73,50),(19,79,69),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,9),(11,16,21),(12,39,1),(15,34,29),(16,12,3),(4,50,64),(5,52,62),(8,3,37),(9,12,1),(10,27,22),(17,28,22),(13,48,61),(7,7,14),(14,58,32),(18,35,20),(19,71,65),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,1),(11,22,17),(12,43,37),(15,58,56),(16,84,83),(4,84,70),(5,87,71),(8,14,12),(9,22,18),(10,10,9),(17,12,11),(13,4,79),(6,65,40),(14,87,82),(18,53,52),(19,85,83),(20,0,44),(0,0,0)]
] = true := by decide +kernel

private lemma column21 : ∀ r ∈ list21,
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 :=
  checkRows21_sound orbitTable_ok col21_ok

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 9450 ∈ ([1071, 4746, 4851, 8631] : List ℕ)) :
    q % 198450 ∈ list21 ∨ q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([1071, 4746, 4851, 8631] : List ℕ), ∀ j : Fin 231,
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
  ∀ r ∈ ([8631, 14196, 38871, 46431, 52101, 55881, 61446, 61551, 80451, 99246, 108801, 123921, 127596, 131481, 133371, 137151, 146601, 165396, 212751, 216531, 237321, 240996, 244881, 256221, 260001, 292131, 307251, 320481, 322371, 326151, 345051, 350721, 354396, 354501, 363951, 369621, 382851, 411201, 452781, 454671, 458346, 458451, 490581, 496146, 505701, 509481, 515046, 520821, 524496, 528381, 533946, 543501, 549171, 552951, 562401, 568071, 581301, 609546, 618996, 634221, 656796, 675801, 694596, 704151, 717381, 719271, 722946, 728721, 732501, 760746, 760851, 789201, 798546, 802431, 807996, 808101, 811881, 817446, 840231, 845901, 851571, 864696, 874251, 887481, 906381, 921396, 927171, 930951, 959196, 959301, 1000881, 1021671, 1034796, 1040571, 1053696, 1053801, 1072701, 1085931, 1091496, 1104831] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ r ∈ ([1110396, 1114281, 1119846, 1119951, 1123731, 1129401, 1138851, 1144521, 1148196, 1157646, 1176651, 1199331, 1204896, 1214346, 1220121, 1233246, 1237131, 1242801, 1246581, 1252146, 1289946, 1299501, 1312731, 1322181, 1327746, 1327851, 1361871, 1375101, 1393896, 1403346, 1407231, 1431696, 1441251, 1450596, 1460046, 1469601, 1497951, 1511181, 1516746, 1516851, 1520631, 1541421, 1554651, 1583001, 1596231, 1601796, 1601901, 1611246, 1617021, 1626471, 1634031, 1639701, 1643481, 1649046, 1649151, 1705746, 1715301, 1719081, 1724751, 1734201, 1739871, 1743651, 1800246, 1800351, 1809696, 1815471, 1828596, 1838151, 1841931, 1843821, 1847496, 1856946, 1885296, 1894851, 1898631, 1904196, 1932651, 1957221, 1993131, 1998801, 2002581, 2008146, 2013921, 2023371, 2027046, 2032821, 2036601, 2042271, 2046051, 2064951, 2083746, 2106531, 2112201, 2115981, 2121546, 2131101, 2136771, 2140446, 2149896, 2150001, 2178351] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H3 : Prop :=
  ∀ r ∈ ([48321, 57771, 93681, 118146, 122031, 127701, 137046, 155946, 156051, 165501, 171171, 184401, 207081, 222096, 254331, 259896, 269346, 316596, 329931, 331821, 335496, 335601, 401646, 439446, 445221, 518931, 524601, 534051, 552846, 590751, 600096, 603981, 613431, 651231, 707931, 713496, 751296, 751401, 766521, 779751, 823221, 832671, 836346, 842121, 855246, 855351, 893046, 911946, 915831, 925281, 940401, 946071, 987651, 996996, 1006446, 1010331, 1015896, 1031121, 1101051, 1116171, 1163421, 1186101, 1195446, 1205001, 1229571, 1239021, 1248471, 1261596, 1271151, 1284381, 1308846, 1318296, 1337301, 1342971, 1397781, 1412796, 1435581, 1445031, 1446921, 1450701, 1482831, 1522521, 1526196, 1526301, 1535751, 1545201, 1554546, 1573551, 1592346, 1605681, 1630146, 1645371, 1658496, 1668051, 1681281, 1696401, 1709631, 1711521, 1715196, 1720971, 1724646, 1758771, 1781451, 1794681, 1804131, 1832481, 1847601, 1879731, 1908081, 1913646, 1919421, 1942101, 1951446, 1951551, 1989246, 1998696, 2040381, 2045946, 2055396, 2093301, 2097081, 2112096, 2117871, 2140551] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H4 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([4746, 14301, 18081, 23646, 29421, 42546, 70896, 112581, 152271, 193851, 203196, 212646, 227871, 246771, 250551, 278901, 297696, 311031, 326046, 363846, 392301, 405531, 411096, 414981, 420546, 426321, 435771, 443331, 449001, 467796, 477351, 530271, 562296, 609651, 624771, 637896, 641781, 643671, 647451, 653121, 656901, 666246, 689031, 723051, 726831, 732396, 741951, 747621, 849681, 902601, 917721, 921501, 930846, 949746, 949851, 964971, 978201, 1006551, 1038681, 1044351, 1048131, 1050021, 1063146, 1125621, 1129296, 1148301, 1157751, 1208781, 1252251, 1303281, 1314621, 1318401, 1324071, 1346646, 1346751, 1356096, 1356201, 1384551, 1403451, 1418571, 1428021, 1437471, 1488396, 1501731, 1507296, 1513071, 1545096, 1560321, 1635921, 1686846, 1700181, 1743546, 1752996, 1753101, 1772001, 1790796, 1824921, 1834371, 1866501, 1909971, 1913751, 1917531, 1923096, 1923201, 1938321, 1941996, 1970451, 1979901, 2030931, 2078181, 2102646, 2108421, 2121651, 2155671, 2168901] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2705)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2705)).choose k) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h22a h22b h23 hrem q hq
  have hq' : q % 9450 ∈ ([1071, 4746, 4851, 8631] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 2705) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h
  · exact witness _ 21 (by decide) (by omega) (lift21 q (column21 _ h))
  · rcases split22 _ h with ha | hb
    · exact witness _ 22 (by decide) (by omega) (lift22 q (h22a _ ha))
    · exact witness _ 22 (by decide) (by omega) (lift22 q (h22b _ hb))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
