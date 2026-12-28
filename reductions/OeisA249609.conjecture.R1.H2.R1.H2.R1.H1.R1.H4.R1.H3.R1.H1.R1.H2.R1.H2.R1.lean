import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
import Mathlib.Tactic

/- Column-21 shared-orbit binary long-division proof and column-22/23 reduction
   for OeisA249609 progression 3240*q + 2801 on 2 classes mod 9450.
   Unconditionally proves 19/42 mod-198450 lifts via column 21 inline, and reduces the rest to
   H1 (118 finite column-22 checks), H2 (62 finite column-23 checks), and H3 (73 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1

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
private def orb4 : Orbit := (26723773125, 19541775122, [
  (1361891,19864294906,1), (2892791,17573685781,0), (3913391,24954537406,0), (6464891,3321006781,0), (11567891,13501491781,0), (13098791,11210882656,1), 
  (17860500,10633850747,0), (18201791,21391367656,1), (19222391,2048446156,0), (20753291,26481610156,1), (29428391,22409416156,1), (30959291,20118807031,0), 
  (31979891,775885531,0), (35721000,1725926372,1), (36062291,3575518906,1), (37082891,10956370531,0), (38613791,8665761406,0), (42185891,21136855531,1), 
  (44737391,26227098031,0), (47288891,4593567406,1), (51371291,7393200781,0), (53581500,19541775122,0)
])
private lemma orb4_ok : OrbitValid orb4 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (32662389375, 6697919747, [
  (1091,30743817031,1), (227891,5236046281,0), (510300,22562508872,0), (511391,22344916906,1), (794891,6791398156,0), (1077300,25673212622,1), 
  (1134000,12919327247,1), (1360800,27228564497,1), (1417500,14474679122,0), (1418591,18301002031,1), (1645391,25455620656,1), (1701000,16030030997,1), 
  (1702091,2747483281,0), (1928891,9902101906,0), (1984500,17585382872,1), (2211300,31894620122,0), (2212391,27010972531,1), (2269091,4302835156,0), 
  (2494800,787582622,1), (2551500,20696086622,0), (2779391,28566324406,1), (3061800,3898286372,0), (3345300,5453638247,1), (3346391,30121676281,1), 
  (3402000,25362142247,1), (3403091,7413538906,0), (3629891,14568157531,1), (3686591,24522409531,1), (3969000,28472845997,0), (4253591,26077761406,1), 
  (4479300,11675045747,1), (4763891,17678861281,1), (4819500,476512247,0), (5386500,3587215997,1), (5387591,29188465156,0), (5614391,3680694406,0), 
  (5670000,5142567872,1), (5953500,6697919747,1)
])
private lemma orb5_ok : OrbitValid orb5 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (97987168125, 263988808, [
  (171191,16305892109,1), (511391,54567548234,1), (1361891,3240936359,1), (1530900,50657389558,1), (1701000,88919045683,1), (1872191,11639836484,0), 
  (3062891,96562048859,0), (3231900,41325278308,1), (4082400,36659222683,1), (4763891,91895993234,1), (5614391,40569381359,0), (5953500,65588767558,1), 
  (6124691,48968281484,1), (6633900,22661055808,1), (6804000,60922711933,1), (6975191,95628837734,0), (7654500,56256656308,0), (8505000,51590600683,0), 
  (8676191,90962782109,1), (9016391,31237270109,0), (9185400,8662888933,0), (9355500,46924545058,1), (10206000,42258489433,0), (11567891,73231770734,0), 
  (11907000,32926378183,1), (12078191,81630670859,0), (12587400,87985834558,1), (12757500,28260322558,1), (12928691,30304058984,0), (13268891,68565715109,1), 
  (13437900,83319778933,0), (13608000,23594266933,1), (14119391,17239103234,1), (14629691,25638003359,0), (14969891,63899659484,1), (15138900,73987667683,0), 
  (17521391,7906991984,0), (17860500,263988808,0)
])
private lemma orb6_ok : OrbitValid orb6 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (115803016875, 57918489632, [
  (1361891,76400049136,0), (2041200,14905940507,1), (2382491,36696157636,0), (2551500,91005065882,0), (3913391,92943337261,0), (4592700,47992516757,0), 
  (5103000,8288625257,0), (6464891,109486625386,0), (7654500,41375201507,1), (9016391,10226896636,0), (9695700,114165669257,0), (10036991,86326022011,1), 
  (10206000,74461777757,0), (11567891,26770184761,1), (12247200,31449228632,1), (12588491,102869310136,0), (12757500,107548354007,0), (16670891,59856761011,1), 
  (17691491,20152869511,1), (17860500,57918489632,0)
])
private lemma orb7_ok : OrbitValid orb7 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (115803016875, 31803168599, [
  (511391,90600954727,1), (850500,92461891724,1), (1360800,13054108724,1), (2211300,73712831849,1), (2212391,35456660977,0), (3402000,42832027349,1), 
  (3403091,20016258727,1), (3913391,96115384102,1), (4252500,103490750474,1), (4763891,68543237227,0), (5103000,48346456724,1), (5104091,80674981852,0), 
  (5613300,84741690599,0), (5614391,40971090352,1), (5953500,109005179849,0), (6804000,53860886099,1), (8164800,35111826224,1), (8165891,74057666602,0), 
  (8506091,86189411227,1), (9016391,46485519727,1), (9865800,40626255599,0), (9866891,18913372852,0), (10207091,31045117477,1), (11057591,3472970602,0), 
  (11567891,79572095977,0), (11907000,70404174224,0), (12757500,15259880474,0), (13267800,51655114349,0), (13608000,75918603599,1), (14118300,112313837474,0), 
  (14119391,112658672227,0), (14459591,8987399977,0), (15309000,81433032974,1), (15819300,2025249974,0), (16160591,69646123102,1), (17011091,42073976227,0), 
  (17521391,2370084727,1), (17860500,31803168599,1)
])
private lemma orb8_ok : OrbitValid orb8 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (293961504375, 52127772776, [
  (2551500,276098442776,1), (7654500,136116774026,1), (8675100,49328139401,0), (10206000,66125939651,0), (11226600,273298809401,0), (11567891,14611220023,1), 
  (13778100,203307975026,1), (16329600,133317140651,1), (17860500,150114940901,1), (22963500,10133272151,0), (26535600,147315307526,1), (28066500,164113107776,0), 
  (29087100,77324473151,1), (29428391,210585556273,1), (35721000,248102109026,0), (40824000,108120440276,0), (44396100,245302475651,1), (45927000,262100275901,1), 
  (47288891,112598388148,1), (51030000,122118607151,1), (52050600,35329972526,1), (53581500,52127772776,1)
])
private lemma orb9_ok : OrbitValid orb9 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (881884513125, 368606530696, [
  (3913391,782447908808,0), (11567891,446491903808,0), (13098791,202923800183,0), (19222391,110535898808,1), (22963500,116639526946,0), (45927000,746557036321,1), 
  (49840391,530480905058,0), (51371291,286912801433,1), (57494891,194524900058,0), (65149391,740453408183,1), (66680291,496885304558,1), (68890500,494590032571,0), 
  (74334791,160929299558,1), (80458391,68541398183,0), (88112891,614469906308,0), (91854000,242623028821,1), (111076391,488486404433,1), (114817500,872540538196,1), 
  (118730891,152530399433,0), (120261791,790846808933,0), (127916291,454890803933,1), (137781000,620573534446,0), (141694391,26546897558,0), (143225291,664863307058,1), 
  (158534291,874835810183,0), (160744500,368606530696,0)
])
private lemma orb10_ok : OrbitValid orb10 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1273833185625, 334631136454, [
  (1020600,407421604204,0), (1361891,150628983767,0), (3913391,878533661267,1), (5103000,698583475204,0), (6123600,771373942954,1), (6464891,332605153142,1), 
  (7654500,880559644579,1), (8675100,953350112329,1), (9016391,1060509830642,1), (10206000,1062535813954,0), (11567891,514581322517,1), (12757500,1244511983329,0), 
  (14119391,1242486000017,1), (15309000,152654967079,0), (16329600,225445434829,1), (16670891,696557491892,1), (17860500,334631136454,1)
])
private lemma orb11_ok : OrbitValid orb11 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1273833185625, 599889291013, [
  (850500,721206737263,1), (1361891,1018721226074,0), (2382491,1091511693824,1), (2551500,963841629763,0), (3913391,1200697395449,0), (4083491,1212829140074,0), 
  (4252500,1206476522263,1), (4592700,1255003500763,0), (4933991,1273487863199,0), (5443200,102487761388,1), (5614391,48181656074,0), (5953500,175278229138,0), 
  (7485491,181630846949,1), (8165891,230157825449,0), (8335991,242289570074,0), (8505000,539230567888,0), (8845200,587757546388,1), (9695700,709074992638,1), 
  (9866891,351475271699,1), (10036991,363607016324,1), (10206000,781865460388,0), (10546200,830392438888,1), (10717391,412133994824,0), (10887491,424265739449,0), 
  (11396700,951709885138,1), (11567891,472792717949,1), (11907000,1024500352888,0), (14289491,666900631949,1), (14458500,114619506013,0), (14798700,163146484513,1), 
  (14969891,715427610449,0), (15309000,235936952263,0), (15820391,776086333574,0), (16670891,836745056699,0), (17010000,478571844763,1), (17350200,527098823263,1), 
  (17521391,897403779824,0), (17860500,599889291013,1)
])
private lemma orb12_ok : OrbitValid orb12 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (3821499556875, 3590364800348, [
  (2041200,3517574332598,1), (2382491,1332968935279,0), (2551500,1588626937223,1), (4592700,1515836469473,1), (5103000,3408388630973,0), (6464891,1260178467529,1), 
  (9695700,1333860300098,1), (10036991,241111919029,1), (10206000,3226412461598,0), (11567891,3079940161279,1), (12247200,3153621993848,0), (12588491,1150992765904,0), 
  (17691491,2970754459654,1), (17860500,1042698429098,1), (19901700,969907961348,0), (22453200,2789669655098,0), (22963500,860722259723,0), (24325391,3807844838779,0), 
  (26876891,896226128779,1), (27556200,2607693485723,0), (29428391,1806106975654,0), (30448991,3698659137154,1), (30618000,2498507784098,0), (34531391,3625868669404,0), 
  (35551991,1696921274029,0), (35721000,2316531614723,1), (37082891,714249959404,0), (38103491,2606802120904,1), (38272500,314793751598,1), (39634391,1624130806279,0), 
  (40824000,2134555445348,0), (42185891,2534011653154,1), (43375500,132817582223,0), (44737391,3443892500029,0), (45416700,60027114473,1), (47288891,532273790029,1), 
  (48309491,2424825951529,0), (53581500,3590364800348,1)
])
private lemma orb13_ok : OrbitValid orb13 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (11464498670625, 1764384689794, [
  (15309000,10499240819794,0), (18370800,3074613109294,0), (19222391,10791387910712,0), (23815091,5222917127837,1), (42185891,5878031337587,1), (48988800,9079826698669,0), 
  (53581500,9407383803544,1), (56643300,1982756093044,1), (61236000,2310313197919,1), (65149391,964674764462,1), (68890500,6677741262919,0), (69742091,6860702652212,1), 
  (71952300,10717612223044,0), (76545000,11045169327919,1), (84199500,3948098722294,0), (88112891,7515816861962,0), (91854000,8315526787294,1), (92705591,1947346079087,0), 
  (107163000,5585884246669,1), (110224800,9625755206794,0), (111076391,2602460288837,1), (114817500,9953312311669,1), (122472000,2856241706044,0), (125533800,6896112666169,0), 
  (133188300,11263540731169,1), (138632591,3585131603462,1), (156151800,1436827584919,1), (157003391,4240245813212,0), (160744500,1764384689794,1)
])
private lemma orb14_ok : OrbitValid orb14 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (11464498670625, 8456814964757, [
  (7654500,5727172424132,0), (9185400,595444447757,1), (11567891,6872236200136,0), (14629691,1740508223761,1), (19222391,11239664265136,0), (24494400,6600658037132,1), 
  (26876891,4142593659511,0), (29938691,10475364353761,1), (30618000,9002743472882,1), (37593191,3378293748136,1), (38272500,6273100932257,1), (45927000,3543458391632,1), 
  (53581500,813815851007,0), (55112400,7146586545257,1), (60556691,5016079272511,0), (61236000,9548671981007,1), (62766900,4416944004632,1), (65149391,3050736643261,0), 
  (78075900,10422157594007,0), (80458391,321094102636,1), (83520191,6653864796886,1), (107163000,4635315407882,0), (108693900,10968086102132,0), (114138191,1194579715636,1), 
  (114817500,1905672867257,0), (116348400,8238443561507,0), (118730891,10693735757011,1), (121792691,5562007780636,0), (122472000,10640528997257,1), (126385391,3596665151386,1), 
  (134039891,7964093216386,1), (137101691,2832365240011,1), (137781000,5181243916007,0), (141694391,867022610761,1), (146966400,8784372069632,1), (149348891,5234450675761,0), 
  (157003391,9601878740761,1), (160744500,8456814964757,0)
])
private lemma orb15_ok : OrbitValid orb15 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (11464498670625, 2876212437074, [
  (6123600,4950740767949,0), (15309000,2330283928949,0), (19222391,5314288734652,1), (22963500,7789569010199,1), (30618000,1784355420824,0), (36741600,3858883751699,1), 
  (42185891,2038717685902,1), (44396100,9318168832949,1), (53581500,6697711993949,0), (59705100,8772240324824,1), (61236000,692498404574,0), (65149391,10227645307777,0), 
  (68890500,6151783485824,0), (84199500,5605854977699,1), (88112891,6952074259027,0), (90323100,7680383308574,1), (99508500,5059926469574,1), (105632100,7134454800449,0), 
  (107163000,10519211550824,1), (111076391,3676503210277,0), (134039891,400932161527,1), (137781000,9427354534574,1), (143904600,37384194824,0), (151559100,5496669276074,1), 
  (157003391,8589859783402,0), (160744500,2876212437074,0)
])
private lemma orb16_ok : OrbitValid orb16 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (64965492466875, 15040790579783, [
  (3061800,37314673711283,1), (5103000,8853600821033,0), (14119391,46200482332534,0), (15309000,61444713770408,0), (16160591,31969945887409,0), (18370800,18753104435033,1), 
  (21263591,28876351008034,1), (25515000,49070334252908,1), (29428391,36919697694409,0), (31469591,22689161249284,0), (34531391,33826102815034,1), (35721000,36695954735408,1), 
  (48988800,46595458349408,1), (49840391,24545318176909,1), (51030000,18134385459158,0), (54091800,40408268590658,0), (54943391,21451723297534,1), (56984591,7221186852409,1), 
  (61236000,5760005941658,1), (65149391,15264533538784,0), (67190591,1033997093659,0), (70252391,12170938659409,1), (71442000,58351118891033,0), (74503800,15659509555658,1), 
  (75355391,9077343780034,1), (77396591,59812299801784,0), (79606800,9472319796908,0), (84709800,3285130038158,1), (86751000,39789549614783,0), (87602591,53625110043034,0), 
  (89812800,62063432746283,0), (91854000,33602359856033,1), (92705591,50531515163659,0), (95767391,61668456729409,1), (100870391,58574861850034,0), (102060000,21227980338533,1), 
  (105973391,55481266970659,0), (107163000,15040790579783,0)
])
private lemma orb17_ok : OrbitValid orb17 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (194896477400625, 39233195230142, [
  (9185400,167308023236267,0), (19222391,125756326184491,0), (24494400,120904100045642,1), (30618000,141321826249517,0), (37593191,58934676789991,1), (45927000,94917903058892,0), 
  (55112400,28096253664392,0), (61236000,48513979868267,0), (65149391,153598680098866,0), (80458391,32948479803241,1), (83520191,86777030704366,0), (107163000,104198687697017,0), 
  (114138191,40373107513741,0), (116348400,37377038302517,0), (122472000,57794764506392,1), (126385391,60790833717616,0), (137781000,11390841315767,0), (141694391,135037110822616,0), 
  (146966400,139465669321892,0), (157003391,14386910526991,1), (168399000,113479472335142,1), (172312391,88633187631991,1), (175374191,142461738533116,1), (187621391,162879464736991,0), 
  (190683191,21811538237491,1), (199017000,20671625953892,0), (214326000,169164180163892,1), (221301191,170304092447491,1), (223511400,102342530769392,1), (238820400,55938607578767,1), 
  (269438400,158027238598142,1), (275562000,178444964802017,0), (279475391,23667695165116,1), (282537191,77496246066241,0), (294784391,97913972270116,0), (297846191,151742523171241,0), 
  (310093391,172160249375116,0), (321489000,39233195230142,0)
])
private lemma orb18_ok : OrbitValid orb18 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (194896477400625, 1, [
  (13098791,144784245758198,1), (19222391,87243381001823,0), (65149391,142928088830573,1), (74334791,154065030396323,1), (89643791,107661107205698,1), (95767391,50120242449323,0), 
  (111076391,3716319258698,0), (120261791,14853260824448,1), (126385391,152208873468698,1), (172312391,12997103896823,1), (181497791,24134045462573,1), (187621391,161489658106823,1), 
  (202930391,115085734916198,1), (212115791,126222676481948,1), (233548391,22277888534948,1), (264166391,124366519554323,0), (279475391,77962596363698,0), (288660791,89099537929448,1), 
  (303969791,42695614738823,0), (321489000,1,1)
])
private lemma orb19_ok : OrbitValid orb19 := checkOrbit_sound (by decide +kernel)

private def orbitTable : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19]

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  valid_cons orb0_ok (valid_cons orb1_ok (valid_cons orb2_ok (valid_cons orb3_ok (valid_cons orb4_ok (valid_cons orb5_ok (valid_cons orb6_ok (valid_cons orb7_ok (valid_cons orb8_ok (valid_cons orb9_ok (valid_cons orb10_ok (valid_cons orb11_ok (valid_cons orb12_ok (valid_cons orb13_ok (valid_cons orb14_ok (valid_cons orb15_ok (valid_cons orb16_ok (valid_cons orb17_ok (valid_cons orb18_ok (valid_cons orb19_ok (fun _ h => nomatch h))))))))))))))))))))

set_option maxRecDepth 4096 in
private def list21 : List ℕ := [20107, 27667, 29557, 37117, 39007, 56017, 57907, 65467, 86257, 93817, 103267, 105157, 122167, 133507, 152407, 161857, 171307, 180757, 188317]
set_option maxRecDepth 4096 in
private def list22 : List ℕ := [1207, 10657, 76807, 95707, 112717, 114607, 131617, 141067, 150517, 159967, 169417, 178867, 197767, 199657, 209107, 216667, 245017, 246907, 265807, 311167, 348967, 388657, 396217, 398107, 405667, 471817, 492607, 511507, 537967, 539857, 566317, 575767, 594667, 596557, 613567, 641917, 672157, 679717, 708067, 709957, 726967, 755317, 774217, 785557, 795007, 802567, 840367, 868717, 925417, 936757, 944317, 963217, 1001017, 1038817, 1069057, 1076617, 1133317, 1142767, 1161667, 1191907, 1199467, 1208917, 1239157, 1275067, 1286407, 1305307, 1331767, 1333657, 1341217, 1388467, 1390357, 1397917, 1399807, 1407367, 1473517, 1501867, 1503757, 1532107, 1549117, 1568017, 1579357, 1596367, 1598257, 1605817, 1654957, 1662517, 1700317, 1711657, 1719217, 1730557, 1738117, 1777807, 1785367, 1794817, 1853407, 1862857, 1870417, 1881757, 1898767, 1900657, 1910107, 1917667, 1927117, 1929007, 1936567, 1955467, 1985707, 2032957, 2097217, 2099107, 2108557, 2116117, 2125567, 2127457, 2135017, 2144467, 2163367, 2182267]
set_option maxRecDepth 4096 in
private def list23 : List ℕ := [8767, 46567, 48457, 67357, 190207, 275257, 282817, 294157, 322507, 339517, 358417, 367867, 415117, 443467, 445357, 464257, 509617, 520957, 528517, 547417, 643807, 670267, 719407, 738307, 745867, 793117, 804457, 812017, 842257, 861157, 889507, 1002907, 1040707, 1059607, 1106857, 1123867, 1190017, 1201357, 1267507, 1303417, 1314757, 1350667, 1435717, 1464067, 1465957, 1520767, 1634167, 1702207, 1747567, 1757017, 1766467, 1804267, 1832617, 1946017, 1976257, 1993267, 1995157, 2002717, 2059417, 2068867, 2080207, 2153917]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [18217, 74917, 84367, 124057, 142957, 207217, 273367, 313057, 330067, 341407, 377317, 407557, 473707, 481267, 556867, 587107, 604117, 606007, 662707, 691057, 736417, 764767, 870607, 878167, 906517, 908407, 917857, 934867, 953767, 972667, 984007, 991567, 993457, 1010467, 1067167, 1087957, 1104967, 1116307, 1135207, 1152217, 1171117, 1182457, 1237267, 1258057, 1265617, 1322317, 1360117, 1369567, 1380907, 1437607, 1456507, 1484857, 1513207, 1530217, 1539667, 1558567, 1586917, 1588807, 1636057, 1664407, 1671967, 1683307, 1728667, 1787257, 1796707, 1834507, 1860967, 1964917, 1983817, 2031067, 2051857, 2061307, 2174707]

set_option maxRecDepth 4096 in
private lemma col21_ok : checkRows21 orbitTable list21 [
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,3),(11,0,11),(7,0,14),(14,0,10),(15,0,18),(5,0,36),(6,0,24),(4,0,5),(9,0,6),(10,0,10),(16,0,12),(12,0,26),(8,0,25),(13,0,10),(17,0,20),(18,0,9),(19,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,9),(11,8,9),(7,2,3),(14,6,26),(15,6,24),(5,23,28),(6,27,29),(4,14,8),(9,5,19),(10,12,25),(16,8,21),(12,22,24),(8,21,23),(13,1,28),(17,28,21),(18,3,13),(19,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,7),(11,14,3),(7,4,10),(14,9,28),(15,9,30),(5,37,2),(6,15,30),(4,7,4),(9,16,14),(10,6,23),(16,2,20),(12,7,23),(8,6,22),(13,3,34),(17,8,3),(18,4,16),(19,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,13),(11,5,2),(7,6,19),(14,20,12),(15,14,4),(5,22,30),(6,4,34),(4,0,6),(9,21,6),(10,18,13),(16,10,3),(12,30,20),(8,28,19),(13,4,13),(17,1,5),(18,7,23),(19,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,11),(11,12,13),(7,7,8),(14,23,16),(15,16,7),(5,34,5),(6,32,35),(4,14,1),(9,12,19),(10,16,9),(16,5,25),(12,16,19),(8,16,18),(13,5,18),(17,15,22),(18,8,24),(19,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,7),(11,1,3),(7,11,16),(14,13,18),(15,26,32),(5,19,35),(6,36,1),(4,14,2),(9,11,19),(10,6,11),(16,16,20),(12,10,15),(8,4,12),(13,7,22),(17,16,7),(18,14,36),(19,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,5),(11,7,16),(7,13,1),(14,15,21),(15,29,36),(5,33,14),(6,22,2),(4,7,19),(9,1,14),(10,5,7),(16,11,15),(12,35,14),(8,29,10),(13,9,27),(17,36,25),(18,15,37),(19,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,11),(11,15,13),(7,15,12),(14,25,4),(15,35,10),(5,16,1),(6,9,6),(4,0,21),(9,7,6),(10,16,24),(16,18,25),(12,18,13),(8,13,7),(13,11,8),(17,27,26),(18,19,5),(19,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,3),(11,0,11),(7,0,14),(14,19,10),(15,13,3),(5,29,27),(6,25,11),(4,7,11),(9,9,14),(10,0,19),(16,19,12),(12,27,11),(8,15,37),(13,14,21),(17,23,9),(18,27,22),(19,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,9),(11,8,9),(7,2,3),(14,27,26),(15,19,15),(5,8,13),(6,14,16),(4,0,15),(9,13,6),(10,12,8),(16,24,21),(12,8,9),(8,34,35),(13,15,2),(17,13,10),(18,30,28),(19,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,13),(11,5,2),(7,6,19),(14,8,12),(15,23,28),(5,6,18),(6,31,19),(4,7,12),(9,8,14),(10,18,21),(16,1,3),(12,17,6),(8,3,32),(13,16,25),(17,24,30),(18,31,34),(19,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,11),(11,12,13),(7,7,8),(14,11,16),(15,25,31),(5,25,32),(6,17,20),(4,0,9),(9,18,6),(10,16,17),(16,22,25),(12,4,5),(8,27,31),(13,17,32),(17,4,11),(18,32,35),(19,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,7),(11,1,3),(7,11,16),(14,2,18),(15,2,21),(5,3,26),(6,21,26),(4,0,10),(9,17,6),(10,6,20),(16,6,20),(12,36,3),(8,17,24),(13,20,37),(17,6,33),(18,1,11),(19,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,9),(11,4,9),(7,17,18),(14,17,5),(15,12,37),(5,20,4),(6,23,33),(4,0,3),(9,2,6),(10,12,4),(16,4,21),(12,32,2),(8,11,20),(13,23,24),(17,32,34),(18,6,20),(19,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,3),(11,0,11),(7,0,14),(14,7,10),(15,22,27),(5,15,11),(6,12,37),(4,14,20),(9,15,19),(10,0,2),(16,9,12),(12,12,37),(8,26,14),(13,26,36),(17,12,35),(18,12,33),(19,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,7),(11,14,3),(7,4,10),(14,22,28),(15,33,5),(5,12,17),(6,28,3),(4,0,18),(9,10,6),(10,6,15),(16,13,20),(12,21,34),(8,33,8),(13,29,19),(17,19,14),(18,17,2),(19,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,11),(11,12,13),(7,7,8),(14,1,16),(15,1,20),(5,9,21),(6,5,7),(4,7,16),(9,4,14),(10,16,1),(16,14,25),(12,29,33),(8,2,5),(13,31,6),(17,29,37),(18,21,10),(19,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,1),(11,10,6),(7,9,5),(14,14,3),(15,11,34),(5,7,24),(6,18,10),(4,14,13),(9,20,19),(10,22,14),(16,17,7),(12,1,31),(8,9,1),(13,33,30),(17,2,17),(18,26,18),(19,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,7),(11,1,3),(7,11,16),(14,24,18),(15,17,8),(5,31,10),(6,8,13),(4,7,17),(9,3,14),(10,6,3),(16,23,20),(12,25,28),(8,30,36),(13,35,12),(17,31,18),(18,29,25),(19,0,18),(0,0,0)]
] = true := by decide +kernel

private lemma column21 : ∀ r ∈ list21,
    (Nat.digits 2 ((2 ^ (3240 * r + 2801)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 :=
  checkRows21_sound orbitTable_ok col21_ok

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 9450 ∈ ([1207, 8767] : List ℕ)) :
    q % 198450 ∈ list21 ∨ q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([1207, 8767] : List ℕ), ∀ j : Fin 231,
      (r0 + 9450 * j.val) % 198450 ∈ list21 ∨ r0 + 9450 * j.val ∈ list22 ∨
      r0 + 9450 * j.val ∈ list23 ∨ r0 + 9450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 9450) hq ⟨(q / 9450) % 231, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 9450 + 9450 * (q / 9450 % 231) = q % 2182950 := by omega
  have h2 : (q % 9450 + 9450 * (q / 9450 % 231)) % 198450 = q % 198450 := by omega
  rwa [h2, h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([1207, 10657, 76807, 95707, 112717, 114607, 131617, 141067, 150517, 159967, 169417, 178867, 197767, 199657, 209107, 216667, 245017, 246907, 265807, 311167, 348967, 388657, 396217, 398107, 405667, 471817, 492607, 511507, 537967, 539857, 566317, 575767, 594667, 596557, 613567, 641917, 672157, 679717, 708067, 709957, 726967, 755317, 774217, 785557, 795007, 802567, 840367, 868717, 925417, 936757, 944317, 963217, 1001017, 1038817, 1069057, 1076617, 1133317, 1142767, 1161667, 1191907, 1199467, 1208917, 1239157, 1275067, 1286407, 1305307, 1331767, 1333657, 1341217, 1388467, 1390357, 1397917, 1399807, 1407367, 1473517, 1501867, 1503757, 1532107, 1549117, 1568017, 1579357, 1596367, 1598257, 1605817, 1654957, 1662517, 1700317, 1711657, 1719217, 1730557, 1738117, 1777807, 1785367, 1794817, 1853407, 1862857, 1870417, 1881757, 1898767, 1900657, 1910107, 1917667, 1927117, 1929007, 1936567, 1955467, 1985707, 2032957, 2097217, 2099107, 2108557, 2116117, 2125567, 2127457, 2135017, 2144467, 2163367, 2182267] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2801)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ r ∈ ([8767, 46567, 48457, 67357, 190207, 275257, 282817, 294157, 322507, 339517, 358417, 367867, 415117, 443467, 445357, 464257, 509617, 520957, 528517, 547417, 643807, 670267, 719407, 738307, 745867, 793117, 804457, 812017, 842257, 861157, 889507, 1002907, 1040707, 1059607, 1106857, 1123867, 1190017, 1201357, 1267507, 1303417, 1314757, 1350667, 1435717, 1464067, 1465957, 1520767, 1634167, 1702207, 1747567, 1757017, 1766467, 1804267, 1832617, 1946017, 1976257, 1993267, 1995157, 2002717, 2059417, 2068867, 2080207, 2153917] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2801)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H3 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([18217, 74917, 84367, 124057, 142957, 207217, 273367, 313057, 330067, 341407, 377317, 407557, 473707, 481267, 556867, 587107, 604117, 606007, 662707, 691057, 736417, 764767, 870607, 878167, 906517, 908407, 917857, 934867, 953767, 972667, 984007, 991567, 993457, 1010467, 1067167, 1087957, 1104967, 1116307, 1135207, 1152217, 1171117, 1182457, 1237267, 1258057, 1265617, 1322317, 1360117, 1369567, 1380907, 1437607, 1456507, 1484857, 1513207, 1530217, 1539667, 1558567, 1586917, 1588807, 1636057, 1664407, 1671967, 1683307, 1728667, 1787257, 1796707, 1834507, 1860967, 1964917, 1983817, 2031067, 2051857, 2061307, 2174707] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2801)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2801)).choose k) = true

theorem main : H1 → H2 → H3 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro h22 h23 hrem q _ hq
  have hq' : q % 9450 ∈ ([1207, 8767] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 2801) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h
  · exact witness _ 21 (by decide) (by omega) (lift21 q (column21 _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22 _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
