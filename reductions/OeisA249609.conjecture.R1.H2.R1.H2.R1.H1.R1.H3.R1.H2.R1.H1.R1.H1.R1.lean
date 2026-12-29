import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib.Tactic

/- Column-21 shared-orbit binary long-division proof and column-22/23 reduction
   for OeisA249609 progression 3240*q + 2705 on 2 classes mod 9450.
   Unconditionally proves 18/42 mod-198450 lifts via column 21 inline, and reduces the rest to
   H1 (128 finite column-22 checks), H2 (62 finite column-23 checks), and H3 (74 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1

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
private def orb2 : Orbit := (10693908225, 7500629074, [
  (1175,9743678732,0), (5040,9028330249,0), (6215,5160575207,1), (7560,4445226724,0), (8735,8215977557,0), (10080,10556031424,0), 
  (11255,577471682,0), (12600,5972927899,1), (13775,3632874032,1), (15120,1389824374,0), (16295,6688276382,1), (17640,7500629074,0)
])
private lemma orb2_ok : OrbitValid orb2 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (19249034805, 11568293719, [
  (22680,3318707374,1), (64175,17767707767,1), (68040,6068569489,0), (90720,17068017949,1), (113400,8818431604,1), (136080,568845259,1), 
  (158760,11568293719,0)
])
private lemma orb3_ok : OrbitValid orb3 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (97987168125, 55250603621, [
  (170100,5790413996,0), (449735,23947700278,0), (619835,48211189528,0), (1701000,50584547996,1), (1871100,1124358371,0), (2320835,94871745778,1), 
  (2721600,47784914621,0), (3171335,20214855778,0), (3572100,94445470871,0), (3851735,19281644653,1), (4021835,43545133903,0), (4252500,92579048621,0), 
  (4422600,43118858996,1), (4702235,42611922778,1), (5953500,87912992996,1), (6123600,38452803371,0), (6403235,89272479028,0), (6573335,15548800153,0), 
  (7654500,83246937371,0), (7824600,33786747746,0), (8675100,80447303996,0), (9124835,85539634528,1), (9805235,84606423403,0), (9975335,10882744528,1), 
  (11907000,22588214246,0), (12077100,71115192746,1), (12526835,80873578903,0), (13207235,79940367778,0), (13608000,17922158621,0), (14908235,28613755903,1), 
  (15078335,52877245153,1), (15758735,51944034028,1), (16159500,59916659246,0), (16609235,75274312153,1), (17010000,8590047371,1), (17860500,55250603621,1)
])
private lemma orb4_ok : OrbitValid orb4 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (97987168125, 50190869378, [
  (619835,80100566479,0), (789935,17575421104,1), (850500,12862424378,1), (1360800,29660224628,0), (2211300,90318947753,0), (2320835,42772121479,1), 
  (2490935,78234144229,1), (3061800,52990502753,1), (3912300,15662057753,1), (4191935,40905699229,1), (4872335,84766622104,0), (5953500,82853258753,0), 
  (6573335,47438177104,1), (6743435,82900199854,1), (6804000,45524813753,1), (8274335,10109732104,0), (8444435,45571754854,0), (8505000,68855091878,1), 
  (9015300,85652892128,1), (9294935,26907532354,1), (9865800,48324447128,1), (10716300,10996002128,1), (10995935,87566255479,1), (11056500,54856925003,1), 
  (11676335,33440010229,1), (11907000,17528480003,1), (12526835,14775787729,0), (12696935,50237810479,0), (12757500,78187203128,0), (13267800,94985003378,1), 
  (14227835,75434510854,0), (14968800,20328113378,1), (15248435,92232311104,0), (16779335,19441843354,0), (17010000,87519314378,0), (17860500,50190869378,0)
])
private lemma orb5_ok : OrbitValid orb5 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (141537020625, 59498528801, [
  (71735,26065940893,0), (75600,60846500426,0), (94500,25799238176,1), (241835,9890281393,0), (449735,100204380268,1), (619835,84028720768,1), 
  (661500,106677535676,0), (737100,108025507301,1), (756000,72978245051,1), (808835,50329430143,0), (827735,32805799018,0), (831600,74326216676,0), 
  (903335,104248295143,1), (997835,16630139518,1), (1016735,140643529018,1), (1111235,53025373393,1), (1205735,106944238393,1), (1209600,81066074801,1), 
  (1228500,46018812551,1), (1281335,36849713893,1), (1323000,12319521926,1), (1394735,73244947768,1), (1398600,13667493551,0), (1417500,120157251926,0), 
  (1493100,121505223551,1), (1564835,57069288268,0), (1587600,87805932926,1), (1606500,52758670676,0), (1659335,110988153268,1), (1772735,5846366518,1), 
  (1867235,59765231518,0), (1871100,128245081676,1), (1890000,93197819426,0), (1942835,131207727643,1), (1965600,94545791051,1), (1984500,59498528801,0)
])
private lemma orb6_ok : OrbitValid orb6 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (293961504375, 55050045142, [
  (619835,157572961256,1), (3681635,107179560506,0), (5722835,269558296256,1), (13377335,143574794381,0), (13887635,37188726131,0), (16439135,93181393631,0), 
  (17860500,251024381392,0), (18480335,255560129381,1), (21031835,17591292506,0), (21542135,205166728631,1), (23583335,73583960006,1), (26645135,23190559256,0), 
  (29196635,79183226756,0), (31237835,241561962506,1), (31748135,135175894256,0), (34299635,191168561756,1), (35721000,153037213267,0), (36340835,59585793131,1), 
  (39402635,9192392381,0), (49098335,45587626256,0), (53581500,55050045142,0)
])
private lemma orb7_ok : OrbitValid orb7 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (293961504375, 39324338111, [
  (619835,111355536223,0), (2041200,159708573236,0), (4592700,89717738861,1), (5103000,193304173736,1), (9695700,243697574486,0), (12757500,277293174986,0), 
  (14798700,103715905736,0), (17860500,137311506236,1), (18480335,13368368098,1), (22453200,187704906986,1), (22963500,291291341861,1), (32659200,201703073861,0), 
  (33169500,11328004361,0), (35721000,235298674361,1), (36340835,209342704348,0), (37762200,61721405111,0), (40824000,95317005611,1), (42865200,215701240736,0), 
  (48478500,179306006861,0), (50519700,5728737611,1), (53581500,39324338111,1)
])
private lemma orb8_ok : OrbitValid orb8 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (881884513125, 469084345546, [
  (6233135,477711592553,0), (18480335,292935789803,1), (22963500,217117341796,1), (36851135,15772085678,0), (41443835,166952287928,1), (44505635,561700593803,0), 
  (45927000,847034851171,0), (49098335,712880796053,0), (68890500,595067847421,1), (72061835,586897294178,1), (82778135,645689595053,0), (90432635,309733590053,1), 
  (95025335,460913792303,0), (102679835,124957787303,0), (113396135,183750088178,0), (114817500,91133839921,0), (121050635,729678596303,0), (125643335,880858798553,0), 
  (137781000,721051349296,1), (140952335,208946788553,1), (144014135,603695094428,0), (148606835,754875296678,0), (151668635,267739089428,0), (160744500,469084345546,0)
])
private lemma orb9_ok : OrbitValid orb9 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (1273833185625, 1019077696069, [
  (619835,29782360142,1), (2551500,1201053865444,1), (5722835,211758529517,1), (7144200,254777784694,0), (8274335,939663207017,0), (9695700,436753954069,0), 
  (10206000,473149187944,0), (10825835,393734698892,0), (12247200,618730123444,1), (13377335,1121639376392,1), (14798700,800706292819,1), (15309000,837101526694,0), 
  (15928835,575710868267,0), (17350200,982682462194,1), (17860500,1019077696069,1)
])
private lemma orb10_ok : OrbitValid orb10 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1273833185625, 965297885767, [
  (109535,532632146381,0), (619835,314260743131,1), (2551500,55417038892,1), (3171335,496236912506,0), (4082400,19021805017,0), (6633900,382974143767,1), 
  (7654500,783321716392,1), (7764035,1078560654506,1), (9185400,746926482517,1), (10315535,1260536823881,0), (10825835,1042165420631,0), (11736900,1110878821267,1), 
  (12867035,168679807631,1), (14288400,200997974392,1), (15309000,601345547017,1), (15418535,350655977006,0), (15928835,132284573756,1), (17860500,965297885767,1)
])
private lemma orb11_ok : OrbitValid orb11 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1273833185625, 701904095723, [
  (619835,204307024564,0), (850500,398610480098,0), (1470335,689576809564,0), (1701000,95316864473,1), (3511535,835157745064,0), (4021835,871552978939,1), 
  (4252500,459269203223,1), (4362035,46594344439,0), (5212535,531864129439,1), (5722835,568259363314,1), (5783400,677640606473,1), (5953500,1126515157598,0), 
  (6573335,1053529148314,0), (7423835,264965747689,1), (7764035,713840298814,1), (8614535,1199110083814,0), (9185400,738299329598,1), (9465035,410546683189,1), 
  (10035900,435005713973,0), (10206000,883880265098,1), (11166035,107253067564,1), (11676335,143648301439,1), (11736900,1102251668348,0), (11907000,277293033848,0), 
  (12526835,628918086439,0), (13437900,495664437098,1), (13608000,944538988223,1), (14288400,192370821473,0), (14568035,774499021939,0), (15138900,1162910391473,1), 
  (15418535,1259768806939,0), (15989400,859616775848,0), (16159500,34658141348,0), (17629835,992870425189,1), (17690400,253029544598,1), (17860500,701904095723,1)
])
private lemma orb12_ok : OrbitValid orb12 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (3821499556875, 3510773580458, [
  (109535,2604187853794,1), (619835,3550463934544,1), (2551500,1509035717333,0), (4082400,3365192644958,1), (6633900,1363454781833,0), (7764035,1512330837544,0), 
  (9185400,3183216475583,0), (10315535,2422211684419,0), (11736900,1181478612458,1), (12867035,3332092531294,1), (15928835,1366749902044,0), (17860500,963107209208,0), 
  (17970035,1330354668169,0), (18480335,2276630748919,1), (20412000,2782868902958,0), (21031835,3186511595794,1), (25515000,2600892733583,1), (27045900,635550104333,0), 
  (28176035,1148378498794,1), (28686335,2094654579544,0), (29597400,2455311798083,0), (30727535,2058259345669,0), (32148900,453573934958,0), (33169500,417178701083,0), 
  (33789335,92916716419,1), (35721000,2236940394833,1), (36340835,1002797563294,0), (38272500,235202531708,1), (38892335,1912678410169,1), (39803400,2091359459333,1), 
  (44906400,1909383289958,0), (48588035,784426160044,0), (51030000,1691011886708,0), (51139535,1694307006919,1), (51649835,2640583087669,1), (53581500,3510773580458,1)
])
private lemma orb13_ok : OrbitValid orb13 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (11464498670625, 6911803113214, [
  (4702235,6897011203127,0), (6123600,3527046362839,0), (7654500,11279231178214,0), (18480335,1656097525127,0), (27665735,1983654630002,0), (50629235,8534796727502,1), 
  (53581500,3090303556339,0), (59705100,11170045476589,0), (61236000,7457731621339,1), (67359600,4072974870964,1), (87370835,9845025147002,0), (96556235,10172582251877,0), 
  (97977600,10078188460339,1), (99508500,6365874605089,0), (107163000,10733302670089,0), (110334335,4931668573877,1), (113286600,7348545919714,0), (114817500,3636232064464,1), 
  (119519735,5259225678752,1), (120941100,251475314089,0), (128595600,4618903379089,1), (130126500,906589523839,1), (133297835,18312000752,0), (151559100,6256688903464,0), 
  (153090000,2544375048214,1), (159213600,10624116968464,0), (160744500,6911803113214,1)
])
private lemma orb14_ok : OrbitValid orb14 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (11464498670625, 2359035984737, [
  (3061800,3560078702612,0), (9294935,3471303847591,0), (10825835,6637689194716,1), (16949435,7838731912591,1), (18480335,11005117259716,1), (24603935,741661306966,0), 
  (26134835,3908046654091,0), (30618000,2904964492862,1), (33679800,4106007210737,0), (48988800,10111220800112,0), (53581500,6180535541612,0), (56643300,7381578259487,1), 
  (64297800,4651935718862,0), (72061835,7183617702841,1), (76545000,9456106590362,1), (78185435,8384660420716,1), (79606800,10657149308237,1), (79716335,86547097216,0), 
  (84199500,6726464049737,0), (85839935,1287589815091,1), (107163000,10002035098487,1), (110224800,11203077816362,0), (116457935,7292803404466,0), (117988835,10459188751591,1), 
  (125643335,3362118145966,0), (130126500,1813107476612,0), (131766935,4563160863841,0), (133297835,7729546210966,0), (137781000,10547963606612,0), (139421435,8930588928841,0), 
  (140842800,284507653862,1), (145435500,7818321065987,1), (147075935,1833518323216,0), (148606835,4999903670341,1), (156151800,6289721243237,0), (160744500,2359035984737,0)
])
private lemma orb15_ok : OrbitValid orb15 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (11464498670625, 2998449198539, [
  (12247200,7147505860289,0), (15309000,2452520690414,0), (18480335,10158117060352,0), (38272500,7365877263539,0), (41443835,6882546011602,1), (53581500,6819948755414,0), 
  (64407335,3606974962852,1), (65828700,10969005417164,0), (68890500,6274020247289,1), (81137700,10423076909039,0), (87370835,331403914102,0), (88792200,4417863319664,0), 
  (96446700,9877148400914,1), (104101200,3871934811539,1), (107163000,10641448312289,0), (119410200,3326006303414,1), (122472000,10095519804164,0), (133297835,5244760487227,0), 
  (134719200,2780077795289,1), (142373700,8239362876539,0), (145435500,3544377706664,0), (153090000,9003662787914,1), (156261335,1969189438477,1), (160744500,2998449198539,1)
])
private lemma orb16_ok : OrbitValid orb16 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (64965492466875, 42057433623173, [
  (3171335,34555614318664,0), (6123600,21639707419298,0), (10206000,29683054105673,0), (18480335,25274829680539,1), (21432600,3078138143048,0), (22562735,61779249257164,1), 
  (25515000,11121484829423,0), (27665735,58685654377789,1), (31638600,55669251092423,0), (35721000,63712597778798,0), (38892335,12900450163039,0), (40824000,57525408020048,0), 
  (41844600,43294871574923,0), (43995335,9806855283664,0), (48077735,46311274860289,0), (54201335,3619665524914,0), (58283735,40124085101539,1), (61236000,32776648985048,1), 
  (62256600,18546112539923,1), (63386735,37030490222164,1), (69510335,59304373353664,1), (71442000,20402269467548,0), (74613335,56210778474289,1), (77565600,64950035730548,0), 
  (78695735,27749705584039,0), (81648000,8027889950048,0), (83798735,24656110704664,0), (87771600,52575656213048,1), (89922335,46929993836164,0), (96957000,54431813140673,1), 
  (97977600,40201276695548,1), (99107735,15375326066539,0), (103080600,34014086936798,1), (104210735,12281731187164,1), (105231335,37649209198039,1), (107163000,42057433623173,1)
])
private lemma orb17_ok : OrbitValid orb17 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (194896477400625, 71901345665972, [
  (3061800,179558447468222,1), (9294935,126328790657071,1), (18480335,92917965959821,0), (24603935,5678590361446,1), (30618000,173989976685347,0), (33679800,86750601086972,1), 
  (48988800,40346677896347,1), (64297800,188839232106347,0), (76545000,34778207113472,0), (79606800,142435308915722,1), (79716335,110119578571,1), (85839935,107767221380821,1), 
  (107163000,136866838132847,0), (110224800,49627462534472,0), (116457935,61363298190196,1), (125643335,27952473492946,0), (131766935,135609575295196,0), (137781000,44058991751597,1), 
  (140842800,151716093553847,0), (147075935,14959374999571,1), (156151800,105312170363222,1), (171570335,55794827407321,1), (177693935,163451929209571,1), (186879335,130041104512321,0), 
  (214326000,6935853199097,0), (217387800,114592955001347,1), (232806335,157883458426696,1), (238929935,70644082828321,1), (244944000,109024484218472,0), (278733335,185725812341071,0), 
  (290871000,164709192047222,0), (294042335,65075612045446,1), (300165935,172732713847696,0), (306180000,118305268856597,0), (309351335,139321889150446,0), (321489000,71901345665972,1)
])
private lemma orb18_ok : OrbitValid orb18 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (194896477400625, 1, [
  (3171335,55265022976118,1), (18480335,8861099785493,1), (21542135,77538906107618,1), (49098335,110949730804868,1), (52160135,179627537126993,0), (67469135,133223613936368,0), 
  (82778135,86819690745743,1), (95025335,166634438633618,1), (98087135,40415767555118,0), (125643335,73826592252368,1), (128705135,142504398574493,1), (156261335,175915223271743,0), 
  (159323135,49696552193243,1), (174632135,3292629002618,1), (232806335,138792084719243,1), (235868135,12573413640743,0), (263424335,45984238337993,0), (309351335,101668946166743,0), 
  (321489000,1,1)
])
private lemma orb19_ok : OrbitValid orb19 := checkOrbit_sound (by decide +kernel)

private def orbitTable : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19]

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  valid_cons orb0_ok (valid_cons orb1_ok (valid_cons orb2_ok (valid_cons orb3_ok (valid_cons orb4_ok (valid_cons orb5_ok (valid_cons orb6_ok (valid_cons orb7_ok (valid_cons orb8_ok (valid_cons orb9_ok (valid_cons orb10_ok (valid_cons orb11_ok (valid_cons orb12_ok (valid_cons orb13_ok (valid_cons orb14_ok (valid_cons orb15_ok (valid_cons orb16_ok (valid_cons orb17_ok (valid_cons orb18_ok (valid_cons orb19_ok (fun _ h => nomatch h))))))))))))))))))))

private def list21 : List ℕ := [5703, 15153, 20823, 30273, 39723, 49173, 71853, 81303, 100203, 105873, 115323, 124773, 128553, 138003, 147453, 153123, 172023, 194703]
private def list22 : List ℕ := [24603, 58623, 62403, 68073, 77523, 86973, 119103, 156903, 175803, 181473, 190923, 223053, 232503, 257073, 275973, 285423, 289203, 294873, 308103, 332673, 342123, 364803, 374253, 383703, 389373, 398823, 449853, 455523, 474423, 540573, 553803, 563253, 572703, 587823, 597273, 653973, 657753, 663423, 672873, 691773, 714453, 739023, 752253, 757923, 776823, 780603, 786273, 852423, 861873, 890223, 903453, 928023, 937473, 960153, 969603, 984723, 1003623, 1035753, 1045203, 1050873, 1060323, 1079223, 1088673, 1111353, 1158603, 1192623, 1215303, 1224753, 1249323, 1253103, 1268223, 1281453, 1287123, 1309803, 1324923, 1334373, 1353273, 1357053, 1366503, 1423203, 1432653, 1442103, 1451553, 1479903, 1498803, 1532823, 1551723, 1555503, 1564953, 1570623, 1574403, 1580073, 1598973, 1621653, 1631103, 1640553, 1646223, 1655673, 1678353, 1684023, 1697253, 1706703, 1721823, 1731273, 1744503, 1750173, 1753953, 1778523, 1787973, 1797423, 1810653, 1839003, 1844673, 1873023, 1895703, 1905153, 1929723, 1942953, 1961853, 1995873, 2018553, 2043123, 2052573, 2080923, 2118723, 2128173, 2160303, 2175423]
private def list23 : List ℕ := [34053, 52953, 162573, 166353, 185253, 200373, 209823, 241953, 464973, 487653, 493323, 506553, 516003, 531123, 578373, 582153, 619953, 638853, 648303, 686103, 705003, 761703, 827853, 856203, 950703, 994173, 1054653, 1126473, 1149153, 1154823, 1173723, 1183173, 1202073, 1243653, 1300353, 1347603, 1372173, 1375953, 1391073, 1447773, 1466673, 1508253, 1523373, 1546053, 1589523, 1612203, 1674573, 1772853, 1820103, 1829553, 1848453, 1854123, 1882473, 1948623, 1976973, 2009103, 2028003, 2037453, 2062023, 2075253, 2147073, 2165973]
private def listRem : List ℕ := [1923, 11373, 43503, 90753, 96423, 109653, 134223, 143673, 251403, 260853, 266523, 317553, 355353, 361023, 379923, 408273, 421503, 430953, 440403, 459303, 483873, 559473, 606723, 629403, 682323, 729573, 771153, 795723, 805173, 818403, 837303, 846753, 871323, 880773, 884553, 912903, 956373, 975273, 979053, 1016853, 1026303, 1069773, 1083003, 1101903, 1135923, 1168053, 1177503, 1234203, 1258773, 1277673, 1381623, 1400523, 1413753, 1457223, 1476123, 1485573, 1650003, 1665123, 1763403, 1769073, 1863573, 1876803, 1920273, 1952403, 1967523, 1971303, 1986423, 2046903, 2071473, 2094153, 2103603, 2141403, 2150853, 2169753]

private lemma col21_ok : checkRows21 orbitTable list21 [
  [(0,0,0),(0,0,1),(1,0,1),(3,0,2),(2,0,7),(10,0,1),(11,0,2),(14,0,4),(15,0,5),(4,0,3),(5,0,1),(7,0,8),(8,0,9),(9,0,2),(16,0,3),(12,0,1),(6,0,6),(13,0,14),(17,0,4),(18,0,3),(19,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,2),(2,6,11),(10,12,8),(11,3,17),(14,9,16),(15,8,18),(4,4,31),(5,3,31),(7,7,4),(8,17,15),(9,7,13),(16,2,7),(12,33,22),(6,9,4),(13,3,35),(17,7,23),(18,5,11),(19,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,2),(2,8,5),(10,14,10),(11,5,1),(14,13,1),(15,10,23),(4,7,34),(5,4,33),(7,7,15),(8,10,15),(9,19,6),(16,12,23),(12,30,21),(6,18,17),(13,4,13),(17,19,6),(18,7,15),(19,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,2),(2,2,9),(10,11,3),(11,6,16),(14,26,12),(15,17,4),(4,13,28),(5,5,23),(7,17,12),(8,5,1),(9,3,17),(16,14,5),(12,26,8),(6,35,11),(13,5,34),(17,28,25),(18,10,23),(19,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,2),(2,10,1),(10,9,13),(11,9,13),(14,8,5),(15,22,16),(4,16,23),(5,8,14),(7,0,10),(8,20,9),(9,9,4),(16,16,11),(12,23,31),(6,8,5),(13,7,22),(17,2,8),(18,14,28),(19,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,2),(2,4,3),(10,6,5),(11,12,10),(14,20,19),(15,31,30),(4,20,17),(5,9,7),(7,7,6),(8,16,15),(9,16,15),(16,19,18),(12,19,16),(6,25,1),(13,9,8),(17,9,27),(18,19,33),(19,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,2),(2,0,7),(10,0,1),(11,0,2),(14,15,4),(15,11,25),(4,25,27),(5,12,13),(7,7,18),(8,8,15),(9,0,10),(16,15,3),(12,12,13),(6,21,34),(13,12,27),(17,22,29),(18,25,16),(19,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,2),(2,6,11),(10,12,8),(11,3,17),(14,3,16),(15,19,7),(4,29,22),(5,15,6),(7,17,14),(8,4,1),(9,7,22),(16,17,7),(12,7,34),(6,3,26),(13,15,11),(17,30,11),(18,29,24),(19,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,2),(2,8,5),(10,7,10),(11,7,11),(14,22,23),(15,32,34),(4,35,6),(5,18,25),(7,7,9),(8,13,15),(9,19,20),(16,22,23),(12,2,6),(6,28,10),(13,17,20),(17,12,14),(18,34,35),(19,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,2),(2,10,1),(10,9,13),(11,9,13),(14,2,5),(15,1,6),(4,1,10),(5,19,28),(7,7,19),(8,7,15),(9,9,12),(16,8,11),(12,35,5),(6,2,30),(13,18,32),(17,24,32),(18,1,4),(19,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,2),(2,4,3),(10,6,5),(11,12,10),(14,10,19),(15,9,20),(4,5,2),(5,21,17),(7,17,16),(8,2,1),(9,16,1),(16,10,18),(12,32,29),(6,12,22),(13,21,19),(17,33,15),(18,6,12),(19,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,2),(2,0,7),(10,4,1),(11,14,8),(14,21,6),(15,13,33),(4,9,30),(5,22,10),(7,0,13),(8,18,9),(9,0,11),(16,13,3),(12,28,15),(6,27,15),(13,23,6),(17,5,34),(18,8,20),(19,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,2),(2,4,3),(10,2,5),(11,15,4),(14,25,11),(15,15,3),(4,12,24),(5,24,34),(7,7,3),(8,19,15),(9,16,8),(16,4,18),(12,27,3),(6,33,29),(13,24,16),(17,3,35),(18,9,22),(19,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,2),(2,0,7),(10,0,1),(11,0,2),(14,7,4),(15,21,14),(4,15,18),(5,26,27),(7,17,1),(8,14,1),(9,0,18),(16,6,3),(12,24,25),(6,7,20),(13,26,2),(17,10,16),(18,13,27),(19,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,2),(2,6,11),(10,12,8),(11,3,17),(14,18,16),(15,29,28),(4,19,8),(5,29,16),(7,0,20),(8,11,9),(9,7,5),(16,9,7),(12,20,10),(6,24,13),(13,28,25),(17,18,1),(18,18,32),(19,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,2),(2,8,5),(10,14,10),(11,5,1),(14,24,1),(15,35,2),(4,21,14),(5,30,20),(7,0,5),(8,3,9),(9,19,23),(16,20,23),(12,17,9),(6,32,31),(13,30,1),(17,31,17),(18,21,2),(19,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,2),(2,10,1),(10,9,13),(11,9,13),(14,17,5),(15,12,27),(4,26,32),(5,32,2),(7,17,2),(8,12,1),(9,9,21),(16,1,11),(12,11,18),(6,23,16),(13,31,10),(17,13,20),(18,26,17),(19,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,2),(2,4,3),(10,2,5),(11,15,4),(14,14,11),(15,26,24),(4,33,11),(5,35,11),(7,17,11),(8,6,1),(9,16,14),(16,21,18),(12,4,14),(6,19,14),(13,33,29),(17,26,21),(18,31,30),(19,0,18),(0,0,0)]
] = true := by decide +kernel

private lemma column21 : ∀ r ∈ list21,
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 :=
  checkRows21_sound orbitTable_ok col21_ok

private lemma route (q : ℕ) (hq : q % 9450 ∈ ([1923, 5703] : List ℕ)) :
    q % 198450 ∈ list21 ∨ q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([1923, 5703] : List ℕ), ∀ j : Fin 231,
      (r0 + 9450 * j.val) % 198450 ∈ list21 ∨ r0 + 9450 * j.val ∈ list22 ∨
      r0 + 9450 * j.val ∈ list23 ∨ r0 + 9450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 9450) hq ⟨(q / 9450) % 231, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 9450 + 9450 * (q / 9450 % 231) = q % 2182950 := by omega
  have h2 : (q % 9450 + 9450 * (q / 9450 % 231)) % 198450 = q % 198450 := by omega
  rwa [h2, h1] at h

def H1 : Prop :=
  ∀ r ∈ ([24603, 58623, 62403, 68073, 77523, 86973, 119103, 156903, 175803, 181473, 190923, 223053, 232503, 257073, 275973, 285423, 289203, 294873, 308103, 332673, 342123, 364803, 374253, 383703, 389373, 398823, 449853, 455523, 474423, 540573, 553803, 563253, 572703, 587823, 597273, 653973, 657753, 663423, 672873, 691773, 714453, 739023, 752253, 757923, 776823, 780603, 786273, 852423, 861873, 890223, 903453, 928023, 937473, 960153, 969603, 984723, 1003623, 1035753, 1045203, 1050873, 1060323, 1079223, 1088673, 1111353, 1158603, 1192623, 1215303, 1224753, 1249323, 1253103, 1268223, 1281453, 1287123, 1309803, 1324923, 1334373, 1353273, 1357053, 1366503, 1423203, 1432653, 1442103, 1451553, 1479903, 1498803, 1532823, 1551723, 1555503, 1564953, 1570623, 1574403, 1580073, 1598973, 1621653, 1631103, 1640553, 1646223, 1655673, 1678353, 1684023, 1697253, 1706703, 1721823, 1731273, 1744503, 1750173, 1753953, 1778523, 1787973, 1797423, 1810653, 1839003, 1844673, 1873023, 1895703, 1905153, 1929723, 1942953, 1961853, 1995873, 2018553, 2043123, 2052573, 2080923, 2118723, 2128173, 2160303, 2175423] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

def H2 : Prop :=
  ∀ r ∈ ([34053, 52953, 162573, 166353, 185253, 200373, 209823, 241953, 464973, 487653, 493323, 506553, 516003, 531123, 578373, 582153, 619953, 638853, 648303, 686103, 705003, 761703, 827853, 856203, 950703, 994173, 1054653, 1126473, 1149153, 1154823, 1173723, 1183173, 1202073, 1243653, 1300353, 1347603, 1372173, 1375953, 1391073, 1447773, 1466673, 1508253, 1523373, 1546053, 1589523, 1612203, 1674573, 1772853, 1820103, 1829553, 1848453, 1854123, 1882473, 1948623, 1976973, 2009103, 2028003, 2037453, 2062023, 2075253, 2147073, 2165973] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

def H3 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([1923, 11373, 43503, 90753, 96423, 109653, 134223, 143673, 251403, 260853, 266523, 317553, 355353, 361023, 379923, 408273, 421503, 430953, 440403, 459303, 483873, 559473, 606723, 629403, 682323, 729573, 771153, 795723, 805173, 818403, 837303, 846753, 871323, 880773, 884553, 912903, 956373, 975273, 979053, 1016853, 1026303, 1069773, 1083003, 1101903, 1135923, 1168053, 1177503, 1234203, 1258773, 1277673, 1381623, 1400523, 1413753, 1457223, 1476123, 1485573, 1650003, 1665123, 1763403, 1769073, 1863573, 1876803, 1920273, 1952403, 1967523, 1971303, 1986423, 2046903, 2071473, 2094153, 2103603, 2141403, 2150853, 2169753] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2705)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2705)).choose k) = true

theorem main : H1 → H2 → H3 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro h22 h23 hrem q hq
  have hq' : q % 9450 ∈ ([1923, 5703] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 2705) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h
  · exact witness _ 21 (by decide) (by omega) (lift21 q (column21 _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22 _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
