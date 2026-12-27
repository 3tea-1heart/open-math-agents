import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- Column-21 shared-orbit binary long-division proof and column-22/23 reduction
   for OeisA249609 progression 3240*q + 2705 on 4 classes mod 9450.
   Unconditionally proves 30/84 mod-198450 lifts via column 21 inline, and reduces the rest to
   H1 (282 finite column-22 checks), H2 (171 finite column-23 checks), and H3 (141 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1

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
private def orb4 : Orbit := (97987168125, 96871819796, [
  (7475,69861687628,1), (207900,58195403171,0), (1058400,6868791296,1), (1701000,92205764171,1), (2256575,64055040628,0), (2558975,41865353878,1), 
  (2596775,14594851003,0), (3402000,87539708546,1), (3409475,65195632003,1), (3609900,48863291921,1), (4120200,96457059296,1), (4297775,61255407253,0), 
  (4460400,95523848171,1), (4808075,36058706878,1), (4883675,79504869253,1), (5103000,82873652921,0), (5310900,44197236296,0), (5658575,59388985003,0), 
  (5821200,91791003671,0), (5896800,15371381546,0), (5953500,31547041046,0), (5960975,37199298253,0), (5998775,9928795378,0), (6509075,82719263128,1), 
  (6584675,28178257378,1), (6671700,40464391796,1), (7435175,51508535503,0), (7522200,87124948046,1), (8285675,74838813628,0), (8505000,73541541671,1), 
  (8512475,9202964503,1), (9362975,32533242628,1), (9400775,5262739753,1), (9563400,81525681296,0), (9911075,78053207503,0), (10206000,68875486046,1), 
  (10213475,55863520753,0), (11063975,79193798878,1), (11264400,76859625671,0), (11612075,26726595628,0), (11850300,48033770921,1), (12757500,12882818546,1), 
  (12764975,27867187003,1), (13313075,73387151878,0), (13388675,18846146128,0), (13608000,59543374796,0), (13615475,51197465128,0), (14163575,96717430003,1), 
  (14401800,90028271546,1), (14458500,8216762921,0), (14666400,67527514421,1), (15252300,38701659671,0), (15516900,16200902546,0), (15864575,45390818128,1), 
  (16102800,85362215921,1), (16159500,3550707296,0), (16367400,62861458796,0), (17017475,46531409503,0), (17565575,92051374378,0), (17860500,96871819796,1)
])
private lemma orb4_ok : OrbitValid orb4 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (97987168125, 61762687328, [
  (812700,8673343328,1), (850500,24434242328,1), (1663200,69332066453,0), (1701000,85092965453,1), (2343600,59066744078,1), (2551500,47764520453,0), 
  (2558975,19815127804,0), (2785775,67097824804,0), (2861375,17533945054,0), (2948400,17279623703,1), (3711875,96856890679,0), (4252500,71094798578,1), 
  (4259975,80473850929,1), (4486775,29769379804,1), (4562375,78192668179,1), (4649400,40609901828,1), (5103000,33766353578,1), (5412875,59528445679,1), 
  (6766200,41335732703,1), (6773675,49263123304,0), (6804000,57096631703,0), (6811475,24481183429,1), (7038275,71763880429,0), (7661975,5816960929,1), 
  (8467200,64666010828,1), (8814875,82858723804,1), (8901900,49942013078,0), (9665375,64194501304,0), (9998100,17072243453,0), (10168200,87996288953,0), 
  (10440275,95094158554,1), (10515875,45530278804,0), (10848600,77730966578,1), (11026175,53929178929,0), (11063975,29147239054,0), (11699100,40402521578,0), 
  (11907000,29100297953,0), (11914475,10483016554,1), (12216875,8201833804,1), (12719700,73998122078,0), (12764975,89805962179,0), (13154400,59274124328,1), 
  (13570200,36669677078,0), (13842275,20437268554,1), (13917875,68860556929,0), (14004900,21945679328,0), (14465975,52477517179,0), (14768375,50196334429,1), 
  (15271200,59999955203,1), (15278675,58595234554,1), (15309000,75760854203,0), (15316475,33813294679,0), (16121700,22671510203,0), (16159500,38432409203,0), 
  (16166975,15149072179,1), (16972200,83330233328,1), (17010000,1103964203,0), (17017475,94472017804,0), (17830175,2602567054,1), (17860500,61762687328,0)
])
private lemma orb5_ok : OrbitValid orb5 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (141537020625, 80796480476, [
  (94500,47097189851,0), (196475,20134865743,1), (283500,121235629226,0), (290975,74053730743,0), (472500,53837047976,0), (567000,20137757351,0), 
  (568175,5756501743,1), (574475,94273305118,1), (661500,127975487351,1), (668975,6655149493,1), (756000,94276196726,1), (757175,113594231743,1), 
  (851675,25976076118,0), (946175,79894941118,1), (952475,26874723868,0), (1108800,100566730976,1), (1228500,67316764226,0), (1235975,47094298243,0), 
  (1297800,33168149726,1), (1330475,101013163243,0), (1424975,13395007618,0), (1486800,107306589101,1), (1512000,107755912976,0), (1513175,120334089868,1), 
  (1519475,67313872618,0), (1701000,40357331726,0), (1708475,33614581993,0), (1795500,6658041101,0), (1802975,87533446993,0), (1864800,114046447226,0), 
  (1959300,80347156601,0), (1984500,80796480476,0)
])
private lemma orb6_ok : OrbitValid orb6 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (141537020625, 77950762601, [
  (37800,7856238101,1), (64175,23429907493,1), (94500,44251471976,0), (215375,24777879118,1), (253175,131267637493,1), (347675,43649481868,1), 
  (378000,84690620726,0), (415800,14596096226,1), (536675,9950191243,1), (661500,125129769476,0), (725675,117787921243,0), (888300,129173684351,0), 
  (1009175,138007495618,0), (1039500,131869627601,0), (1134000,98170336976,0), (1292675,16690049368,1), (1323000,30771755726,0), (1387175,70608914368,1), 
  (1417500,138609485726,0), (1443875,18038020993,0), (1481675,124527779368,0), (1512000,104910195101,0), (1606500,71210904476,0), (1632875,125875750993,1), 
  (1644300,1116379976,1), (1821875,92176460368,0), (1859675,57129198118,1), (1984500,77950762601,0)
])
private lemma orb7_ok : OrbitValid orb7 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (293961504375, 35452611517, [
  (2558975,66864839906,1), (3466175,8383609406,1), (6017675,64376276906,0), (7661975,178850174906,0), (8569175,120368944406,1), (9922500,274976800267,0), 
  (11907000,264089337142,0), (12764975,290835509906,1), (15316475,52866673031,1), (17860500,231426947767,0), (17867975,108859340531,1), (18548375,64998417656,0), 
  (18775175,50378110031,0), (21099875,120991085156,1), (23651375,176983752656,1), (23878175,162363445031,0), (25522475,276837343031,1), (27783000,176989632142,1), 
  (29767500,166102169017,0), (30625475,94861173656,0), (31305875,51000250781,1), (35721000,133439779642,0), (36635675,148365278156,1), (38279975,262839176156,1), 
  (39187175,204357945656,0), (40718075,179161245281,1), (40831475,24870339281,1), (41738675,260350613156,0), (43269575,235153912781,1), (45643500,79002464017,1), 
  (45821075,291146580281,1), (45934475,136855674281,1), (47628000,68115000892,0), (49166375,148987418906,1), (49393175,134367111281,0), (50924075,109170410906,0), 
  (51037475,248841009281,0), (51944675,190359778781,1), (53581500,35452611517,0)
])
private lemma orb8_ok : OrbitValid orb8 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (293961504375, 116034292586, [
  (226800,227397486836,0), (2558975,228940137973,1), (5103000,270014128211,1), (6350400,627183461,0), (6527975,272489990473,1), (7824600,136564937336,0), 
  (10432800,241395653711,1), (12757500,60041625086,0), (12927600,290544772961,1), (12984300,171404819336,0), (14465975,65628191098,0), (15309000,284012295086,1), 
  (15535800,101413984961,1), (19107900,238596020336,0), (20419475,130952969848,0), (20582100,80572269836,1), (20638800,255393820586,1), (24388475,174502822348,1), 
  (25515000,4048957586,0), (25741800,115412151836,0), (26762400,28623517211,1), (28066500,228019627586,0), (28293300,45421317461,1), (30618000,158028793211,1), 
  (30788100,94570436711,0), (32326475,261602527348,0), (35721000,18047124461,1), (38272500,242017794461,0), (38279975,32965801723,0), (40824000,172026960086,1), 
  (40994100,108568603586,0), (42248975,76515654223,1), (43375500,102036125711,0), (46153800,143408485586,0), (47174400,56619850961,0), (48705300,73417651211,0), 
  (50186975,163615359223,0), (51256800,3426816836,0), (53581500,116034292586,1)
])
private lemma orb9_ok : OrbitValid orb9 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (881884513125, 166723941046, [
  (177575,35742803753,1), (2558975,734717936378,1), (10213475,398761931378,1), (15309000,586668947296,0), (22963500,796641450421,1), (24501875,183190161503,1), 
  (29264675,699255913628,1), (32156375,729118669628,0), (36919175,363299908628,1), (38272500,334701943546,1), (38450075,119731805003,0), (44573675,27343903628,1), 
  (45927000,544674446671,1), (52228175,573272411753,1), (61236000,82734939796,0), (62774375,267179162753,1), (63794975,692723435753,0), (67537175,783244914878,1), 
  (68890500,292707442921,0), (71449475,356767430753,1), (75191675,447288909878,0), (76722575,203720806253,0), (79103975,20811425753,0), (82846175,111332904878,0), 
  (84199500,712652449171,1), (84377075,749649314378,0), (85737875,141195660878,1), (86758475,566739933878,1), (91854000,40740439171,1), (94412975,230783928878,1), 
  (105809675,867233916128,1), (107163000,460685445421,0), (109721975,440756432003,1), (114817500,670657948546,1), (121118675,195321906128,0), (130126500,208718441671,1), 
  (132685475,314772930128,0), (136427675,405294409253,1), (137781000,418690944796,1), (140339975,860701438253,0), (146973875,99201160253,1), (153090000,838635951046,0), 
  (155648975,188789428253,0), (160744500,166723941046,0)
])
private lemma orb10_ok : OrbitValid orb10 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1273833185625, 553218702469, [
  (7475,29782360142,0), (1020600,626009170219,0), (1360800,1074883721344,1), (2381400,1147674189094,0), (2551500,735194871844,1), (2558975,757687037642,0), 
  (3912300,1256859890719,1), (4932900,55817172844,0), (5103000,917171041219,0), (5110475,211758529517,0), (7654500,1099147210594,1), (7661975,939663207017,1), 
  (8675100,1171937678344,1), (9015300,346979043844,1), (10035900,419769511594,1), (10206000,7290194344,0), (10213475,393734698892,1), (11566800,528955213219,1), 
  (12757500,189266363719,0), (12764975,1121639376392,0), (13778100,262056831469,1), (14118300,710931382594,0), (15309000,371242533094,1), (15316475,575710868267,1), 
  (16329600,444033000844,1), (16669800,892907551969,1), (17690400,965698019719,0), (17860500,553218702469,1)
])
private lemma orb11_ok : OrbitValid orb11 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1273833185625, 572229359917, [
  (7475,1144072075481,1), (687875,428299142606,1), (1020600,972576932542,1), (1028075,707329268981,0), (2041200,99091319542,1), (2218775,1047018118481,1), 
  (2551500,936181698667,0), (2558975,52215059231,0), (3061800,499438892167,0), (3572100,62696085667,1), (3579575,889305438356,0), (4770275,1228994287856,1), 
  (5103000,26300851792,0), (5110475,234191228606,0), (6123600,426648424417,0), (7321775,137137271606,1), (7654500,390253190542,1), (7661975,416167397981,0), 
  (8164800,1227343569667,0), (8342375,974227650731,1), (8675100,790600763167,0), (9695700,1190948335792,0), (9873275,319113440981,0), (10206000,754205529292,0), 
  (10213475,598143567356,1), (10716300,317462722792,1), (10893875,1156203820106,1), (11226600,1154553101917,1), (11234075,161400760856,0), (12247200,281067488917,0), 
  (12424775,501089610356,1), (12757500,1118157868042,1), (12764975,780119736731,0), (13267800,681415061542,1), (13445375,64346803856,0), (14798700,645019827667,1), 
  (15309000,208277021167,1), (15316475,962095906106,0), (16329600,608624593792,0), (16337075,525353099606,0), (17527775,865041949106,0), (17860500,572229359917,1)
])
private lemma orb12_ok : OrbitValid orb12 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (1273833185625, 488385390323, [
  (7475,308640028339,1), (56700,638010240698,0), (423275,432653417839,0), (1443875,505443885589,1), (1595075,1129554747964,1), (1701000,1155631344698,1), 
  (1708475,5346412714,1), (2124275,129359802214,0), (2558975,490616197714,1), (2627100,627226467698,1), (2974775,614629587214,1), (3296075,826261132339,0), 
  (3402000,549044113448,1), (4252500,245750497823,0), (4259975,187322582089,1), (4328100,20639236448,1), (4845875,1172689839964,1), (5103000,1216290067823,1), 
  (5110475,672592367089,0), (6369300,311801107448,1), (6376775,8042355964,0), (6811475,369298751464,1), (7219800,8507491823,1), (7654500,306409220948,1), 
  (7711200,456034071323,1), (8070300,979047061823,0), (8247875,566102608714,1), (8561700,152740455698,1), (8580600,1051837529573,0), (8928275,190018525339,1), 
  (9355500,973655175323,1), (9362975,551274920839,0), (9412200,1123280025698,0), (9431100,748543913948,0), (9771300,372459830573,0), (10281600,445250298323,1), 
  (11479775,371994694714,0), (11907000,63774328448,1), (11963700,213399178823,1), (12330275,857264479714,1), (12757500,1034313898448,0), (12833100,809202637073,1), 
  (13502075,280332624214,0), (13615475,429957474589,0), (13683600,505909021448,0), (14352575,765602409214,1), (14458500,427726667198,0), (14465975,915227259589,0), 
  (15051875,626761331839,0), (15316475,126663858964,0), (15384600,1173154975823,0), (15732275,250677248464,0), (16159500,1094972621573,1), (16166975,611933643964,1), 
  (16235100,869861360198,1), (16582775,735947033464,0), (17085600,566567744573,1), (17433275,1221216818464,1), (17754575,159015177964,1), (17860500,488385390323,1)
])
private lemma orb13_ok : OrbitValid orb13 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (3821499556875, 2411637517433, [
  (7475,2247514561819,1), (404375,2134284945319,1), (2551500,409899654308,1), (2558975,3157395408694,1), (3742200,3552021512183,1), (4486775,2061494477569,1), 
  (5103000,2229661348058,0), (6293700,1550283649058,0), (7654500,227923484933,1), (7661975,1155657545569,0), (8391600,3810832064183,1), (10213475,2065538392444,1), 
  (10610375,1952308775944,1), (12141275,969637461319,0), (12757500,45947315558,1), (13494600,3628855894808,0), (15309000,1865709009308,1), (15316475,63800529319,0), 
  (18087300,1554327563933,1), (18597600,3446879725433,0), (19795775,3699280001944,1), (20412000,1683732839933,1), (20638800,3374089257683,1), (20816375,1770332606569,0), 
  (22347275,787661291944,1), (22970975,2793443069944,0), (23190300,1372351394558,1), (26252100,1263165692933,0), (26705700,822378971558,1), (28244075,2380963752694,0), 
  (28803600,3082927386683,0), (30795575,3290844599569,1), (31808700,640402802183,1), (32553275,605685122569,0), (33906600,2900951217308,0), (35104775,1515565969444,0), 
  (35721000,1137804331808,0), (35728475,3521347747444,1), (36458100,899213354183,0), (37656275,2425446816319,0), (38279975,609729037444,0), (39009600,2718975047933,1), 
  (40207775,3335327663194,0), (40831475,1519609884319,1), (41001575,3108868430194,1), (41228375,1406380267819,1), (43382975,2429490731194,0), (44112600,2536998878558,0), 
  (44566200,2096212157183,0), (45310775,1333589800069,0), (45927000,773851993058,1), (46104575,1107130567069,0), (46664100,535261015433,1), (47862275,2243470646944,1), 
  (48478500,2593613686808,1), (48485975,427752868069,1), (48705300,462470547683,0), (51030000,591875823683,1), (51207575,2926892260819,1), (53581500,2411637517433,1)
])
private lemma orb14_ok : OrbitValid orb14 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (11464498670625, 1583540873914, [
  (2381400,11094828659914,0), (2558975,6831499782152,1), (7654500,5950968938914,1), (10035900,3997758054289,0), (13097700,8037629014414,0), (22963500,3221326398289,0), 
  (25522475,1918143209027,1), (30115175,7814171096777,0), (38272500,491683857664,1), (39300575,8141728201652,1), (40653900,10002971643664,0), (43715700,2578343933164,0), 
  (45927000,4859111922664,0), (48308400,2905901038039,1), (48485975,8469285306527,1), (53078675,2900814523652,1), (53581500,9226539987664,1), (61236000,2129469382039,0), 
  (62264075,3228371628527,0), (66856775,9124399516277,0), (71271900,4543686562414,1), (71449475,3555928733402,0), (74333700,8583557522539,0), (76042175,9451956621152,1), 
  (85227575,9779513726027,0), (89812800,1619936107789,1), (94235400,6181472086789,1), (94412975,10107070830902,0), (99508500,1037612365789,1), (105121800,10354792237789,1), 
  (108191075,4866157152902,0), (112606200,7491700506289,0), (112783775,10762185040652,0), (117376475,5193714257777,1), (120430800,7625149697164,0), (121969175,11089742145527,0), 
  (122472000,2675397890164,1), (124853400,722187005539,1), (131154575,11417299250402,1), (132507900,5089615070539,1), (135747275,5848828467527,0), (137781000,11410254020164,1), 
  (140339975,280357684652,1), (145435500,4313183414539,1), (147816900,2359972529914,0), (151048800,2165864615914,1), (154118075,6503942677277,0), (155471400,6727400594914,1), 
  (158703300,6533292680914,0), (158710775,935471894402,1), (160744500,1583540873914,1)
])
private lemma orb15_ok : OrbitValid orb15 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (11464498670625, 5285212788287, [
  (517775,6652247288266,1), (2558975,7052594860891,0), (7491875,3243227048641,0), (8845200,4933392194162,1), (10213475,11420022925891,1), (10376100,11266162888412,1), 
  (15146375,7610655113641,0), (15826775,3922604747641,0), (22800875,513584508016,1), (22963500,8560783837037,0), (25522475,8690380385266,0), (30455375,4881012573016,1), 
  (30618000,5831141296412,0), (33517175,11213783267266,1), (39463200,5479320702287,1), (40831475,5960737844641,1), (44906400,11436007313162,1), (46444775,9927818337016,0), 
  (47117700,2749678161662,1), (48485975,10328165909641,0), (52560900,8706364772537,1), (54099275,2830747731391,0), (54772200,20035621037,0), (56140475,3231095304016,1), 
  (60215400,5976722231912,1), (61073375,10886226162391,0), (61236000,6377069804537,0), (63794975,7598523369016,1), (64135175,5754498186016,1), (68727875,3789155556766,1), 
  (68890500,3647427263912,1), (75524400,517437150662,0), (77735700,3295606669787,1), (84199500,9652640853287,0), (91691375,5426941081141,1), (91854000,6922998312662,0), 
  (94753175,295213104766,1), (99508500,4193355772037,1), (100699200,6571177718537,1), (102067475,6506666352766,1), (107163000,1463713231412,1), (109884600,10174305872162,1), 
  (114654875,7064726605516,0), (116008200,1111892637287,1), (125030975,8144451877141,0), (130126500,4739284280162,0), (131317200,7117106226662,0), (133025675,10667854759141,0), 
  (138971700,4387463686037,1), (140339975,5414809336516,0), (140502600,10720234380287,0), (145272875,1605441524266,1), (145953275,9381889828891,0), (147994475,9782237401516,1), 
  (152927375,5972869589266,1), (153090000,8014855328912,1), (154280700,10392677275412,1), (155811600,5260949299037,1), (159723900,4884865215662,1), (160744500,5285212788287,0)
])
private lemma orb16_ok : OrbitValid orb16 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (11464498670625, 9702451278314, [
  (2558975,10813231270102,0), (3912300,3066386968439,1), (11566800,8525672049689,1), (15309000,9156522770189,1), (17867975,4808017680727,0), (19221300,2520458460314,0), 
  (25522475,7537660221352,1), (30618000,8610594262064,0), (31638600,10867098762314,1), (40653900,4049058283064,0), (40831475,1532446631977,0), (45927000,8064665753939,0), 
  (48485975,4262089172602,1), (53581500,2059452164564,1), (55962900,3503129774939,1), (57493800,6887886525314,1), (63617400,8962414856189,1), (63794975,9721374253852,1), 
  (71271900,2957201266814,1), (71449475,986518123852,0), (72802800,6341958017189,1), (76545000,6972808737689,1), (85220100,3224099648564,1), (86758475,6445803205102,0), 
  (91854000,6426880229564,0), (94412975,9175445745727,0), (103420800,5250101000939,1), (108183600,8137456221689,0), (109721975,3170232156352,1), (111075300,10709386082189,0), 
  (114817500,11340236802689,1), (115838100,2132242632314,0), (117376475,5899874696977,1), (118729800,4704172492814,0), (122472000,5335023213314,0), (123492600,7591527713564,1), 
  (130126500,10794308294564,0), (132685475,11359159778227,0), (134038800,4158243984689,1), (140339975,2624303648227,1), (141693300,9617529065939,0), (145435500,10248379786439,1), 
  (155648975,8083588729477,0), (160744500,9702451278314,1)
])
private lemma orb17_ok : OrbitValid orb17 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (64965492466875, 974493625073, [
  (2558975,37772952993214,0), (2785775,36191782277089,0), (6301175,44166382410589,1), (7661975,34679358113839,1), (7888775,33098187397714,1), (10950575,44235128963464,0), 
  (14855400,32047935524573,1), (17867975,28492168355089,1), (17917200,54321818656073,1), (19958400,25860745765823,1), (20412000,41191227056948,0), (21156575,38047939204714,0), 
  (22970975,25398573475714,0), (25174800,39747549446573,0), (25515000,35004037298198,0), (30164400,13486366248323,0), (30618000,28816847539448,1), (31362575,31860749445964,1), 
  (33226200,35760249379823,0), (33403775,17630213000839,0), (35721000,22629657780698,1), (38279975,16117788837589,0), (40370400,1111986730823,1), (45473400,59890289438948,1), 
  (45586800,14998790411573,1), (45927000,10255278263198,1), (46671575,22579964807839,1), (47125175,19417623375589,0), (48485975,9930599078839,1), (50576400,53703099680198,0), 
  (51030000,4068088504448,1), (51774575,19486369928464,0), (53588975,6837004199464,1), (56133000,62846391212573,1), (56877575,16392775049089,1), (58691975,3743409320089,0), 
  (58741200,4824300586073,0), (58918775,2162238603964,1), (62434175,10136838737464,0), (63794975,649814440714,0), (65998800,55215523843448,0), (67083575,10205585290339,1), 
  (68897975,62521712028214,0), (70988400,28954340645198,0), (72186575,7111990410964,0), (76091400,22767150886448,0), (76545000,38097632177573,0), (77289575,4018395531589,1), 
  (81194400,16579961127698,0), (81307800,36653954567198,0), (81648000,31910442418823,1), (82392575,924800652214,1), (82846175,62727951686839,0), (84256200,38853844259198,0), 
  (86297400,10392771368948,1), (87949175,59634356807464,0), (91513800,24279575049698,0), (96957000,13348873142573,1), (104618975,40866547872589,1), (107163000,974493625073,1)
])
private lemma orb18_ok : OrbitValid orb18 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (194896477400625, 96773848496147, [
  (517775,68911669695871,1), (2558975,39831877829746,0), (4940375,38388200219371,1), (29257200,107704550403272,1), (30618000,3966002114897,0), (48485975,67674231744121,1), 
  (50867375,66230554133746,1), (59875200,14896704022022,0), (61236000,106054633134272,0), (63794975,141920508849121,1), (91854000,13246786753022,1), (92371775,124596377524621,1), 
  (96794375,94072908048121,1), (106142400,190819132829147,0), (107163000,161739340963022,1), (107680775,3946177228996,0), (115165175,27251258653621,0), (121111200,24177488660147,1), 
  (122989775,78192454333996,0), (125030975,49112662467871,1), (127412375,47668984857496,0), (136420200,172670042870147,0), (140339975,123358939572871,0), (151729200,126266119679522,1), 
  (152069400,51607363257272,1), (153090000,22527571391147,1), (153607775,31788531143371,0), (158030375,1265061666871,1), (167378400,5203440066647,0), (170957975,76955016382246,0), 
  (173339375,75511338771871,1), (176401175,129339889672996,0), (182347200,33458273298272,1), (182687400,153695994276647,1), (183708000,124616202410522,0), (186266975,151201293487246,1), 
  (197656200,181950827508272,1), (201575975,30551093191621,1), (203957375,29107415581246,0), (207019175,82935966482371,0), (216884975,104797370296621,1), (229635000,180300910239272,0), 
  (234575375,177599969791246,0), (237637175,36532043291746,1), (243583200,42739057936397,0), (244944000,133896987048647,1), (252768600,170813885942522,1), (258892200,191231612146397,1), 
  (260253000,87493063858022,1), (262811975,132639724210996,1), (274201200,144827688955772,1), (283386600,78006039561272,0), (290871000,189581694877397,0), (295811375,84792123409996,1), 
  (298695600,31602116370647,1), (308738975,160482078125371,0), (311120375,159038400514996,0), (314004600,180094670580647,1), (320468400,125853640362272,0), (321489000,96773848496147,1)
])
private lemma orb19_ok : OrbitValid orb19 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (194896477400625, 1, [
  (2558975,2550166231568,1), (33176975,104638797250943,0), (52228175,163829579276318,1), (63794975,11830950869693,1), (67537175,117425656085693,0), (82846175,71021732895068,1), 
  (94412975,113919581889068,0), (108701375,109588549057943,1), (109721975,67515658698443,1), (113464175,173110363914443,0), (128773175,126706440723818,0), (155648975,123200366527193,0), 
  (174700175,182391148552568,0), (183885575,193528090118318,1), (186266975,30392520145943,1), (190009175,135987225361943,0), (205318175,89583302171318,1), (214503575,100720243737068,1), 
  (215864375,174554041524818,0), (229812575,54316320546443,1), (232193975,86077227974693,0), (245121575,7912397355818,0), (247502975,39673304784068,1), (261791375,35342271952943,0), 
  (262811975,188165858994068,1), (277100375,183834826162943,1), (281863175,52460163618818,0), (292409375,137430902972318,0), (293429975,95358012612818,1), (312481175,154548794638193,0), 
  (321489000,1,1)
])
private lemma orb20_ok : OrbitValid orb20 := checkOrbit_sound (by decide +kernel)

private def orbitTable : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19, orb20]

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  valid_cons orb0_ok (valid_cons orb1_ok (valid_cons orb2_ok (valid_cons orb3_ok (valid_cons orb4_ok (valid_cons orb5_ok (valid_cons orb6_ok (valid_cons orb7_ok (valid_cons orb8_ok (valid_cons orb9_ok (valid_cons orb10_ok (valid_cons orb11_ok (valid_cons orb12_ok (valid_cons orb13_ok (valid_cons orb14_ok (valid_cons orb15_ok (valid_cons orb16_ok (valid_cons orb17_ok (valid_cons orb18_ok (valid_cons orb19_ok (valid_cons orb20_ok (fun _ h => nomatch h)))))))))))))))))))))

private def list21 : List ℕ := [789, 10239, 19689, 20844, 29139, 39744, 48039, 56754, 57489, 58644, 66204, 66624, 75654, 76389, 85524, 86994, 96444, 115344, 124794, 132774, 133089, 134244, 153144, 162594, 170154, 170889, 180024, 180339, 189474, 189789]
private def list22 : List ℕ := [1944, 11394, 28404, 28824, 37854, 38274, 38589, 47304, 47724, 76074, 105894, 113454, 132354, 141804, 142224, 151254, 161439, 172044, 179604, 181494, 190944, 198924, 200394, 209844, 226854, 227274, 228744, 236304, 237039, 246174, 247644, 255624, 265389, 274524, 283554, 284289, 293739, 302454, 311904, 312324, 321354, 340254, 342144, 349704, 350124, 359574, 359889, 369024, 379944, 406404, 406824, 415854, 425724, 435174, 435489, 446094, 454074, 472974, 482739, 491874, 492189, 501324, 501639, 502794, 510354, 510774, 519804, 529254, 540594, 548574, 548889, 557604, 558024, 558339, 567474, 568944, 576504, 578394, 585954, 604854, 606744, 614304, 614724, 623754, 624174, 652524, 680454, 681189, 689904, 690324, 709224, 727704, 737154, 737574, 739044, 746604, 767394, 784404, 786294, 803304, 822624, 824094, 831654, 832074, 832389, 841104, 850974, 878904, 898539, 907989, 916704, 917124, 926154, 936024, 937494, 954924, 955239, 965844, 975294, 992724, 994194, 1003644, 1011204, 1020654, 1022544, 1030104, 1030839, 1041444, 1049424, 1059189, 1060344, 1069794, 1096989, 1098144, 1115574, 1134789, 1135944, 1143924, 1144239, 1152954, 1153689, 1164294, 1171854, 1183194, 1190754, 1191174, 1200204, 1202094, 1209654, 1219104, 1220994, 1228554, 1228974, 1238004, 1239894, 1257639, 1258794, 1266774, 1275804, 1285254, 1285674, 1285989, 1295124, 1295439, 1304154, 1304889, 1313604, 1323054, 1332504, 1332924, 1334394, 1351404, 1361274, 1370304, 1372194, 1379754, 1398654, 1399074, 1417554, 1417974, 1427424, 1427739, 1436454, 1457244, 1466694, 1474254, 1474989, 1484439, 1493154, 1493889, 1495044, 1502604, 1503339, 1521504, 1530954, 1531374, 1550274, 1568754, 1570644, 1580094, 1587654, 1588074, 1589544, 1597104, 1598994, 1606974, 1626189, 1634904, 1635324, 1644774, 1655694, 1673439, 1691604, 1692024, 1692339, 1701789, 1710504, 1710924, 1719954, 1729824, 1730139, 1738854, 1739274, 1748304, 1748724, 1758174, 1759644, 1769094, 1786524, 1795974, 1797444, 1805004, 1805424, 1814454, 1814874, 1816344, 1833774, 1835244, 1843224, 1854144, 1863594, 1871889, 1880604, 1881024, 1890789, 1891944, 1900239, 1909374, 1928274, 1929744, 1946754, 1947174, 1947489, 1956624, 1975104, 1984554, 1984974, 1994424, 2012904, 2022354, 2022774, 2023089, 2033694, 2041674, 2070339, 2079054, 2079474, 2097954, 2098374, 2107824, 2108139, 2116854, 2126304, 2127039, 2128194, 2135754, 2136174, 2136489, 2145204, 2164104, 2173554, 2175444]
private def list23 : List ℕ := [474, 9504, 18954, 49194, 85839, 94554, 94974, 104004, 104739, 113874, 122904, 123639, 143694, 151674, 151989, 161124, 198504, 207954, 208374, 217404, 217824, 236724, 275994, 293424, 303189, 304344, 312639, 321774, 322089, 330804, 340674, 350439, 387504, 398844, 408294, 416274, 434754, 444624, 464994, 474444, 491454, 500904, 520224, 520539, 539439, 548154, 587844, 595824, 597294, 625644, 643074, 671424, 699354, 699774, 700089, 708804, 718254, 737889, 747024, 756054, 765924, 774954, 776844, 795744, 803724, 812754, 822204, 842994, 860739, 869874, 897804, 898224, 907254, 917439, 945054, 945474, 945789, 954504, 973404, 982854, 984744, 1001754, 1002174, 1030524, 1039974, 1068324, 1077354, 1078089, 1087224, 1087539, 1096674, 1105704, 1106124, 1115154, 1124604, 1134474, 1143504, 1173744, 1181304, 1192644, 1210074, 1229289, 1238424, 1247874, 1296594, 1304574, 1314024, 1314339, 1341954, 1342374, 1342689, 1351824, 1389624, 1400544, 1408524, 1419444, 1427004, 1446324, 1456089, 1483704, 1484124, 1503024, 1512054, 1512474, 1532844, 1540404, 1541139, 1559724, 1561194, 1606554, 1617894, 1654539, 1663674, 1682574, 1693494, 1711239, 1729404, 1731294, 1739589, 1749039, 1776654, 1778544, 1787994, 1795554, 1824324, 1824639, 1871154, 1881339, 1890054, 1890474, 1908954, 1927854, 1937304, 1937724, 1958094, 1965654, 1976994, 1986444, 1994004, 2003454, 2013324, 2032224, 2051439, 2052594, 2079789, 2088504, 2089239, 2090394, 2145939, 2155074, 2165994]
private def listRem : List ℕ := [54, 9924, 19374, 30294, 57174, 66939, 68094, 77544, 85104, 95289, 104424, 114189, 123324, 142539, 160704, 170574, 189054, 245754, 266544, 293004, 302874, 340989, 359154, 370494, 378054, 389394, 396954, 397374, 425304, 427194, 444204, 463839, 482004, 511089, 538704, 539124, 595404, 605274, 633204, 633624, 633939, 642654, 644544, 662289, 663444, 672894, 690639, 701244, 709539, 718674, 718989, 747339, 756474, 756789, 793854, 794274, 805194, 813174, 841524, 861894, 871344, 879639, 888354, 888774, 889089, 899694, 907674, 935604, 936339, 964374, 992304, 1011624, 1021074, 1039554, 1086804, 1096254, 1106439, 1115889, 1134054, 1153374, 1162824, 1200624, 1219524, 1268244, 1276539, 1294704, 1333239, 1352139, 1362744, 1381644, 1389204, 1391094, 1408104, 1436874, 1438344, 1465224, 1493574, 1512789, 1531689, 1540824, 1549854, 1550589, 1578204, 1597524, 1616004, 1616424, 1625454, 1625874, 1636794, 1665144, 1672704, 1682154, 1682889, 1701054, 1701474, 1767204, 1786104, 1823904, 1833354, 1852989, 1862124, 1899504, 1899924, 1909689, 1918404, 1928589, 1938039, 1967544, 1995894, 2003874, 2014794, 2031804, 2060574, 2062044, 2069604, 2088924, 2098689, 2107404, 2126724, 2145624, 2156544]

private lemma col21_ok : checkRows21 orbitTable list21 [
  [(0,0,0),(0,0,1),(1,0,1),(3,0,1),(2,0,1),(11,0,6),(12,0,8),(15,0,2),(16,0,2),(4,0,6),(5,0,7),(8,0,1),(9,0,2),(10,0,2),(17,0,1),(13,0,9),(6,0,8),(14,0,4),(18,0,1),(19,0,2),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,1),(2,8,5),(11,23,20),(12,7,1),(15,18,28),(16,13,28),(4,4,58),(5,2,55),(8,10,37),(9,30,15),(10,13,23),(17,4,13),(13,53,44),(6,11,2),(14,3,38),(18,15,36),(19,5,10),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,1),(2,2,9),(11,19,10),(12,13,38),(15,37,7),(16,27,45),(4,8,47),(5,4,38),(8,22,32),(9,22,29),(10,29,43),(17,8,26),(13,47,22),(6,23,29),(14,7,18),(18,31,4),(19,9,20),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(11,7,1),(12,39,31),(15,11,31),(16,57,26),(4,53,40),(5,19,9),(8,30,3),(9,34,5),(10,4,24),(17,30,5),(13,55,40),(7,0,2),(14,11,25),(18,55,27),(19,22,39),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(11,16,24),(12,17,33),(15,6,34),(16,36,11),(4,16,37),(5,6,24),(8,0,27),(9,12,2),(10,39,20),(17,12,40),(13,41,1),(6,3,21),(14,9,56),(18,47,40),(19,11,36),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,1),(2,0,1),(11,26,6),(12,10,16),(15,1,39),(16,23,9),(4,3,14),(5,25,39),(8,18,35),(9,17,32),(10,32,21),(17,41,29),(13,42,56),(7,22,16),(14,16,36),(18,16,32),(19,37,3),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(11,9,1),(12,32,18),(15,44,43),(16,56,54),(4,30,9),(5,12,58),(8,22,20),(9,33,29),(10,19,17),(17,22,20),(13,31,15),(6,28,10),(14,15,10),(18,11,43),(19,26,56),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,1),(2,6,11),(11,8,17),(12,19,35),(15,32,41),(16,42,48),(4,11,33),(5,29,50),(8,18,36),(9,14,32),(10,15,26),(17,10,18),(13,35,49),(7,12,4),(14,19,46),(18,19,2),(19,47,17),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,1),(2,6,11),(11,5,17),(12,37,14),(15,13,22),(16,10,20),(4,36,1),(5,17,41),(8,0,17),(9,24,2),(10,34,40),(17,25,33),(13,24,50),(6,6,4),(14,17,44),(18,26,8),(19,35,6),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,1),(2,2,9),(11,18,10),(12,21,6),(15,38,47),(16,44,52),(4,13,54),(5,30,11),(8,6,25),(9,36,18),(10,10,18),(17,3,11),(13,34,11),(7,14,9),(14,20,54),(18,49,35),(19,48,21),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,1),(2,0,1),(11,4,6),(12,26,27),(15,5,20),(16,51,14),(4,19,23),(5,33,34),(8,30,31),(9,4,5),(10,32,1),(17,15,29),(13,26,27),(7,25,26),(14,23,24),(18,37,38),(19,52,32),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(11,21,24),(12,36,40),(15,49,16),(16,59,22),(4,41,45),(5,10,14),(8,19,21),(9,9,11),(10,39,8),(17,23,40),(13,39,43),(6,31,24),(14,29,30),(18,50,53),(19,14,1),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,1),(2,8,5),(11,27,20),(12,34,20),(15,23,50),(16,6,37),(4,28,7),(5,36,20),(8,6,26),(9,35,18),(10,42,22),(17,19,43),(13,20,4),(7,8,20),(14,27,2),(18,54,5),(19,58,44),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,1),(2,8,5),(11,23,20),(12,7,1),(15,3,28),(16,34,5),(4,46,38),(5,21,13),(8,22,9),(9,3,29),(10,13,37),(17,35,13),(13,14,7),(6,1,25),(14,22,1),(18,58,13),(19,46,30),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(11,13,1),(12,5,29),(15,35,24),(16,25,8),(4,52,25),(5,16,44),(8,7,14),(9,31,37),(10,19,6),(17,32,20),(13,28,59),(6,22,12),(14,33,45),(18,14,56),(19,29,19),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(11,7,1),(12,39,31),(15,45,31),(16,19,3),(4,34,18),(5,40,26),(8,6,16),(9,7,18),(10,4,38),(17,16,5),(13,16,3),(7,17,18),(14,28,43),(18,30,6),(19,4,57),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,1),(2,6,11),(11,3,17),(12,3,23),(15,14,10),(16,33,30),(4,39,5),(5,43,15),(8,18,13),(9,38,32),(10,15,14),(17,21,18),(13,10,37),(7,3,13),(14,31,21),(18,46,42),(19,8,7),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,1),(2,8,5),(11,22,20),(12,15,12),(15,4,19),(16,49,12),(4,51,44),(5,49,45),(8,6,5),(9,20,18),(10,42,12),(17,27,43),(13,57,52),(7,23,5),(14,35,34),(18,10,45),(19,18,31),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,1),(2,2,9),(11,18,10),(12,21,6),(15,21,47),(16,4,35),(4,57,35),(5,53,28),(8,18,2),(9,10,32),(10,10,35),(17,34,11),(13,51,30),(7,7,27),(14,39,14),(18,24,12),(19,24,43),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(11,21,24),(12,36,40),(15,30,16),(16,21,1),(4,20,27),(5,27,31),(8,33,34),(9,25,26),(10,39,27),(17,9,40),(13,2,5),(6,19,13),(14,49,52),(18,25,28),(19,59,16),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,1),(2,0,1),(11,0,6),(12,0,8),(15,17,2),(16,41,24),(4,21,31),(5,37,47),(8,22,24),(9,27,29),(10,0,33),(17,14,1),(13,38,48),(6,9,18),(14,37,41),(18,21,22),(19,15,41),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(11,14,24),(12,28,41),(15,40,25),(16,15,55),(4,2,24),(5,56,18),(8,30,38),(9,1,5),(10,25,9),(17,39,24),(13,45,8),(7,15,21),(14,42,50),(18,44,48),(19,33,54),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(11,7,1),(12,39,31),(15,27,31),(16,39,43),(4,10,59),(5,1,48),(8,18,28),(9,23,32),(10,4,7),(17,2,5),(13,36,21),(7,10,11),(14,48,6),(18,7,52),(19,45,13),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,1),(2,6,11),(11,3,17),(12,3,23),(15,48,10),(16,47,7),(4,17,48),(5,3,32),(8,30,23),(9,13,5),(10,15,31),(17,6,18),(13,29,58),(7,19,6),(14,53,40),(18,23,18),(19,51,28),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,1),(2,4,3),(11,15,12),(12,9,2),(15,12,33),(16,58,29),(4,26,12),(5,5,59),(8,18,29),(9,21,32),(10,36,11),(17,17,38),(13,23,17),(7,1,24),(14,57,13),(18,9,20),(19,55,40),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,1),(2,4,3),(11,11,12),(12,24,25),(15,42,15),(16,31,50),(4,42,43),(5,51,52),(8,0,11),(9,28,2),(10,5,30),(17,31,7),(13,18,19),(6,26,27),(14,51,12),(18,17,29),(19,42,23),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,1),(2,8,5),(11,2,20),(12,22,11),(15,26,8),(16,17,53),(4,49,29),(5,42,23),(8,19,15),(9,16,11),(10,13,41),(17,28,13),(13,33,12),(6,16,14),(14,5,59),(18,41,3),(19,25,12),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(11,9,1),(12,32,18),(15,9,43),(16,38,16),(4,50,32),(5,54,35),(8,10,8),(9,19,15),(10,19,3),(17,37,20),(13,13,54),(6,5,20),(14,55,47),(18,34,59),(19,49,38),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,1),(2,2,9),(11,25,10),(12,30,4),(15,46,36),(16,32,18),(4,55,15),(5,46,8),(8,33,12),(9,6,26),(10,29,16),(17,36,26),(13,25,46),(6,30,7),(14,8,32),(18,57,39),(19,34,27),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,1),(2,6,11),(11,5,17),(12,37,14),(15,29,22),(16,46,40),(4,56,22),(5,57,22),(8,22,4),(9,8,29),(10,34,28),(17,42,33),(13,6,32),(6,17,15),(14,58,26),(18,51,33),(19,53,50),(20,0,29),(0,0,0)]
] = true := by decide +kernel

private lemma column21 : ∀ r ∈ list21,
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 :=
  checkRows21_sound orbitTable_ok col21_ok

private lemma route (q : ℕ) (hq : q % 9450 ∈ ([54, 474, 789, 1944] : List ℕ)) :
    q % 198450 ∈ list21 ∨ q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([54, 474, 789, 1944] : List ℕ), ∀ j : Fin 231,
      (r0 + 9450 * j.val) % 198450 ∈ list21 ∨ r0 + 9450 * j.val ∈ list22 ∨
      r0 + 9450 * j.val ∈ list23 ∨ r0 + 9450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 9450) hq ⟨(q / 9450) % 231, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 9450 + 9450 * (q / 9450 % 231) = q % 2182950 := by omega
  have h2 : (q % 9450 + 9450 * (q / 9450 % 231)) % 198450 = q % 198450 := by omega
  rwa [h2, h1] at h

private lemma split22 (r : ℕ) (h : r ∈ list22) : r ∈ ([1944, 11394, 28404, 28824, 37854, 38274, 38589, 47304, 47724, 76074, 105894, 113454, 132354, 141804, 142224, 151254, 161439, 172044, 179604, 181494, 190944, 198924, 200394, 209844, 226854, 227274, 228744, 236304, 237039, 246174, 247644, 255624, 265389, 274524, 283554, 284289, 293739, 302454, 311904, 312324, 321354, 340254, 342144, 349704, 350124, 359574, 359889, 369024, 379944, 406404, 406824, 415854, 425724, 435174, 435489, 446094, 454074, 472974, 482739, 491874, 492189, 501324, 501639, 502794, 510354, 510774, 519804, 529254, 540594, 548574, 548889, 557604, 558024, 558339, 567474, 568944, 576504, 578394, 585954, 604854, 606744, 614304, 614724, 623754, 624174, 652524, 680454, 681189, 689904, 690324, 709224, 727704, 737154, 737574, 739044, 746604, 767394, 784404, 786294, 803304, 822624, 824094, 831654, 832074, 832389, 841104, 850974, 878904, 898539, 907989, 916704, 917124, 926154, 936024, 937494, 954924, 955239, 965844, 975294, 992724, 994194, 1003644, 1011204, 1020654, 1022544, 1030104, 1030839, 1041444, 1049424, 1059189, 1060344, 1069794, 1096989, 1098144, 1115574, 1134789, 1135944, 1143924, 1144239, 1152954, 1153689] : List ℕ) ∨ r ∈ ([1164294, 1171854, 1183194, 1190754, 1191174, 1200204, 1202094, 1209654, 1219104, 1220994, 1228554, 1228974, 1238004, 1239894, 1257639, 1258794, 1266774, 1275804, 1285254, 1285674, 1285989, 1295124, 1295439, 1304154, 1304889, 1313604, 1323054, 1332504, 1332924, 1334394, 1351404, 1361274, 1370304, 1372194, 1379754, 1398654, 1399074, 1417554, 1417974, 1427424, 1427739, 1436454, 1457244, 1466694, 1474254, 1474989, 1484439, 1493154, 1493889, 1495044, 1502604, 1503339, 1521504, 1530954, 1531374, 1550274, 1568754, 1570644, 1580094, 1587654, 1588074, 1589544, 1597104, 1598994, 1606974, 1626189, 1634904, 1635324, 1644774, 1655694, 1673439, 1691604, 1692024, 1692339, 1701789, 1710504, 1710924, 1719954, 1729824, 1730139, 1738854, 1739274, 1748304, 1748724, 1758174, 1759644, 1769094, 1786524, 1795974, 1797444, 1805004, 1805424, 1814454, 1814874, 1816344, 1833774, 1835244, 1843224, 1854144, 1863594, 1871889, 1880604, 1881024, 1890789, 1891944, 1900239, 1909374, 1928274, 1929744, 1946754, 1947174, 1947489, 1956624, 1975104, 1984554, 1984974, 1994424, 2012904, 2022354, 2022774, 2023089, 2033694, 2041674, 2070339, 2079054, 2079474, 2097954, 2098374, 2107824, 2108139, 2116854, 2126304, 2127039, 2128194, 2135754, 2136174, 2136489, 2145204, 2164104, 2173554, 2175444] : List ℕ) := by
  have h0 : list22 = ([1944, 11394, 28404, 28824, 37854, 38274, 38589, 47304, 47724, 76074, 105894, 113454, 132354, 141804, 142224, 151254, 161439, 172044, 179604, 181494, 190944, 198924, 200394, 209844, 226854, 227274, 228744, 236304, 237039, 246174, 247644, 255624, 265389, 274524, 283554, 284289, 293739, 302454, 311904, 312324, 321354, 340254, 342144, 349704, 350124, 359574, 359889, 369024, 379944, 406404, 406824, 415854, 425724, 435174, 435489, 446094, 454074, 472974, 482739, 491874, 492189, 501324, 501639, 502794, 510354, 510774, 519804, 529254, 540594, 548574, 548889, 557604, 558024, 558339, 567474, 568944, 576504, 578394, 585954, 604854, 606744, 614304, 614724, 623754, 624174, 652524, 680454, 681189, 689904, 690324, 709224, 727704, 737154, 737574, 739044, 746604, 767394, 784404, 786294, 803304, 822624, 824094, 831654, 832074, 832389, 841104, 850974, 878904, 898539, 907989, 916704, 917124, 926154, 936024, 937494, 954924, 955239, 965844, 975294, 992724, 994194, 1003644, 1011204, 1020654, 1022544, 1030104, 1030839, 1041444, 1049424, 1059189, 1060344, 1069794, 1096989, 1098144, 1115574, 1134789, 1135944, 1143924, 1144239, 1152954, 1153689] : List ℕ) ++ ([1164294, 1171854, 1183194, 1190754, 1191174, 1200204, 1202094, 1209654, 1219104, 1220994, 1228554, 1228974, 1238004, 1239894, 1257639, 1258794, 1266774, 1275804, 1285254, 1285674, 1285989, 1295124, 1295439, 1304154, 1304889, 1313604, 1323054, 1332504, 1332924, 1334394, 1351404, 1361274, 1370304, 1372194, 1379754, 1398654, 1399074, 1417554, 1417974, 1427424, 1427739, 1436454, 1457244, 1466694, 1474254, 1474989, 1484439, 1493154, 1493889, 1495044, 1502604, 1503339, 1521504, 1530954, 1531374, 1550274, 1568754, 1570644, 1580094, 1587654, 1588074, 1589544, 1597104, 1598994, 1606974, 1626189, 1634904, 1635324, 1644774, 1655694, 1673439, 1691604, 1692024, 1692339, 1701789, 1710504, 1710924, 1719954, 1729824, 1730139, 1738854, 1739274, 1748304, 1748724, 1758174, 1759644, 1769094, 1786524, 1795974, 1797444, 1805004, 1805424, 1814454, 1814874, 1816344, 1833774, 1835244, 1843224, 1854144, 1863594, 1871889, 1880604, 1881024, 1890789, 1891944, 1900239, 1909374, 1928274, 1929744, 1946754, 1947174, 1947489, 1956624, 1975104, 1984554, 1984974, 1994424, 2012904, 2022354, 2022774, 2023089, 2033694, 2041674, 2070339, 2079054, 2079474, 2097954, 2098374, 2107824, 2108139, 2116854, 2126304, 2127039, 2128194, 2135754, 2136174, 2136489, 2145204, 2164104, 2173554, 2175444] : List ℕ) := rfl
  rw [h0, List.mem_append] at h; exact h

def H1 : Prop :=
  ∀ r ∈ ([1944, 11394, 28404, 28824, 37854, 38274, 38589, 47304, 47724, 76074, 105894, 113454, 132354, 141804, 142224, 151254, 161439, 172044, 179604, 181494, 190944, 198924, 200394, 209844, 226854, 227274, 228744, 236304, 237039, 246174, 247644, 255624, 265389, 274524, 283554, 284289, 293739, 302454, 311904, 312324, 321354, 340254, 342144, 349704, 350124, 359574, 359889, 369024, 379944, 406404, 406824, 415854, 425724, 435174, 435489, 446094, 454074, 472974, 482739, 491874, 492189, 501324, 501639, 502794, 510354, 510774, 519804, 529254, 540594, 548574, 548889, 557604, 558024, 558339, 567474, 568944, 576504, 578394, 585954, 604854, 606744, 614304, 614724, 623754, 624174, 652524, 680454, 681189, 689904, 690324, 709224, 727704, 737154, 737574, 739044, 746604, 767394, 784404, 786294, 803304, 822624, 824094, 831654, 832074, 832389, 841104, 850974, 878904, 898539, 907989, 916704, 917124, 926154, 936024, 937494, 954924, 955239, 965844, 975294, 992724, 994194, 1003644, 1011204, 1020654, 1022544, 1030104, 1030839, 1041444, 1049424, 1059189, 1060344, 1069794, 1096989, 1098144, 1115574, 1134789, 1135944, 1143924, 1144239, 1152954, 1153689] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

def H2 : Prop :=
  ∀ r ∈ ([1164294, 1171854, 1183194, 1190754, 1191174, 1200204, 1202094, 1209654, 1219104, 1220994, 1228554, 1228974, 1238004, 1239894, 1257639, 1258794, 1266774, 1275804, 1285254, 1285674, 1285989, 1295124, 1295439, 1304154, 1304889, 1313604, 1323054, 1332504, 1332924, 1334394, 1351404, 1361274, 1370304, 1372194, 1379754, 1398654, 1399074, 1417554, 1417974, 1427424, 1427739, 1436454, 1457244, 1466694, 1474254, 1474989, 1484439, 1493154, 1493889, 1495044, 1502604, 1503339, 1521504, 1530954, 1531374, 1550274, 1568754, 1570644, 1580094, 1587654, 1588074, 1589544, 1597104, 1598994, 1606974, 1626189, 1634904, 1635324, 1644774, 1655694, 1673439, 1691604, 1692024, 1692339, 1701789, 1710504, 1710924, 1719954, 1729824, 1730139, 1738854, 1739274, 1748304, 1748724, 1758174, 1759644, 1769094, 1786524, 1795974, 1797444, 1805004, 1805424, 1814454, 1814874, 1816344, 1833774, 1835244, 1843224, 1854144, 1863594, 1871889, 1880604, 1881024, 1890789, 1891944, 1900239, 1909374, 1928274, 1929744, 1946754, 1947174, 1947489, 1956624, 1975104, 1984554, 1984974, 1994424, 2012904, 2022354, 2022774, 2023089, 2033694, 2041674, 2070339, 2079054, 2079474, 2097954, 2098374, 2107824, 2108139, 2116854, 2126304, 2127039, 2128194, 2135754, 2136174, 2136489, 2145204, 2164104, 2173554, 2175444] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

def H3 : Prop :=
  ∀ r ∈ ([474, 9504, 18954, 49194, 85839, 94554, 94974, 104004, 104739, 113874, 122904, 123639, 143694, 151674, 151989, 161124, 198504, 207954, 208374, 217404, 217824, 236724, 275994, 293424, 303189, 304344, 312639, 321774, 322089, 330804, 340674, 350439, 387504, 398844, 408294, 416274, 434754, 444624, 464994, 474444, 491454, 500904, 520224, 520539, 539439, 548154, 587844, 595824, 597294, 625644, 643074, 671424, 699354, 699774, 700089, 708804, 718254, 737889, 747024, 756054, 765924, 774954, 776844, 795744, 803724, 812754, 822204, 842994, 860739, 869874, 897804, 898224, 907254, 917439, 945054, 945474, 945789, 954504, 973404, 982854, 984744, 1001754, 1002174, 1030524, 1039974, 1068324, 1077354, 1078089, 1087224, 1087539, 1096674, 1105704, 1106124, 1115154, 1124604, 1134474, 1143504, 1173744, 1181304, 1192644, 1210074, 1229289, 1238424, 1247874, 1296594, 1304574, 1314024, 1314339, 1341954, 1342374, 1342689, 1351824, 1389624, 1400544, 1408524, 1419444, 1427004, 1446324, 1456089, 1483704, 1484124, 1503024, 1512054, 1512474, 1532844, 1540404, 1541139, 1559724, 1561194, 1606554, 1617894, 1654539, 1663674, 1682574, 1693494, 1711239, 1729404, 1731294, 1739589, 1749039, 1776654, 1778544, 1787994, 1795554, 1824324, 1824639, 1871154, 1881339, 1890054, 1890474, 1908954, 1927854, 1937304, 1937724, 1958094, 1965654, 1976994, 1986444, 1994004, 2003454, 2013324, 2032224, 2051439, 2052594, 2079789, 2088504, 2089239, 2090394, 2145939, 2155074, 2165994] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

def H4 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([54, 9924, 19374, 30294, 57174, 66939, 68094, 77544, 85104, 95289, 104424, 114189, 123324, 142539, 160704, 170574, 189054, 245754, 266544, 293004, 302874, 340989, 359154, 370494, 378054, 389394, 396954, 397374, 425304, 427194, 444204, 463839, 482004, 511089, 538704, 539124, 595404, 605274, 633204, 633624, 633939, 642654, 644544, 662289, 663444, 672894, 690639, 701244, 709539, 718674, 718989, 747339, 756474, 756789, 793854, 794274, 805194, 813174, 841524, 861894, 871344, 879639, 888354, 888774, 889089, 899694, 907674, 935604, 936339, 964374, 992304, 1011624, 1021074, 1039554, 1086804, 1096254, 1106439, 1115889, 1134054, 1153374, 1162824, 1200624, 1219524, 1268244, 1276539, 1294704, 1333239, 1352139, 1362744, 1381644, 1389204, 1391094, 1408104, 1436874, 1438344, 1465224, 1493574, 1512789, 1531689, 1540824, 1549854, 1550589, 1578204, 1597524, 1616004, 1616424, 1625454, 1625874, 1636794, 1665144, 1672704, 1682154, 1682889, 1701054, 1701474, 1767204, 1786104, 1823904, 1833354, 1852989, 1862124, 1899504, 1899924, 1909689, 1918404, 1928589, 1938039, 1967544, 1995894, 2003874, 2014794, 2031804, 2060574, 2062044, 2069604, 2088924, 2098689, 2107404, 2126724, 2145624, 2156544] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2705)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2705)).choose k) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h22a h22b h23 hrem q hq
  have hq' : q % 9450 ∈ ([54, 474, 789, 1944] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 2705) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h
  · exact witness _ 21 (by decide) (by omega) (lift21 q (column21 _ h))
  · rcases split22 _ h with ha | hb
    · exact witness _ 22 (by decide) (by omega) (lift22 q (h22a _ ha))
    · exact witness _ 22 (by decide) (by omega) (lift22 q (h22b _ hb))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
