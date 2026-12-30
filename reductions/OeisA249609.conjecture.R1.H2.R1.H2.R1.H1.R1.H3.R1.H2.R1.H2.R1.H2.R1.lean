import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- Column-21 shared-orbit binary long-division proof and column-22/23 reduction
   for OeisA249609 progression 3240*q + 2705 on 4 classes mod 9450.
   Unconditionally proves 38/84 mod-198450 lifts via column 21 inline, and reduces the rest to
   H1 (259 finite column-22 checks), H2 (119 finite column-23 checks), and H3 (128 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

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
private def orb2 : Orbit := (10693908225, 9028330249, [
  (1175,5160575207,1), (2520,4445226724,0), (3695,8215977557,0), (5040,10556031424,0), (6215,577471682,0), (7560,5972927899,1), 
  (8735,3632874032,1), (10080,1389824374,0), (11255,6688276382,1), (12600,7500629074,0), (13775,9743678732,0), (15120,2917525549,1), 
  (16295,2105172857,0), (17640,9028330249,0)
])
private lemma orb2_ok : OrbitValid orb2 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (19249034805, 17068017949, [
  (22680,8818431604,0), (45360,568845259,0), (68040,11568293719,1), (90720,3318707374,0), (113400,14318155834,0), (132215,17767707767,0), 
  (136080,6068569489,1), (158760,17068017949,0)
])
private lemma orb3_ok : OrbitValid orb3 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (97987168125, 96975509921, [
  (177575,77845827253,0), (378000,8838903671,1), (555575,1115134753,1), (850500,45648898046,1), (1152900,33931913921,1), (1190700,44715686921,0), 
  (1228500,55499459921,0), (1538375,75979405003,0), (1701000,92309454296,0), (1878575,26519215378,0), (2256575,47775691003,0), (2729075,49849493503,0), 
  (2891700,40049631296,0), (3107075,71105969128,0), (3239375,24652793128,0), (3371675,76186785253,1), (3742200,86710187546,0), (3780000,97493960546,1), 
  (4252500,36316786796,1), (4430075,96510049753,0), (4592700,35383575671,0), (4630500,46167348671,1), (4808075,19779357253,1), (5405400,71260358921,0), 
  (5790875,94643627503,0), (5923175,48190451503,1), (5953500,31650731171,0), (6131075,45183437878,0), (6641375,19986737503,1), (6773675,71520729628,0), 
  (6804000,78311287421,1), (7144200,77378076296,1), (7359575,89770191628,1), (7654500,26984675546,1), (7832075,91843994128,1), (7994700,26051464421,0), 
  (8032500,36835237421,0), (8505000,73645231796,0), (8682575,17187104128,1), (8845200,72712020671,0), (8883000,83495793671,0), (9060575,38443579753,1), 
  (9192875,89977571878,1), (9657900,10601635796,1), (9911075,61773857878,1), (10043375,15320681878,0), (10383575,63847660378,0), (10546200,68045965046,0), 
  (10893875,38650960003,1), (11026175,90184952128,1), (11234075,87177938503,0), (11358900,5935580171,0), (11434500,27503126171,0), (11612075,10447246003,0), 
  (12285000,74163682421,0), (12462575,33777524128,1), (12594875,85311516253,1), (12727175,38858340253,1), (13059900,1269524546,0), (13608000,59647064921,1), 
  (13948200,58713853796,1), (13986000,69497626796,1), (14458500,8320453046,0), (14836500,18171014921,1), (15278675,10862006503,1), (15611400,43264025171,1), 
  (15864575,29111468503,0), (16337075,31185271003,1), (16461900,89924581421,1), (16537500,13504959296,1), (16847375,5988570628,0), (17350200,49381742546,1), 
  (17565575,75772024753,1), (17697875,29318848753,1), (17830175,80852840878,1), (17860500,96975509921,1)
])
private lemma orb4_ok : OrbitValid orb4 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (97987168125, 97432090328, [
  (177575,96442130179,0), (517775,69379007554,0), (650075,31635802054,0), (850500,60103645328,0), (1323000,61140546578,1), (1368275,50714785054,0), 
  (1568700,65599221953,0), (1871100,93699245828,0), (1878575,59113685179,0), (2729075,40449462679,1), (2936975,51129545554,1), (3024000,84470824703,1), 
  (3201575,73630302679,0), (3402000,46105478453,0), (3572100,19042355828,1), (3579575,21785240179,0), (3787475,32465323054,0), (4252500,8777033453,1), 
  (4422600,79701078953,0), (4637975,13801100554,0), (4725000,9813934703,0), (4770275,74045063179,1), (4902575,36301857679,0), (5273100,42372633953,0), 
  (5753075,17637635179,0), (5821200,74931333203,0), (6338975,74459823679,1), (6426000,33144212828,1), (6471275,36716618179,1), (6603575,96960580804,1), 
  (6671700,37602888203,1), (6804000,92766034703,1), (6974100,65702912078,1), (7276500,93802935953,1), (7454075,78296358304,0), (7522200,274443203,0), 
  (8127000,56474490953,0), (8304575,59632135804,1), (8675100,89033190203,1), (8682575,7787073304,1), (9022775,78711118804,0), (9223200,23604721328,0), 
  (9355500,78767867828,1), (9525600,51704745203,1), (9533075,87110018929,0), (9828000,79804769078,1), (9873275,60046896304,1), (10376100,14376300203,1), 
  (10383575,68445796429,0), (10723775,41382673804,0), (11056500,4110977828,1), (11226600,75035023328,1), (11907000,64769700953,1), (12292475,41797434304,0), 
  (12379500,65806602203,1), (12625200,70265277578,1), (12757500,27441255953,1), (12927600,378133328,1), (13407575,45633968929,0), (13785575,91776074554,0), 
  (14080500,89136880328,0), (14843975,83791934929,0), (14931000,51808435328,0), (14976275,46048729429,1), (15108575,8305523929,1), (15486575,54447629554,0), 
  (15826775,27384506929,1), (15959075,87628469554,1), (16159500,74101812203,1), (16337075,35783407054,0), (16544975,46463489929,0), (16809575,68964247054,0), 
  (17482500,37810268453,0), (17527775,88043230054,1), (17728200,42268943828,0), (17860500,97432090328,0)
])
private lemma orb5_ok : OrbitValid orb5 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (141537020625, 33317924351, [
  (26375,130518764368,0), (56700,69713158226,1), (94500,141155654351,0), (177575,131866735993,0), (245700,2314576976,0), (309875,9201318118,0), 
  (366575,98167445368,0), (378000,40057782476,1), (404375,63120183118,0), (472500,6358491851,1), (498875,117039048118,1), (529200,42753725726,1), 
  (555575,64468154743,0), (650075,118387019743,1), (661500,80496931226,1), (687875,83339757493,0), (718200,116892165101,1), (756000,46797640601,1), 
  (839075,84687729118,0), (933575,138606594118,0), (1039500,87236789351,1), (1160375,69860041243,1), (1190700,89932732601,0), (1254875,123778906243,1), 
  (1285200,56233441976,1), (1417500,93976647476,1), (1443875,90079615618,1), (1500575,37508722243,1), (1568700,96672590726,1), (1632875,56380324993,1), 
  (1663200,62973300101,0), (1689575,3809431618,1), (1757700,29274009476,1), (1795500,100716505601,0), (1878575,111647161618,0), (1890000,67017214976,0), 
  (1916375,76599899368,0), (1946700,103412448851,1), (1973075,24029005993,0), (1984500,33317924351,0)
])
private lemma orb6_ok : OrbitValid orb6 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (141537020625, 4860745601, [
  (94500,112698475601,0), (177575,70459139743,0), (189000,78999184976,0), (366575,36759849118,0), (461075,90678714118,1), (472500,119438333726,1), 
  (567000,85739043101,1), (650075,56979423493,0), (661500,52039752476,0), (744575,110898288493,0), (756000,18340461851,0), (933575,77198997868,0), 
  (1039500,58779610601,1), (1134000,25080319976,1), (1217075,97418572243,1), (1406075,63719281618,1), (1500575,117638146618,0), (1606500,139657908101,1), 
  (1689575,83938855993,0), (1784075,137857720993,0), (1890000,38560036226,1), (1984500,4860745601,0)
])
private lemma orb7_ok : OrbitValid orb7 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (141537020625, 94126422101, [
  (45275,49041368368,0), (94500,60427131476,0), (189000,26727840851,1), (328775,69260942743,1), (661500,141305428976,0), (706775,1862361493,0), 
  (756000,107606138351,0), (990275,22081935868,1), (1039500,6508266476,1), (1084775,76000800868,0), (1512000,121085854601,1), (1557275,62521084618,1), 
  (1746275,28821793993,1), (1984500,94126422101,0)
])
private lemma orb8_ok : OrbitValid orb8 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (293961504375, 220539484642, [
  (347675,179472315656,0), (744575,227377153406,1), (2502275,187560145406,0), (2899175,235464983156,0), (5053775,243552812906,1), (5450675,291457650656,1), 
  (5847575,45400984031,1), (7938000,176989632142,1), (9922500,166102169017,0), (10950575,157386319031,1), (12084575,84284780906,0), (12708275,117569311031,1), 
  (13105175,165474148781,1), (13502075,213378986531,1), (14636075,140277448406,1), (15656675,221466816281,1), (17187575,196270115906,1), (17811275,229554646031,0), 
  (17860500,122552316517,1), (18208175,277459483781,1), (18605075,31402817156,1), (19739075,252262783406,1), (21156575,87395484656,0), (22914275,47578476656,0), 
  (23311175,95483314406,0), (24842075,70286614031,1), (25798500,79002464017,1), (27783000,68115000892,0), (28414175,207468649406,0), (28811075,255373487156,1), 
  (31362575,17404650281,1), (32496575,238264616531,0), (35048075,295779656,0), (35671775,33580309781,1), (35721000,24565148392,1), (37599575,56288447156,1), 
  (38620175,137477815031,0), (41568575,241375320281,0), (43659000,274976800267,0), (44120075,3406483406,1), (45643500,264089337142,0), (47805575,280259117156,0), 
  (48429275,19582142906,1), (48826175,67486980656,0), (50357075,42290280281,1), (51774575,171384485906,1), (53581500,220539484642,0)
])
private lemma orb9_ok : OrbitValid orb9 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (293961504375, 232374612836, [
  (793800,34222783961,0), (1878575,22078338598,0), (2551500,162383778461,0), (3345300,258193453961,0), (4082400,179181578711,1), (4819500,100169703461,1), 
  (5103000,92392944086,0), (5847575,65628191098,1), (5896800,188202619586,1), (6633900,109190744336,0), (9185400,39199909961,0), (9922500,254149539086,1), 
  (10999800,48220950836,1), (12474000,184158704711,1), (15025500,114167870336,1), (15770075,174502822348,0), (19391400,53198076836,0), (19739075,218052674848,0), 
  (20128500,268147705961,1), (20412000,260370946586,1), (22963500,190380112211,0), (23708075,261602527348,1), (24494400,207177912461,1), (25515000,120389277836,1), 
  (27783000,58175202836,0), (28860300,146208118961,1), (32148900,291166913711,0), (32886000,212155038461,1), (33630575,76515654223,0), (34700400,221176079336,0), 
  (35437500,142164204086,1), (35721000,134387444711,1), (36514800,230197120211,0), (37251900,151185244961,1), (37599575,120065506723,0), (37989000,72173369711,0), 
  (40540500,2182535336,1), (40824000,288367280336,0), (41568575,163615359223,1), (41617800,90215451461,1), (43092000,226153205336,1), (43375500,218376445961,1), 
  (48478500,78394777211,1), (50009400,95192577461,1), (51491075,272489990473,1), (52560900,25201743086,1), (53581500,232374612836,1)
])
private lemma orb10_ok : OrbitValid orb10 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (881884513125, 628663447921, [
  (5450675,554608189253,1), (6131075,250381362503,1), (6981575,311040085628,1), (13105175,218652184253,1), (13785575,796309870628,0), (15309000,166723941046,0), 
  (21440075,460353865628,1), (22290575,521012588753,1), (22963500,376696444171,0), (36749075,670326368753,1), (37599575,730985091878,1), (38272500,796641450421,1), 
  (43723175,638597190503,0), (44403575,334370363753,1), (45254075,395029086878,0), (45927000,124729440421,1), (51377675,302641185503,0), (53581500,334701943546,1), 
  (59032175,848569693628,0), (60563075,605001590003,0), (61236000,544674446671,1), (67367075,208386861878,0), (68217575,269045585003,0), (68890500,754646949796,1), 
  (73660775,480884510378,0), (75872075,814974093128,0), (76545000,82734939796,0), (81995675,722586191753,1), (84199500,292707442921,0), (91854000,502679946046,1), 
  (96624275,354901008503,0), (98835575,688990591253,0), (99508500,712652449171,1), (104278775,18945003503,1), (107163000,40740439171,1), (113294075,838304371253,0), 
  (114144575,17078581253,0), (114817500,250712942296,0), (127242275,774846014753,0), (130126500,670657948546,1), (135577175,134663183003,1), (136257575,712320869378,0), 
  (142551275,102934004753,0), (143231675,680591691128,1), (143912075,376364864378,0), (144762575,437023587503,1), (145435500,208718441671,1), (150205775,648862512878,1), 
  (150886175,344635686128,0), (151566575,40408859378,1), (153090000,418690944796,1), (157860275,312906507878,0), (158540675,8679681128,1), (159221075,586337367503,1), 
  (160744500,628663447921,0)
])
private lemma orb11_ok : OrbitValid orb11 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1273833185625, 359110788469, [
  (850500,844380573469,0), (1530900,468296490094,0), (1878575,211758529517,0), (2211300,92212406719,0), (2551500,541086957844,0), (3402000,1026356742844,0), 
  (4082400,650272659469,0), (4430075,939663207017,1), (4762800,274188576094,1), (5103000,723063127219,1), (5953500,1208332912219,1), (6981575,393734698892,1), 
  (7654500,905039296594,1), (8505000,116475895969,1), (9185400,1014224998219,0), (9533075,1121639376392,0), (11056500,298452065344,0), (11736900,1196201167594,1), 
  (12084575,575710868267,1), (12417300,820117084219,1), (13608000,480428234719,0), (14288400,104344151344,1), (14636075,29782360142,1), (15309000,177134619094,0), 
  (16159500,662404404094,1), (16839900,286320320719,0), (17187575,757687037642,1), (17520300,1184069422969,0), (17860500,359110788469,1)
])
private lemma orb12_ok : OrbitValid orb12 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (1273833185625, 1045367400292, [
  (687875,27951569981,1), (857975,804383225981,1), (1028075,306981696356,1), (1878575,367640419481,0), (2551500,135486553417,0), (3061800,972576932542,0), 
  (3409475,986359395356,1), (3572100,535834126042,1), (3579575,488957865731,0), (4430075,549616588856,1), (5103000,499438892167,1), (5613300,62696085667,0), 
  (5960975,1168335564731,1), (6123600,899786464792,1), (6131075,670934035106,1), (6981575,731592758231,0), (7654500,863391230917,0), (8164800,426648424417,1), 
  (8342375,573880078106,0), (8675100,1263738803542,0), (8682575,852910204481,0), (9533075,913568927606,0), (10206000,1227343569667,1), (10716300,790600763167,1), 
  (11063975,258454717856,1), (11234075,1034886373856,1), (12757500,317462722792,0), (13267800,1154553101917,0), (13445375,937832416856,0), (13615475,440430887231,0), 
  (13778100,717810295417,0), (13785575,1216862543231,1), (15309000,681415061542,0), (15819300,244672255042,0), (15996875,1119808586231,0), (16166975,622407056606,0), 
  (16337075,125005526981,0), (17187575,185664250106,1), (17860500,1045367400292,1)
])
private lemma orb13_ok : OrbitValid orb13 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (1273833185625, 1154283373073, [
  (83075,1165949981839,1), (510300,1227073840823,0), (933575,377386581214,1), (1028075,289768425589,1), (1606500,1147543514948,1), (1878575,775038210589,0), 
  (2457000,844249899323,0), (2483375,723815288839,1), (2558975,398954127214,1), (2729075,1260307995589,0), (2816100,93429704198,1), (3333875,1209085073839,1), 
  (3402000,1214942096198,1), (3485075,559362750589,0), (3579575,471744594964,0), (3912300,13899378323,1), (4252500,911648480573,0), (4259975,95660511589,1), 
  (4335575,1044632535589,0), (5008500,1208202238073,0), (5186075,256069134964,0), (5367600,457382042948,0), (5859000,904908622448,1), (6036575,741338919964,0), 
  (6218100,154088427323,1), (6811475,277636680964,0), (6981575,1138990549339,1), (7314300,74558101448,0), (7586375,1087767627589,1), (8436875,299204226964,1), 
  (8512475,1248176250964,1), (8588075,923315089339,0), (8769600,518040766073,0), (9015300,741804055823,1), (9261000,965567345573,0), (9287375,784474011964,1), 
  (9355500,365719972448,0), (9362975,459612850339,0), (9438575,134751688714,0), (9865800,438510440198,1), (10111500,662273729948,0), (10206000,62426356823,0), 
  (10289075,620021473714,1), (10383575,532403318089,0), (10470600,1185286720448,0), (10716300,135216824573,0), (11056500,1032965926823,0), (11063975,156319234714,1), 
  (11139575,1105291258714,0), (11907000,729672311198,1), (11914475,641589019714,0), (12171600,578699489198,0), (12663000,1026226068698,1), (12764975,1126858804714,1), 
  (12935075,714379487464,1), (13267800,499169163323,1), (13513500,722932453073,0), (13539875,663156565714,0), (13608000,123085079948,1), (13691075,13434242464,0), 
  (13785575,1199649272464,1), (14118300,195875547698,0), (14968800,1166415117698,1), (15214500,116345221823,1), (15316475,35001788464,1), (15486575,896355656839,0), 
  (16159500,487037418698,0), (16166975,520271573464,0), (16337075,107792256214,1), (16424100,336064596698,1), (16669800,559827886448,1), (16915500,783591176198,1), 
  (17010000,183743803073,1), (17766000,480297560573,1), (17792375,541839119464,0), (17860500,1154283373073,1)
])
private lemma orb14_ok : OrbitValid orb14 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (3821499556875, 2625965005808, [
  (744575,2235382817194,0), (857975,3294888514444,1), (2268000,422031398933,0), (2551500,624227142683,0), (3296075,3145263664069,0), (3409475,383269804444,1), 
  (5613300,515041441058,0), (5847575,233644954069,1), (5960975,1293150651319,1), (6074375,2352656348569,1), (7371000,240055229558,0), (8399075,1143525800944,0), 
  (8625875,3262537195444,0), (9533075,274084102819,1), (9922500,2059816923308,0), (10206000,2262012667058,0), (10716300,333065271683,1), (11510100,2427813176933,0), 
  (12474000,58079060183,0), (12757500,260274803933,1), (13267800,2152826965433,0), (13615475,201293635069,0), (15819300,151089102308,0), (16053575,51668784694,1), 
  (16166975,1111174481944,0), (16613100,2245837007558,0), (17187575,3003726643444,0), (17577000,3697602447683,1), (18605075,961549631569,0), (19739075,92107933444,0), 
  (20412000,1898060328308,1), (20922300,3790612489808,1), (21156575,1871430478444,1), (21383375,168942316069,0), (23708075,2781311325319,1), (23934875,1078823162944,0), 
  (24842075,1911869627194,0), (25231500,1513888415183,0), (26025300,3608636320433,1), (26486375,1988704009819,0), (27393575,2821750474069,1), (28066500,3535845852683,1), 
  (28576800,1606898457308,0), (28924475,1839079159444,1), (29370600,3701646362558,0), (30334500,1331912245808,1), (31128300,3426660151058,0), (31362575,1689454309069,0), 
  (31922100,1699908499433,0), (32886000,3151673939558,0), (33169500,3353869683308,1), (33679800,1424922287933,1), (34027475,3658840853194,1), (34473600,3519670193183,0), 
  (35048075,1729893457819,0), (35721000,1352131820183,1), (37599575,2639774304694,1), (38272500,3171893513933,1), (38782800,1242946118558,1), (39243875,2716608687319,0), 
  (39576600,3337694023808,1), (40151075,3549655151569,1), (40540500,967959907058,0), (41681975,2566983836944,1), (42702575,638036441569,0), (44120075,2417358986569,0), 
  (45643500,785983737683,0), (46671575,3327239833444,0), (46784975,565245973819,1), (48478500,2807941175183,0), (49336475,1475126820694,0), (49782600,2973741685058,1), 
  (50746500,604007568308,0), (52001375,3444513364819,1), (52908575,456060272194,1), (53581500,2625965005808,1)
])
private lemma orb15_ok : OrbitValid orb15 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (11464498670625, 8704874968789, [
  (4592700,9032432073664,1), (5450675,8796842411402,0), (7654500,1607804363164,0), (8505000,3366907333789,1), (10043375,3228371628527,0), (14636075,9124399516277,0), 
  (16159500,7734335398789,0), (19901700,6302789533039,0), (23643900,4871243667289,0), (28414175,3883485838277,0), (30618000,3245589887539,1), (33006875,9779513726027,0), 
  (37599575,4211042943152,1), (38272500,7613017952539,0), (42865200,7940575057414,1), (51377675,10434627935777,1), (53581500,4883375411914,0), (54432000,6642478382539,1), 
  (58174200,5210932516789,1), (60563075,10762185040652,0), (61236000,9250803476914,0), (61916400,3779386651039,0), (69570900,8146814716039,1), (77225400,1049744110414,1), 
  (77395500,8280263906914,0), (78933875,11417299250402,1), (83526575,5848828467527,0), (84199500,10888589001289,0), (85050000,1183193301289,1), (92704500,5550621366289,1), 
  (96446700,4119075500539,0), (97304675,607914789527,0), (100359000,9918049431289,1), (101897375,6503942677277,0), (104101200,8486503565539,0), (106490075,935471894402,1), 
  (114817500,5429303920039,0), (115497900,11422385764789,0), (123152400,4325315159164,0), (123322500,91336285039,1), (124860875,1590586104152,1), (127064700,10124289089914,0), 
  (129453575,7486613991902,1), (130977000,4458764350039,1), (134719200,3027218484289,0), (138631500,8826192415039,1), (142373700,7394646549289,1), (145435500,11434517509414,0), 
  (146115900,5963100683539,0), (146286000,1729121809414,1), (147824375,8141728201652,0), (152417075,2573257418777,1), (153090000,4337446903789,0), (157682700,4665004008664,1), 
  (160744500,8704874968789,1)
])
private lemma orb16_ok : OrbitValid orb16 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (11464498670625, 1196814849662, [
  (3919775,11007543608641,0), (5110475,4553455468141,0), (7994700,2422121056787,0), (11574275,3910473003016,0), (11907000,2046036973412,1), (15309000,7202028439037,0), 
  (18038075,3267490537891,0), (19228775,8277901068016,1), (19561500,10780893103412,1), (21432600,9604113874787,1), (22290575,3146173091641,0), (25692575,7634918602891,0), 
  (29087100,6874471334162,1), (29945075,7513601156641,1), (30618000,1742743357787,0), (33347075,537847997266,0), (34537775,5548258527391,1), (34870500,5321608022162,0), 
  (37599575,416530551016,0), (38612700,2968049564912,0), (41001575,4905276062266,1), (42192275,9915686592391,0), (42525000,2591965481537,1), (43382975,3461598451891,0), 
  (45254075,4783958616016,1), (52050600,10150042382912,0), (57501275,7186044051766,0), (57834000,8597179070912,1), (61576200,6243620613662,0), (63965075,6543061586641,0), 
  (67359600,4690757301662,0), (68217575,6421744140391,0), (71619575,10910489651641,1), (75872075,10789172205391,0), (76545000,8293885455287,0), (80464775,8823829576141,0), 
  (80797500,408251449037,0), (81655475,2369741435641,1), (82668600,10695970891037,0), (84199500,5564242914662,0), (84539700,9519191662412,1), (89309975,6737169500641,0), 
  (90323100,7966328350412,0), (91181075,8059529664766,0), (95773775,6094187035516,1), (96106500,6413465038412,1), (96964475,11104597565641,1), (98835575,962459059141,0), 
  (99508500,104957833412,1), (99848700,4059906581162,1), (103761000,3683822497787,1), (107163000,8839813963412,1), (109892075,9818632635391,0), (119070000,9689036087162,0), 
  (121799075,2600244583516,1), (122472000,3380528882162,0), (126724500,6959393546537,1), (128595600,5782614317912,1), (132855575,11456418159766,0), (134046275,5002330019266,0), 
  (135236975,10012740549391,1), (137781000,9385742471537,0), (138121200,1876192548662,0), (140510075,4359347554141,1), (141700775,9369758084266,1), (142033500,1500108465287,0), 
  (142891475,2915669943766,1), (143904600,323329236662,1), (145775700,10611048678662,1), (148164575,8726775619141,1), (151559100,9058185366662,0), (152417075,8605458172891,1), 
  (153090000,3926457390287,0), (155819075,1629705013516,0), (159213600,6328542826037,0), (160744500,1196814849662,0)
])
private lemma orb17_ok : OrbitValid orb17 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (11464498670625, 5383550191814, [
  (850500,3442471051814,1), (1530900,8768306942189,0), (2211300,2629644161939,1), (6981575,5899874696977,1), (7654500,10842835273064,1), (8505000,8901756133064,1), 
  (9185400,2763093352814,0), (15309000,4837621683689,0), (17520300,2083715653814,1), (22290575,11359159778227,0), (23814000,8355827624939,1), (29945075,2624303648227,1), 
  (32148900,7676449925939,0), (37599575,5353946188852,1), (38272500,9750978256814,0), (39123000,7809899116814,1), (39803400,1671236336564,0), (40483800,6997072226939,0), 
  (46777500,1804685527439,1), (47457900,7130521417814,1), (48138300,991858637564,1), (52908575,10813231270102,1), (53581500,9205049748689,1), (60563075,2078375140102,0), 
  (61236000,3199836159314,0), (62766900,6584592909689,0), (68890500,8659121240564,1), (69741000,6718042100564,1), (71101800,5905215210689,0), (75872075,7537660221352,0), 
  (76545000,2653907651189,1), (77395500,712828511189,0), (83526575,10267302761977,1), (91181075,1532446631977,1), (93384900,5492735893439,0), (98835575,4262089172602,0), 
  (106490075,6991731713227,1), (108013500,11085470165564,0), (109374300,10272643275689,1), (114144575,9721374253852,0), (115668000,5080256576189,1), (121799075,986518123852,1), 
  (122472000,1016122126814,1), (124002900,4400878877189,0), (129453575,3716160664477,1), (130126500,6475407208064,1), (137108075,6445803205102,1), (138631500,9993613149314,1), 
  (139311900,3854950369064,0), (144762575,9175445745727,1), (146286000,3988399559939,0), (147646800,3175572670064,0), (152417075,440589615727,0), (154620900,3309021860939,1), 
  (160744500,5383550191814,1)
])
private lemma orb18_ok : OrbitValid orb18 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (64965492466875, 24760800919823, [
  (567000,60165275650448,0), (2041200,61265220496448,0), (4940375,22236232043464,0), (5670000,53978085891698,0), (7144200,55078030737698,0), (10043375,19142637164089,1), 
  (10206000,12386421402323,1), (12084575,4912100718964,1), (13721400,49990785824948,1), (15146375,16049042284714,1), (15876000,41603706374198,0), (17187575,1818505839589,0), 
  (20412000,12041884823,1), (22290575,63690403427089,0), (23927400,37616406307448,1), (25515000,58790344592948,0), (29030400,31429216548698,0), (29661575,44785101386464,0), 
  (31185000,23042137097948,1), (31249175,33716906373589,1), (32496575,57503213668339,0), (32659200,24142081943948,1), (34133400,25242026789948,1), (35721000,46415965075448,1), 
  (36352175,30623311494214,0), (37599575,54409618788964,0), (37762200,17954892185198,1), (41391000,10667757580448,1), (41455175,27529716614839,0), (42865200,11767702426448,0), 
  (44970575,35504316748339,0), (46494000,4480567821698,0), (47805575,48222429030214,0), (50073575,32410721868964,0), (50867375,59359370595964,0), (51597000,63258870529823,0), 
  (51661175,21342526856089,0), (56133000,21667206040448,1), (58011575,42035239271464,0), (58174200,58171625617073,1), (59648400,59271570463073,0), (60279575,26223532110214,0), 
  (61236000,15480016281698,1), (61803000,50884491012323,1), (65382575,23129937230839,0), (66176375,50078585957839,0), (66339000,9292826522948,0), (66970175,12061742217964,0), 
  (68380200,45797246099573,0), (69854400,46897190945573,1), (70485575,20036342351464,0), (71279375,46984991078464,0), (72073175,8968147338589,1), (73320575,32754454633339,0), 
  (75588575,16942747472089,1), (76382375,43891396199089,1), (80691575,13849152592714,1), (85163400,28335621669323,0), (85794575,10755557713339,0), (87382175,64652855167339,1), 
  (88792200,21048487064573,0), (90897575,7661962833964,1), (92421000,13761352459823,1), (93732575,20380075115839,0), (93895200,14861297305823,1), (96794375,31517016681589,1), 
  (96957000,37135180437323,0), (97524000,7574162701073,1), (98998200,8674107547073,0), (101897375,28423421802214,0), (102060000,30947990678573,0), (102627000,1386972942323,1), 
  (103938575,14192885357089,0), (106206575,63346670662714,0), (107000375,25329826922839,1), (107163000,24760800919823,1)
])
private lemma orb19_ok : OrbitValid orb19 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (194896477400625, 29539719784397, [
  (177575,72623983551121,1), (1701000,46038892474397,1), (3919775,181724762963746,1), (15309000,178032273994397,1), (15486575,146870260656121,0), (17010000,194531446684397,0), 
  (19228775,61074562668121,0), (21432600,3553522797647,1), (22290575,114903113569246,1), (22970975,170175342080746,1), (25855200,7472076311522,0), (30618000,131628350803772,0), 
  (34537775,135320839773121,0), (37599575,189149390674246,0), (46104575,100466337465496,1), (52050600,105642153817022,0), (56473200,109560707330897,1), (62937000,55319677112522,1), 
  (67359600,59238230626397,0), (68217575,142745467483621,1), (76545000,187313058632522,0), (78246000,8915753921897,0), (80464775,163163193687496,1), (82668600,12834307435772,0), 
  (92031575,128308691379871,0), (95773775,42512993391871,0), (98835575,96341544292996,1), (99515975,151613772804496,1), (102400200,165245415159647,0), (107163000,94505212251272,0), 
  (108864000,111004384941272,1), (114824975,30963572508871,0), (117709200,118841491969022,0), (122472000,48101289060647,1), (122649575,81904768189246,0), (124173000,64600461750647,1), 
  (128595600,68519015264522,1), (137781000,1697365870022,0), (137958575,156151045294246,1), (141700775,70355347306246,1), (143904600,22115092073897,0), (153090000,150189920080022,1), 
  (154791000,166689092770022,1), (159213600,170607646283897,1), (160751975,58805926423246,1), (163636200,174526199797772,1), (168576575,109747122103621,1), (172318775,23951424115621,0), 
  (183885575,183993399208621,1), (185409000,73881246388772,1), (189831600,77799799902647,1), (190689575,152026252121746,1), (200718000,27477323198147,1), (202936775,172443978325621,0), 
  (205998575,31376051826121,1), (214503575,137589476017996,1), (218245775,51793778029996,1), (221987975,160894557442621,1), (236616575,179868606036121,0), (240181200,137403061245272,1), 
  (244944000,66662858336897,1), (246645000,83162031026897,1), (251067600,87080584540772,0), (251925575,59218405740496,0), (260253000,20258935146272,1), (261954000,36758107836272,1), 
  (267914975,188736911356996,0), (275739575,44781629636746,1), (282543575,12814482549871,1), (291048575,119027906741746,0), (294790775,33232208753746,0), (312303600,96361369178897,0), 
  (313161575,161307036759871,1), (313841975,21682787870746,0), (316726200,100279922692772,0), (321489000,29539719784397,1)
])
private lemma orb20_ok : OrbitValid orb20 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (194896477400625, 1, [
  (27733775,4200083500568,1), (28414175,41116982394443,1), (29094575,78033881288318,0), (37599575,52253923960193,0), (44403575,31629958097693,0), (52908575,5850000769568,0), 
  (59032175,143205613413818,1), (68217575,154342554979568,1), (75021575,133718589117068,0), (89650175,50397767032568,1), (90330575,87314665926443,0), (104278775,161973422348693,1), 
  (104959175,3993843841943,1), (114144575,15130785407693,0), (120268175,152486398051943,0), (120948575,189403296945818,1), (134896775,69165575967443,0), (144762575,117219416427068,1), 
  (151566575,96595450564568,1), (160071575,70815493236443,0), (165514775,171254206986818,1), (166195175,13274628480068,0), (166875575,50191527373943,1), (175380575,24411570045818,1), 
  (181504175,161767182690068,1), (190689575,172904124255818,0), (196813175,115363259499443,1), (211441775,32042437414943,1), (212802575,105876235202693,0), (226750775,180534991624943,1), 
  (227431175,22555413118193,1), (228111575,59472312012068,1), (272677775,41323222053068,1), (282543575,89377062512693,1), (288667175,31836197756318,0), (289347575,68753096650193,1), 
  (297852575,42973139322068,1), (304656575,22349173459568,1), (321489000,1,1)
])
private lemma orb21_ok : OrbitValid orb21 := checkOrbit_sound (by decide +kernel)

private def orbitTable : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19, orb20, orb21]

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  valid_cons orb0_ok (valid_cons orb1_ok (valid_cons orb2_ok (valid_cons orb3_ok (valid_cons orb4_ok (valid_cons orb5_ok (valid_cons orb6_ok (valid_cons orb7_ok (valid_cons orb8_ok (valid_cons orb9_ok (valid_cons orb10_ok (valid_cons orb11_ok (valid_cons orb12_ok (valid_cons orb13_ok (valid_cons orb14_ok (valid_cons orb15_ok (valid_cons orb16_ok (valid_cons orb17_ok (valid_cons orb18_ok (valid_cons orb19_ok (valid_cons orb20_ok (valid_cons orb21_ok (fun _ h => nomatch h))))))))))))))))))))))

private def list21 : List ℕ := [11604, 13704, 21054, 23154, 32184, 32394, 41634, 49404, 51084, 51294, 51504, 58854, 60744, 69984, 70194, 70404, 87204, 89094, 89304, 107784, 107994, 108204, 115554, 117444, 126894, 127104, 134454, 136344, 136554, 143904, 146004, 153354, 155244, 164484, 164904, 183384, 191154, 193254]
private def list22 : List ℕ := [2154, 13284, 13494, 22734, 42054, 68304, 98334, 98544, 106104, 117654, 126684, 172254, 174354, 183594, 192834, 193044, 200604, 202704, 211734, 211944, 228954, 231054, 240294, 240504, 258984, 276204, 277884, 287334, 295104, 296784, 296994, 297204, 304554, 315684, 316104, 325134, 344244, 372384, 372594, 380154, 382254, 391494, 399054, 401154, 410184, 410394, 419634, 427404, 474654, 476544, 476754, 485784, 495234, 495444, 503004, 514134, 533034, 551934, 552354, 559704, 569154, 578604, 580494, 580704, 589734, 597504, 599394, 599604, 608634, 618084, 625854, 635304, 637194, 656304, 663654, 673104, 674784, 692004, 693894, 694104, 701454, 712584, 713004, 720354, 722034, 731484, 740934, 750804, 760044, 767604, 769284, 777054, 778944, 779154, 788184, 788394, 798054, 816744, 824304, 826404, 833754, 835854, 854754, 873654, 882684, 890454, 892134, 892344, 911034, 911454, 918804, 948834, 949254, 956604, 967734, 967944, 975504, 977394, 994404, 996294, 1005744, 1014984, 1015194, 1052784, 1070004, 1071684, 1090584, 1098354, 1117254, 1128384, 1137834, 1155054, 1164504, 1166184, 1175844, 1176054, 1192854, 1194534, 1194744, 1194954, 1213434, 1213644, 1221204, 1232754, 1259004, 1268454, 1279584, 1287354, 1296804, 1317384, 1326834, 1336284, 1336494, 1346154, 1353504, 1362954, 1374294, 1374504, 1383744, 1412094, 1419654, 1421754, 1429104, 1430994, 1431204, 1449684, 1457454, 1466904, 1469004, 1478034, 1487484, 1487694, 1534734, 1534944, 1544184, 1553844, 1561404, 1563084, 1563294, 1563504, 1572744, 1572954, 1581984, 1591434, 1591644, 1591854, 1600884, 1601094, 1610334, 1610544, 1648134, 1655904, 1676484, 1684254, 1685934, 1686144, 1686354, 1693704, 1704834, 1705254, 1712604, 1723734, 1733184, 1733394, 1742634, 1750404, 1759854, 1761534, 1771194, 1771404, 1780644, 1789884, 1790094, 1799334, 1799544, 1808784, 1826004, 1827894, 1863804, 1865694, 1865904, 1874934, 1882704, 1884594, 1903284, 1903704, 1911054, 1931844, 1950744, 1958304, 1959984, 1960194, 1960404, 1969854, 1979094, 1988544, 1997784, 1997994, 2007444, 2015004, 2026344, 2045454, 2063934, 2064144, 2064354, 2081154, 2083254, 2090604, 2101734, 2111184, 2139534, 2139954, 2147304, 2149194, 2156754, 2158644, 2158854, 2166204, 2168094]
private def list23 : List ℕ := [22944, 30504, 39954, 41844, 77754, 88884, 98754, 125004, 145584, 145794, 155034, 164694, 174144, 181704, 202284, 221394, 238404, 259404, 278304, 323454, 353484, 353904, 361254, 363144, 382044, 400734, 400944, 429504, 436854, 457434, 465204, 495654, 514554, 521904, 542484, 542694, 571044, 589944, 599184, 608844, 655884, 684234, 693684, 741144, 750384, 758154, 769704, 795954, 797844, 807084, 862104, 873234, 920484, 958494, 966054, 968154, 977604, 1005534, 1022754, 1032204, 1071894, 1109904, 1118934, 1138044, 1147284, 1147704, 1204194, 1230654, 1232544, 1251234, 1251654, 1270134, 1270554, 1289244, 1289454, 1308354, 1345734, 1355394, 1364844, 1365054, 1372404, 1383534, 1391304, 1392984, 1506384, 1506804, 1515834, 1582194, 1589754, 1618104, 1627554, 1629444, 1629654, 1667034, 1667244, 1714284, 1743054, 1769304, 1780434, 1790304, 1818654, 1828104, 1854354, 1884384, 1884804, 1892154, 1912734, 1922184, 1969644, 1988754, 2007234, 2052804, 2062254, 2082834, 2102154, 2109504, 2120634, 2158434, 2168304]
private def listRem : List ℕ := [3834, 4044, 4254, 32604, 60534, 60954, 79434, 79644, 79854, 96654, 117234, 136134, 155454, 162804, 173934, 183804, 202494, 221184, 266754, 278094, 334584, 344034, 370704, 372804, 391284, 419844, 438744, 438954, 457854, 476334, 493554, 523584, 561594, 570834, 571254, 618294, 627954, 637404, 674994, 675204, 769494, 797634, 807294, 816534, 835644, 854334, 871554, 873444, 892554, 899904, 929934, 939384, 939594, 986634, 986844, 996084, 996504, 1024854, 1034094, 1034304, 1053204, 1060554, 1072104, 1081134, 1088904, 1090794, 1091004, 1109484, 1156944, 1166394, 1166604, 1173954, 1185084, 1185294, 1203984, 1223304, 1270344, 1289034, 1307934, 1315704, 1364634, 1393194, 1393404, 1402434, 1402644, 1411884, 1450104, 1468584, 1468794, 1485804, 1487904, 1495254, 1514154, 1525284, 1544604, 1551954, 1570854, 1620204, 1648554, 1665354, 1667454, 1752294, 1761744, 1761954, 1788204, 1808994, 1816554, 1846584, 1847004, 1865484, 1931634, 1941084, 1941504, 1948854, 1967754, 1978884, 1986654, 1988334, 2017104, 2024454, 2026554, 2045034, 2073384, 2083044, 2130084, 2130294, 2177334, 2177544]

private lemma col21_ok : checkRows21 orbitTable list21 [
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,7),(12,0,3),(13,0,4),(16,0,13),(17,0,19),(4,0,10),(5,0,9),(9,0,36),(10,0,35),(11,0,11),(18,0,14),(14,0,6),(6,0,35),(15,0,57),(19,0,26),(20,0,14),(21,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,11),(12,6,19),(13,5,26),(16,29,43),(17,46,64),(4,55,14),(5,61,23),(9,28,21),(10,28,22),(11,51,10),(18,51,12),(14,5,43),(7,0,10),(15,46,33),(19,4,34),(20,22,35),(21,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,11),(12,24,19),(13,5,38),(16,21,43),(17,15,48),(4,9,68),(5,4,66),(9,19,32),(10,38,2),(11,16,37),(18,8,33),(14,67,55),(6,18,28),(15,4,27),(19,16,64),(20,12,27),(21,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,1),(12,1,8),(13,11,21),(16,50,20),(17,57,21),(4,62,73),(5,63,3),(9,41,14),(10,19,39),(11,12,36),(18,1,30),(14,74,14),(7,11,4),(15,50,1),(19,19,74),(20,31,49),(21,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,7),(12,9,3),(13,8,1),(16,22,2),(17,63,38),(4,44,30),(5,26,11),(9,27,24),(10,1,45),(11,18,52),(18,52,34),(14,52,36),(8,0,10),(15,45,40),(19,23,20),(20,75,28),(21,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,13),(12,2,27),(13,12,7),(16,45,26),(17,31,4),(4,17,8),(5,8,74),(9,19,16),(10,5,2),(11,24,4),(18,2,37),(14,62,51),(6,31,27),(15,7,6),(19,69,66),(20,19,48),(21,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,11),(12,4,19),(13,14,35),(16,39,32),(17,3,67),(4,52,16),(5,31,71),(9,39,18),(10,40,16),(11,33,25),(18,3,47),(14,45,8),(8,7,6),(15,49,10),(19,41,60),(20,11,45),(21,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,9),(12,13,12),(13,23,22),(16,28,27),(17,56,55),(4,31,28),(5,14,10),(9,19,17),(10,3,2),(11,9,8),(18,25,24),(14,47,44),(6,21,7),(15,16,14),(19,71,33),(20,34,69),(21,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,1),(12,28,8),(13,20,29),(16,9,10),(17,20,24),(4,59,75),(5,36,54),(9,8,12),(10,26,29),(11,47,48),(18,9,10),(14,33,58),(8,11,4),(15,54,60),(19,58,25),(20,17,58),(21,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,7),(12,22,3),(13,24,36),(16,31,34),(17,58,60),(4,32,57),(5,15,41),(9,0,6),(10,27,35),(11,0,1),(18,13,14),(14,46,68),(6,23,16),(15,17,25),(19,30,70),(20,37,71),(21,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,13),(12,17,27),(13,27,3),(16,4,6),(17,28,30),(4,7,33),(5,73,25),(9,41,46),(10,31,39),(11,6,7),(18,19,22),(14,53,3),(7,13,15),(15,63,68),(19,1,42),(20,53,15),(21,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,13),(12,10,27),(13,27,16),(16,48,6),(17,73,11),(4,38,12),(5,18,70),(9,35,11),(10,42,18),(11,24,32),(18,31,37),(14,37,15),(6,34,39),(15,20,65),(19,13,73),(20,42,9),(21,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,11),(12,18,19),(13,28,30),(16,54,12),(17,75,17),(4,40,43),(5,19,22),(9,19,1),(10,17,2),(11,16,28),(18,20,33),(14,34,38),(6,38,6),(15,21,71),(19,49,35),(20,44,13),(21,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,9),(12,20,12),(13,31,19),(16,49,16),(17,50,2),(4,69,50),(5,42,17),(9,39,3),(10,4,16),(11,27,43),(18,21,40),(14,22,75),(8,9,12),(15,61,74),(19,17,29),(20,33,10),(21,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,1),(12,15,8),(13,34,25),(16,19,41),(17,13,45),(4,48,25),(5,24,2),(9,35,44),(10,10,18),(11,30,53),(18,26,45),(14,28,9),(6,17,37),(15,23,44),(19,65,75),(20,51,26),(21,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,7),(12,11,3),(13,0,32),(16,44,13),(17,54,12),(4,22,3),(5,5,65),(9,28,38),(10,12,22),(11,35,5),(18,32,50),(14,35,21),(7,7,5),(15,67,8),(19,36,45),(20,66,47),(21,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,11),(12,24,19),(13,5,38),(16,3,43),(17,40,25),(4,60,47),(5,32,16),(9,35,45),(10,7,18),(11,16,3),(18,43,33),(14,17,4),(6,3,19),(15,31,55),(19,67,39),(20,61,55),(21,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,9),(12,7,12),(13,6,13),(16,8,51),(17,43,27),(4,61,71),(5,33,47),(9,19,37),(10,30,2),(11,9,49),(18,35,24),(14,16,26),(6,5,22),(15,32,64),(19,27,3),(20,63,57),(21,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,1),(12,1,8),(13,11,21),(16,30,20),(17,9,70),(4,37,54),(5,12,30),(9,9,31),(10,36,8),(11,12,2),(18,38,30),(14,23,39),(7,1,19),(15,73,29),(19,72,51),(20,2,70),(21,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,11),(12,4,19),(13,14,35),(16,23,32),(17,29,42),(4,24,65),(5,56,20),(9,8,34),(10,9,29),(11,33,39),(18,39,47),(14,70,30),(8,2,1),(15,72,36),(19,15,37),(20,60,67),(21,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,3),(12,26,16),(13,18,2),(16,47,5),(17,71,8),(4,72,46),(5,39,6),(9,0,29),(10,11,35),(11,38,44),(18,44,53),(14,2,48),(6,33,9),(15,39,2),(19,61,6),(20,72,7),(21,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,9),(12,21,12),(13,23,9),(16,18,27),(17,37,53),(4,53,23),(5,21,68),(9,41,23),(10,14,39),(11,40,54),(18,48,4),(14,7,60),(7,18,12),(15,3,48),(19,32,55),(20,18,25),(21,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,9),(12,13,12),(13,23,22),(16,11,27),(17,6,32),(4,4,1),(5,43,40),(9,35,33),(10,20,18),(11,9,26),(18,5,24),(14,73,69),(6,8,32),(15,42,41),(19,47,8),(20,4,20),(21,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,7),(12,22,3),(13,24,36),(16,15,34),(17,10,36),(4,6,29),(5,44,64),(9,19,25),(10,44,2),(11,0,19),(18,49,14),(14,71,18),(6,12,1),(15,43,53),(19,5,46),(20,8,23),(21,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,11),(12,18,19),(13,28,30),(16,35,12),(17,26,65),(4,13,15),(5,48,50),(9,35,20),(10,34,18),(11,16,41),(18,54,33),(14,63,65),(6,25,30),(15,47,22),(19,22,10),(20,16,40),(21,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,3),(12,14,16),(13,33,37),(16,7,36),(17,66,33),(4,64,67),(5,28,35),(9,28,10),(10,37,22),(11,21,50),(18,6,36),(14,72,1),(7,14,2),(15,11,66),(19,68,57),(20,36,56),(21,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,3),(12,5,16),(13,33,10),(16,53,36),(17,35,14),(4,19,51),(5,51,1),(9,19,26),(10,43,2),(11,38,23),(18,15,53),(14,59,10),(6,36,20),(15,51,62),(19,7,12),(20,21,52),(21,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,1),(12,15,8),(13,34,25),(16,1,41),(17,39,22),(4,21,74),(5,52,29),(9,0,13),(10,23,35),(11,30,17),(18,7,45),(14,56,31),(6,2,24),(15,52,69),(19,40,52),(20,24,54),(21,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,7),(12,11,3),(13,0,32),(16,25,13),(17,5,59),(4,70,56),(5,34,13),(9,41,7),(10,25,39),(11,35,22),(18,11,50),(14,64,49),(7,21,20),(15,15,35),(19,11,18),(20,43,68),(21,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,7),(12,0,3),(13,0,4),(16,17,13),(17,52,44),(4,27,35),(5,53,60),(9,35,22),(10,32,18),(11,0,46),(18,23,14),(14,50,61),(6,15,13),(15,56,30),(19,24,54),(20,30,64),(21,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,11),(12,6,19),(13,5,26),(16,46,43),(17,23,16),(4,2,42),(5,37,72),(9,9,2),(10,15,8),(11,51,45),(18,16,12),(14,57,19),(7,9,16),(15,19,5),(19,28,59),(20,50,5),(21,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,11),(12,24,19),(13,5,38),(16,37,43),(17,62,72),(4,34,20),(5,57,45),(9,0,15),(10,21,35),(11,16,20),(18,27,33),(14,42,27),(6,26,4),(15,58,75),(19,43,14),(20,38,73),(21,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,9),(12,7,12),(13,6,13),(16,42,51),(17,68,1),(4,36,49),(5,58,67),(9,35,4),(10,46,18),(11,9,13),(18,17,24),(14,40,54),(6,29,11),(15,59,9),(19,2,56),(20,41,3),(21,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,7),(12,9,3),(13,8,1),(16,38,2),(17,41,61),(4,66,58),(5,75,62),(9,8,5),(10,33,29),(11,18,34),(18,18,34),(14,25,12),(8,5,13),(15,18,13),(19,50,48),(20,29,74),(21,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,5),(12,25,23),(13,17,15),(16,33,52),(17,51,74),(4,18,11),(5,46,38),(9,41,40),(10,41,39),(11,29,42),(18,28,42),(14,41,32),(7,3,8),(15,28,24),(19,63,62),(20,62,39),(21,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,1),(12,28,8),(13,20,29),(16,24,10),(17,69,47),(4,5,26),(5,7,27),(9,39,43),(10,13,16),(11,47,31),(18,29,10),(14,11,29),(8,3,8),(15,26,34),(19,9,53),(20,46,32),(21,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,13),(12,10,27),(13,27,16),(16,14,6),(17,49,34),(4,63,39),(5,69,49),(9,19,42),(10,24,2),(11,24,15),(18,46,37),(14,13,66),(6,10,14),(15,70,37),(19,38,21),(20,65,59),(21,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,3),(12,14,16),(13,33,37),(16,40,36),(17,18,7),(4,41,45),(5,55,59),(9,41,30),(10,6,39),(11,21,14),(18,41,36),(14,20,24),(7,6,17),(15,38,12),(19,44,31),(20,6,1),(21,0,38),(0,0,0)]
] = true := by decide +kernel

private lemma column21 : ∀ r ∈ list21,
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 :=
  checkRows21_sound orbitTable_ok col21_ok

private lemma route (q : ℕ) (hq : q % 9450 ∈ ([2154, 3834, 4044, 4254] : List ℕ)) :
    q % 198450 ∈ list21 ∨ q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([2154, 3834, 4044, 4254] : List ℕ), ∀ j : Fin 231,
      (r0 + 9450 * j.val) % 198450 ∈ list21 ∨ r0 + 9450 * j.val ∈ list22 ∨
      r0 + 9450 * j.val ∈ list23 ∨ r0 + 9450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 9450) hq ⟨(q / 9450) % 231, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 9450 + 9450 * (q / 9450 % 231) = q % 2182950 := by omega
  have h2 : (q % 9450 + 9450 * (q / 9450 % 231)) % 198450 = q % 198450 := by omega
  rwa [h2, h1] at h

private lemma split22 (r : ℕ) (h : r ∈ list22) : r ∈ ([2154, 13284, 13494, 22734, 42054, 68304, 98334, 98544, 106104, 117654, 126684, 172254, 174354, 183594, 192834, 193044, 200604, 202704, 211734, 211944, 228954, 231054, 240294, 240504, 258984, 276204, 277884, 287334, 295104, 296784, 296994, 297204, 304554, 315684, 316104, 325134, 344244, 372384, 372594, 380154, 382254, 391494, 399054, 401154, 410184, 410394, 419634, 427404, 474654, 476544, 476754, 485784, 495234, 495444, 503004, 514134, 533034, 551934, 552354, 559704, 569154, 578604, 580494, 580704, 589734, 597504, 599394, 599604, 608634, 618084, 625854, 635304, 637194, 656304, 663654, 673104, 674784, 692004, 693894, 694104, 701454, 712584, 713004, 720354, 722034, 731484, 740934, 750804, 760044, 767604, 769284, 777054, 778944, 779154, 788184, 788394, 798054, 816744, 824304, 826404, 833754, 835854, 854754, 873654, 882684, 890454, 892134, 892344, 911034, 911454, 918804, 948834, 949254, 956604, 967734, 967944, 975504, 977394, 994404, 996294, 1005744, 1014984, 1015194, 1052784, 1070004, 1071684, 1090584, 1098354, 1117254] : List ℕ) ∨ r ∈ ([1128384, 1137834, 1155054, 1164504, 1166184, 1175844, 1176054, 1192854, 1194534, 1194744, 1194954, 1213434, 1213644, 1221204, 1232754, 1259004, 1268454, 1279584, 1287354, 1296804, 1317384, 1326834, 1336284, 1336494, 1346154, 1353504, 1362954, 1374294, 1374504, 1383744, 1412094, 1419654, 1421754, 1429104, 1430994, 1431204, 1449684, 1457454, 1466904, 1469004, 1478034, 1487484, 1487694, 1534734, 1534944, 1544184, 1553844, 1561404, 1563084, 1563294, 1563504, 1572744, 1572954, 1581984, 1591434, 1591644, 1591854, 1600884, 1601094, 1610334, 1610544, 1648134, 1655904, 1676484, 1684254, 1685934, 1686144, 1686354, 1693704, 1704834, 1705254, 1712604, 1723734, 1733184, 1733394, 1742634, 1750404, 1759854, 1761534, 1771194, 1771404, 1780644, 1789884, 1790094, 1799334, 1799544, 1808784, 1826004, 1827894, 1863804, 1865694, 1865904, 1874934, 1882704, 1884594, 1903284, 1903704, 1911054, 1931844, 1950744, 1958304, 1959984, 1960194, 1960404, 1969854, 1979094, 1988544, 1997784, 1997994, 2007444, 2015004, 2026344, 2045454, 2063934, 2064144, 2064354, 2081154, 2083254, 2090604, 2101734, 2111184, 2139534, 2139954, 2147304, 2149194, 2156754, 2158644, 2158854, 2166204, 2168094] : List ℕ) := by
  have h0 : list22 = ([2154, 13284, 13494, 22734, 42054, 68304, 98334, 98544, 106104, 117654, 126684, 172254, 174354, 183594, 192834, 193044, 200604, 202704, 211734, 211944, 228954, 231054, 240294, 240504, 258984, 276204, 277884, 287334, 295104, 296784, 296994, 297204, 304554, 315684, 316104, 325134, 344244, 372384, 372594, 380154, 382254, 391494, 399054, 401154, 410184, 410394, 419634, 427404, 474654, 476544, 476754, 485784, 495234, 495444, 503004, 514134, 533034, 551934, 552354, 559704, 569154, 578604, 580494, 580704, 589734, 597504, 599394, 599604, 608634, 618084, 625854, 635304, 637194, 656304, 663654, 673104, 674784, 692004, 693894, 694104, 701454, 712584, 713004, 720354, 722034, 731484, 740934, 750804, 760044, 767604, 769284, 777054, 778944, 779154, 788184, 788394, 798054, 816744, 824304, 826404, 833754, 835854, 854754, 873654, 882684, 890454, 892134, 892344, 911034, 911454, 918804, 948834, 949254, 956604, 967734, 967944, 975504, 977394, 994404, 996294, 1005744, 1014984, 1015194, 1052784, 1070004, 1071684, 1090584, 1098354, 1117254] : List ℕ) ++ ([1128384, 1137834, 1155054, 1164504, 1166184, 1175844, 1176054, 1192854, 1194534, 1194744, 1194954, 1213434, 1213644, 1221204, 1232754, 1259004, 1268454, 1279584, 1287354, 1296804, 1317384, 1326834, 1336284, 1336494, 1346154, 1353504, 1362954, 1374294, 1374504, 1383744, 1412094, 1419654, 1421754, 1429104, 1430994, 1431204, 1449684, 1457454, 1466904, 1469004, 1478034, 1487484, 1487694, 1534734, 1534944, 1544184, 1553844, 1561404, 1563084, 1563294, 1563504, 1572744, 1572954, 1581984, 1591434, 1591644, 1591854, 1600884, 1601094, 1610334, 1610544, 1648134, 1655904, 1676484, 1684254, 1685934, 1686144, 1686354, 1693704, 1704834, 1705254, 1712604, 1723734, 1733184, 1733394, 1742634, 1750404, 1759854, 1761534, 1771194, 1771404, 1780644, 1789884, 1790094, 1799334, 1799544, 1808784, 1826004, 1827894, 1863804, 1865694, 1865904, 1874934, 1882704, 1884594, 1903284, 1903704, 1911054, 1931844, 1950744, 1958304, 1959984, 1960194, 1960404, 1969854, 1979094, 1988544, 1997784, 1997994, 2007444, 2015004, 2026344, 2045454, 2063934, 2064144, 2064354, 2081154, 2083254, 2090604, 2101734, 2111184, 2139534, 2139954, 2147304, 2149194, 2156754, 2158644, 2158854, 2166204, 2168094] : List ℕ) := rfl
  rw [h0, List.mem_append] at h; exact h

def H1 : Prop :=
  ∀ r ∈ ([2154, 13284, 13494, 22734, 42054, 68304, 98334, 98544, 106104, 117654, 126684, 172254, 174354, 183594, 192834, 193044, 200604, 202704, 211734, 211944, 228954, 231054, 240294, 240504, 258984, 276204, 277884, 287334, 295104, 296784, 296994, 297204, 304554, 315684, 316104, 325134, 344244, 372384, 372594, 380154, 382254, 391494, 399054, 401154, 410184, 410394, 419634, 427404, 474654, 476544, 476754, 485784, 495234, 495444, 503004, 514134, 533034, 551934, 552354, 559704, 569154, 578604, 580494, 580704, 589734, 597504, 599394, 599604, 608634, 618084, 625854, 635304, 637194, 656304, 663654, 673104, 674784, 692004, 693894, 694104, 701454, 712584, 713004, 720354, 722034, 731484, 740934, 750804, 760044, 767604, 769284, 777054, 778944, 779154, 788184, 788394, 798054, 816744, 824304, 826404, 833754, 835854, 854754, 873654, 882684, 890454, 892134, 892344, 911034, 911454, 918804, 948834, 949254, 956604, 967734, 967944, 975504, 977394, 994404, 996294, 1005744, 1014984, 1015194, 1052784, 1070004, 1071684, 1090584, 1098354, 1117254] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

def H2 : Prop :=
  ∀ r ∈ ([1128384, 1137834, 1155054, 1164504, 1166184, 1175844, 1176054, 1192854, 1194534, 1194744, 1194954, 1213434, 1213644, 1221204, 1232754, 1259004, 1268454, 1279584, 1287354, 1296804, 1317384, 1326834, 1336284, 1336494, 1346154, 1353504, 1362954, 1374294, 1374504, 1383744, 1412094, 1419654, 1421754, 1429104, 1430994, 1431204, 1449684, 1457454, 1466904, 1469004, 1478034, 1487484, 1487694, 1534734, 1534944, 1544184, 1553844, 1561404, 1563084, 1563294, 1563504, 1572744, 1572954, 1581984, 1591434, 1591644, 1591854, 1600884, 1601094, 1610334, 1610544, 1648134, 1655904, 1676484, 1684254, 1685934, 1686144, 1686354, 1693704, 1704834, 1705254, 1712604, 1723734, 1733184, 1733394, 1742634, 1750404, 1759854, 1761534, 1771194, 1771404, 1780644, 1789884, 1790094, 1799334, 1799544, 1808784, 1826004, 1827894, 1863804, 1865694, 1865904, 1874934, 1882704, 1884594, 1903284, 1903704, 1911054, 1931844, 1950744, 1958304, 1959984, 1960194, 1960404, 1969854, 1979094, 1988544, 1997784, 1997994, 2007444, 2015004, 2026344, 2045454, 2063934, 2064144, 2064354, 2081154, 2083254, 2090604, 2101734, 2111184, 2139534, 2139954, 2147304, 2149194, 2156754, 2158644, 2158854, 2166204, 2168094] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

def H3 : Prop :=
  ∀ r ∈ ([22944, 30504, 39954, 41844, 77754, 88884, 98754, 125004, 145584, 145794, 155034, 164694, 174144, 181704, 202284, 221394, 238404, 259404, 278304, 323454, 353484, 353904, 361254, 363144, 382044, 400734, 400944, 429504, 436854, 457434, 465204, 495654, 514554, 521904, 542484, 542694, 571044, 589944, 599184, 608844, 655884, 684234, 693684, 741144, 750384, 758154, 769704, 795954, 797844, 807084, 862104, 873234, 920484, 958494, 966054, 968154, 977604, 1005534, 1022754, 1032204, 1071894, 1109904, 1118934, 1138044, 1147284, 1147704, 1204194, 1230654, 1232544, 1251234, 1251654, 1270134, 1270554, 1289244, 1289454, 1308354, 1345734, 1355394, 1364844, 1365054, 1372404, 1383534, 1391304, 1392984, 1506384, 1506804, 1515834, 1582194, 1589754, 1618104, 1627554, 1629444, 1629654, 1667034, 1667244, 1714284, 1743054, 1769304, 1780434, 1790304, 1818654, 1828104, 1854354, 1884384, 1884804, 1892154, 1912734, 1922184, 1969644, 1988754, 2007234, 2052804, 2062254, 2082834, 2102154, 2109504, 2120634, 2158434, 2168304] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

def H4 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([3834, 4044, 4254, 32604, 60534, 60954, 79434, 79644, 79854, 96654, 117234, 136134, 155454, 162804, 173934, 183804, 202494, 221184, 266754, 278094, 334584, 344034, 370704, 372804, 391284, 419844, 438744, 438954, 457854, 476334, 493554, 523584, 561594, 570834, 571254, 618294, 627954, 637404, 674994, 675204, 769494, 797634, 807294, 816534, 835644, 854334, 871554, 873444, 892554, 899904, 929934, 939384, 939594, 986634, 986844, 996084, 996504, 1024854, 1034094, 1034304, 1053204, 1060554, 1072104, 1081134, 1088904, 1090794, 1091004, 1109484, 1156944, 1166394, 1166604, 1173954, 1185084, 1185294, 1203984, 1223304, 1270344, 1289034, 1307934, 1315704, 1364634, 1393194, 1393404, 1402434, 1402644, 1411884, 1450104, 1468584, 1468794, 1485804, 1487904, 1495254, 1514154, 1525284, 1544604, 1551954, 1570854, 1620204, 1648554, 1665354, 1667454, 1752294, 1761744, 1761954, 1788204, 1808994, 1816554, 1846584, 1847004, 1865484, 1931634, 1941084, 1941504, 1948854, 1967754, 1978884, 1986654, 1988334, 2017104, 2024454, 2026554, 2045034, 2073384, 2083044, 2130084, 2130294, 2177334, 2177544] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2705)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2705)).choose k) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h22a h22b h23 hrem q hq
  have hq' : q % 9450 ∈ ([2154, 3834, 4044, 4254] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 2705) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h
  · exact witness _ 21 (by decide) (by omega) (lift21 q (column21 _ h))
  · rcases split22 _ h with ha | hb
    · exact witness _ 22 (by decide) (by omega) (lift22 q (h22a _ ha))
    · exact witness _ 22 (by decide) (by omega) (lift22 q (h22b _ hb))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
