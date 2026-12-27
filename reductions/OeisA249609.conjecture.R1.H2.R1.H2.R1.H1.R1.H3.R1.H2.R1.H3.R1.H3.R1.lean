import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
import Mathlib.Tactic

/- Column-21 shared-orbit binary long-division proof and column-22/23 reduction
   for OeisA249609 progression 3240*q + 2705 on 4 classes mod 9450.
   Unconditionally proves 41/84 mod-198450 lifts via column 21 inline, and reduces the rest to
   H1 (238 finite column-22 checks), H2 (112 finite column-23 checks), and H3 (123 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1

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
private def orb4 : Orbit := (97987168125, 78096994496, [
  (37800,88880767496,0), (56700,94272653996,0), (393035,54501723778,1), (487535,35319050653,0), (619835,86853042778,0), (888300,37554155621,1), 
  (1111235,26298009778,0), (1338035,58649328778,0), (1701000,73430938871,1), (1738800,84214711871,0), (1757700,89606598371,0), (1795500,2403203246,0), 
  (1961735,49628287903,1), (2094035,3175111903,1), (2320835,35526430903,1), (2551500,22104326996,0), (2589300,32888099996,0), (2812235,72958566028,1), 
  (2944535,26505390028,1), (3039035,7322716903,1), (3171335,58856709028,1), (3458700,84940542746,1), (3496500,95724315746,0), (3889535,30652995028,0), 
  (4021835,82186987153,0), (4309200,33613930871,1), (4347000,44397703871,1), (4513235,21631954153,0), (4740035,53983273153,0), (5103000,64098827621,0), 
  (5140800,74882600621,0), (5363735,44962232278,0), (5496035,96496224403,0), (5722835,30860375278,0), (5953500,12772215746,1), (5991300,23555988746,0), 
  (6010200,28947875246,0), (6214235,68292510403,0), (6573335,54190653403,0), (7064735,91622788528,1), (7692300,18889933121,1), (7749000,35065592621,1), 
  (8274335,2864041528,0), (8542800,65550489371,1), (8765735,40296176653,0), (8898035,91830168778,1), (9393300,14223877496,0), (9412200,19615763996,0), 
  (9616235,63626454778,0), (9843035,95977773778,0), (9975335,49524597778,1), (10206000,50100660746,1), (10262700,66276320246,1), (10300500,77060093246,0), 
  (10599035,40503556903,1), (11094300,9557821871,0), (11113200,14949708371,1), (11151000,25733481371,1), (11449535,63833835028,0), (11963700,61610264621,1), 
  (12001500,72394037621,1), (12167735,35630121028,1), (12300035,87164113153,0), (12394535,67981440028,0), (12526835,21528264028,1), (12757500,92095161371,1), 
  (13150535,12507223153,0), (13664700,56944208996,1), (13868735,82290677278,1), (14458500,87429105746,1), (15078335,91519098403,0), (15309000,36102493871,1), 
  (15403500,63061926371,0), (15702035,82498057528,0), (15928835,16862208403,0), (16159500,82763050121,0), (16197300,93546823121,0), (16216200,951541496,0), 
  (16647035,86645662528,0), (17066700,47612097746,1), (17629835,63522764653,0), (17860500,78096994496,1)
])
private lemma orb4_ok : OrbitValid orb4 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (97987168125, 5051101628, [
  (302400,33151125503,1), (393035,64685301229,0), (525335,26942095729,0), (756000,26307577253,1), (850500,65709824753,1), (1016735,96725549854,1), 
  (1243535,46021078729,1), (1375835,8277873229,0), (1867235,78061327354,0), (2003400,56481403628,1), (2154600,21537831503,0), (2551500,89040102878,1), 
  (2717735,59397104854,0), (2853900,19152958628,0), (2944535,8692633729,0), (3005100,82196554628,1), (3076835,68936596354,1), (3568235,40732882354,1), 
  (3704400,79811681753,1), (3855600,44868109628,1), (3927335,50272373854,0), (4158000,72968133503,0), (4554900,42483236753,1), (4706100,7539664628,1), 
  (5103000,75041936003,0), (5269235,3404437354,0), (5496035,50687134354,1), (5859000,96298411628,0), (6252035,44984177479,0), (7106400,28485069878,0), 
  (7560000,21641521628,0), (7654500,61043769128,1), (7820735,45398937979,0), (7953035,7655732479,1), (7956900,89143793003,0), (8047535,92681634979,1), 
  (8108100,54200220878,1), (8179835,54938429479,1), (8671235,26734715479,1), (8807400,51815348003,0), (8958600,16871775878,1), (9521735,8070492979,1), 
  (9654035,68314455604,0), (9748535,55353189979,0), (9809100,77530499003,0), (9880835,17609984479,1), (10206000,47045602253,0), (10504535,49650233104,0), 
  (10508400,75145626128,1), (10599035,36688967479,0), (10731335,96932930104,0), (11222735,68729216104,1), (11510100,2873609003,0), (11812500,30973632878,0), 
  (11907000,70375880378,1), (12209400,488736128,1), (12663000,91632356003,0), (12923735,31400771104,1), (13282835,40940262604,0), (13774235,12736548604,1), 
  (13906535,72980511229,0), (14001035,60019245604,0), (14061600,86862610253,0), (14133335,22276040104,0), (14912100,49534165253,0), (15309000,19049268503,0), 
  (15475235,73395271729,0), (15607535,35652066229,1), (15702035,22690800604,0), (16065000,40305744128,1), (16159500,79707991628,0), (16458035,16987843729,1), 
  (16613100,72864443378,1), (16684835,64270540729,0), (16915500,2977299128,1), (17010000,42379546628,0), (17308535,96310789354,1), (17312400,70479570503,1), 
  (17403035,83349523729,0), (17463600,35535998378,0), (17535335,45606318229,0), (17860500,5051101628,0)
])
private lemma orb5_ok : OrbitValid orb5 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (141537020625, 24950515301, [
  (25200,72578846051,1), (109535,36650014393,0), (204035,90568879393,1), (210335,131906675893,1), (214200,5180264801,1), (283500,65389664051,1), 
  (298535,2950723768,1), (304835,44288520268,1), (308700,113017994801,0), (393035,56869588768,0), (472500,139528103426,0), (493835,10589229643,0), 
  (567000,105828812801,0), (588335,64508094643,1), (592200,11920122926,1), (661500,72129522176,1), (676535,77089163143,0), (686700,119757852926,1), 
  (756000,38430231551,0), (777335,30808804018,0), (781200,86058562301,1), (850500,4730940926,0), (871835,84727669018,0), (875700,52359271676,0), 
  (960035,97308737518,1), (966335,138646534018,1), (1134000,45170089676,1), (1149035,63609446893,1), (1155335,104947243393,1), (1228500,11470799051,1), 
  (1243535,117528311893,0), (1249835,17329087768,1), (1253700,59099129801,1), (1348200,25399839176,1), (1438835,125166817768,0), (1442700,133237569176,0), 
  (1527035,137747886268,0), (1627835,91467527143,0), (1631700,65838987926,1), (1701000,126048387176,1), (1905035,70349305018,0), (1911335,111687101518,1), 
  (1915200,106278136676,1), (1984500,24950515301,0)
])
private lemma orb6_ok : OrbitValid orb6 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (141537020625, 88604730926, [
  (8735,138346984768,1), (94500,54905440301,1), (103235,50728829143,0), (163800,115114839551,1), (189000,21206149676,1), (197735,104647694143,0), 
  (204035,4448470018,0), (258300,81415548926,0), (292235,17029538518,0), (352800,47716258301,1), (481235,124867268518,0), (487535,24668044393,0), 
  (567000,27946007801,1), (575735,37249112893,0), (636300,88155407051,0), (730800,54456116426,0), (859235,57468687268,0), (919800,128594555801,0), 
  (960035,11188328143,1), (1048235,23769396643,0), (1108800,61195974551,0), (1149035,119026058143,1), (1203300,27496683926,0), (1228500,75125014676,1), 
  (1243535,31407902518,0), (1392300,101635123301,0), (1417500,7726433426,1), (1432535,139245632518,1), (1512000,115564163426,0), (1527035,51627476893,0), 
  (1606500,81864872801,0), (1615235,64208545393,1), (1621535,105546341893,0), (1709735,118127410393,0), (1770300,108374981426,1), (1804235,30509254768,0), 
  (1959300,40976400176,1), (1984500,88604730926,1)
])
private lemma orb7_ok : OrbitValid orb7 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (293961504375, 269170153267, [
  (2264135,166801382381,1), (3341435,170845297256,1), (5212535,270698887631,0), (5496035,178933127006,0), (5953500,236507763892,0), (7367135,278786717381,0), 
  (7764035,32730050756,0), (8047535,234925794506,1), (9922500,214732837642,1), (10315535,88722718256,0), (12470135,96810548006,1), (15021635,152803215506,1), 
  (15702035,108942292631,0), (15876000,182070448267,1), (17573135,208795883006,1), (17860500,171182985142,1), (17970035,256700720756,1), (18253535,164934960131,1), 
  (18650435,212839797881,0), (23356535,276920295131,0), (23753435,30863628506,0), (23814000,138520595767,0), (25227635,82812381131,0), (26304935,86856296006,1), 
  (27783000,116745669517,1), (28176035,186709886381,1), (28459535,94944125756,1), (28856435,142848963506,1), (30330635,194797716131,0), (30727535,242702553881,1), 
  (31011035,150936793256,1), (32882135,250790383631,0), (33562535,206929460756,1), (33736500,84083280142,1), (33959435,254834298506,0), (35433635,12821546756,0), 
  (35721000,73195817017,0), (35830535,60726384506,1), (36510935,16865461631,0), (37985135,68814214256,0), (38665535,24953291381,1), (41674500,40533427642,0), 
  (44165435,184843464131,0), (45643500,18758501392,1), (46320035,192931293881,1), (46716935,240836131631,0), (48191135,292784884256,1), (48588035,46728217631,1), 
  (49268435,2867294756,0), (51597000,280057616392,1), (51819935,58859962256,0), (53294135,110808714881,1), (53581500,269170153267,0)
])
private lemma orb8_ok : OrbitValid orb8 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (293961504375, 196311187361, [
  (737100,117299312111,0), (2381400,189778709486,0), (4932900,119787875111,1), (5496035,227488476223,0), (5840100,271279147736,0), (7654500,280300188611,0), 
  (8221500,264746669861,0), (8391600,201288313361,1), (9465035,271038328723,1), (10035900,273767710736,1), (11449535,292813254973,0), (12757500,140318519861,1), 
  (13324500,124765001111,1), (15138900,133786041986,1), (15309000,70327685486,1), (15418535,42401603098,0), (17690400,63795207611,0), (18427500,278744836736,0), 
  (20979000,208754002361,1), (21149100,145295645861,0), (22793400,217775043236,1), (23356535,129501308098,1), (25515000,84325852361,1), (26252100,5313977111,0), 
  (27325535,173051160598,0), (28803600,229284647111,1), (29310035,194826086848,1), (30618000,238305687986,1), (31185000,222752169236,1), (32999400,231773210111,1), 
  (33279035,238375939348,0), (35550900,161782375736,1), (35721000,98324019236,0), (36288000,82770500486,0), (36458100,19312143986,0), (38102400,91791541361,1), 
  (38272500,28333184861,0), (38839500,12779666111,1), (39009600,243282813986,0), (40653900,21800706986,1), (40824000,252303854861,0), (41217035,31514139973,0), 
  (41391000,236750336111,1), (45186035,75063992473,0), (45756900,175780542611,1), (45927000,112322186111,1), (46664100,33310310861,0), (47170535,96838918723,1), 
  (49215600,257280980861,0), (51139535,140388771223,0), (51767100,187290146486,0), (53411400,259769543861,1), (53581500,196311187361,1)
])
private lemma orb9_ok : OrbitValid orb9 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (881884513125, 539075179921, [
  (393035,478333733303,0), (1073435,174106906553,0), (2094035,599651179553,0), (8727935,720035414678,1), (9068135,567922001303,1), (15309000,77135673046,0), 
  (16722635,231965996303,1), (22963500,287108176171,1), (23356535,352350231428,0), (24036935,48123404678,1), (24377135,777894504428,1), (25057535,473667677678,0), 
  (31011035,16394226428,0), (32712035,137711672678,1), (38272500,707053182421,1), (39686135,105982494428,0), (40366535,683640180803,1), (45927000,35141172421,0), 
  (47000435,804024415928,1), (47340635,651911002553,0), (54654935,468068410928,1), (55675535,11728170803,1), (61236000,455086178671,1), (62309435,132112405928,1), 
  (62649635,861883505678,1), (63330035,557656678928,0), (68890500,665058681796,1), (69283535,100383227678,0), (69963935,678040914053,1), (77958635,189971495678,1), 
  (84199500,203119174921,0), (85272935,6128904053,0), (86293535,431673177053,0), (91854000,413091678046,0), (92247035,856284238928,0), (92927435,552057412178,0), 
  (99901535,520328233928,0), (100581935,216101407178,1), (100922135,63987993803,0), (107163000,833036684296,1), (107556035,184372228928,1), (114817500,161124674296,0), 
  (115210535,730300737053,0), (123885635,819889005053,0), (130126500,581069680546,0), (130519535,58388727053,0), (131540135,483933000053,1), (137781000,791042183671,0), 
  (138174035,604317235178,1), (146508935,846018916553,1), (146849135,693905503178,1), (147529535,389678676428,1), (153090000,329102676796,0), (154503635,357949498178,1), 
  (160744500,539075179921,0)
])
private lemma orb10_ok : OrbitValid orb10 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1273833185625, 711740165569, [
  (393035,575710868267,1), (850500,1197009950569,1), (1530900,820925867194,1), (1871100,1269800418319,0), (2551500,893716334944,0), (2944535,29782360142,1), 
  (3402000,105152934319,1), (4082400,1002902036569,0), (4422600,177943402069,1), (5103000,1075692504319,0), (5496035,757687037642,1), (6633900,1184878205944,0), 
  (6974100,359919571444,0), (7654500,1257668673694,0), (8047535,211758529517,1), (9525600,541895740819,1), (10206000,165811657444,1), (10599035,939663207017,0), 
  (11056500,651081442444,0), (12077100,723871910194,0), (12757500,347787826819,0), (13150535,393734698892,0), (13608000,833057611819,1), (14288400,456973528444,1), 
  (14628600,905848079569,0), (15309000,529763996194,0), (15702035,1121639376392,1), (16159500,1015033781194,0), (16839900,638949697819,1), (17180100,1087824248944,0), 
  (17860500,711740165569,1)
])
private lemma orb11_ok : OrbitValid orb11 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1273833185625, 334447165267, [
  (393035,662037422381,0), (510300,1171537544392,1), (563135,164635892756,1), (1923935,6923212631,0), (2041200,1135142310517,0), (2551500,698399504017,0), 
  (2944535,844013591756,1), (3061800,261656697517,1), (3114635,346612062131,1), (4475435,188899382006,1), (4592700,225261463642,1), (4645535,965331038006,0), 
  (5103000,1062351842767,1), (5496035,1025989761131,0), (5613300,625609036267,1), (5666135,528588231506,1), (7026935,370875551381,0), (7144200,589213802392,0), 
  (7197035,1147307207381,1), (7654500,152470995892,1), (8047535,1207965930506,1), (8164800,989561375017,0), (8217635,710564400881,0), (9578435,552851720756,1), 
  (9695700,953166141142,1), (9748535,55450191131,0), (10206000,516423334642,0), (10599035,116108914256,0), (10716300,79680528142,0), (10769135,892540570256,1), 
  (12129935,734827890131,1), (12247200,43285294267,0), (12300035,237426360506,0), (12757500,880375673392,1), (13150535,298085083631,1), (13320635,1074516739631,1), 
  (14798700,407237633017,0), (14851535,419402529881,1), (15309000,1244328012142,1), (15702035,480061253006,1), (15872135,1256492909006,0), (17350200,771189971767,1), 
  (17860500,334447165267,1)
])
private lemma orb12_ok : OrbitValid orb12 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (1273833185625, 505998886223, [
  (189000,580137325598,0), (393035,90178760314,1), (468635,1039150784314,1), (506435,239803610689,0), (793800,53080420223,0), (1243535,575448545314,0), 
  (1356935,725073395689,1), (1432535,400212234064,1), (1644300,1023619990223,1), (1701000,1173244840598,0), (2169635,735857168689,1), (2283035,885482019064,1), 
  (2494800,720326374598,0), (2551500,869951224973,1), (2797200,1093714514723,1), (2944535,272154929689,0), (3133535,96918618439,0), (3402000,566657609348,0), 
  (3591000,640796048723,0), (3870635,432563553064,0), (3908435,907049565064,1), (4441500,337502433098,0), (4498200,487127283473,1), (4758935,118486164439,1), 
  (5103000,1233903563723,0), (5348700,183833667848,0), (5496035,454131099064,0), (5896800,780985097723,0), (6142500,1004748387473,1), (6199200,1154373237848,1), 
  (6459935,1089025734439,0), (6535535,764164572814,0), (7272635,1099809507439,0), (7310435,300462333814,1), (7386035,1249434357814,0), (7597800,174397866473,0), 
  (7654500,324022716848,0), (7900200,547786006598,1), (8047535,636107268439,0), (8236535,460870957189,1), (8448300,1144937436473,0), (8750700,244492390973,0), 
  (8973635,796515891814,1), (9824135,7952491189,0), (9861935,482438503189,0), (9937535,157577341564,1), (10149300,538350205223,1), (10395000,762113494973,1), 
  (11302200,608444729723,1), (11525135,978492061189,1), (11562935,179144887564,0), (11850300,1205596159598,1), (11907000,81387824348,0), (12152700,305151114098,1), 
  (12300035,514789822189,1), (12413435,664414672564,0), (12700800,902302543973,1), (12757500,1051927394348,1), (13003200,1857498473,1), (13150535,1000059607189,1), 
  (13226135,675198445564,0), (13263935,1149684457564,0), (13551300,599008928348,0), (13797000,822772218098,1), (13853700,972397068473,1), (14076635,1160468230564,0), 
  (14647500,519478602473,0), (15309000,142046547473,0), (15498000,216184986848,0), (15554700,365809837223,1), (15702035,1182035776564,1), (15891035,1006799465314,0), 
  (16102800,962961267098,0), (16159500,1112586117473,1), (16552535,393472375939,1), (16628135,68611214314,0), (16665935,543097226314,0), (17403035,878742160939,1), 
  (17478635,553880999314,1), (17516435,1028367011314,0), (17803800,356374035848,1), (17860500,505998886223,1)
])
private lemma orb13_ok : OrbitValid orb13 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (3821499556875, 1054769279708, [
  (222935,3284913524419,1), (393035,1052672513419,1), (1757700,779783068208,0), (2551500,2874530973458,1), (2661035,3135288674044,1), (2831135,903047663044,1), 
  (2944535,1962553360294,0), (5212535,223669964044,0), (5382635,1812928509919,0), (5496035,2872434207169,0), (5670000,1277184597833,1), (6463800,3371932503083,0), 
  (7654500,2692554804083,0), (7764035,1133550810919,0), (8047535,3782315054044,1), (8221500,3096946291583,1), (9015300,1370194639958,1), (9412200,2417568592583,1), 
  (10428935,3102937355044,1), (10485635,3632690203669,0), (10599035,870696344044,0), (11566800,3189956333708,0), (11963700,415830729458,0), (12867035,2953312504669,0), 
  (12980435,191318645044,0), (14515200,2235592423208,1), (15309000,508840771583,0), (15531935,1101199491919,0), (15588635,1630952340544,0), (15702035,2690458037794,1), 
  (16669800,3007980164333,1), (18083435,2011080338794,1), (18140135,2540833187419,0), (18427500,2732993952833,0), (19618200,2053616253833,0), (20979000,731256089708,0), 
  (22963500,2146626295958,1), (23356535,1598601021544,1), (24324300,824266131833,0), (24721200,1871640084458,1), (25737935,919223322544,1), (25794635,1448976171169,1), 
  (26082000,549279920333,1), (26875800,2644027825583,0), (28289435,1829104169419,1), (28346135,2358857018044,0), (30618000,3784411820333,1), (30727535,1679479319044,1), 
  (30897635,3268737864919,1), (31011035,506744005294,0), (31978800,2462051656208,0), (33392435,3648865863169,0), (34530300,460313793083,1), (35721000,3602435650958,1), 
  (35943935,737247153169,0), (36000635,1267000001794,1), (36288000,185327581583,1), (40030200,1325711576333,1), (40933535,1497503149669,1), (41103635,3086761695544,0), 
  (41391000,3351412208,0), (42184800,2098099317458,1), (42581700,3145473270083,1), (43485035,2407383996544,0), (43598435,3466889693794,1), (43768535,1234648682794,0), 
  (44736300,96361454333,0), (45927000,3238483312208,1), (46036535,3317264843419,1), (46320035,2144529529669,1), (46494000,3642874799708,1), (47287800,1916123148083,1), 
  (47684700,2963497100708,1), (48478500,1236745449083,0), (48701435,1465151830669,0), (49839300,3735884841833,0), (50236200,961759237583,1), (51030000,3056507142833,0), 
  (51252935,2375032677544,0), (51309635,2904785526169,0), (52787700,2781520931333,1), (53581500,1054769279708,1)
])
private lemma orb14_ok : OrbitValid orb14 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (11464498670625, 9164263698589, [
  (393035,10063396550252,1), (2041200,4214511891589,1), (4985735,4494925767377,1), (9695700,8581939956589,1), (19221300,769096418089,1), (21262500,7283843281714,1), 
  (22963500,10802049222964,0), (23356535,5150039977127,1), (25004700,5852297415964,0), (26875800,5136524483089,1), (27949235,11046067864877,0), (28917000,186772676089,1), 
  (36571500,4554200741089,0), (38272500,8072406682339,0), (41727335,5805154186877,1), (42184800,2406881942464,0), (45927000,975336076714,0), (46320035,236683404002,0), 
  (47968200,7490082940339,1), (50912735,6132711291752,0), (53581500,5342764141714,0), (55622700,393012334714,1), (57493800,11141738072464,1), (61236000,9710192206714,1), 
  (64690835,891797613752,0), (65148300,4044667466839,0), (67189500,10559414330464,1), (68890500,2613121601089,0), (69283535,6787825501502,0), (70931700,9127868464714,1), 
  (73876235,1219354718627,0), (78586200,2030797859089,0), (80457300,1315024926214,1), (87654335,7442939711252,1), (91854000,4250907125464,0), (92247035,1874468928377,0), 
  (96839735,7770496816127,0), (99508500,8618335190464,0), (101549700,3668583383464,1), (109204200,8036011448464,0), (111075300,7320238515589,0), (115210535,8425611025877,0), 
  (116858700,938940842839,1), (119803235,2857140243002,1), (120771000,6737914773589,0), (124513200,5306368907839,0), (126384300,4590595974964,1), (133581335,9080725235627,1), 
  (136080000,4008272232964,1), (137781000,7526478174214,0), (138174035,3512254452752,0), (141693300,1860953434339,1), (142766735,9408282340502,1), (143734500,8375700297964,1), 
  (149347800,6228381499339,1), (151389000,1278629692339,0), (155131200,11311582497214,1), (156544835,4167368662502,0), (157002300,10595809564339,1), (160744500,9164263698589,1)
])
private lemma orb15_ok : OrbitValid orb15 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (11464498670625, 11065584710612, [
  (393035,10855492409341,1), (1020600,1433612612,0), (5783400,9512721398612,1), (6804000,9913068971237,0), (6856835,10212509944216,0), (8898035,10612857516841,1), 
  (13437900,6783078857987,0), (16552535,3515786911216,0), (17743235,8526197441341,1), (22165835,7482867403591,0), (22963500,2876657088737,0), (23356535,1028779263091,1), 
  (23984100,3277004661362,1), (24207035,7883214976216,0), (25397735,1429126835716,1), (28746900,1323793776737,0), (29820335,385796797966,0), (30618000,147014548112,0), 
  (36401400,10058649906737,0), (37474835,4753224862966,0), (39293100,9282218250737,0), (40706735,10163982965716,1), (44055900,7329007366112,1), (45076500,7729354938737,1), 
  (45927000,6152228137487,0), (46320035,2666564787466,0), (48361235,3066912360091,0), (51710400,4599364825487,1), (54602100,3822933169487,1), (54825035,2423929894966,1), 
  (60438335,6391010387341,1), (61629035,11401420917466,1), (62256600,1093290628862,1), (67019400,10604578414862,0), (68040000,11004925987487,0), (68092835,10758438452341,0), 
  (68890500,9427799186237,0), (69283535,4304350311841,1), (71324735,4704697884466,0), (74673900,7874935874237,0), (76938035,8671778376841,0), (77565600,7098504218237,1), 
  (78979235,9072125949466,0), (82328400,5145293333612,0), (83401835,8028795911716,0), (84592535,1574707771216,0), (85220100,4368861677612,1), (86633735,1975055343841,0), 
  (91854000,1238871564362,1), (92247035,5942135836216,1), (92874600,1639219136987,1), (94288235,6342483408841,0), (98710835,5299153371091,1), (99508500,9973727694362,0), 
  (106365335,9666581436091,1), (107163000,7244085153737,1), (108183600,7644432726362,1), (108406535,10066929008716,0), (113967000,6091569414362,0), (114817500,4514442613112,1), 
  (115210535,7579921360591,1), (115838100,4914790185737,1), (121621500,3361926873737,0), (121674335,6936938895466,0), (122865035,482850754966,0), (123715535,7337286468091,0), 
  (124906235,883198327591,1), (128255400,231936760487,1), (129276000,632284333112,1), (130126500,10519656202487,0), (131147100,10920003775112,1), (131370035,240215862466,1), 
  (132560735,5250626392591,0), (138801600,8190361234487,0), (139024535,4607643927466,1), (140215235,9618054457591,1), (143564400,6237150349862,0), (144585000,6637497922487,1), 
  (152239500,3907855381862,1), (152292335,1477653814216,1), (155524235,6888411916966,1), (160744500,11065584710612,0)
])
private lemma orb16_ok : OrbitValid orb16 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (11464498670625, 6775465691789, [
  (393035,2879070285352,1), (6633900,9978246272789,1), (6974100,6908914882664,1), (14288400,3973032683414,1), (15309000,6229537183664,1), (15702035,8338355366602,0), 
  (21262500,4106481874289,1), (21942900,9432317764664,1), (22963500,224323594289,1), (23356535,11067997907227,0), (28917000,9565766955539,1), (36571500,3560553366164,0), 
  (37251900,8886389256539,1), (38665535,5062784317852,1), (45927000,5137680167414,0), (46320035,7792426858477,0), (52560900,8340460748414,0), (52901100,5271129358289,1), 
  (53581500,10596965248664,1), (60215400,2335247159039,1), (61629035,1787213269102,0), (67189500,2468696349914,1), (68210100,4725200850164,1), (69283535,4516855809727,1), 
  (75524400,1789318650914,0), (75864600,10184485931414,0), (83519100,4179272342039,0), (84592535,9976140890977,0), (91173600,9638557423289,1), (91854000,3499894643039,1), 
  (92247035,1241284760977,0), (105462000,6836124414914,0), (106142400,697461634664,0), (107556035,6700569842227,0), (113796900,6156746715914,1), (114137100,3087415325789,1), 
  (114817500,8413251216164,1), (115210535,9430212382852,0), (120771000,6290195906789,1), (121451400,151533126539,1), (121791600,8546700407039,0), (128425500,284982317414,1), 
  (129105900,5610818207789,1), (130126500,7867322708039,1), (130519535,3424998793477,1), (137100600,8000771898914,0), (137781000,1862109118664,1), (138174035,6154641334102,0), 
  (144414900,5064889699664,0), (144755100,1995558309539,0), (145435500,7321394199914,0), (152409600,7454843390789,1), (153483035,149427744727,1), (159043500,10657623971789,1), 
  (160744500,6775465691789,1)
])
private lemma orb17_ok : OrbitValid orb17 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (64965492466875, 42424081905173, [
  (340200,37680569756798,1), (2150735,16589848500664,1), (4305335,34051472930914,0), (7253735,13496253621289,0), (9072000,24206245393298,0), (13717535,915634445164,0), 
  (13834800,22762567782923,0), (14511335,27864283172164,1), (15309000,23862512628923,1), (15649200,19119000480548,1), (17459735,7309063862539,0), (18253535,34257712589539,0), 
  (18937800,16575378024173,0), (19614335,24770688292789,0), (23356535,31164117710164,1), (23923535,59693937153289,0), (25515000,11488133111423,1), (25855200,6744620963048,0), 
  (29143800,4200998506673,1), (29484000,64422978825173,1), (29820335,18583498534039,0), (30618000,5300943352673,0), (30958200,557431204298,1), (34587000,58235789066423,1), 
  (34923335,15489903654664,1), (35721000,64079246060798,1), (36061200,59335733912423,0), (38665535,21883333072039,0), (40026335,12396308775289,1), (41164200,53148544153673,1), 
  (44793000,45861409548923,1), (45927000,51704866543298,0), (48077735,53712987053164,0), (50232335,6209119016539,0), (53180735,50619392173789,0), (53974535,12602548433914,1), 
  (54658800,38230542179798,1), (54999000,33487030031423,1), (55335335,3115524137164,1), (56133000,39330487025798,0), (58283735,47525797294414,1), (59077535,9508953554539,1), 
  (59761800,32043352421048,0), (61576200,28399785118673,0), (64747535,34945178118289,1), (65541335,61893826845289,0), (68489735,41338607535664,0), (69283535,3321763795789,0), 
  (69967800,19668972903548,1), (70644335,58800231965914,0), (71782200,16025405601173,0), (73592735,38245012656289,0), (74386535,228168916414,1), (75070800,13481783144798,1), 
  (76545000,14581727990798,1), (76885200,9838215842423,0), (78695735,35151417776914,0), (79489535,62100066503914,1), (80056535,25664393480164,1), (80173800,7294593386048,0), 
  (81648000,8394538232048,1), (83798735,32057822897539,0), (84592535,59006471624539,1), (85159535,22570798600789,0), (85276800,1107403627298,0), (85953335,49519447327789,1), 
  (87091200,62429328791798,1), (91854000,60985651181423,0), (95365535,16383608842039,0), (95823000,48955004428298,1), (97297200,50054949274298,0), (99107735,22777038259414,0), 
  (99901535,49725686986414,0), (100468535,13290013962664,1), (100585800,47511326817923,1), (100926000,42767814669548,1), (101262335,40238662689664,1), (102400200,43867759515548,1), 
  (105571535,10196419083289,1), (105688800,41324137059173,0), (106029000,36580624910798,0), (107163000,42424081905173,1)
])
private lemma orb18_ok : OrbitValid orb18 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (194896477400625, 5148442824347, [
  (1020600,170965128358847,1), (4305335,1622543741821,1), (6346535,167439229276321,0), (10886400,149722443520472,0), (19614335,75868820846821,0), (23356535,184969600259446,1), 
  (25397735,155889808393321,1), (26195400,103318520329847,1), (27216000,74238728463722,0), (30618000,107237073843722,1), (31638600,78157281977597,0), (42525000,27834805273097,1), 
  (45927000,60833150653097,0), (50232335,29464897656196,1), (52273535,385105790071,1), (56813400,10510673948597,1), (65541335,103711174761196,1), (69283535,17915476773196,0), 
  (71324735,183732162307696,0), (77565600,133841989806347,0), (80850335,177957451866196,1), (84592535,92161753878196,0), (91854000,116517858481847,0), (92874600,87438066615722,0), 
  (101942735,137328239117071,1), (103761000,37115589911222,1), (107163000,70113935291222,1), (108183600,41034143425097,1), (115210535,45757830687571,0), (132560735,90924315926446,1), 
  (138801600,143122774444472,0), (144127535,56069813618821,1), (147869735,165170593031446,1), (148667400,121880089606097,0), (149688000,92800297739972,0), (159436535,130316090723821,1), 
  (161137535,73600184601946,0), (164997000,46396374549347,1), (169419600,50314928063222,0), (172704335,38745682294321,1), (174745535,9665890428196,1), (178487735,118766669840821,0), 
  (179285400,29072243224847,0), (180306000,194888928759347,1), (183708000,32990796738722,0), (184728600,3911004872597,0), (193796735,193012946945821,1), (194594400,177564797434847,1), 
  (203322335,187238236504321,0), (205363535,158158444638196,1), (207064535,101442538516321,1), (209105735,72362746650196,1), (209903400,131160874244222,1), (215346600,105999635891972,0), 
  (220672535,37508244342571,0), (222373535,175688815621321,1), (225212400,84756951053597,0), (229635000,88675504567472,1), (237682535,55038615325696,0), (239723735,25958823459571,0), 
  (241542000,9273235996847,0), (249249335,20184113018071,1), (251290535,186000798552571,0), (252991535,129284892430696,1), (255032735,100205100564571,1), (260253000,190764135586847,0), 
  (264558335,94430390123071,0), (271139400,140441658882347,1), (275562000,144360212396222,0), (276582600,115280420530097,1), (283609535,82880969240071,0), (285650735,53801177373946,1), 
  (286448400,94037735691722,0), (290871000,97956289205597,1), (291891600,68876497339472,1), (295176335,48026466932446,1), (300959735,128047454478946,1), (307200600,22472574148847,0), 
  (310485335,122272744037446,0), (317066400,1229889310472,1), (318087000,167046574844972,1), (321489000,5148442824347,1)
])
private lemma orb19_ok : OrbitValid orb19 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (194896477400625, 1, [
  (8727935,194339299442243,0), (9068135,115349510188868,1), (9748535,152266409082743,1), (23356535,111018477357743,1), (24377135,68945586998243,0), (25057535,105862485892118,1), 
  (53974535,18210630976493,1), (54995135,171034218017618,1), (69283535,166703185186493,1), (85613135,78226371636368,0), (86293535,115143270530243,1), (100581935,110812237699118,0), 
  (100922135,31822448445743,0), (115210535,27491415614618,0), (130519535,175983969824618,1), (131199935,18004391317868,0), (131540135,133911079465118,0), (146508935,166496945527868,0), 
  (161817935,120093022337243,1), (162838535,78020131977743,0), (177126935,73689099146618,1), (192776135,143191864103243,0), (193456535,180108762997118,1), (207064535,138860831272118,0), 
  (208085135,96787940912618,1), (208765535,133704839806493,1), (223053935,129373806975368,0), (223394135,50384017721993,1), (238362935,82969883784743,1), (238703135,3980094531368,0), 
  (252991535,194545539100868,0), (268980935,185058514804118,1), (269321135,106068725550743,1), (270001535,142985624444618,1), (283609535,101737692719618,0), (284289935,138654591613493,0), 
  (298918535,55333769528993,1), (299598935,92250668422868,1), (314227535,8929846338368,1), (315248135,161753433379493,0), (315928535,3773854872743,0), (321489000,1,1)
])
private lemma orb20_ok : OrbitValid orb20 := checkOrbit_sound (by decide +kernel)

private def orbitTable : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19, orb20]

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  valid_cons orb0_ok (valid_cons orb1_ok (valid_cons orb2_ok (valid_cons orb3_ok (valid_cons orb4_ok (valid_cons orb5_ok (valid_cons orb6_ok (valid_cons orb7_ok (valid_cons orb8_ok (valid_cons orb9_ok (valid_cons orb10_ok (valid_cons orb11_ok (valid_cons orb12_ok (valid_cons orb13_ok (valid_cons orb14_ok (valid_cons orb15_ok (valid_cons orb16_ok (valid_cons orb17_ok (valid_cons orb18_ok (valid_cons orb19_ok (valid_cons orb20_ok (fun _ h => nomatch h)))))))))))))))))))))

private def list21 : List ℕ := [7208, 7523, 7733, 16658, 16973, 26423, 26633, 35558, 45218, 54668, 63908, 64223, 64433, 73568, 73673, 83018, 83123, 83333, 92258, 92468, 101918, 102023, 102233, 120608, 130268, 130373, 139508, 139718, 139823, 149168, 149483, 158723, 158933, 168068, 168173, 177308, 186758, 186968, 196208, 196523, 196733]
private def list22 : List ℕ := [17183, 35768, 35873, 45533, 54458, 64118, 73358, 92573, 92783, 111473, 120818, 120923, 121133, 130058, 130583, 140033, 148958, 167858, 168383, 196418, 205868, 215318, 215633, 224558, 234323, 234533, 243458, 252908, 253433, 262568, 271808, 291023, 291233, 300158, 309608, 310133, 319373, 319583, 347408, 347723, 356858, 357068, 376073, 385523, 394868, 404318, 432668, 432983, 441908, 442433, 451358, 451673, 461018, 470783, 498608, 508583, 517718, 526958, 546173, 564758, 565283, 574418, 574523, 574733, 612218, 621458, 621668, 631223, 640358, 640673, 640883, 649808, 650333, 668708, 669233, 678158, 687923, 688133, 697058, 707033, 716273, 725408, 735383, 753968, 763208, 772973, 773183, 782423, 782633, 801218, 819908, 829673, 848258, 848573, 857918, 867158, 867683, 886583, 914933, 933833, 952208, 971318, 971423, 971633, 980873, 990218, 999668, 1009433, 1018358, 1018568, 1028018, 1028333, 1037573, 1047233, 1065608, 1113068, 1113383, 1122308, 1122833, 1132283, 1141208, 1141523, 1160633, 1169873, 1188668, 1207883, 1217018, 1226783, 1235708, 1236023, 1245158, 1245473, 1245683, 1264583, 1273508, 1301858, 1302068, 1302173, 1311833, 1330733, 1339973, 1349108, 1349318, 1358558, 1359083, 1387118, 1406018, 1415468, 1424918, 1434158, 1434683, 1443923, 1453268, 1463033, 1471958, 1481723, 1481933, 1490858, 1500518, 1500623, 1510073, 1510283, 1547558, 1557008, 1557533, 1566668, 1566983, 1576223, 1576433, 1585568, 1613708, 1613918, 1623368, 1623683, 1632608, 1642583, 1651718, 1660958, 1680383, 1698968, 1699073, 1708418, 1708523, 1717658, 1727633, 1746218, 1755458, 1765118, 1765223, 1765433, 1774883, 1784018, 1793468, 1812158, 1821818, 1821923, 1831058, 1831373, 1859933, 1878833, 1887758, 1897418, 1897523, 1897733, 1906868, 1907183, 1916108, 1916633, 1926083, 1944458, 1954433, 1963568, 1963673, 1973123, 1973333, 1982468, 1991918, 2001683, 2010608, 2010818, 2020268, 2020373, 2020583, 2029823, 2030033, 2067308, 2077283, 2095868, 2095973, 2105318, 2105633, 2114558, 2133458, 2133773, 2142908, 2152883, 2171573, 2171783]
private def list23 : List ℕ := [7418, 26108, 26318, 45008, 54983, 111158, 149273, 158618, 177623, 177833, 187073, 224768, 234218, 243983, 272333, 319268, 328508, 329033, 366833, 376283, 385733, 413768, 414083, 423008, 432773, 442223, 489473, 489683, 508058, 508268, 517823, 518033, 555308, 593318, 612533, 631118, 631433, 706718, 716483, 725933, 744308, 744623, 753758, 772868, 791768, 829883, 838808, 839333, 886373, 905168, 905483, 914618, 914723, 923858, 943073, 961658, 981083, 1009118, 1028123, 1037783, 1047023, 1066133, 1084823, 1085033, 1103933, 1160108, 1169768, 1207568, 1216808, 1226468, 1264058, 1283483, 1311623, 1321283, 1368323, 1368533, 1377983, 1396568, 1425233, 1434473, 1443608, 1500308, 1509968, 1519208, 1538108, 1566773, 1604783, 1633133, 1698758, 1708733, 1736873, 1746008, 1755983, 1803233, 1840823, 1850168, 1859408, 1868858, 1897208, 1906973, 1935323, 1944668, 1963883, 2029508, 2038958, 2039273, 2057858, 2077073, 2115083, 2124533, 2143118, 2162333]
private def listRem : List ℕ := [16868, 36083, 45323, 54773, 73883, 82808, 101708, 111368, 111683, 158408, 177518, 187283, 243773, 253223, 281258, 309818, 309923, 338483, 366308, 375968, 423218, 451883, 470258, 479708, 508373, 527483, 536933, 545858, 555518, 583973, 584183, 602768, 650123, 659468, 706508, 706823, 716168, 763733, 810668, 810983, 820118, 829568, 839123, 848783, 876608, 895508, 904958, 905273, 924383, 942758, 952418, 962183, 1037258, 1046708, 1056368, 1075058, 1093958, 1103408, 1103618, 1103723, 1113173, 1150658, 1150868, 1170083, 1179323, 1179533, 1198118, 1226573, 1236233, 1254818, 1283273, 1292408, 1302383, 1311518, 1320758, 1339658, 1368218, 1377773, 1406333, 1415258, 1425023, 1444133, 1462508, 1500833, 1519733, 1529183, 1538423, 1547768, 1595018, 1604468, 1623473, 1632923, 1642058, 1642373, 1661483, 1670408, 1680173, 1689308, 1699283, 1718183, 1736558, 1774673, 1802918, 1812368, 1822133, 1831583, 1840508, 1841033, 1878623, 1935008, 1953908, 2001368, 2039483, 2048618, 2058383, 2086208, 2095658, 2096183, 2105423, 2152358, 2162018, 2162123, 2180918]

private lemma col21_ok : checkRows21 orbitTable list21 [
  [(0,0,0),(0,0,1),(1,0,1),(3,0,1),(2,0,1),(11,0,11),(12,0,14),(15,0,8),(16,0,12),(4,0,33),(5,0,27),(8,0,20),(9,0,22),(10,0,9),(17,0,10),(13,0,27),(6,0,37),(14,0,38),(18,0,15),(19,0,6),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,1),(2,4,3),(11,8,18),(12,8,24),(15,40,48),(16,29,43),(4,2,39),(5,16,42),(8,42,11),(9,3,27),(10,8,20),(17,8,16),(13,52,4),(6,18,32),(14,67,28),(18,71,8),(19,28,30),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,1),(2,2,9),(11,2,15),(12,13,33),(15,6,18),(16,78,6),(4,61,8),(5,75,29),(8,34,3),(9,7,31),(10,15,26),(17,12,21),(13,64,17),(7,0,25),(14,36,69),(18,38,59),(19,44,50),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,1),(2,8,5),(11,26,27),(12,6,7),(15,24,42),(16,18,46),(4,9,14),(5,5,7),(8,16,18),(9,41,42),(10,18,37),(17,5,24),(13,74,75),(6,19,28),(14,4,7),(18,17,58),(19,10,22),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(11,3,6),(12,15,17),(15,4,25),(16,47,76),(4,11,21),(5,20,26),(8,5,6),(9,45,48),(10,27,44),(17,13,31),(13,47,51),(6,36,23),(14,72,75),(18,10,50),(19,31,47),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,1),(2,6,11),(11,29,22),(12,22,10),(15,30,58),(16,62,22),(4,22,81),(5,24,6),(8,22,1),(9,30,11),(10,42,16),(17,17,48),(13,41,24),(6,5,12),(14,76,45),(18,30,14),(19,39,65),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,1),(2,4,3),(11,23,18),(12,27,19),(15,54,29),(16,24,72),(4,73,64),(5,4,68),(8,14,48),(9,34,16),(10,45,22),(17,22,53),(13,48,35),(7,29,12),(14,43,8),(18,81,64),(19,61,3),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(11,17,1),(12,20,40),(15,7,51),(16,49,26),(4,30,67),(5,12,50),(8,0,8),(9,15,22),(10,48,35),(17,15,1),(13,58,16),(6,6,10),(14,13,30),(18,55,63),(19,23,51),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,1),(2,2,9),(11,9,15),(12,32,41),(15,59,53),(16,28,20),(4,6,28),(5,78,17),(8,9,49),(9,5,44),(10,15,10),(17,26,21),(13,59,76),(7,10,1),(14,58,42),(18,43,72),(19,48,5),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(11,4,1),(12,37,36),(15,23,31),(16,44,53),(4,17,7),(5,1,74),(8,25,43),(9,47,9),(10,31,38),(17,29,34),(13,49,44),(7,21,32),(14,63,9),(18,65,33),(19,57,21),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,1),(2,6,11),(11,5,22),(12,39,21),(15,17,36),(16,11,38),(4,52,19),(5,25,69),(8,0,45),(9,28,22),(10,42,1),(17,30,48),(13,37,2),(6,13,31),(14,27,15),(18,32,28),(19,45,18),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(11,12,1),(12,2,31),(15,57,15),(16,42,67),(4,53,25),(5,37,9),(8,42,36),(9,32,27),(10,48,11),(17,35,1),(13,9,62),(6,33,26),(14,12,1),(18,27,21),(19,75,42),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,1),(2,8,5),(11,7,27),(12,6,38),(15,27,42),(16,4,30),(4,27,79),(5,22,72),(8,34,26),(9,38,31),(10,53,17),(17,42,6),(13,19,72),(7,13,19),(14,57,48),(18,76,69),(19,12,63),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(11,25,6),(12,5,23),(15,5,37),(16,77,31),(4,36,62),(5,10,38),(8,9,35),(9,20,44),(10,6,36),(17,41,14),(13,38,66),(7,15,17),(14,73,33),(18,19,35),(19,73,49),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,1),(2,4,3),(11,8,18),(12,8,24),(15,22,48),(16,57,15),(4,60,5),(5,41,67),(8,5,29),(9,21,48),(10,8,39),(17,43,16),(13,81,31),(6,1,14),(14,17,52),(18,44,66),(19,1,60),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,1),(2,6,11),(11,20,22),(12,11,16),(15,33,11),(16,7,64),(4,41,45),(5,14,21),(8,25,28),(9,8,9),(10,23,4),(17,46,28),(13,30,33),(7,26,11),(14,77,80),(18,37,2),(19,80,67),(20,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(11,3,6),(12,15,17),(15,43,25),(16,74,48),(4,68,71),(5,45,52),(8,22,23),(9,10,11),(10,27,7),(17,49,31),(13,73,80),(6,21,4),(14,22,25),(18,67,25),(19,11,77),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(11,28,1),(12,20,26),(15,12,51),(16,35,8),(4,42,50),(5,28,34),(8,14,17),(9,13,16),(10,31,14),(17,54,34),(13,1,12),(7,2,7),(14,61,64),(18,31,74),(19,26,15),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,1),(2,2,9),(11,21,15),(12,13,1),(15,28,18),(16,60,50),(4,72,55),(5,32,15),(8,0,31),(9,46,22),(10,34,28),(17,47,38),(13,14,71),(6,22,2),(14,37,2),(18,9,73),(19,69,64),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,1),(2,0,1),(11,16,11),(12,18,9),(15,52,44),(16,23,10),(4,47,32),(5,19,81),(8,44,21),(9,49,25),(10,40,32),(17,52,45),(13,23,3),(7,4,3),(14,81,49),(18,60,41),(19,8,2),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,1),(2,8,5),(11,13,27),(12,25,3),(15,16,20),(16,40,45),(4,56,13),(5,23,59),(8,9,19),(9,35,44),(10,53,2),(17,3,6),(13,15,50),(7,18,34),(14,3,20),(18,80,4),(19,16,17),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,1),(2,0,1),(11,24,11),(12,29,4),(15,32,34),(16,21,27),(4,80,43),(5,53,13),(8,5,12),(9,36,48),(10,0,5),(17,4,10),(13,57,21),(6,9,35),(14,31,41),(18,23,29),(19,24,25),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(11,19,6),(12,34,12),(15,56,1),(16,69,75),(4,58,20),(5,31,77),(8,50,7),(9,43,50),(10,6,12),(17,11,14),(13,67,32),(7,31,28),(14,71,5),(18,70,79),(19,38,41),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(11,10,6),(12,34,28),(15,35,1),(16,25,61),(4,16,3),(5,47,36),(8,0,13),(9,6,22),(10,27,49),(17,9,31),(13,68,60),(6,27,25),(14,47,70),(18,68,36),(19,13,29),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,1),(2,4,3),(11,30,18),(12,42,30),(15,26,3),(16,3,55),(4,77,49),(5,30,3),(8,9,2),(9,51,44),(10,45,29),(17,18,53),(13,70,43),(7,23,14),(14,18,6),(18,54,47),(19,34,62),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(11,12,1),(12,2,31),(15,39,15),(16,71,39),(4,26,75),(5,63,33),(8,5,52),(9,52,48),(10,48,30),(17,20,1),(13,36,7),(6,15,8),(14,39,32),(18,1,77),(19,46,72),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,1),(2,0,1),(11,0,11),(12,0,14),(15,21,8),(16,56,41),(4,35,59),(5,55,79),(8,37,4),(9,33,4),(10,0,46),(17,19,10),(13,53,78),(6,16,3),(14,54,10),(18,26,42),(19,27,59),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(11,25,6),(12,5,23),(15,47,37),(16,19,5),(4,1,38),(5,35,64),(8,25,51),(9,39,9),(10,6,50),(17,23,14),(13,65,11),(7,37,6),(14,23,56),(18,75,11),(19,43,79),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,1),(2,4,3),(11,8,18),(12,8,24),(15,2,48),(16,2,73),(4,37,65),(5,65,18),(8,22,47),(9,40,11),(10,8,54),(17,25,16),(13,28,56),(6,34,42),(14,44,79),(18,18,34),(19,54,7),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,1),(2,6,11),(11,20,22),(12,11,16),(15,10,11),(16,34,36),(4,10,18),(5,40,46),(8,44,46),(9,24,25),(10,23,24),(17,27,28),(13,54,61),(7,16,36),(14,26,29),(18,13,52),(19,53,14),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(11,28,1),(12,20,26),(15,49,51),(16,63,66),(4,12,24),(5,54,61),(8,34,38),(9,29,31),(10,31,33),(17,32,34),(13,29,40),(7,27,30),(14,11,14),(18,5,45),(19,81,36),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,1),(2,6,11),(11,29,22),(12,22,10),(15,46,58),(16,33,52),(4,48,34),(5,73,58),(8,5,40),(9,14,48),(10,42,51),(17,33,48),(13,13,77),(6,24,29),(14,51,19),(18,56,39),(19,70,33),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,1),(2,4,3),(11,23,18),(12,27,19),(15,13,29),(16,79,14),(4,23,4),(5,57,43),(8,50,30),(9,18,50),(10,45,3),(17,39,53),(13,22,8),(7,5,22),(14,16,59),(18,24,6),(19,9,55),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,1),(2,8,5),(11,13,27),(12,25,3),(15,55,20),(16,68,17),(4,31,69),(5,49,8),(8,25,39),(9,1,9),(10,53,21),(17,36,6),(13,42,79),(7,8,20),(14,35,46),(18,49,57),(19,68,40),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,1),(2,0,1),(11,24,11),(12,29,4),(15,9,34),(16,51,81),(4,57,15),(5,80,39),(8,22,32),(9,2,11),(10,0,25),(17,40,10),(13,5,45),(6,39,20),(14,53,65),(18,78,3),(19,78,52),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,1),(2,4,3),(11,14,18),(12,27,35),(15,50,29),(16,37,1),(4,66,74),(5,66,2),(8,0,41),(9,37,22),(10,8,43),(17,37,16),(13,25,39),(6,40,17),(14,68,50),(18,22,48),(19,58,37),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(11,10,6),(12,34,28),(15,14,1),(16,54,32),(4,70,63),(5,71,62),(8,16,33),(9,23,42),(10,27,13),(17,44,31),(13,18,6),(6,11,7),(14,74,21),(18,40,12),(19,66,56),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(11,4,1),(12,37,36),(15,41,31),(16,16,80),(4,44,40),(5,56,51),(8,9,24),(9,26,44),(10,31,19),(17,50,34),(13,26,20),(7,35,9),(14,40,60),(18,7,62),(19,4,76),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,1),(2,6,11),(11,5,22),(12,39,21),(15,38,36),(16,70,65),(4,76,46),(5,76,44),(8,37,27),(9,12,4),(10,42,41),(17,51,48),(13,10,55),(6,30,41),(14,78,66),(18,61,53),(19,74,71),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(11,12,1),(12,2,31),(15,19,15),(16,13,9),(4,78,51),(5,11,60),(8,22,15),(9,17,11),(10,48,47),(17,2,1),(13,63,34),(6,43,38),(14,62,55),(18,51,46),(19,20,19),(20,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,1),(2,8,5),(11,7,27),(12,6,38),(15,45,42),(16,59,58),(4,54,29),(5,70,48),(8,14,10),(9,19,16),(10,53,52),(17,7,6),(13,69,46),(7,24,33),(14,34,24),(18,20,16),(19,35,32),(20,0,41),(0,0,0)]
] = true := by decide +kernel

private lemma column21 : ∀ r ∈ list21,
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 :=
  checkRows21_sound orbitTable_ok col21_ok

private lemma route (q : ℕ) (hq : q % 9450 ∈ ([7208, 7418, 7523, 7733] : List ℕ)) :
    q % 198450 ∈ list21 ∨ q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([7208, 7418, 7523, 7733] : List ℕ), ∀ j : Fin 231,
      (r0 + 9450 * j.val) % 198450 ∈ list21 ∨ r0 + 9450 * j.val ∈ list22 ∨
      r0 + 9450 * j.val ∈ list23 ∨ r0 + 9450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 9450) hq ⟨(q / 9450) % 231, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 9450 + 9450 * (q / 9450 % 231) = q % 2182950 := by omega
  have h2 : (q % 9450 + 9450 * (q / 9450 % 231)) % 198450 = q % 198450 := by omega
  rwa [h2, h1] at h

private lemma split22 (r : ℕ) (h : r ∈ list22) : r ∈ ([17183, 35768, 35873, 45533, 54458, 64118, 73358, 92573, 92783, 111473, 120818, 120923, 121133, 130058, 130583, 140033, 148958, 167858, 168383, 196418, 205868, 215318, 215633, 224558, 234323, 234533, 243458, 252908, 253433, 262568, 271808, 291023, 291233, 300158, 309608, 310133, 319373, 319583, 347408, 347723, 356858, 357068, 376073, 385523, 394868, 404318, 432668, 432983, 441908, 442433, 451358, 451673, 461018, 470783, 498608, 508583, 517718, 526958, 546173, 564758, 565283, 574418, 574523, 574733, 612218, 621458, 621668, 631223, 640358, 640673, 640883, 649808, 650333, 668708, 669233, 678158, 687923, 688133, 697058, 707033, 716273, 725408, 735383, 753968, 763208, 772973, 773183, 782423, 782633, 801218, 819908, 829673, 848258, 848573, 857918, 867158, 867683, 886583, 914933, 933833, 952208, 971318, 971423, 971633, 980873, 990218, 999668, 1009433, 1018358, 1018568, 1028018, 1028333, 1037573, 1047233, 1065608, 1113068, 1113383, 1122308, 1122833] : List ℕ) ∨ r ∈ ([1132283, 1141208, 1141523, 1160633, 1169873, 1188668, 1207883, 1217018, 1226783, 1235708, 1236023, 1245158, 1245473, 1245683, 1264583, 1273508, 1301858, 1302068, 1302173, 1311833, 1330733, 1339973, 1349108, 1349318, 1358558, 1359083, 1387118, 1406018, 1415468, 1424918, 1434158, 1434683, 1443923, 1453268, 1463033, 1471958, 1481723, 1481933, 1490858, 1500518, 1500623, 1510073, 1510283, 1547558, 1557008, 1557533, 1566668, 1566983, 1576223, 1576433, 1585568, 1613708, 1613918, 1623368, 1623683, 1632608, 1642583, 1651718, 1660958, 1680383, 1698968, 1699073, 1708418, 1708523, 1717658, 1727633, 1746218, 1755458, 1765118, 1765223, 1765433, 1774883, 1784018, 1793468, 1812158, 1821818, 1821923, 1831058, 1831373, 1859933, 1878833, 1887758, 1897418, 1897523, 1897733, 1906868, 1907183, 1916108, 1916633, 1926083, 1944458, 1954433, 1963568, 1963673, 1973123, 1973333, 1982468, 1991918, 2001683, 2010608, 2010818, 2020268, 2020373, 2020583, 2029823, 2030033, 2067308, 2077283, 2095868, 2095973, 2105318, 2105633, 2114558, 2133458, 2133773, 2142908, 2152883, 2171573, 2171783] : List ℕ) := by
  have h0 : list22 = ([17183, 35768, 35873, 45533, 54458, 64118, 73358, 92573, 92783, 111473, 120818, 120923, 121133, 130058, 130583, 140033, 148958, 167858, 168383, 196418, 205868, 215318, 215633, 224558, 234323, 234533, 243458, 252908, 253433, 262568, 271808, 291023, 291233, 300158, 309608, 310133, 319373, 319583, 347408, 347723, 356858, 357068, 376073, 385523, 394868, 404318, 432668, 432983, 441908, 442433, 451358, 451673, 461018, 470783, 498608, 508583, 517718, 526958, 546173, 564758, 565283, 574418, 574523, 574733, 612218, 621458, 621668, 631223, 640358, 640673, 640883, 649808, 650333, 668708, 669233, 678158, 687923, 688133, 697058, 707033, 716273, 725408, 735383, 753968, 763208, 772973, 773183, 782423, 782633, 801218, 819908, 829673, 848258, 848573, 857918, 867158, 867683, 886583, 914933, 933833, 952208, 971318, 971423, 971633, 980873, 990218, 999668, 1009433, 1018358, 1018568, 1028018, 1028333, 1037573, 1047233, 1065608, 1113068, 1113383, 1122308, 1122833] : List ℕ) ++ ([1132283, 1141208, 1141523, 1160633, 1169873, 1188668, 1207883, 1217018, 1226783, 1235708, 1236023, 1245158, 1245473, 1245683, 1264583, 1273508, 1301858, 1302068, 1302173, 1311833, 1330733, 1339973, 1349108, 1349318, 1358558, 1359083, 1387118, 1406018, 1415468, 1424918, 1434158, 1434683, 1443923, 1453268, 1463033, 1471958, 1481723, 1481933, 1490858, 1500518, 1500623, 1510073, 1510283, 1547558, 1557008, 1557533, 1566668, 1566983, 1576223, 1576433, 1585568, 1613708, 1613918, 1623368, 1623683, 1632608, 1642583, 1651718, 1660958, 1680383, 1698968, 1699073, 1708418, 1708523, 1717658, 1727633, 1746218, 1755458, 1765118, 1765223, 1765433, 1774883, 1784018, 1793468, 1812158, 1821818, 1821923, 1831058, 1831373, 1859933, 1878833, 1887758, 1897418, 1897523, 1897733, 1906868, 1907183, 1916108, 1916633, 1926083, 1944458, 1954433, 1963568, 1963673, 1973123, 1973333, 1982468, 1991918, 2001683, 2010608, 2010818, 2020268, 2020373, 2020583, 2029823, 2030033, 2067308, 2077283, 2095868, 2095973, 2105318, 2105633, 2114558, 2133458, 2133773, 2142908, 2152883, 2171573, 2171783] : List ℕ) := rfl
  rw [h0, List.mem_append] at h; exact h

def H1 : Prop :=
  ∀ r ∈ ([17183, 35768, 35873, 45533, 54458, 64118, 73358, 92573, 92783, 111473, 120818, 120923, 121133, 130058, 130583, 140033, 148958, 167858, 168383, 196418, 205868, 215318, 215633, 224558, 234323, 234533, 243458, 252908, 253433, 262568, 271808, 291023, 291233, 300158, 309608, 310133, 319373, 319583, 347408, 347723, 356858, 357068, 376073, 385523, 394868, 404318, 432668, 432983, 441908, 442433, 451358, 451673, 461018, 470783, 498608, 508583, 517718, 526958, 546173, 564758, 565283, 574418, 574523, 574733, 612218, 621458, 621668, 631223, 640358, 640673, 640883, 649808, 650333, 668708, 669233, 678158, 687923, 688133, 697058, 707033, 716273, 725408, 735383, 753968, 763208, 772973, 773183, 782423, 782633, 801218, 819908, 829673, 848258, 848573, 857918, 867158, 867683, 886583, 914933, 933833, 952208, 971318, 971423, 971633, 980873, 990218, 999668, 1009433, 1018358, 1018568, 1028018, 1028333, 1037573, 1047233, 1065608, 1113068, 1113383, 1122308, 1122833] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

def H2 : Prop :=
  ∀ r ∈ ([1132283, 1141208, 1141523, 1160633, 1169873, 1188668, 1207883, 1217018, 1226783, 1235708, 1236023, 1245158, 1245473, 1245683, 1264583, 1273508, 1301858, 1302068, 1302173, 1311833, 1330733, 1339973, 1349108, 1349318, 1358558, 1359083, 1387118, 1406018, 1415468, 1424918, 1434158, 1434683, 1443923, 1453268, 1463033, 1471958, 1481723, 1481933, 1490858, 1500518, 1500623, 1510073, 1510283, 1547558, 1557008, 1557533, 1566668, 1566983, 1576223, 1576433, 1585568, 1613708, 1613918, 1623368, 1623683, 1632608, 1642583, 1651718, 1660958, 1680383, 1698968, 1699073, 1708418, 1708523, 1717658, 1727633, 1746218, 1755458, 1765118, 1765223, 1765433, 1774883, 1784018, 1793468, 1812158, 1821818, 1821923, 1831058, 1831373, 1859933, 1878833, 1887758, 1897418, 1897523, 1897733, 1906868, 1907183, 1916108, 1916633, 1926083, 1944458, 1954433, 1963568, 1963673, 1973123, 1973333, 1982468, 1991918, 2001683, 2010608, 2010818, 2020268, 2020373, 2020583, 2029823, 2030033, 2067308, 2077283, 2095868, 2095973, 2105318, 2105633, 2114558, 2133458, 2133773, 2142908, 2152883, 2171573, 2171783] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

def H3 : Prop :=
  ∀ r ∈ ([7418, 26108, 26318, 45008, 54983, 111158, 149273, 158618, 177623, 177833, 187073, 224768, 234218, 243983, 272333, 319268, 328508, 329033, 366833, 376283, 385733, 413768, 414083, 423008, 432773, 442223, 489473, 489683, 508058, 508268, 517823, 518033, 555308, 593318, 612533, 631118, 631433, 706718, 716483, 725933, 744308, 744623, 753758, 772868, 791768, 829883, 838808, 839333, 886373, 905168, 905483, 914618, 914723, 923858, 943073, 961658, 981083, 1009118, 1028123, 1037783, 1047023, 1066133, 1084823, 1085033, 1103933, 1160108, 1169768, 1207568, 1216808, 1226468, 1264058, 1283483, 1311623, 1321283, 1368323, 1368533, 1377983, 1396568, 1425233, 1434473, 1443608, 1500308, 1509968, 1519208, 1538108, 1566773, 1604783, 1633133, 1698758, 1708733, 1736873, 1746008, 1755983, 1803233, 1840823, 1850168, 1859408, 1868858, 1897208, 1906973, 1935323, 1944668, 1963883, 2029508, 2038958, 2039273, 2057858, 2077073, 2115083, 2124533, 2143118, 2162333] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

def H4 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([16868, 36083, 45323, 54773, 73883, 82808, 101708, 111368, 111683, 158408, 177518, 187283, 243773, 253223, 281258, 309818, 309923, 338483, 366308, 375968, 423218, 451883, 470258, 479708, 508373, 527483, 536933, 545858, 555518, 583973, 584183, 602768, 650123, 659468, 706508, 706823, 716168, 763733, 810668, 810983, 820118, 829568, 839123, 848783, 876608, 895508, 904958, 905273, 924383, 942758, 952418, 962183, 1037258, 1046708, 1056368, 1075058, 1093958, 1103408, 1103618, 1103723, 1113173, 1150658, 1150868, 1170083, 1179323, 1179533, 1198118, 1226573, 1236233, 1254818, 1283273, 1292408, 1302383, 1311518, 1320758, 1339658, 1368218, 1377773, 1406333, 1415258, 1425023, 1444133, 1462508, 1500833, 1519733, 1529183, 1538423, 1547768, 1595018, 1604468, 1623473, 1632923, 1642058, 1642373, 1661483, 1670408, 1680173, 1689308, 1699283, 1718183, 1736558, 1774673, 1802918, 1812368, 1822133, 1831583, 1840508, 1841033, 1878623, 1935008, 1953908, 2001368, 2039483, 2048618, 2058383, 2086208, 2095658, 2096183, 2105423, 2152358, 2162018, 2162123, 2180918] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2705)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2705)).choose k) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro h22a h22b h23 hrem q hq
  have hq' : q % 9450 ∈ ([7208, 7418, 7523, 7733] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 2705) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h
  · exact witness _ 21 (by decide) (by omega) (lift21 q (column21 _ h))
  · rcases split22 _ h with ha | hb
    · exact witness _ 22 (by decide) (by omega) (lift22 q (h22a _ ha))
    · exact witness _ 22 (by decide) (by omega) (lift22 q (h22b _ hb))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
