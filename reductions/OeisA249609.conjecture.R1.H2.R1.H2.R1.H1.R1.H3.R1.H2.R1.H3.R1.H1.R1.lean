import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
import Mathlib.Tactic

/- Column-21 shared-orbit binary long-division proof and column-22/23 reduction
   for OeisA249609 progression 3240*q + 2705 on 2 classes mod 9450.
   Unconditionally proves 22/42 mod-198450 lifts via column 21 inline, and reduces the rest to
   H1 (108 finite column-22 checks), H2 (64 finite column-23 checks), and H3 (48 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1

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
  (1175,9743678732,0), (2520,2917525549,1), (3695,2105172857,0), (5040,9028330249,0), (6215,5160575207,1), (7560,4445226724,0), 
  (8735,8215977557,0), (10080,10556031424,0), (11255,577471682,0), (12600,5972927899,1), (13775,3632874032,1), (15120,1389824374,0), 
  (16295,6688276382,1), (17640,7500629074,0)
])
private lemma orb2_ok : OrbitValid orb2 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (19249034805, 11568293719, [
  (22680,3318707374,1), (45360,14318155834,1), (64175,17767707767,1), (68040,6068569489,0), (90720,17068017949,1), (113400,8818431604,1), 
  (136080,568845259,1), (158760,11568293719,0)
])
private lemma orb3_ok : OrbitValid orb3 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (97987168125, 71460826496, [
  (283500,54351955871,1), (846635,83223888403,0), (850500,20134214621,0), (1134000,3025343996,1), (1701000,66794770871,1), (2264135,89445295903,1), 
  (2835000,96346456496,1), (3114635,14788405903,1), (3398135,55227554653,1), (3685500,45019844621,0), (3965135,38118684028,1), (4252500,10802103371,1), 
  (4815635,61448962153,0), (5099135,3900942778,0), (5103000,57462659621,0), (5386500,40353788996,0), (5949635,27231220903,1), (6237000,87014345246,0), 
  (6800135,50561499028,1), (7087500,35687733371,0), (7654500,1469992121,1), (7938000,82348289621,1), (8501135,97222055278,1), (8505000,48130548371,1), 
  (9351635,22565165278,0), (9355500,94791104621,1), (9918635,5456294653,0), (10206000,43464492746,0), (10489500,26355622121,1), (10769135,28786572778,0), 
  (11619635,52116850903,1), (11903135,92555999653,0), (12470135,75447129028,1), (13320635,790239028,0), (13604135,41229387778,0), (13608000,34132381496,1), 
  (13891500,17023510871,1), (14171135,24120517153,1), (14458500,80792937746,0), (15592500,12357455246,0), (15872135,70781073403,1), (16155635,13233054028,0), 
  (17006135,36563332153,1), (17860500,71460826496,1)
])
private lemma orb4_ok : OrbitValid orb4 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (97987168125, 73901344628, [
  (279635,10144295479,1), (563135,69247666729,0), (567000,16353325253,1), (850500,36572899628,1), (2264135,31919221729,1), (2268000,39683603378,0), 
  (2551500,59903177753,0), (2831135,52138796104,1), (3114635,13254999229,1), (3965135,92577944854,1), (3969000,63013881503,0), (4252500,83233455878,1), 
  (4532135,14810351104,1), (4819500,25685436503,0), (5103000,45905010878,0), (5382635,94133296729,1), (5666135,55249499854,0), (6520500,49015714628,0), 
  (6804000,69235289003,0), (7083635,56804851729,0), (7371000,11687269628,1), (7934135,38140629229,0), (9068135,78579777979,0), (9072000,35017547753,1), 
  (9355500,55237122128,0), (9635135,812184229,1), (9918635,59915555479,0), (9922500,95676270878,1), (11056500,78567400253,0), (11619635,22587110479,1), 
  (12757500,3910510253,1), (13037135,24142462354,0), (13320635,83245833604,1), (13608000,64569233378,1), (15021635,45917388604,0), (15025500,67679937128,1), 
  (15588635,66136962979,1), (16159500,50571066503,0), (16439135,47472740479,1), (16722635,8588943604,0), (16726500,91010215253,1), (17289635,28808517979,0), 
  (17577000,53681770253,0), (17860500,73901344628,0)
])
private lemma orb5_ok : OrbitValid orb5 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (141537020625, 91300674176, [
  (27635,122171325268,0), (31500,80067577301,0), (94500,57601383551,0), (126000,46368286676,0), (185135,23320072768,1), (189000,23902092926,1), 
  (279635,77238937768,1), (283500,131739822926,0), (311135,853879018,0), (315000,120506726051,1), (374135,131157802768,1), (378000,98040532301,0), 
  (468635,43539647143,0), (472500,64341241676,0), (500135,108691609018,1), (504000,53108144801,1), (567000,30641951051,0), (594635,21073453393,1), 
  (598500,19408854176,1), (689135,74992318393,1), (756000,104780390426,0), (878135,41293027768,1), (882000,59848002926,0), (972635,95211892768,1), 
  (976500,26148712301,0), (1035635,83978795893,1), (1130135,137897660893,0), (1224635,50279505268,1), (1256135,115431467143,0), (1319135,104198370268,0), 
  (1413635,16580214643,0), (1417500,10422376676,0), (1445135,81732176518,1), (1449000,140726300426,0), (1508135,70499079643,0), (1543500,107027009801,1), 
  (1697135,36799789018,1), (1728635,101951750893,0), (1732500,39628428551,1), (1795500,17162234801,0), (1823135,14333595268,1), (1827000,5929137926,0), 
  (1890000,124999964801,1), (1984500,91300674176,1)
])
private lemma orb6_ok : OrbitValid orb6 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (293961504375, 182070448267, [
  (563135,281897421131,1), (3114635,43928584256,1), (5666135,99921251756,0), (7367135,137249696756,1), (8217635,155913919256,0), (9918635,193242364256,1), 
  (11907000,116745669517,0), (12470135,249235031756,1), (15021635,11266194881,1), (15872135,29930417381,0), (17860500,84083280142,0), (18423635,85923084881,1), 
  (20124635,123251529881,1), (22676135,179244197381,0), (26078135,253901087381,1), (27779135,291229532381,0), (28629635,15932250506,0), (29767500,18758501392,0), 
  (30330635,53260695506,1), (31181135,71924918006,0), (35721000,280057616392,0), (37985135,221238698006,0), (41387135,1934083631,0), (43088135,39262528631,0), 
  (43938635,57926751131,0), (47628000,214732837642,0), (53294135,263233198631,0), (53581500,182070448267,0)
])
private lemma orb7_ok : OrbitValid orb7 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (293961504375, 99568300736, [
  (1701000,52907744486,1), (5103000,253548136361,0), (6804000,206887580111,0), (7367135,75063992473,1), (10206000,113566467611,0), (13320635,140388771223,1), 
  (15309000,267546303236,0), (17010000,220885746986,1), (20412000,127564634486,0), (22963500,57573800111,0), (24664500,10913243861,0), (25227635,271038328723,1), 
  (25515000,281544470111,1), (27216000,234883913861,0), (29767500,164893079486,1), (30618000,141562801361,1), (31181135,42401603098,0), (32319000,94902245111,0), 
  (39973500,178891246361,0), (40824000,155560968236,1), (43088135,173051160598,0), (43375500,85570133861,0), (45076500,38909577611,0), (47628000,262880247611,0), 
  (48478500,239549969486,1), (49041635,238375939348,0), (52731000,122898578861,0), (53581500,99568300736,1)
])
private lemma orb8_ok : OrbitValid orb8 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (881884513125, 77135673046, [
  (563135,171307273178,1), (8217635,717235781303,0), (13320635,199303606928,1), (22963500,707053182421,1), (28629635,409276110053,1), (31181135,591252279428,0), 
  (36284135,73320105053,0), (38835635,255296274428,1), (45927000,455086178671,1), (54144635,465268777553,0), (59247635,829221116303,1), (61799135,129312772553,1), 
  (68890500,203119174921,0), (69453635,675241280678,0), (91854000,833036684296,1), (92417135,549257778803,0), (97520135,31325604428,0), (100071635,213301773803,0), 
  (105174635,577254112553,1), (107726135,759230281928,1), (114817500,581069680546,0), (120483635,787226615678,0), (128138135,451270610678,1), (130689635,633246780053,1), 
  (135792635,115314605678,0), (137781000,329102676796,0), (143447135,661243113803,0), (151101635,325287108803,0), (160744500,77135673046,0)
])
private lemma orb9_ok : OrbitValid orb9 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (1273833185625, 396314805319, [
  (563135,211758529517,0), (2551500,578290974694,1), (3114635,939663207017,1), (5103000,760267144069,0), (5666135,393734698892,1), (7654500,942243313444,1), 
  (8217635,1121639376392,0), (10206000,1124219482819,0), (10769135,575710868267,1), (12757500,32362466569,0), (13320635,29782360142,1), (15309000,214338635944,1), 
  (15872135,757687037642,1), (17860500,396314805319,1)
])
private lemma orb10_ok : OrbitValid orb10 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1273833185625, 625609036267, [
  (563135,310216828256,0), (2551500,989561375017,1), (3114635,492192997631,1), (5103000,79680528142,1), (5666135,674169167006,1), (7654500,443632866892,1), 
  (8217635,856145336381,0), (10206000,807585205642,0), (10769135,1038121505756,1), (12757500,1171537544392,1), (13320635,1220097675131,0), (15309000,261656697517,1), 
  (15872135,128240658881,0), (17860500,625609036267,1)
])
private lemma orb11_ok : OrbitValid orb11 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1273833185625, 1198856301473, [
  (279635,711593679439,1), (563135,448739212564,0), (567000,147438433973,1), (1130135,1196863464439,1), (2268000,814684388348,0), (2831135,893569848814,1), 
  (3118500,511390772723,0), (3402000,1259515024598,0), (3681635,105006448189,0), (4252500,956221408973,1), (4819500,1178636727098,0), (5382635,1075546018189,0), 
  (5670000,875343111473,1), (6233135,286982617564,1), (6516635,24128150689,1), (7654500,1016880132098,0), (8217635,994667720689,0), (8221500,1239295450223,0), 
  (8505000,713586516473,1), (9068135,206104320064,0), (9355500,410292900848,1), (9918635,691374105064,1), (9922500,632708218973,1), (10206000,106999285223,0), 
  (10485635,165665171314,1), (10769135,1176643890064,0), (11336135,650934956314,0), (11619635,388080489439,1), (12470135,873350274439,1), (12757500,470951623973,0), 
  (13320635,84786873814,0), (13324500,693366942098,0), (13608000,167658008348,0), (13887635,832911125689,0), (14171135,570056658814,0), (14738135,44347725064,1), 
  (15021635,1055326443814,0), (15876000,1057319280848,1), (16159500,531610347098,1), (16439135,1014887295064,1), (16726500,754025665223,0), (17010000,228316731473,0), 
  (17577000,450732049598,1), (17860500,1198856301473,1)
])
private lemma orb12_ok : OrbitValid orb12 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (3821499556875, 2623808251208, [
  (2551500,622070388083,1), (4815635,2395252251919,0), (7367135,3305133098794,1), (7654500,440094218708,1), (9355500,1653268681208,0), (10769135,696808004419,1), 
  (12757500,258118049333,0), (14458500,1471292511833,1), (15021635,2213276082544,0), (15309000,2077879743083,0), (15872135,2516569698169,1), (17010000,3291054205583,1), 
  (17573135,3123156929419,0), (18423635,3426450545044,1), (19561500,1289316342458,0), (20412000,1895903573708,1), (20975135,514831835044,1), (22676135,1121419066294,1), 
  (23526635,1424712681919,0), (24664500,1107340173083,1), (26078135,2334593528794,1), (27779135,2941180760044,0), (28066500,3533689098083,0), (28629635,3244474375669,0), 
  (29767500,925364003708,1), (30330635,29562050044,0), (31181135,332855665669,0), (32319000,2745125697458,0), (33169500,3351712928708,0), (33732635,1242736512544,1), 
  (35433635,1849323743794,0), (36284135,2152617359419,1), (37422000,2563149528083,0), (37985135,2759204590669,1), (38272500,3169736759333,0), (39973500,561411664958,1), 
  (40824000,1167998896208,0), (43088135,757466727544,1), (45076500,379435495583,1), (45639635,1667347574419,0), (46490135,1970641190044,0), (47628000,2199197189333,1), 
  (48478500,2805784420583,1), (53581500,2623808251208,1)
])
private lemma orb13_ok : OrbitValid orb13 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (11464498670625, 514329780964, [
  (7654500,4881757845964,0), (8217635,5805154186877,1), (15309000,9249185910964,0), (17860500,3061996152214,1), (22963500,2152115305339,1), (25515000,7429424217214,1), 
  (30618000,6519543370339,0), (31181135,891797613752,0), (38272500,10886971435339,0), (45927000,3789900829714,0), (54144635,7442939711252,1), (61236000,1060258289089,0), 
  (63787500,6337567200964,0), (71442000,10704995265964,1), (77108135,2529583138127,1), (86751000,7975352725339,1), (94405500,878282119714,0), (100071635,9080725235627,1), 
  (109714500,9613138249714,1), (114817500,8703257402839,1), (117369000,2516067644089,0), (123035135,4167368662502,0), (132678000,11250923774089,1), (145435500,3243972321589,0), 
  (145998635,10718510760002,1), (147987000,8521281233464,1), (153090000,7611400386589,0), (155641500,1424210627839,0), (160744500,514329780964,1)
])
private lemma orb14_ok : OrbitValid orb14 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (11464498670625, 9039583358237, [
  (7654500,6309940817612,1), (10769135,9011467226341,1), (12757500,8311678680737,1), (15309000,3580298276987,1), (15872135,4280086822591,0), (18423635,1914396620716,0), 
  (22963500,850655736362,1), (23526635,8647514887591,0), (30618000,9585511866362,0), (31181135,1550444281966,0), (33732635,10649252750716,0), (35721000,122751058862,0), 
  (38835635,5917872346966,1), (41387135,3552182145091,0), (43375500,8857607188862,1), (46490135,10285300411966,0), (54144635,3188229806341,0), (56696135,822539604466,0), 
  (58684500,3398322107612,0), (61799135,7555657871341,0), (66339000,668679566987,0), (69453635,458587265716,0), (72005135,9557395734466,1), (73993500,9403535696987,0), 
  (76545000,4672155293237,0), (77108135,4826015330716,1), (79659635,2460325128841,1), (84199500,1942512752612,0), (89302500,3944250615737,1), (91854000,10677368882612,1), 
  (92417135,2096372790091,0), (99508500,7947726341987,1), (102623135,4098110653216,1), (110277635,8465538718216,1), (112266000,7219821664487,1), (127575000,1760536583237,0), 
  (135229500,10495392713237,1), (137781000,5764012309487,0), (145998635,9739371903841,1), (148550135,7373681701966,1), (153090000,304727228237,0), (156204635,276611096341,0), 
  (158193000,2306465091362,0), (160744500,9039583358237,0)
])
private lemma orb15_ok : OrbitValid orb15 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (11464498670625, 8037167132789, [
  (2551500,2213929712789,1), (7654500,2031953543414,1), (8217635,8338355366602,0), (10206000,7673214794039,1), (15309000,7491238624664,0), (17860500,1668001204664,0), 
  (31181135,5062784317852,1), (38272500,940096527164,1), (40824000,6581357777789,0), (45927000,6399381608414,0), (54144635,1787213269102,0), (68890500,11312738181539,0), 
  (71442000,5489500761539,0), (76545000,5307524592164,1), (77108135,9976140890977,0), (84199500,10766809673414,1), (86751000,4943572253414,0), (91854000,4761596084039,0), 
  (100071635,6700569842227,0), (109714500,9856928826539,1), (117369000,3851715237164,0), (122472000,3669739067789,1), (123035135,3424998793477,1), (130126500,9129024149039,1), 
  (132678000,3305786729039,0), (140332500,8765071810289,0), (145998635,149427744727,1), (155641500,8219143302164,1), (160744500,8037167132789,1)
])
private lemma orb16_ok : OrbitValid orb16 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (64965492466875, 14306741779298, [
  (1701000,55554673504298,1), (2264135,45050921390914,1), (5666135,21333360649039,0), (7367135,41957326511539,1), (10206000,1932362261798,0), (10769135,18239765769664,0), 
  (11907000,43180293986798,0), (15872135,15146170890289,1), (17010000,36993104228048,0), (17573135,35770136752789,1), (20412000,54523475211173,1), (22676135,32676541873414,1), 
  (25515000,48336285452423,1), (26078135,8958981131539,0), (27216000,24618724710548,1), (31181135,5865386252164,1), (42525000,6057155434298,0), (45927000,23587526417423,0), 
  (46490135,61550094080914,0), (47628000,64835458142423,0), (48191135,17208567476539,0), (51593135,58456499201539,0), (52731000,58648268383673,0), (56133000,11213146899923,0), 
  (57834000,52461078624923,0), (61236000,5025957141173,1), (63500135,7927782838414,0), (66339000,63804259849298,1), (68603135,4834187959039,1), (72005135,46082119684039,0), 
  (73143000,33899509348673,0), (76545000,51429880331798,1), (78809135,63612490667164,0), (86751000,39055500814298,1), (87314135,36801335045914,1), (92417135,33707740166539,0), 
  (93555000,9150750313673,1), (94118135,54331706029039,0), (96957000,26681121296798,1), (97520135,30614145287164,1), (99221135,51238111149664,1), (103761000,61741863263048,0), 
  (104324135,48144516270289,1), (107163000,14306741779298,1)
])
private lemma orb17_ok : OrbitValid orb17 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (194896477400625, 20410177562597, [
  (5103000,69907695632597,0), (15309000,168902731772597,1), (15872135,104329893737071,1), (20412000,23503772441972,1), (26078135,153827411807071,0), (30618000,122498808581972,0), 
  (31181135,178576170842071,1), (35721000,171996326651972,0), (46490135,57925970546446,1), (56696135,107423488616446,1), (61799135,132172247651446,0), (76545000,178183516410722,1), 
  (77108135,11522047355821,1), (81648000,32784557080097,0), (91854000,131779593220097,0), (92417135,85768324460821,0), (102623135,135265842530821,0), (117932135,14615642235196,0), 
  (137781000,187464301048847,0), (142884000,42065341718222,1), (148550135,163108196445196,0), (153090000,141060377858222,0), (163859135,42457996149571,0), (168399000,94656454667597,1), 
  (173502000,144153972737597,0), (179168135,116704273254571,0), (183708000,48252531476972,1), (184271135,141453032289571,0), (199580135,20802831993946,1), (209786135,70300350063946,1), 
  (214889135,95049109098946,1), (219429000,4942203165722,0), (230198135,169295386203946,1), (234738000,153434757375722,1), (244944000,57533316115097,0), (255713135,98142703978321,0), 
  (260253000,11129392924472,1), (265356000,60626910994472,0), (280665000,14222987803847,0), (286331135,51738780787696,1), (301640135,125985057892696,0), (306743135,150733816927696,1), 
  (311283000,116311618823222,0), (321489000,20410177562597,1)
])
private lemma orb18_ok : OrbitValid orb18 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (194896477400625, 1, [
  (31181135,48321621135743,0), (36284135,32853646738868,0), (46490135,1917697945118,0), (51593135,181346200948868,1), (61799135,150410252155118,0), (82211135,88538354567618,1), 
  (97520135,42134431376993,1), (107726135,11198482583243,0), (123035135,159691036793243,0), (128138135,144223062396368,0), (143447135,97819139205743,1), (158756135,51415216015118,1), 
  (168962135,20479267221368,0), (174065135,5011292824493,0), (184271135,168971821431368,1), (199580135,122567898240743,0), (214889135,76163975050118,1), (219992135,60696000653243,0), 
  (276125135,85444759688243,0), (281228135,69976785291368,1), (291434135,39040836497618,1), (311846135,172065416310743,1), (321489000,1,1)
])
private lemma orb19_ok : OrbitValid orb19 := checkOrbit_sound (by decide +kernel)

private def orbitTable : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19]

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  valid_cons orb0_ok (valid_cons orb1_ok (valid_cons orb2_ok (valid_cons orb3_ok (valid_cons orb4_ok (valid_cons orb5_ok (valid_cons orb6_ok (valid_cons orb7_ok (valid_cons orb8_ok (valid_cons orb9_ok (valid_cons orb10_ok (valid_cons orb11_ok (valid_cons orb12_ok (valid_cons orb13_ok (valid_cons orb14_ok (valid_cons orb15_ok (valid_cons orb16_ok (valid_cons orb17_ok (valid_cons orb18_ok (valid_cons orb19_ok (fun _ h => nomatch h))))))))))))))))))))

private def list21 : List ℕ := [9623, 11198, 19073, 30098, 37973, 39548, 48998, 56873, 66323, 67898, 85223, 86798, 96248, 113573, 115148, 124598, 132473, 143498, 151373, 152948, 160823, 189173]
private def list22 : List ℕ := [20648, 28523, 58448, 77348, 104123, 105698, 141923, 170273, 171848, 179723, 181298, 190748, 219098, 226973, 245873, 274223, 275798, 293123, 304148, 332498, 360848, 368723, 378173, 397073, 398648, 455348, 472673, 474248, 491573, 502598, 538823, 567173, 568748, 576623, 587648, 595523, 597098, 615998, 642773, 653798, 718373, 729398, 737273, 757748, 765623, 767198, 776648, 795548, 814448, 822323, 841223, 852248, 869573, 888473, 897923, 899498, 916823, 1039673, 1050698, 1069598, 1086923, 1096373, 1162523, 1164098, 1171973, 1173548, 1182998, 1190873, 1211348, 1219223, 1266473, 1285373, 1296398, 1324748, 1332623, 1362548, 1381448, 1409798, 1436573, 1464923, 1466498, 1531073, 1560998, 1570448, 1589348, 1608248, 1616123, 1663373, 1757873, 1767323, 1787798, 1806698, 1844498, 1861823, 1863398, 1880723, 1890173, 1891748, 1927973, 1948448, 1957898, 1967348, 1976798, 1984673, 1986248, 2061848, 2154773, 2164223]
private def list23 : List ℕ := [173, 1748, 75773, 123023, 134048, 162398, 198623, 200198, 302573, 321473, 379748, 417548, 425423, 444323, 501023, 530948, 559298, 578198, 671123, 786098, 793973, 871148, 935723, 965648, 975098, 992423, 993998, 1068023, 1097948, 1115273, 1134173, 1192448, 1249148, 1294823, 1313723, 1353098, 1370423, 1371998, 1389323, 1447598, 1483823, 1494848, 1523198, 1559423, 1568873, 1579898, 1587773, 1635023, 1664948, 1721648, 1729523, 1749998, 1759448, 1768898, 1778348, 1814573, 1909073, 1965773, 2031923, 2088623, 2126423, 2146898, 2156348, 2175248]
private def listRem : List ℕ := [47423, 94673, 256898, 340373, 370298, 389198, 519923, 623873, 672698, 690023, 699473, 701048, 775073, 927848, 956198, 964073, 973523, 984548, 1012898, 1020773, 1126298, 1154648, 1238123, 1268048, 1360973, 1390898, 1417673, 1493273, 1512173, 1551548, 1646048, 1682273, 1691723, 1693298, 1710623, 1786223, 1833473, 1920098, 1956323, 2005148, 2013023, 2042948, 2060273, 2079173, 2090198, 2107523, 2118548, 2165798]

private lemma col21_ok : checkRows21 orbitTable list21 [
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,9),(10,0,11),(11,0,11),(14,0,8),(15,0,10),(4,0,34),(5,0,33),(7,0,20),(8,0,17),(9,0,6),(16,0,7),(12,0,31),(6,0,31),(13,0,27),(17,0,16),(18,0,7),(19,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,5),(10,2,3),(11,12,13),(14,13,18),(15,35,40),(4,1,2),(5,36,37),(7,26,19),(8,11,4),(9,21,28),(16,20,27),(12,13,14),(6,34,1),(13,5,40),(17,25,38),(18,32,36),(19,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,13),(10,12,5),(11,2,9),(14,12,22),(15,9,31),(4,5,27),(5,4,23),(7,11,15),(8,20,26),(9,9,20),(16,5,15),(12,39,15),(6,21,26),(13,1,6),(17,13,35),(18,6,16),(19,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,13),(10,12,5),(11,2,9),(14,6,22),(15,3,34),(4,10,32),(5,41,20),(7,18,13),(8,27,21),(9,9,27),(16,26,15),(12,5,25),(6,25,29),(13,8,2),(17,1,41),(18,39,10),(19,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,7),(10,8,7),(11,6,5),(14,5,25),(15,30,17),(4,15,8),(5,7,2),(7,0,10),(8,7,17),(9,26,18),(16,10,3),(12,30,26),(6,8,7),(13,4,19),(17,32,36),(18,15,31),(19,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,3),(10,10,13),(11,4,7),(14,16,11),(15,15,2),(4,16,23),(5,43,8),(7,26,9),(8,19,4),(9,15,11),(16,28,23),(12,3,9),(6,39,22),(13,12,34),(17,15,21),(18,43,18),(19,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,7),(10,8,7),(11,6,5),(14,26,25),(15,24,23),(4,20,14),(5,3,39),(7,7,6),(8,14,12),(9,26,25),(16,4,3),(12,41,36),(6,16,15),(13,15,13),(17,23,43),(18,4,26),(19,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,1),(10,4,9),(11,10,1),(14,24,2),(15,41,5),(4,24,38),(5,12,27),(7,21,3),(8,22,6),(9,13,16),(16,14,19),(12,21,37),(6,40,35),(13,7,32),(17,11,40),(18,22,3),(19,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,5),(10,2,3),(11,12,13),(14,10,18),(15,7,26),(4,28,30),(5,15,17),(7,0,1),(8,16,17),(9,21,2),(16,18,27),(12,16,17),(6,17,27),(13,10,11),(17,18,19),(18,27,13),(19,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,1),(10,4,9),(11,10,1),(14,19,2),(15,37,11),(4,29,42),(5,6,22),(7,26,27),(8,1,4),(9,13,23),(16,9,19),(12,32,4),(6,2,38),(13,20,26),(17,42,2),(18,14,41),(19,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,13),(10,12,5),(11,2,9),(14,1,22),(15,28,13),(4,36,11),(5,19,35),(7,21,25),(8,2,6),(9,9,1),(16,22,15),(12,10,29),(6,3,11),(13,16,24),(17,39,22),(18,35,29),(19,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,9),(10,0,11),(11,0,11),(14,14,8),(15,12,42),(4,37,25),(5,11,42),(7,18,24),(8,15,21),(9,0,22),(16,13,7),(12,23,12),(6,36,24),(13,25,38),(17,20,4),(18,20,17),(19,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,13),(10,12,5),(11,2,9),(14,23,22),(15,21,18),(4,40,17),(5,14,32),(7,26,22),(8,8,4),(9,9,7),(16,17,15),(12,18,40),(6,10,18),(13,28,18),(17,31,27),(18,25,23),(19,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,11),(10,6,1),(11,8,3),(14,7,15),(15,4,20),(4,3,31),(5,25,5),(7,21,17),(8,9,6),(9,4,14),(16,2,11),(12,42,22),(6,12,28),(13,23,17),(17,28,3),(18,2,11),(19,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,7),(10,8,7),(11,6,5),(14,17,25),(15,36,6),(4,4,43),(5,18,13),(7,18,16),(8,23,21),(9,26,5),(16,21,3),(12,11,6),(6,42,41),(13,33,31),(17,9,29),(18,34,40),(19,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,11),(10,6,1),(11,8,3),(14,28,15),(15,43,27),(4,7,35),(5,21,1),(7,26,14),(8,18,4),(9,4,19),(16,25,11),(12,7,34),(6,19,33),(13,36,9),(17,17,10),(18,38,5),(19,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,5),(10,2,3),(11,12,13),(14,27,18),(15,25,8),(4,12,13),(5,29,30),(7,11,12),(8,25,26),(9,21,12),(16,8,27),(12,33,35),(6,43,13),(13,29,30),(17,5,6),(18,12,28),(19,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,5),(10,2,3),(11,12,13),(14,21,18),(15,19,14),(4,18,19),(5,24,26),(7,18,8),(8,3,21),(9,21,17),(16,1,27),(12,43,1),(6,4,20),(13,39,22),(17,37,12),(18,1,21),(19,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,13),(10,12,5),(11,2,9),(14,20,22),(15,38,39),(4,21,41),(5,31,9),(7,0,5),(8,10,17),(9,9,10),(16,12,15),(12,24,2),(6,32,37),(13,35,41),(17,26,8),(18,19,42),(19,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,9),(10,0,11),(11,0,11),(14,4,8),(15,29,33),(4,22,9),(5,28,16),(7,26,4),(8,24,4),(9,0,3),(16,6,7),(12,38,27),(6,23,9),(13,42,3),(17,7,33),(18,8,30),(19,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,3),(10,10,13),(11,4,7),(14,3,11),(15,1,16),(4,26,33),(5,34,40),(7,11,2),(8,5,26),(9,15,24),(16,16,23),(12,19,28),(6,6,30),(13,37,21),(17,34,30),(18,24,9),(19,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,1),(10,4,9),(11,10,1),(14,9,2),(15,32,22),(4,39,6),(5,38,10),(7,11,23),(8,13,26),(9,13,8),(16,24,19),(12,8,20),(6,14,5),(13,43,14),(17,24,14),(18,37,33),(19,0,21),(0,0,0)]
] = true := by decide +kernel

private lemma column21 : ∀ r ∈ list21,
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 :=
  checkRows21_sound orbitTable_ok col21_ok

private lemma route (q : ℕ) (hq : q % 9450 ∈ ([173, 1748] : List ℕ)) :
    q % 198450 ∈ list21 ∨ q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([173, 1748] : List ℕ), ∀ j : Fin 231,
      (r0 + 9450 * j.val) % 198450 ∈ list21 ∨ r0 + 9450 * j.val ∈ list22 ∨
      r0 + 9450 * j.val ∈ list23 ∨ r0 + 9450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 9450) hq ⟨(q / 9450) % 231, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 9450 + 9450 * (q / 9450 % 231) = q % 2182950 := by omega
  have h2 : (q % 9450 + 9450 * (q / 9450 % 231)) % 198450 = q % 198450 := by omega
  rwa [h2, h1] at h

def H1 : Prop :=
  ∀ r ∈ ([20648, 28523, 58448, 77348, 104123, 105698, 141923, 170273, 171848, 179723, 181298, 190748, 219098, 226973, 245873, 274223, 275798, 293123, 304148, 332498, 360848, 368723, 378173, 397073, 398648, 455348, 472673, 474248, 491573, 502598, 538823, 567173, 568748, 576623, 587648, 595523, 597098, 615998, 642773, 653798, 718373, 729398, 737273, 757748, 765623, 767198, 776648, 795548, 814448, 822323, 841223, 852248, 869573, 888473, 897923, 899498, 916823, 1039673, 1050698, 1069598, 1086923, 1096373, 1162523, 1164098, 1171973, 1173548, 1182998, 1190873, 1211348, 1219223, 1266473, 1285373, 1296398, 1324748, 1332623, 1362548, 1381448, 1409798, 1436573, 1464923, 1466498, 1531073, 1560998, 1570448, 1589348, 1608248, 1616123, 1663373, 1757873, 1767323, 1787798, 1806698, 1844498, 1861823, 1863398, 1880723, 1890173, 1891748, 1927973, 1948448, 1957898, 1967348, 1976798, 1984673, 1986248, 2061848, 2154773, 2164223] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

def H2 : Prop :=
  ∀ r ∈ ([173, 1748, 75773, 123023, 134048, 162398, 198623, 200198, 302573, 321473, 379748, 417548, 425423, 444323, 501023, 530948, 559298, 578198, 671123, 786098, 793973, 871148, 935723, 965648, 975098, 992423, 993998, 1068023, 1097948, 1115273, 1134173, 1192448, 1249148, 1294823, 1313723, 1353098, 1370423, 1371998, 1389323, 1447598, 1483823, 1494848, 1523198, 1559423, 1568873, 1579898, 1587773, 1635023, 1664948, 1721648, 1729523, 1749998, 1759448, 1768898, 1778348, 1814573, 1909073, 1965773, 2031923, 2088623, 2126423, 2146898, 2156348, 2175248] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

def H3 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([47423, 94673, 256898, 340373, 370298, 389198, 519923, 623873, 672698, 690023, 699473, 701048, 775073, 927848, 956198, 964073, 973523, 984548, 1012898, 1020773, 1126298, 1154648, 1238123, 1268048, 1360973, 1390898, 1417673, 1493273, 1512173, 1551548, 1646048, 1682273, 1691723, 1693298, 1710623, 1786223, 1833473, 1920098, 1956323, 2005148, 2013023, 2042948, 2060273, 2079173, 2090198, 2107523, 2118548, 2165798] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2705)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2705)).choose k) = true

theorem main : H1 → H2 → H3 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro h22 h23 hrem q hq
  have hq' : q % 9450 ∈ ([173, 1748] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 2705) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h
  · exact witness _ 21 (by decide) (by omega) (lift21 q (column21 _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22 _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
