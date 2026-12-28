import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib.Tactic

/- Column-21 shared-orbit binary long-division proof and column-22/23 reduction
   for OeisA249609 progression 3240*q + 2705 on 3 classes mod 9450.
   Unconditionally proves 30/63 mod-198450 lifts via column 21 inline, and reduces the rest to
   H1 (181 finite column-22 checks), H2 (97 finite column-23 checks), and H3 (85 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1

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
private def orb4 : Orbit := (97987168125, 61886771621, [
  (170100,12426581996,1), (1130135,58994962528,1), (1300235,83258451778,1), (1470335,9534772903,0), (1530900,8693737496,1), (1701000,57220715996,0), 
  (1980635,82325240653,1), (2150735,8601561778,0), (2320835,32865051028,0), (2381400,55354293746,1), (2551500,5894104121,0), (2721600,54421082621,1), 
  (3681635,30998628778,0), (4021835,79525607278,1), (4252500,1228048496,0), (4422600,49755026996,0), (4532135,54328906903,0), (4702235,78592396153,0), 
  (5273100,96415583246,1), (5382635,77659185028,1), (5552735,3935506153,1), (6123600,45088971371,1), (6233135,3002295028,0), (6403235,27265784278,0), 
  (6633900,92682738746,0), (6804000,43222549121,1), (7253735,50596062403,1), (7484400,41356126871,1), (7654500,89883105371,1), (7934135,49662851278,1), 
  (8104235,73926340528,0), (8784635,72993129403,0), (9355500,85217049746,0), (9805235,22599728653,0), (9975335,46863217903,1), (10206000,33890437871,1), 
  (10376100,82417416371,0), (10655735,45930006778,0), (11056500,80550994121,0), (11336135,44996795653,0), (11676335,93523774153,0), (11736900,78684571871,0), 
  (11907000,29224382246,0), (12077100,77751360746,0), (12356735,92590563028,0), (12587400,27357959996,1), (12927600,26424748871,1), (13207235,17933673028,1), 
  (13608000,24558326621,0), (13778100,73085305121,1), (13887635,17000461903,0), (14057735,41263951153,1), (14458500,71218882871,0), (14908235,64594229278,0), 
  (15479100,68419249496,0), (16159500,66552827246,1), (17010000,15226215371,1), (17459735,36597895528,0), (17629835,60861384778,0), (17860500,61886771621,1)
])
private lemma orb4_ok : OrbitValid orb4 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (97987168125, 79327794503, [
  (449735,75538200979,1), (850500,41999349503,1), (1130135,21411955729,0), (1190700,85860272378,1), (1300235,56873978479,1), (1360800,58797149753,1), 
  (2211300,21468704753,1), (2320835,73671778729,0), (3001235,19545533479,0), (3061800,82127427878,1), (3171335,55007556229,1), (3402000,28001182628,1), 
  (3742200,71862105503,0), (3851735,881310979,1), (4532135,44742233854,0), (4872335,17679111229,0), (5103000,51331460753,0), (5953500,14003015753,0), 
  (6233135,7413788854,0), (6293700,57863938628,0), (6403235,42875811604,1), (6463800,30800816003,0), (6573335,78337834354,0), (6804000,74661738878,1), 
  (7423835,59673611854,1), (8505000,4848878,0), (8954735,84870312229,0), (9015300,16802649128,1), (9695700,6537326753,0), (9805235,66206089729,0), 
  (9975335,3680944354,0), (10206000,23335127003,0), (10655735,47541867229,0), (10825835,83003889979,1), (11056500,83993850128,1), (11336135,91402790104,1), 
  (11506235,28877644729,0), (11566800,2804482253,1), (12186635,72738567604,0), (12247200,90526328003,1), (12356735,10213422229,1), (12757500,9336960128,1), 
  (13207235,89536367854,1), (13608000,69995683253,0), (14057735,70872145354,0), (14118300,86793483503,1), (14458500,32667238253,0), (14798700,76528161128,1), 
  (14908235,52207922854,0), (14968800,49465038503,0), (15078335,87669945604,1), (15819300,12136593503,1), (16159500,55997516378,1), (16609235,14879477854,1), 
  (16669800,72795316628,1), (16779335,50341500604,0), (17010000,18669071378,1), (17289635,58740400729,0), (17629835,31677278104,1), (17860500,79327794503,0)
])
private lemma orb5_ok : OrbitValid orb5 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (141537020625, 134685390551, [
  (52835,128362009768,0), (71735,110838378643,0), (75600,136033362176,1), (94500,100986099926,1), (166235,23220223018,0), (170100,102334071551,1), 
  (189000,67286809301,0), (260735,77139088018,0), (355235,131057953018,0), (359100,34935490301,1), (449735,43439797393,0), (468635,25916166268,0), 
  (472500,107725958051,1), (563135,79835031268,0), (567000,74026667426,1), (638735,9740506768,1), (642600,75374639051,0), (680400,5280114551,1), 
  (714335,81183002893,0), (733235,63659371768,1), (737100,41675348426,0), (752135,46135740643,1), (756000,6628086176,1), (846635,100054605643,0), 
  (903335,47483712268,0), (922235,29960081143,0), (926100,115813787801,0), (941135,12436450018,1), (945000,80766525551,1), (963900,45719263301,0), 
  (997835,101402577268,1), (1016735,83878946143,1), (1035635,66355315018,0), (1039500,47067234926,0), (1058400,12019972676,0), (1111235,137797811143,1), 
  (1134000,13367944301,1), (1186835,67703286643,0), (1205735,50179655518,1), (1209600,14715915926,0), (1224635,32656024393,1), (1228500,121205674301,0), 
  (1247400,86158412051,1), (1319135,86574889393,0), (1323000,87506383676,1), (1341900,52459121426,1), (1398600,88854355301,0), (1417500,53807093051,0), 
  (1489235,70399229893,0), (1602635,106794463768,1), (1606500,127945532426,0), (1625400,92898270176,0), (1678235,36699939268,0), (1772735,90618804268,1), 
  (1776600,95594213426,1), (1848335,20524279768,1), (1886135,127014038143,1), (1890000,26847660551,1), (1965600,28195632176,0), (1984500,134685390551,0)
])
private lemma orb6_ok : OrbitValid orb6 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (293961504375, 142149750142, [
  (960035,130198768256,0), (3001235,292577504006,1), (5042435,160994735381,0), (5552735,54608667131,1), (7593935,216987402881,1), (10655735,166594002131,0), 
  (13207235,222586669631,0), (13717535,116200601381,0), (15758735,278579337131,1), (16269035,172193268881,1), (17860500,44162582017,0), (18820535,228185936381,1), 
  (20351435,202989236006,0), (20861735,96603167756,0), (22902935,258981903506,1), (23413235,152595835256,0), (23923535,46209767006,0), (28516235,264581170256,1), 
  (31067735,26612333381,1), (31578035,214187769506,1), (33619235,82605000881,0), (35660435,244983736631,1), (35721000,240136918267,0), (36170735,138597668381,1), 
  (38211935,7014899756,1), (39232535,88204267631,1), (41273735,250583003381,0), (43825235,12614166506,0), (44335535,200189602631,1), (46887035,256182270131,0), 
  (49438535,18213433256,1), (51479735,180592169006,0), (53581500,142149750142,0)
])
private lemma orb7_ok : OrbitValid orb7 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (293961504375, 136067224736, [
  (2551500,66076390361,1), (3061800,169662825236,1), (5103000,290047060361,1), (7144200,116469791111,1), (7654500,220056225986,1), (8164800,29681156486,1), 
  (9695700,46478956736,1), (10206000,150065391611,1), (10655735,100468073098,1), (12757500,80074557236,1), (14798700,200458792361,1), (17860500,234054392861,0), 
  (19901700,60477123611,1), (22453200,284447793611,0), (22963500,94072724111,0), (23473800,197659158986,1), (25515000,24081889736,1), (26025300,127668324611,0), 
  (28516235,2480904973,0), (30107700,74475290486,1), (30618000,178061725361,0), (32659200,4484456111,0), (33169500,108070890986,1), (40824000,192059892236,1), 
  (41334300,1684822736,1), (45416700,242453292986,1), (46376735,198455241223,1), (46437300,155664658361,0), (48478500,276048893486,0), (50519700,102471624236,0), 
  (51030000,206058059111,1), (53071200,32480789861,0), (53581500,136067224736,1)
])
private lemma orb8_ok : OrbitValid orb8 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (881884513125, 49139339296, [
  (10655735,54033741803,0), (13717535,448782047678,1), (15248435,205213944053,1), (18310235,599962249928,0), (22963500,679056848671,1), (25964735,264006244928,0), 
  (29026535,658754550803,1), (30557435,415186447178,1), (33619235,809934753053,0), (36681035,322798545803,1), (41273735,473978748053,0), (45927000,427089844921,1), 
  (51990035,532771048928,0), (53520935,289202945303,1), (59644535,196815043928,1), (64237235,347995246178,1), (68890500,175122841171,0), (82608035,70831542053,1), 
  (84138935,709147951553,1), (87200735,222011744303,1), (91854000,805040350546,1), (94855235,767940252428,1), (110164235,96028242428,1), (113226035,490776548303,1), 
  (114817500,553073346796,1), (122411435,793136952803,0), (125473235,306000745553,1), (128535035,700749051428,0), (133127735,851929253678,0), (136189535,364793046428,0), 
  (137781000,301106343046,1), (140782235,515973248678,0), (148436735,180017243678,0), (151498535,574765549553,1), (153029435,331197445928,1), (156091235,725945751803,1), 
  (160744500,49139339296,0)
])
private lemma orb9_ok : OrbitValid orb9 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (1273833185625, 60669870694, [
  (449735,393734698892,1), (2041200,206250806194,1), (2551500,242646040069,1), (3001235,1121639376392,0), (3061800,279041273944,1), (4592700,388226975569,0), 
  (5103000,424622209444,1), (5552735,575710868267,1), (5613300,461017443319,0), (7144200,570203144944,1), (7654500,606598378819,0), (8104235,29782360142,1), 
  (9695700,752179314319,0), (10206000,788574548194,1), (10655735,757687037642,1), (10716300,824969782069,1), (12247200,934155483694,1), (12757500,970550717569,0), 
  (13207235,211758529517,1), (13267800,1006945951444,0), (14798700,1116131653069,0), (15309000,1152526886944,1), (15758735,939663207017,0), (17350200,24274636819,0), 
  (17860500,60669870694,1)
])
private lemma orb10_ok : OrbitValid orb10 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1273833185625, 674136014767, [
  (449735,666081337256,0), (1020600,1074483587392,1), (1530900,637740780892,0), (2490935,1066428909881,0), (2551500,1038088353517,0), (3001235,848057506631,1), 
  (3511535,629686103381,0), (3572100,164602740517,1), (4082400,1001693119642,0), (5042435,1248405079256,0), (5103000,128207506642,0), (5552735,1030033676006,1), 
  (6063035,811662272756,1), (6633900,91812272767,0), (7593935,156548063006,1), (7654500,492159845392,1), (8104235,1212009845381,1), (8675100,892507418017,1), 
  (9185400,455764611517,1), (10145435,338524232381,1), (10206000,856112184142,1), (10655735,120152829131,1), (11226600,1256459756767,0), (11736900,819716950267,1), 
  (12696935,520500401756,1), (12757500,1220064522892,1), (13207235,302128998506,1), (13717535,83757595256,1), (14288400,1183669289017,1), (15248435,702476571131,1), 
  (15309000,310183676017,0), (15758735,484105167881,0), (16269035,265733764631,1), (16839900,273788442142,1), (17799935,884452740506,0), (17860500,674136014767,1)
])
private lemma orb11_ok : OrbitValid orb11 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1273833185625, 9046680473, [
  (449735,1119579757939,0), (850500,979586250473,1), (960035,1155974991814,1), (1300235,331016357314,1), (1640435,779890908439,1), (1701000,676292634848,0), 
  (2150735,816286142314,1), (2381400,1197957653723,0), (3341435,476597292814,0), (3402000,69705403598,0), (3851735,512992526689,1), (4082400,591370422473,0), 
  (4252500,1040244973598,0), (4932900,288076806848,1), (5273100,1185825909098,1), (5552735,209698911064,0), (5783400,1258616376848,0), (5892935,658573462189,1), 
  (5953500,433657742348,0), (6123600,882532293473,1), (6403235,694968696064,1), (6804000,130364126723,0), (7484400,652029145598,0), (7593935,355279846564,1), 
  (7654500,1100903696723,1), (8444435,840549631564,0), (8505000,797610081098,0), (8954735,876944865439,1), (9805235,88381464814,0), (10206000,191022849848,1), 
  (10315535,124776698689,0), (10376100,639897400973,1), (10655735,573651249814,1), (10995935,1022525800939,1), (11056500,1161562419848,1), (11226600,336603785348,0), 
  (11506235,1058921034814,1), (11736900,409394253098,1), (12587400,106100637473,1), (12696935,719232185314,0), (12867035,306752868064,1), (13437900,1076640207473,0), 
  (13547435,1204501970314,0), (13608000,251681572973,1), (13717535,792022653064,1), (14057735,1240897204189,1), (14397935,415938569689,1), (15138900,470052976223,1), 
  (15309000,918927527348,1), (15418535,488729037439,1), (15479100,93968892848,1), (15758735,937603588564,0), (16098935,112644954064,0), (16159500,615633911723,0), 
  (16269035,973998822439,0), (16329600,1064508462848,0), (16609235,149040187939,0), (17459735,634309972939,1), (17690400,834005314973,0), (17860500,9046680473,1)
])
private lemma orb12_ok : OrbitValid orb12 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (3821499556875, 1941734608958, [
  (2551500,3761496302708,0), (3511535,1759009644919,0), (3572100,3725101068833,0), (4082400,1796153673458,1), (5042435,776338330294,0), (5552735,1722614411044,1), 
  (6063035,2668890491794,0), (6633900,3615915367208,1), (8104235,2632495257919,0), (9185400,1614177504083,0), (10145435,2596100024044,1), (10206000,1577782270208,0), 
  (10655735,3542376104794,1), (11226600,1541387036333,1), (13207235,630757394794,0), (13717535,1577033475544,0), (15309000,1395806100833,0), (17799935,1504243007794,1), 
  (17860500,3215567794583,1), (18881100,3179172560708,0), (19391400,1250225165333,0), (20412000,1213829931458,0), (20861735,3360399935419,1), (22902935,3324004701544,1), 
  (25454435,412385991544,0), (25515000,1031853762083,1), (25964735,1358662072294,1), (27045900,2888010689708,1), (28516235,2268542919169,1), (29087100,2815220221958,1), 
  (30618000,849877592708,1), (31067735,3178423766044,0), (33108935,3142028532169,1), (33169500,2669639286458,1), (33619235,266805056044,1), (34700400,704296657208,1), 
  (36170735,1176685902919,1), (36741600,631506189458,0), (38211935,1140290669044,1), (38272500,2487663117083,0), (38722235,2086566749794,0), (40763435,2050171515919,1), 
  (40824000,485925253958,1), (41784035,121224120544,1), (42354900,2342082181583,0), (43314935,2960052362794,0), (43375500,2305686947708,1), (43825235,84828886669,1), 
  (44396100,2269291713833,0), (44906400,340344318458,0), (47457900,2160106012208,0), (48417935,958314499669,0), (48478500,2123710778333,0), (48928235,1904590580419,1), 
  (49438535,2850866661169,0), (50009400,158368149083,1), (51030000,121972915208,0), (51479735,2814471427294,1), (51990035,3760747508044,1), (53581500,1941734608958,1)
])
private lemma orb13_ok : OrbitValid orb13 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (11464498670625, 4097238360214, [
  (1470335,5586782783627,1), (6123600,712481609839,1), (7654500,8464666425214,0), (10655735,5914339888502,0), (13778100,5079909674839,1), (15309000,1367595819589,0), 
  (19841135,6241896993377,1), (29087100,2350267134214,1), (33619235,1000983315377,0), (38272500,3005381343964,0), (42804635,1328540420252,0), (45927000,7372809408964,1), 
  (47397335,7224568308002,1), (52050600,3988052658589,0), (55112400,8027923618714,1), (56582735,7552125412877,1), (59705100,8355480723589,0), (61236000,4643166868339,1), 
  (65768135,7879682517752,1), (75014100,5625838182964,1), (76545000,1913524327714,1), (78075900,9665709143089,1), (79546235,2638768839752,1), (84199500,6280952392714,1), 
  (85730400,2568638537464,0), (88731635,2966325944627,0), (91854000,10648380457714,0), (93324335,8862353832377,1), (97977600,7263623707339,1), (99508500,3551309852089,0), 
  (101039400,11303494667464,1), (102509735,9189910937252,0), (107163000,7918737917089,1), (108693900,4206424061839,1), (111695135,9517468042127,0), (113286600,4533981166714,1), 
  (114817500,821667311464,0), (125473235,4276554364127,0), (130126500,9556523441464,0), (131657400,5844209586214,0), (134658635,4604111469002,1), (139251335,10500139356752,0), 
  (143904600,10539194756089,0), (148436735,10827696461627,0), (153090000,11194308965839,0), (157622135,11155253566502,0), (159213600,7809552215464,1), (160744500,4097238360214,1)
])
private lemma orb14_ok : OrbitValid orb14 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (11464498670625, 4385037337112, [
  (3001235,6116024175841,0), (3061800,5586080054987,0), (7654500,1655394796487,1), (9124835,7317066893716,1), (10655735,10483452240841,1), (16779335,219996288091,1), 
  (18310235,3386381635216,1), (22963500,7660608385862,1), (24433835,4587424353091,0), (25964735,7753809700216,0), (26025300,8861651103737,1), (27556200,3729923127362,1), 
  (30618000,4930965845237,0), (38272500,2201323304612,0), (39742835,1857781812466,0), (42865200,9735136716737,0), (45927000,10936179434612,0), (48928235,9391595224591,0), 
  (48988800,672723481862,1), (50519700,7005494176112,0), (53581500,8206536893987,0), (56582735,2294524618966,0), (56643300,9407579611862,1), (62706335,3495567336841,0), 
  (65768135,9828338031091,0), (65828700,1546209094862,1), (70360835,7862995401841,1), (71891735,11029380748966,0), (71952300,3948294530612,1), (76545000,17609272112,1), 
  (79606800,1218651989987,0), (84199500,8752465402112,1), (85669835,5133352861216,0), (87200735,8299738208341,0), (87261300,9953508119987,1), (88731635,1624884841,1), 
  (94855235,1202667602716,0), (94915800,7223865579362,1), (96386135,4369052949841,1), (99508500,3293180320862,1), (102509735,5570095667716,0), (108633335,6771138385591,0), 
  (110164235,9937523732716,1), (110224800,1764580498112,1), (111695135,1639410409216,1), (117818735,2840453127091,0), (117879300,10499436628112,0), (119349635,6006838474216,0), 
  (119410200,5367708651737,0), (122472000,6568751369612,0), (123942335,4041495844966,0), (125473235,7207881192091,1), (130126500,3839108828987,1), (134719200,11372922241112,1), 
  (137781000,1109466288362,0), (140782235,4478238651466,0), (142313135,7644623998591,1), (145435500,9844322418362,0), (154560335,10046709434341,1), (160744500,4385037337112,0)
])
private lemma orb15_ok : OrbitValid orb15 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (11464498670625, 1736747757539, [
  (3061800,8506261258289,0), (10655735,4698831979102,1), (12247200,5885804419289,0), (15309000,1190819249414,0), (19901700,11345089500539,0), (22963500,6650104330664,0), 
  (27556200,5339875911164,0), (33619235,1423260930352,1), (38272500,6104175822539,1), (41334300,1409190652664,0), (42865200,4793947403039,0), (48988800,6868475733914,0), 
  (56582735,9612188552227,1), (61236000,11017532395664,1), (65828700,9707303976164,0), (68890500,5012318806289,1), (79546235,6336617503477,0), (84199500,4466390298164,1), 
  (88792200,3156161878664,1), (91854000,9925675379414,1), (99508500,3920461790039,0), (102509735,3061046454727,0), (104101200,2610233370539,0), (107163000,9379746871289,1), 
  (110224800,4684761701414,0), (111755700,8069518451789,1), (117879300,10144046782664,1), (119410200,2064304862414,1), (122472000,8833818363164,0), (125473235,11249974076602,1), 
  (130126500,2828604773789,0), (145435500,2282676265664,1), (148436735,7974403027852,0), (153090000,7741961346914,1), (156151800,3046976177039,0), (157682700,6431732927414,1), 
  (160744500,1736747757539,1)
])
private lemma orb16_ok : OrbitValid orb16 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (64965492466875, 5209281282173, [
  (449735,56760750897289,1), (1020600,55944237303923,0), (1470335,17162736441289,1), (4532135,28299678007039,1), (5103000,63987583990298,0), (5552735,53667156017914,1), 
  (6123600,49757047545173,0), (10206000,57800394231548,0), (10655735,50573561138539,1), (14288400,878248451048,1), (14738135,22112488248289,0), (16329600,37382668027673,1), 
  (19841135,19018893368914,1), (20861735,44386371379789,0), (21882335,4788356923789,1), (24494400,53469361400423,0), (25515000,39238824955298,0), (25964735,41292776500414,0), 
  (30047135,12831703610164,1), (31067735,38199181621039,1), (36170735,35105586741664,0), (40824000,20677255679048,1), (41273735,32011991862289,1), (41844600,6446719233923,1), 
  (45356135,3550918972039,1), (45927000,14490065920298,1), (46947600,259529475173,0), (47397335,54285874993789,0), (51479735,25824802103539,1), (55112400,16346222847923,0), 
  (55562135,62329221680164,0), (56133000,2115686402798,1), (60215400,10159033089173,1), (60665135,59235626800789,1), (61236000,60893989110923,0), (61685735,19637612344789,0), 
  (62256600,46663452665798,0), (66788735,16544017465414,1), (67359600,40476262907048,0), (67809335,41911495476289,0), (70871135,53048437042039,1), (71442000,48519609593423,1), 
  (77565600,28101883389548,0), (81648000,36145230075923,1), (82097735,7263232827289,1), (83118335,32630710838164,1), (86751000,29958040317173,1), (87771600,15727503872048,0), 
  (90833400,38001387003548,1), (91283135,40674057524539,0), (91854000,23770850558423,0), (92874600,9540314113298,1), (93324335,26443521079414,1), (96957000,17583660799673,0), 
  (97406735,62947940656039,1), (101039400,25627007486048,0), (102060000,11396471040923,1), (102509735,59854345776664,1), (106592135,31393272886414,0), (107163000,5209281282173,1)
])
private lemma orb17_ok : OrbitValid orb17 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (194896477400625, 56639610927722, [
  (3061800,164296712729972,0), (10655735,99311395377196,1), (16779335,12072019778821,0), (25964735,173557672482196,1), (27556200,51071140144847,0), (30618000,158728241947097,1), 
  (42865200,4667216954222,1), (45927000,112324318756472,0), (48988800,25084943158097,1), (56582735,127153749291571,0), (62706335,39914373693196,1), (65768135,93742924594321,0), 
  (71891735,6503548995946,0), (76545000,19516472375222,0), (79606800,127173574177472,0), (87200735,80749826100946,1), (94915800,80769650986847,1), (96386135,47339001403696,0), 
  (102509735,154996103205946,1), (108633335,67756727607571,0), (110224800,34365727796222,1), (111695135,121585278508696,0), (117818735,34345902910321,1), (119410200,162440555802347,1), 
  (122472000,75201180203972,1), (123942335,142003004712571,0), (134719200,116036632611722,0), (137781000,28797257013347,0), (142313135,75181355318071,1), (154560335,95599081521946,1), 
  (163745735,62188256824696,0), (168399000,130885888032722,1), (169869335,169845358626946,0), (179054735,136434533929696,1), (183708000,84481964842097,1), (185178335,49195158331321,0), 
  (186769800,192139066644347,1), (199017000,38078041651472,0), (200487335,123441435436321,1), (209672735,90030610739071,0), (211264200,78913494059222,0), (214326000,186570595861472,0), 
  (217387800,99331220263097,0), (226573200,32509570868597,0), (231105335,77037512245696,1), (232696800,52927297072472,1), (244944000,93762749480222,1), (246414335,151283789350696,1), 
  (248005800,6523373881847,0), (249476135,10215862851196,0), (255599735,117872964653446,0), (260253000,47358826289597,0), (270908735,192119241758446,1), (278623800,108612004901222,1), 
  (280094135,158708417061196,1), (286217735,71469041462821,0), (290871000,149447457308972,0), (301526735,145715318567821,1), (306180000,103043534118347,1), (321489000,56639610927722,1)
])
private lemma orb18_ok : OrbitValid orb18 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (194896477400625, 1, [
  (10655735,71557956007493,1), (13717535,140235762329618,1), (38211935,104968780704743,1), (41273735,173646587026868,1), (53520935,58564857514118,0), (56582735,127242663836243,0), 
  (59644535,1023992757743,0), (87200735,34434817454993,0), (90262535,103112623777118,1), (105571535,56708700586493,0), (120880535,10304777395868,0), (130065935,21441718961618,1), 
  (133127735,90119525283743,1), (145374935,169934273171618,0), (148436735,43715602093118,0), (179054735,145804233112493,0), (194363735,99400309921868,1), (197425535,168078116243993,0), 
  (209672735,52996386731243,1), (221919935,132811134619118,1), (224981735,6592463540618,1), (228043535,75270269862743,1), (237228935,86407211428493,1), (243352535,28866346672118,0), 
  (255599735,108681094559993,0), (258661535,177358900882118,0), (270908735,62277171369368,0), (289279535,84551054500868,1), (301526735,164365802388743,1), (316835735,117961879198118,1), 
  (321489000,1,1)
])
private lemma orb19_ok : OrbitValid orb19 := checkOrbit_sound (by decide +kernel)

private def orbitTable : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19]

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  valid_cons orb0_ok (valid_cons orb1_ok (valid_cons orb2_ok (valid_cons orb3_ok (valid_cons orb4_ok (valid_cons orb5_ok (valid_cons orb6_ok (valid_cons orb7_ok (valid_cons orb8_ok (valid_cons orb9_ok (valid_cons orb10_ok (valid_cons orb11_ok (valid_cons orb12_ok (valid_cons orb13_ok (valid_cons orb14_ok (valid_cons orb15_ok (valid_cons orb16_ok (valid_cons orb17_ok (valid_cons orb18_ok (valid_cons orb19_ok (fun _ h => nomatch h))))))))))))))))))))

private def list21 : List ℕ := [3288, 12738, 16518, 18408, 27858, 37308, 41088, 44868, 59988, 69438, 73218, 75108, 78888, 97788, 103458, 111018, 116688, 126138, 131808, 139368, 145038, 154488, 160158, 163938, 167718, 169608, 179058, 182838, 188508, 192288]
private def list22 : List ℕ := [22188, 25968, 46758, 50538, 56208, 82668, 84558, 88338, 94008, 112908, 122358, 129918, 135588, 148818, 150708, 158268, 173388, 186618, 196068, 197958, 205518, 220638, 230088, 245208, 248988, 264108, 281118, 305688, 311358, 320808, 334038, 347268, 349158, 385068, 394518, 396408, 422868, 432318, 443658, 462558, 479568, 481458, 485238, 489018, 517368, 526818, 538158, 545718, 547608, 574068, 594858, 602418, 621318, 642108, 651558, 659118, 661008, 678018, 683688, 689358, 696918, 702588, 715818, 736608, 744168, 772518, 791418, 793308, 800868, 819768, 850008, 882138, 887808, 901038, 923718, 944508, 989868, 991758, 999318, 1014438, 1018218, 1023888, 1027668, 1039008, 1056018, 1074918, 1080588, 1084368, 1093818, 1099488, 1105158, 1142958, 1150518, 1165638, 1169418, 1178868, 1188318, 1212888, 1245018, 1246908, 1273368, 1282818, 1297938, 1303608, 1311168, 1313058, 1348968, 1364088, 1367868, 1386768, 1388658, 1398108, 1411338, 1415118, 1420788, 1443468, 1445358, 1452918, 1454808, 1483158, 1496388, 1502058, 1530408, 1537968, 1562538, 1585218, 1587108, 1594668, 1609788, 1638138, 1641918, 1651368, 1670268, 1672158, 1675938, 1679718, 1689168, 1709958, 1717518, 1736418, 1764768, 1785558, 1793118, 1812018, 1817688, 1840368, 1842258, 1849818, 1851708, 1868718, 1870608, 1880058, 1893288, 1898958, 1906518, 1908408, 1921638, 1934868, 1936758, 1944318, 1963218, 1972668, 1982118, 1984008, 1993458, 2006688, 2031258, 2035038, 2048268, 2069058, 2072838, 2076618, 2086068, 2097408, 2104968, 2114418, 2120088, 2125758, 2142768, 2171118, 2182458]
private def list23 : List ℕ := [7068, 8958, 31638, 35418, 54318, 63768, 92118, 120468, 141258, 177168, 252768, 254658, 286788, 328368, 375618, 403968, 405858, 428538, 447438, 451218, 498468, 504138, 532488, 570288, 583518, 645888, 687468, 708258, 717708, 725268, 730938, 753618, 768738, 781968, 802758, 825438, 829218, 844338, 876468, 878358, 885918, 895368, 906708, 914268, 916158, 929388, 935058, 952068, 967188, 980418, 1001208, 1046568, 1086258, 1122168, 1133508, 1141068, 1190208, 1197768, 1216668, 1222338, 1241238, 1275258, 1279038, 1292268, 1320618, 1339518, 1396218, 1424568, 1439688, 1471818, 1519068, 1524738, 1539858, 1566318, 1596558, 1619238, 1653258, 1694838, 1700508, 1708068, 1723188, 1745868, 1760988, 1808238, 1832808, 1915968, 1927308, 1959438, 2016138, 2038818, 2050158, 2067168, 2078508, 2091738, 2157888, 2161668, 2180568]
private def listRem : List ℕ := [65658, 101568, 107238, 207408, 224418, 233868, 262218, 283008, 290568, 292458, 300018, 318918, 339708, 356718, 371838, 419088, 453108, 460668, 490908, 509808, 519258, 555168, 592968, 604308, 617538, 626988, 630768, 649668, 679908, 746058, 815988, 840558, 848118, 857568, 859458, 942618, 970968, 1042788, 1048458, 1057908, 1076808, 1112718, 1114608, 1127838, 1199658, 1226118, 1237458, 1254468, 1256358, 1284708, 1326288, 1331958, 1341408, 1377318, 1435908, 1473708, 1477488, 1481268, 1490718, 1509618, 1511508, 1547418, 1575768, 1613568, 1623018, 1634358, 1643808, 1681608, 1728858, 1738308, 1774218, 1783668, 1795008, 1821468, 1836588, 1874388, 1878168, 1887618, 1991568, 2010468, 2019918, 2040708, 2106858, 2133318, 2135208]

private lemma col21_ok : checkRows21 orbitTable list21 [
  [(0,0,0),(0,0,1),(1,0,1),(3,0,1),(2,0,1),(10,0,15),(11,0,22),(14,0,4),(15,0,5),(4,0,38),(5,0,33),(7,0,6),(8,0,9),(9,0,1),(16,0,2),(12,0,33),(6,0,20),(13,0,13),(17,0,9),(18,0,2),(19,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,1),(2,8,5),(10,22,4),(11,5,17),(14,18,32),(15,13,28),(4,6,27),(5,2,21),(7,11,4),(8,24,19),(9,12,20),(16,4,13),(12,54,11),(6,23,9),(13,1,48),(17,17,38),(18,6,13),(19,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,1),(2,0,1),(10,16,15),(11,8,7),(14,25,42),(15,16,39),(4,10,9),(5,4,3),(7,23,22),(8,28,27),(9,0,14),(16,27,2),(12,51,50),(6,35,31),(13,3,2),(17,10,40),(18,7,18),(19,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(10,24,8),(11,9,20),(14,29,46),(15,19,42),(4,12,32),(5,6,25),(7,11,17),(8,14,19),(9,31,10),(16,19,33),(12,48,9),(6,40,44),(13,4,11),(17,37,11),(18,9,20),(19,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,1),(2,4,3),(10,21,23),(11,14,15),(14,47,26),(15,31,4),(4,16,20),(5,7,11),(7,23,12),(8,7,27),(9,5,24),(16,23,8),(12,42,47),(6,59,28),(13,8,46),(17,48,41),(18,15,33),(19,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(10,17,12),(11,19,10),(14,17,7),(15,44,27),(4,22,7),(5,10,56),(7,0,8),(8,30,9),(9,17,7),(16,28,17),(12,38,24),(6,21,14),(13,10,24),(17,7,13),(18,21,45),(19,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,1),(2,4,3),(10,11,23),(11,21,1),(14,24,16),(15,50,37),(4,26,54),(5,12,37),(7,11,28),(8,1,19),(9,5,36),(16,14,8),(12,35,4),(6,34,39),(13,12,37),(17,57,14),(18,25,51),(19,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(10,5,8),(11,23,28),(14,34,28),(15,54,48),(4,28,35),(5,13,19),(7,23,13),(8,6,27),(9,31,26),(16,1,33),(12,32,41),(6,46,56),(13,14,55),(17,49,15),(18,27,55),(19,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,1),(2,6,11),(10,3,1),(11,31,27),(14,12,23),(15,8,22),(4,36,31),(5,17,9),(7,0,21),(8,21,9),(9,25,33),(16,20,30),(12,25,16),(6,15,11),(13,17,54),(17,26,18),(18,35,10),(19,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,1),(2,0,1),(10,0,15),(11,0,22),(14,33,4),(15,21,46),(4,43,18),(5,18,54),(7,11,18),(8,12,19),(9,0,16),(16,24,2),(12,19,57),(6,45,2),(13,19,29),(17,42,45),(18,42,23),(19,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,1),(2,6,11),(10,20,1),(11,2,13),(14,40,13),(15,26,57),(4,46,59),(5,20,36),(7,23,3),(8,16,27),(9,25,8),(16,12,30),(12,15,31),(6,52,19),(13,20,44),(17,33,46),(18,44,29),(19,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,1),(2,2,9),(10,2,19),(11,3,25),(14,43,19),(15,29,59),(4,47,23),(5,22,59),(7,11,30),(8,32,19),(9,21,2),(16,5,22),(12,14,53),(6,55,33),(13,21,52),(17,2,19),(18,46,30),(19,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,1),(2,8,5),(10,22,4),(11,5,17),(14,3,32),(15,32,7),(4,49,3),(5,24,41),(7,23,16),(8,3,27),(9,12,32),(16,29,13),(12,13,29),(6,4,53),(13,22,9),(17,54,20),(18,47,34),(19,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(10,14,8),(11,16,6),(14,39,38),(15,58,56),(4,57,45),(5,26,14),(7,11,7),(8,23,19),(9,31,29),(16,34,33),(12,2,46),(6,51,26),(13,26,23),(17,22,21),(18,59,58),(19,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(10,17,12),(11,19,10),(14,2,7),(15,2,6),(4,1,51),(5,28,16),(7,11,20),(8,11,19),(9,17,18),(16,15,17),(12,59,43),(6,3,57),(13,28,42),(17,43,50),(18,1,3),(19,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(10,5,8),(11,23,28),(14,15,28),(15,12,25),(4,5,14),(5,29,39),(7,0,25),(8,18,9),(9,31,3),(16,25,33),(12,56,3),(6,18,38),(13,30,16),(17,30,53),(18,5,12),(19,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(10,7,12),(11,26,32),(14,27,44),(15,17,41),(4,11,21),(5,32,43),(7,0,2),(8,5,9),(9,17,27),(16,6,17),(12,49,1),(6,37,5),(13,31,35),(17,51,23),(18,8,19),(19,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,1),(2,6,11),(10,3,1),(11,31,27),(14,45,23),(15,30,1),(4,15,8),(5,35,27),(7,11,32),(8,29,19),(9,25,11),(16,9,30),(12,44,37),(6,58,54),(13,34,15),(17,8,55),(18,14,31),(19,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,1),(2,8,5),(10,6,4),(11,34,30),(14,8,41),(15,38,15),(4,19,13),(5,38,31),(7,11,10),(8,20,19),(9,12,34),(16,26,13),(12,39,34),(6,10,22),(13,36,33),(17,27,25),(18,17,39),(19,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,1),(2,6,11),(10,20,1),(11,2,13),(14,22,13),(15,49,36),(4,25,41),(5,40,58),(7,0,15),(8,25,9),(9,25,19),(16,35,30),(12,36,55),(6,30,1),(13,38,7),(17,16,28),(18,24,50),(19,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,1),(2,8,5),(10,22,4),(11,5,17),(14,37,32),(15,55,52),(4,29,48),(5,42,1),(7,0,27),(8,15,9),(9,12,9),(16,16,13),(12,30,52),(6,48,32),(13,40,27),(17,35,58),(18,28,56),(19,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,1),(2,2,9),(10,18,19),(11,11,12),(14,6,9),(15,3,10),(4,33,34),(5,44,45),(7,11,24),(8,8,19),(9,21,23),(16,18,22),(12,27,28),(6,7,16),(13,43,6),(17,47,29),(18,32,4),(19,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,1),(2,4,3),(10,21,23),(11,14,15),(14,14,26),(15,11,24),(4,37,40),(5,46,51),(7,11,1),(8,26,19),(9,5,15),(16,36,8),(12,23,26),(6,17,50),(13,45,25),(17,12,59),(18,37,11),(19,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(10,14,8),(11,16,6),(14,21,38),(15,14,34),(4,39,24),(5,47,30),(7,23,19),(8,31,27),(9,31,6),(16,21,33),(12,22,7),(6,29,8),(13,47,41),(17,5,1),(18,38,16),(19,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,1),(2,2,9),(10,9,19),(11,18,33),(14,31,1),(15,20,45),(4,42,4),(5,48,15),(7,0,5),(8,2,9),(9,21,35),(16,10,22),(12,20,45),(6,43,25),(13,49,59),(17,56,3),(18,41,22),(19,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(10,17,12),(11,19,10),(14,36,7),(15,23,51),(4,44,30),(5,50,34),(7,23,31),(8,22,27),(9,17,30),(16,3,17),(12,17,5),(6,47,41),(13,50,5),(17,24,31),(18,43,26),(19,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,1),(2,6,11),(10,13,1),(11,24,4),(14,5,35),(15,35,9),(4,50,17),(5,52,23),(7,0,29),(8,13,9),(9,25,13),(16,7,30),(12,12,40),(6,6,24),(13,51,39),(17,39,4),(18,49,36),(19,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(10,7,12),(11,26,32),(14,10,44),(15,40,18),(4,53,58),(5,53,5),(7,11,14),(8,17,19),(9,17,4),(16,31,17),(12,10,21),(6,13,49),(13,53,58),(17,32,6),(18,52,40),(19,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,1),(2,0,1),(10,10,15),(11,29,35),(14,20,11),(15,47,33),(4,55,2),(5,55,8),(7,11,26),(8,4,19),(9,0,28),(16,11,2),(12,8,18),(6,27,12),(13,56,18),(17,52,34),(18,54,48),(19,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,1),(2,6,11),(10,3,1),(11,31,27),(14,30,23),(15,53,43),(4,56,52),(5,57,49),(7,23,9),(8,10,27),(9,25,22),(16,32,30),(12,6,58),(6,42,36),(13,57,32),(17,44,36),(18,57,53),(19,0,29),(0,0,0)]
] = true := by decide +kernel

private lemma column21 : ∀ r ∈ list21,
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 :=
  checkRows21_sound orbitTable_ok col21_ok

private lemma route (q : ℕ) (hq : q % 9450 ∈ ([3288, 7068, 8958] : List ℕ)) :
    q % 198450 ∈ list21 ∨ q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([3288, 7068, 8958] : List ℕ), ∀ j : Fin 231,
      (r0 + 9450 * j.val) % 198450 ∈ list21 ∨ r0 + 9450 * j.val ∈ list22 ∨
      r0 + 9450 * j.val ∈ list23 ∨ r0 + 9450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 9450) hq ⟨(q / 9450) % 231, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 9450 + 9450 * (q / 9450 % 231) = q % 2182950 := by omega
  have h2 : (q % 9450 + 9450 * (q / 9450 % 231)) % 198450 = q % 198450 := by omega
  rwa [h2, h1] at h

def H1 : Prop :=
  ∀ r ∈ ([22188, 25968, 46758, 50538, 56208, 82668, 84558, 88338, 94008, 112908, 122358, 129918, 135588, 148818, 150708, 158268, 173388, 186618, 196068, 197958, 205518, 220638, 230088, 245208, 248988, 264108, 281118, 305688, 311358, 320808, 334038, 347268, 349158, 385068, 394518, 396408, 422868, 432318, 443658, 462558, 479568, 481458, 485238, 489018, 517368, 526818, 538158, 545718, 547608, 574068, 594858, 602418, 621318, 642108, 651558, 659118, 661008, 678018, 683688, 689358, 696918, 702588, 715818, 736608, 744168, 772518, 791418, 793308, 800868, 819768, 850008, 882138, 887808, 901038, 923718, 944508, 989868, 991758, 999318, 1014438, 1018218, 1023888, 1027668, 1039008, 1056018, 1074918, 1080588, 1084368, 1093818, 1099488, 1105158, 1142958, 1150518, 1165638, 1169418, 1178868, 1188318, 1212888, 1245018, 1246908, 1273368, 1282818, 1297938, 1303608, 1311168, 1313058, 1348968, 1364088, 1367868, 1386768, 1388658, 1398108, 1411338, 1415118, 1420788, 1443468, 1445358, 1452918, 1454808, 1483158, 1496388, 1502058, 1530408, 1537968, 1562538, 1585218, 1587108, 1594668, 1609788, 1638138, 1641918, 1651368, 1670268, 1672158, 1675938, 1679718, 1689168, 1709958, 1717518, 1736418, 1764768, 1785558, 1793118, 1812018, 1817688, 1840368, 1842258, 1849818, 1851708, 1868718, 1870608, 1880058, 1893288, 1898958, 1906518, 1908408, 1921638, 1934868, 1936758, 1944318, 1963218, 1972668, 1982118, 1984008, 1993458, 2006688, 2031258, 2035038, 2048268, 2069058, 2072838, 2076618, 2086068, 2097408, 2104968, 2114418, 2120088, 2125758, 2142768, 2171118, 2182458] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

def H2 : Prop :=
  ∀ r ∈ ([7068, 8958, 31638, 35418, 54318, 63768, 92118, 120468, 141258, 177168, 252768, 254658, 286788, 328368, 375618, 403968, 405858, 428538, 447438, 451218, 498468, 504138, 532488, 570288, 583518, 645888, 687468, 708258, 717708, 725268, 730938, 753618, 768738, 781968, 802758, 825438, 829218, 844338, 876468, 878358, 885918, 895368, 906708, 914268, 916158, 929388, 935058, 952068, 967188, 980418, 1001208, 1046568, 1086258, 1122168, 1133508, 1141068, 1190208, 1197768, 1216668, 1222338, 1241238, 1275258, 1279038, 1292268, 1320618, 1339518, 1396218, 1424568, 1439688, 1471818, 1519068, 1524738, 1539858, 1566318, 1596558, 1619238, 1653258, 1694838, 1700508, 1708068, 1723188, 1745868, 1760988, 1808238, 1832808, 1915968, 1927308, 1959438, 2016138, 2038818, 2050158, 2067168, 2078508, 2091738, 2157888, 2161668, 2180568] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

def H3 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([65658, 101568, 107238, 207408, 224418, 233868, 262218, 283008, 290568, 292458, 300018, 318918, 339708, 356718, 371838, 419088, 453108, 460668, 490908, 509808, 519258, 555168, 592968, 604308, 617538, 626988, 630768, 649668, 679908, 746058, 815988, 840558, 848118, 857568, 859458, 942618, 970968, 1042788, 1048458, 1057908, 1076808, 1112718, 1114608, 1127838, 1199658, 1226118, 1237458, 1254468, 1256358, 1284708, 1326288, 1331958, 1341408, 1377318, 1435908, 1473708, 1477488, 1481268, 1490718, 1509618, 1511508, 1547418, 1575768, 1613568, 1623018, 1634358, 1643808, 1681608, 1728858, 1738308, 1774218, 1783668, 1795008, 1821468, 1836588, 1874388, 1878168, 1887618, 1991568, 2010468, 2019918, 2040708, 2106858, 2133318, 2135208] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2705)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2705)).choose k) = true

theorem main : H1 → H2 → H3 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro h22 h23 hrem q hq
  have hq' : q % 9450 ∈ ([3288, 7068, 8958] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 2705) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h
  · exact witness _ 21 (by decide) (by omega) (lift21 q (column21 _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22 _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
