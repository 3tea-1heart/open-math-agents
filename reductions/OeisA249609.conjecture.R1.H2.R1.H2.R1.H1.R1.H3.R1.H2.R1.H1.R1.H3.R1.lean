import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib.Tactic

/- Column-21 shared-orbit binary long-division proof and column-22/23 reduction
   for OeisA249609 progression 3240*q + 2705 on 3 classes mod 9450.
   Unconditionally proves 28/63 mod-198450 lifts via column 21 inline, and reduces the rest to
   H1 (180 finite column-22 checks), H2 (112 finite column-23 checks), and H3 (93 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1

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
private def orb4 : Orbit := (97987168125, 19062749996, [
  (340200,18129538871,1), (680400,17196327746,0), (850500,65723306246,0), (960035,94975435903,1), (1530900,63856883996,1), (1640435,94042224778,0), 
  (1701000,14396694371,0), (2041200,13463483246,0), (2150735,68845524403,1), (2381400,12530272121,0), (2490935,19385334778,0), (2661035,43648824028,1), 
  (3001235,92175802528,0), (3742200,8797427621,1), (4082400,7864216496,0), (4191935,66045891028,1), (4362035,90309380278,1), (4932900,54524772746,1), 
  (5042435,89376169153,1), (5212535,15652490278,0), (5443200,4131371996,1), (5552735,64179468778,1), (5892935,14719279153,0), (6403235,87509746903,0), 
  (6743435,38049557278,0), (7484400,96519273371,1), (7593935,61379835403,0), (7764035,85643324653,1), (8505000,93719639996,1), (8954735,59513413153,1), 
  (9294935,10053223528,1), (9355500,42393028121,0), (10315535,57646990903,1), (11056500,37726972496,0), (11166035,80977269028,1), (12016535,6320379028,0), 
  (12247200,83454317621,0), (12356735,54847357528,1), (12757500,33060916871,1), (13437900,31194494621,0), (13608000,79721473121,1), (13948200,78788261996,1), 
  (14057735,3520745653,1), (14397935,52047724153,1), (15138900,26528438996,1), (15418535,1654323403,0), (15758735,50181301903,1), (16098935,721112278,1), 
  (16159500,23728805621,1), (16499700,22795594496,1), (16839900,21862383371,1), (17010000,70389361871,1), (17119535,48314879653,1), (17350200,69456150746,1), 
  (17690400,68522939621,0), (17860500,19062749996,1)
])
private lemma orb4_ok : OrbitValid orb4 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (97987168125, 45939574253, [
  (170100,18876451628,0), (279635,88706846854,1), (340200,89800497128,0), (619835,61643724229,1), (789935,97105746979,0), (850500,8611129253,0), 
  (1020600,79535174753,0), (1190700,52472052128,0), (1470335,42979501729,0), (1640435,78441524479,1), (1871100,42206729753,0), (2041200,15143607128,0), 
  (2490935,59777301979,1), (2721600,4878284753,0), (3681635,14049956854,0), (3742200,38473885253,0), (4252500,55271685503,0), (4872335,66309779854,0), 
  (5042435,3784634479,0), (5382635,74708679979,0), (5892935,83107580104,1), (6123600,51538841003,1), (6804000,41273518628,1), (6974100,14210396003,0), 
  (7423835,10317112354,0), (7593935,45779135104,1), (7934135,18716012479,0), (8505000,64603796753,1), (8675100,37540674128,1), (8845200,10477551503,1), 
  (9124835,70975835479,0), (9294935,8450690104,0), (9355500,27275351753,0), (9695700,71136274628,0), (9975335,52311612979,0), (10145435,87773635729,1), 
  (11396700,94466552753,0), (11676335,14983167979,0), (12186635,23382068104,1), (12696935,31780968229,1), (13377335,75641891104,0), (13608000,36607463003,1), 
  (13887635,84040791229,1), (14227835,56977668604,0), (14458500,97266186128,1), (15309000,59937741128,1), (15649200,5811495878,1), (16439135,28048123729,0), 
  (16499700,66470219003,0), (16779335,985001104,0), (16949435,36447023854,0), (17010000,83268019253,1), (17180100,56204896628,1), (17289635,9383901229,0), 
  (17350200,29141774003,0), (17860500,45939574253,0)
])
private lemma orb5_ok : OrbitValid orb5 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (141537020625, 69683203301, [
  (18900,34635941051,1), (33935,19026533518,0), (94500,35983912676,0), (128435,72945398518,0), (151200,72379146551,1), (189000,2284622051,1), 
  (204035,2850874018,0), (207900,108774380426,0), (245700,38679855926,1), (260735,91817001268,1), (302400,75075089801,1), (317435,39246107893,1), 
  (378000,76423061426,1), (393035,110688604018,1), (434700,112818295301,0), (449735,58117710643,1), (582035,76989313393,1), (638735,24418420018,1), 
  (680400,81814947926,0), (756000,83162919551,1), (771035,43290022768,1), (774900,48115657301,1), (884435,79685256643,0), (907200,85858862801,1), 
  (945000,15764338301,1), (960035,9590732143,1), (1054535,63509597143,0), (1058400,88554806051,0), (1073435,45985966018,1), (1111235,10938703768,1), 
  (1205735,64857568768,0), (1228500,56203487051,1), (1338035,83729171518,0), (1341900,128993954801,0), (1379700,58899430301,0), (1451435,120124405393,0), 
  (1474200,25200139676,1), (1489235,85077143143,1), (1530900,61595373551,1), (1545935,32506249768,1), (1583735,138996008143,0), (1606500,62943345176,0), 
  (1621535,103948745893,0), (1663200,99338579051,1), (1701000,29244054551,0), (1716035,16330590268,0), (1734935,140343979768,1), (1757700,65639288426,1), 
  (1795500,137081784551,0), (1810535,70249455268,1), (1814400,102034522301,0), (1829435,52725824143,0), (1867235,17678561893,0), (1908900,68335231676,0), 
  (1923935,106644689143,1), (1984500,69683203301,0)
])
private lemma orb6_ok : OrbitValid orb6 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (293961504375, 131262287017, [
  (789935,13236307256,1), (3341435,69228974756,0), (5892935,125221642256,0), (6913535,206411010131,1), (8444435,181214309756,0), (10995935,237206977256,0), 
  (12016535,24434840756,1), (15588635,161616876131,0), (17860500,33275118892,0), (18650435,111223475381,1), (21201935,167216142881,1), (23243135,35633374256,1), 
  (25794635,91626041756,0), (26304935,279201477881,0), (30897635,203611376756,1), (31407935,97225308506,1), (32428535,178414676381,1), (33449135,259604044256,0), 
  (33959435,153217976006,0), (35721000,229249455142,0), (36000635,21635207381,1), (37531535,290400011381,1), (38552135,77627874881,1), (41103635,133620542381,0), 
  (42634535,108423842006,0), (46206635,245605877381,0), (47737535,220409177006,1), (50289035,276401844506,1), (51309635,63629708006,1), (52840535,38433007631,0), 
  (53581500,131262287017,0)
])
private lemma orb7_ok : OrbitValid orb7 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (293961504375, 3240174611, [
  (510300,106826609486,1), (4082400,244008644861,1), (5103000,157220010236,1), (5613300,260806445111,1), (5892935,89580609973,1), (8164800,190815610736,1), 
  (9185400,104026976111,1), (10206000,17238341486,0), (12757500,241209011486,0), (16839900,188015977361,0), (18370800,204813777611,0), (20412000,31236508361,0), 
  (23753435,285554946223,1), (26025300,288802778861,0), (29597400,132023309861,1), (31128300,148821110111,0), (33169500,269205345236,0), (33679800,78830275736,1), 
  (34700400,286003145486,0), (38272500,129223676486,1), (38782800,232810111361,1), (40824000,59232842111,1), (41613935,187567778098,0), (42354900,76030642361,0), 
  (43375500,283203512111,1), (43885800,92828442611,1), (44906400,6039807986,1), (46437300,22837608236,1), (47457900,230010477986,1), (51030000,73231008986,1), 
  (53581500,3240174611,1)
])
private lemma orb8_ok : OrbitValid orb8 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (881884513125, 637062348046, [
  (2831135,319065701303,0), (5892935,713814007178,1), (10485635,864994209428,1), (21201935,41901997178,0), (22963500,385095344296,0), (42634535,159486598928,1), 
  (44165435,797803008428,1), (45927000,133128340546,0), (48758135,67098697553,0), (56412635,613027205678,1), (57943535,369459102053,1), (64067135,277071200678,0), 
  (65598035,33503097053,0), (67128935,671819506553,1), (68890500,763045849921,0), (73252535,579431605178,1), (82437935,881792009678,0), (90092435,545836004678,1), 
  (91854000,511078846171,1), (94685135,697016206928,1), (97746935,209879999678,0), (105401435,755808507803,1), (111525035,663420606428,1), (114817500,259111842421,0), 
  (117648635,571032705053,1), (119179535,327464601428,1), (125303135,235076700053,0), (128364935,629825005928,1), (132957635,781005208178,0), (136019435,293869000928,1), 
  (137781000,7144838671,0), (140612135,445049203178,0), (142143035,201481099553,1), (149797535,747409607678,0), (160744500,637062348046,0)
])
private lemma orb9_ok : OrbitValid orb9 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (1273833185625, 1249580843944, [
  (510300,12142892194,0), (789935,575710868267,1), (1530900,84933359944,1), (2551500,157723827694,1), (3061800,194119061569,0), (3341435,29782360142,1), 
  (4082400,266909529319,0), (5103000,339699997069,0), (5613300,376095230944,0), (5892935,757687037642,1), (6633900,448885698694,0), (7654500,521676166444,0), 
  (8164800,558071400319,1), (8444435,211758529517,1), (9185400,630861868069,0), (10206000,703652335819,0), (10716300,740047569694,0), (10995935,939663207017,0), 
  (12757500,885628505194,0), (13267800,922023739069,1), (13547435,393734698892,0), (15309000,1067604674569,1), (15819300,1103999908444,1), (16098935,1121639376392,1), 
  (16839900,1176790376194,0), (17860500,1249580843944,1)
])
private lemma orb10_ok : OrbitValid orb10 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1273833185625, 164602740517, [
  (510300,1001693119642,1), (789935,690344826506,1), (1020600,564950313142,1), (1300235,471973423256,0), (2551500,528555079267,0), (3061800,91812272767,1), 
  (3341435,872320995881,1), (3572100,928902651892,1), (3851735,653949592631,0), (4872335,217206786131,0), (5103000,892507418017,0), (5613300,455764611517,0), 
  (5892935,1054297165256,1), (6123600,19021805017,0), (6403235,835925762006,0), (7423835,399182955506,1), (7654500,1256459756767,1), (8164800,819716950267,0), 
  (8444435,1236273334631,0), (8675100,382974143767,1), (8954735,1017901931381,0), (9975335,581159124881,1), (10206000,346578909892,0), (10995935,144416318381,0), 
  (11226600,746926482517,1), (11506235,1199878100756,1), (12526835,763135294256,0), (12757500,710531248642,0), (13547435,326392487756,1), (13778100,1110878821267,1), 
  (14057735,108021084506,0), (15078335,945111463631,0), (15309000,1074483587392,1), (15819300,637740780892,0), (16098935,508368657131,1), (16329600,200997974392,1), 
  (16609235,289997253881,0), (17860500,164602740517,1)
])
private lemma orb11_ok : OrbitValid orb11 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1273833185625, 141147899723, [
  (170100,590022450848,1), (449735,761019305689,1), (510300,213938367473,1), (619835,348539988439,0), (850500,1111687469723,1), (1020600,286728835223,1), 
  (1360800,1184477937473,1), (1701000,808393854098,1), (2150735,457725690064,0), (2490935,906600241189,0), (2721600,953974789598,1), (3001235,942995475064,1), 
  (3851735,154432074439,0), (3912300,274597090598,0), (4191935,603306625564,1), (4252500,1172346192848,0), (4422600,347387558348,0), (4872335,227222542189,1), 
  (5042435,1088576410564,1), (5103000,869052577223,1), (5613300,941843044973,1), (5892935,300013009939,0), (6403235,336408243814,0), (6804000,262465345973,0), 
  (7593935,1270552579939,1), (8104235,33114628189,1), (8444435,481989179314,0), (8505000,929711300348,0), (9124835,105905095939,0), (9294935,967258964314,0), 
  (9355500,626417684723,1), (10376100,771998620223,0), (10655735,215090797564,0), (10825835,1076444665939,0), (11676335,287881265314,1), (12417300,1063160491223,0), 
  (12696935,360671733064,0), (12927600,1135950958973,1), (13207235,397066966939,1), (13778100,832657343348,1), (14057735,882336751939,1), (14118300,456573259973,1), 
  (15078335,955127219689,1), (15248435,542647902439,0), (15479100,226070112098,1), (15819300,1123819214348,1), (15928835,166563819064,1), (16159500,747735130973,0), 
  (16329600,1196609682098,0), (16949435,239354286814,0), (17010000,444441515348,0), (17180100,893316066473,1), (17459735,275749520689,1), (17520300,517231983098,1), 
  (17629835,1137103389064,0), (17860500,141147899723,1)
])
private lemma orb12_ok : OrbitValid orb12 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (3821499556875, 1318971718208, [
  (510300,3211523879708,0), (789935,1496155178044,1), (1020600,1282576484333,1), (2551500,3138733411958,1), (3061800,1209786016583,1), (3341435,2406036024919,1), 
  (3572100,3102338178083,1), (4872335,1423364710294,1), (5613300,3029547710333,1), (5892935,3315916871794,1), (6123600,1100600314958,1), (6403235,440693395669,1), 
  (8164800,1027809847208,0), (8954735,1350574242544,1), (9975335,3243126404044,0), (10995935,1314179008669,0), (11226600,918624145583,0), (12526835,331507694044,0), 
  (12757500,2774781073208,0), (13547435,2224059855544,1), (16098935,3133940702419,1), (18370800,663857508458,1), (19160735,1168598073169,0), (20412000,591067040708,1), 
  (20922300,2483619202208,1), (21712235,2078478920044,0), (22732835,149531524669,0), (25284335,1059412371544,0), (25515000,409090871333,0), (26025300,2301643032833,1), 
  (26304935,2951964533044,0), (26535600,372695637458,0), (26815235,76741056919,0), (28066500,2228852565083,1), (29087100,2192457331208,1), (29366735,986621903794,0), 
  (30387335,2879174065294,0), (31918235,1896502750669,1), (32938835,3789054912169,1), (33959435,1860107516794,1), (34190100,2010481161833,1), (39062435,3679869210544,1), 
  (39572735,804645734419,0), (40824000,3684661920083,0), (43375500,1682924056958,1), (44675735,2624407428169,1), (45696335,695460032794,1), (45927000,3502685750708,1), 
  (46947600,3466290516833,1), (49268435,3497893041169,1), (49499100,1464552653708,1), (51030000,3320709581333,0), (51540300,1391762185958,1), (52050600,3284314347458,0), 
  (52330235,1532550411919,1), (53581500,1318971718208,1)
])
private lemma orb13_ok : OrbitValid orb13 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (11464498670625, 9362415527464, [
  (1530900,5650101672214,1), (5892935,10500139356752,0), (7654500,2265344921839,1), (12247200,2592902026714,1), (15309000,6632772986839,1), (16839900,2920459131589,0), 
  (19671035,5259225678752,1), (19901700,6960330091714,1), (24263735,11155253566502,0), (24494400,7287887196589,1), (28856435,5586782783627,0), (30618000,3903130446214,1), 
  (35210700,4230687551089,1), (42634535,345869105627,0), (47227235,6241896993377,0), (51819935,673426210502,0), (55112400,1828602115339,0), (61236000,9908344035589,1), 
  (62766900,6196030180339,1), (65598035,6897011203127,1), (73483200,3138830534839,1), (74783435,7224568308002,0), (76545000,7178701494964,1), (85730400,7833815704714,0), 
  (88561535,1983654630002,1), (93154235,7879682517752,0), (97746935,2311211734877,0), (99508500,8816487019339,1), (108693900,9471601229089,0), (111525035,8534796727502,0), 
  (111755700,2046973518589,1), (116117735,2966325944627,1), (119410200,6414401583589,0), (120710435,8862353832377,0), (124002900,6741958688464,0), (130126500,3357201938089,0), 
  (134488535,3621440154377,0), (134719200,3684759042964,0), (137781000,7724630003089,0), (139081235,9517468042127,1), (142373700,8052187107964,0), (143673935,3948997259252,1), 
  (145435500,627559397464,0), (146966400,8379744212839,1), (154620900,1282673607214,0), (157452035,10172582251877,1), (160744500,9362415527464,1)
])
private lemma orb14_ok : OrbitValid orb14 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (11464498670625, 7612081407362, [
  (5892935,11162829939841,1), (6123600,10014166843112,0), (7423835,2864716616341,0), (7654500,4882438866737,1), (12247200,951753608237,1), (13547435,4065759334216,0), 
  (15309000,2152796326112,0), (18140135,2100416704966,1), (21201935,8433187399216,1), (22732835,135074075716,0), (25794635,6467844769966,0), (27556200,6956967197612,0), 
  (30387335,4502502140716,0), (30618000,8158009915487,0), (36510935,5703544858591,0), (36741600,10560095351237,1), (38272500,5428367374862,0), (41103635,3738202229341,0), 
  (42865200,1497682116362,0), (59705100,2371167729362,1), (61005335,10507715730091,0), (67128935,244259777341,1), (67359600,11106023859362,0), (68659835,3410645124466,0), 
  (68890500,5974295882987,1), (73483200,2043610624487,1), (79376135,2646345213091,1), (81137700,10778466754487,1), (82437935,8979115907341,1), (84199500,515010801737,1), 
  (88792200,8048824213862,1), (90323100,2917096237487,0), (91623335,5048430648841,0), (97977600,187453696862,1), (105401435,10616901431716,0), (111755700,11324395262612,0), 
  (114586835,6686216173216,1), (117648635,1554488196841,1), (125303135,5921916261841,0), (129895835,3956573632591,0), (130126500,7066152899237,1), (134719200,3135467640737,1), 
  (136019435,5157616350466,0), (136250100,9468238334987,1), (140612135,3192273721216,1), (142373700,405825100112,0), (143673935,9525044415466,0), (145435500,1606867817987,1), 
  (148266635,7559701786216,1), (151328435,2427973809841,0), (151559100,4008953253737,0), (152859335,5594359156966,0), (153090000,10341723947987,0), (157682700,6411038689487,1), 
  (160513835,9961787221966,0), (160744500,7612081407362,0)
])
private lemma orb15_ok : OrbitValid orb15 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (11464498670625, 8445602535164, [
  (1530900,365860614914,0), (3061800,3750617365289,1), (5892935,877332422227,0), (7654500,2440388945789,1), (15309000,7899674027039,0), (16839900,11284430777414,0), 
  (28856435,9066260044102,1), (51819935,5790688995352,0), (56643300,7572116922164,1), (71952300,7026188414039,1), (74783435,2515117946602,0), (76545000,5715959994539,0), 
  (78075900,9100716744914,1), (84199500,11175245075789,0), (87261300,6480259905914,1), (93384900,8554788236789,0), (94915800,475046316539,0), (97746935,10704045568477,1), 
  (99508500,10629316567664,0), (102570300,5934331397789,1), (110224800,11393616479039,0), (114817500,10083388059539,0), (116348400,2003646139289,0), (117879300,5388402889664,0), 
  (120710435,7428474519727,0), (122472000,4078174470164,0), (124002900,7462931220539,0), (131657400,1457717631164,1), (133188300,4842474381539,1), (140842800,10301759462789,1), 
  (143673935,4152903470977,1), (145435500,8991531043289,1), (146966400,911789123039,0), (153090000,2986317453914,1), (160744500,8445602535164,1)
])
private lemma orb16_ok : OrbitValid orb16 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (64965492466875, 56219223515423, [
  (1810535,29468369405914,1), (3851735,15237832960789,1), (5103000,50032033756673,0), (5892935,1007296515664,1), (6913535,26374774526539,1), (8954735,12144238081414,0), 
  (12016535,23281179647164,0), (12247200,15383771107673,1), (14057735,9050643202039,0), (14288400,51888190684298,0), (17119535,20187584767789,1), (17350200,9196581348923,0), 
  (19391400,45701000925548,0), (20412000,31470464480423,0), (22453200,3009391590173,1), (24263735,2863453443289,1), (25515000,25283274721673,0), (26304935,53598409465039,0), 
  (29597400,33326621408048,1), (30618000,19096084962923,0), (31407935,50504814585664,1), (32428535,10906800129664,1), (37762200,49413314780798,0), (39803400,20952241890548,0), 
  (40824000,6721705445423,1), (44906400,14765052131798,1), (46716935,41224029947539,1), (47968200,37038935263298,1), (51819935,38130435068164,0), (52840535,63497913079039,0), 
  (55112400,2390672614298,1), (56922935,35036840188789,1), (57943535,60404318199664,1), (59984735,46173781754539,0), (62025935,31943245309414,1), (63046535,57310723320289,1), 
  (65087735,43080186875164,1), (66339000,40751249118548,0), (70421400,48794595804923,0), (72231935,25756055550664,0), (73483200,6102986469548,0), (80396735,33799402237039,0), 
  (81648000,22189679842298,0), (85499735,30705807357664,1), (86751000,16002490083548,0), (87540935,16475270912539,0), (88561535,41842748923414,1), (88792200,52506909660173,1), 
  (90833400,24045836769923,1), (93664535,38749154044039,1), (95936400,17858647011173,0), (96957000,3628110566048,1), (98998200,40132530142673,0), (102849935,7194486274414,0), 
  (106142400,5484267493673,0), (107163000,56219223515423,1)
])
private lemma orb17_ok : OrbitValid orb17 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (194896477400625, 149034977991722, [
  (5892935,18465449196196,1), (6123600,169452704195597,1), (12247200,189870430399472,1), (15309000,102631054801097,1), (18140135,38883175400071,1), (21201935,92711726301196,1), 
  (27556200,143466507208847,0), (30387335,59300901603946,1), (30618000,56227131610472,1), (36510935,166958003406196,1), (36741600,76644857814347,0), (42865200,97062584018222,1), 
  (61005335,12896978413321,0), (67128935,120554080215571,0), (67359600,178733488833722,1), (73483200,4254737636972,0), (79376135,140971806419446,0), (82437935,194800357320571,0), 
  (88792200,152747291846972,0), (91623335,161389532623321,1), (97977600,85925642452472,1), (125303135,168814160333821,0), (134719200,13535522275097,0), (140612135,48163960038196,1), 
  (143673935,101992510939321,1), (152859335,68581686242071,1), (153090000,74788700886722,0), (168168335,142827963347071,1), (168399000,28384777696097,0), (174291935,55588587748696,1), 
  (183477335,22177763051446,1), (186539135,76006313952571,1), (199017000,130473408715472,0), (201848135,150252591057571,0), (220449600,104487211728722,0), (229404335,50020116965821,1), 
  (229635000,37665562334222,1), (241882200,78501014741972,1), (244944000,186158116544222,1), (251067600,11679365347472,1), (266145935,111273295577446,0), (272500200,180589645761347,0), 
  (275331335,77862470880196,1), (278393135,131691021781321,1), (290640335,152108747985196,1), (290871000,46946346972347,1), (296763935,64869372386821,0), (296994600,67364073176222,1), 
  (303118200,87781799380097,1), (306180000,542423781722,1), (309011135,85287098590696,1), (312072935,139115649491821,0), (312303600,20960149985597,0), (318427200,41377876189472,0), 
  (321258335,105704824794571,0), (321489000,149034977991722,1)
])
private lemma orb18_ok : OrbitValid orb18 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (194896477400625, 1, [
  (2831135,134254812229493,1), (5892935,8036141150993,1), (12016535,145391753795243,1), (18140135,87850889038868,0), (21201935,156528695360993,1), (33449135,41446965848243,1), 
  (36510935,110124772170368,1), (42634535,52583907413993,1), (48758135,189939520058243,1), (73252535,154672538433368,1), (79376135,97131673676993,0), (94685135,50727750486368,1), 
  (103870535,61864692052118,0), (140612135,106412458315118,0), (158982935,128686341446618,1), (174291935,82282418255993,1), (204909935,184371049275368,0), (226342535,80426261328368,0), 
  (235527935,91563202894118,0), (247775135,171377950781993,1), (250836935,45159279703493,1), (256960535,182514892347743,0), (278393135,78570104400743,1), (296763935,100843987532243,0), 
  (302887535,43303122775868,1), (309011135,180658735420118,0), (312072935,54440064341618,1), (318196535,191795676985868,1), (321489000,1,1)
])
private lemma orb19_ok : OrbitValid orb19 := checkOrbit_sound (by decide +kernel)

private def orbitTable : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19]

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  valid_cons orb0_ok (valid_cons orb1_ok (valid_cons orb2_ok (valid_cons orb3_ok (valid_cons orb4_ok (valid_cons orb5_ok (valid_cons orb6_ok (valid_cons orb7_ok (valid_cons orb8_ok (valid_cons orb9_ok (valid_cons orb10_ok (valid_cons orb11_ok (valid_cons orb12_ok (valid_cons orb13_ok (valid_cons orb14_ok (valid_cons orb15_ok (valid_cons orb16_ok (valid_cons orb17_ok (valid_cons orb18_ok (valid_cons orb19_ok (fun _ h => nomatch h))))))))))))))))))))

private def list21 : List ℕ := [1818, 3708, 5598, 11268, 13158, 15048, 22608, 24498, 32058, 43398, 49068, 69858, 77418, 79308, 96318, 98208, 100098, 105768, 109548, 128448, 153018, 162468, 171918, 175698, 185148, 190818, 192708, 194598]
private def list22 : List ℕ := [20718, 30168, 33948, 39618, 52848, 67968, 86868, 115218, 117108, 124668, 126558, 134118, 137898, 147348, 156798, 164358, 183258, 228618, 239958, 251298, 260748, 266418, 270198, 279648, 285318, 287208, 332568, 336348, 343908, 345798, 362808, 372258, 379818, 381708, 430848, 436518, 438408, 447858, 449748, 464868, 485658, 512118, 521568, 531018, 534798, 551808, 561258, 563148, 570708, 578268, 580158, 616068, 636858, 646308, 653868, 657648, 663318, 667098, 676548, 684108, 685998, 703008, 710568, 714348, 729468, 731358, 733248, 738918, 752148, 759708, 761598, 769158, 833418, 846648, 854208, 856098, 861768, 880668, 884448, 901458, 912798, 937368, 958158, 960048, 1026198, 1031868, 1043208, 1045098, 1050768, 1063998, 1109358, 1118808, 1126368, 1130148, 1139598, 1149048, 1166058, 1175508, 1211418, 1249218, 1251108, 1252998, 1262448, 1277568, 1279458, 1298358, 1305918, 1309698, 1315368, 1336158, 1338048, 1355058, 1428768, 1430658, 1440108, 1441998, 1447668, 1449558, 1457118, 1460898, 1476018, 1513818, 1515708, 1523268, 1525158, 1532718, 1534608, 1555398, 1572408, 1608318, 1627218, 1629108, 1646118, 1659348, 1668798, 1674468, 1695258, 1702818, 1704708, 1712268, 1721718, 1723608, 1733058, 1742508, 1751958, 1753848, 1768968, 1770858, 1816218, 1827558, 1837008, 1844568, 1857798, 1876698, 1893708, 1901268, 1910718, 1912608, 1922058, 1929618, 1931508, 1940958, 1967418, 2005218, 2026008, 2035458, 2052468, 2065698, 2073258, 2092158, 2099718, 2101608, 2111058, 2118618, 2120508, 2129958, 2141298, 2148858, 2150748, 2165868]
private def list23 : List ℕ := [60408, 62298, 71748, 81198, 88758, 90648, 107658, 143568, 154908, 166248, 181368, 219168, 232398, 289098, 306108, 317448, 325008, 342018, 427068, 455418, 457308, 468648, 478098, 504558, 514008, 553698, 625518, 629298, 682218, 712458, 740808, 742698, 750258, 778608, 814518, 823968, 844758, 852318, 874998, 909018, 910908, 918468, 927918, 929808, 931698, 948708, 967608, 975168, 1022418, 1033758, 1054548, 1060218, 1073448, 1079118, 1081008, 1082898, 1111248, 1128258, 1135818, 1137708, 1147158, 1156608, 1173618, 1220868, 1230318, 1232208, 1241658, 1243548, 1271898, 1281348, 1307808, 1317258, 1324818, 1326708, 1328598, 1334268, 1345608, 1347498, 1356948, 1372068, 1373958, 1451448, 1477908, 1479798, 1504368, 1506258, 1508148, 1536498, 1553508, 1640448, 1648008, 1649898, 1678248, 1706598, 1725498, 1744398, 1806768, 1825668, 1846458, 1848348, 1867248, 1903158, 1905048, 1920168, 1933398, 1950408, 2014668, 2043018, 2056248, 2075148, 2128068, 2139408]
private def listRem : List ℕ := [41508, 50958, 58518, 118998, 136008, 145458, 173808, 238068, 249408, 256968, 258858, 313668, 315558, 323118, 334458, 353358, 355248, 364698, 417618, 459198, 483768, 487548, 515898, 523458, 532908, 540468, 542358, 544248, 634968, 648198, 655758, 720018, 721908, 776718, 827748, 835308, 865548, 882558, 920358, 939258, 941148, 950598, 977058, 1012968, 1052658, 1099908, 1107468, 1116918, 1158498, 1224648, 1258668, 1364508, 1409868, 1419318, 1423098, 1470348, 1496808, 1527048, 1544058, 1545948, 1562958, 1570518, 1617768, 1621548, 1638558, 1655568, 1676358, 1714158, 1731168, 1734948, 1761408, 1819998, 1838898, 1854018, 1872918, 1874808, 1923948, 1942848, 1952298, 1959858, 1969308, 2018448, 2024118, 2037348, 2044908, 2046798, 2071368, 2103498, 2109168, 2122398, 2131848, 2158308, 2167758]

private lemma col21_ok : checkRows21 orbitTable list21 [
  [(0,0,0),(0,0,1),(1,0,1),(3,0,1),(2,0,1),(10,0,10),(11,0,13),(14,0,2),(15,0,1),(4,0,23),(5,0,21),(7,0,3),(8,0,5),(9,0,2),(16,0,3),(12,0,22),(6,0,55),(13,0,10),(17,0,4),(18,0,1),(19,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(10,11,2),(11,1,27),(14,4,9),(15,2,8),(4,1,38),(5,1,39),(7,20,27),(8,15,23),(9,31,34),(16,28,31),(12,54,35),(6,5,10),(13,1,18),(17,28,34),(18,2,5),(19,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,1),(2,6,11),(10,20,21),(11,3,4),(14,10,14),(15,5,13),(4,2,4),(5,3,4),(7,9,21),(8,4,13),(9,24,29),(16,20,25),(12,52,53),(6,11,17),(13,3,23),(17,51,5),(18,3,8),(19,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,1),(2,8,5),(10,22,24),(11,5,7),(14,18,27),(15,14,22),(4,7,11),(5,6,10),(7,9,1),(8,22,13),(9,8,17),(16,5,8),(12,48,50),(6,20,40),(13,4,42),(17,17,35),(18,9,14),(19,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,1),(2,4,3),(10,7,18),(11,6,22),(14,21,32),(15,16,27),(4,8,30),(5,7,27),(7,0,25),(8,10,5),(9,5,13),(16,33,7),(12,46,18),(6,24,53),(13,5,47),(17,41,6),(18,11,17),(19,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,1),(2,0,1),(10,17,10),(11,8,37),(14,24,37),(15,19,33),(4,10,46),(5,8,44),(7,20,15),(8,28,23),(9,0,9),(16,24,3),(12,45,33),(6,28,7),(13,7,55),(17,10,36),(18,12,20),(19,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(10,3,6),(11,12,16),(14,38,15),(15,23,45),(4,14,22),(5,11,15),(7,9,22),(8,2,13),(9,15,33),(16,1,11),(12,42,47),(6,44,38),(13,9,28),(17,53,37),(18,15,24),(19,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,1),(2,8,5),(10,13,24),(11,14,31),(14,44,20),(15,26,52),(4,15,36),(5,12,35),(7,0,13),(8,18,5),(9,8,27),(16,29,8),(12,40,13),(6,51,50),(13,11,38),(17,24,7),(18,16,26),(19,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,1),(2,6,11),(10,25,21),(11,18,10),(14,13,40),(15,34,18),(4,21,9),(5,14,54),(7,20,17),(8,27,23),(9,24,11),(16,6,25),(12,36,29),(6,15,30),(13,13,8),(17,12,9),(18,21,34),(19,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(10,5,2),(11,25,21),(14,29,25),(15,42,37),(4,26,20),(5,16,9),(7,20,8),(8,6,23),(9,31,25),(16,2,31),(12,32,26),(6,34,27),(13,17,46),(17,49,11),(18,23,43),(19,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(10,8,6),(11,28,24),(14,43,42),(15,53,50),(4,29,25),(5,17,13),(7,20,19),(8,25,23),(9,15,14),(16,12,11),(12,31,25),(6,49,2),(13,19,16),(17,14,40),(18,27,52),(19,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(10,11,2),(11,1,27),(14,33,9),(15,20,39),(4,37,24),(5,22,2),(7,0,7),(8,29,5),(9,31,6),(16,13,31),(12,21,55),(6,37,41),(13,22,37),(17,8,16),(18,35,22),(19,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,1),(2,8,5),(10,22,24),(11,5,7),(14,3,27),(15,30,6),(4,41,44),(5,23,26),(7,20,10),(8,3,23),(9,8,30),(16,26,8),(12,16,19),(6,3,23),(13,24,6),(17,52,18),(18,39,30),(19,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,1),(2,4,3),(10,7,18),(11,6,22),(14,8,32),(15,32,11),(4,42,13),(5,24,43),(7,9,4),(8,19,13),(9,5,26),(16,16,7),(12,14,34),(6,9,31),(13,25,15),(17,23,42),(18,40,32),(19,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(10,16,2),(11,17,35),(14,36,34),(15,48,43),(4,52,27),(5,28,51),(7,9,5),(8,17,13),(9,31,28),(16,34,31),(12,5,30),(6,42,4),(13,29,21),(17,25,21),(18,50,47),(19,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,1),(2,6,11),(10,25,21),(11,18,10),(14,41,40),(15,51,49),(4,54,43),(5,29,20),(7,0,28),(8,7,5),(9,24,23),(16,27,25),(12,3,43),(6,48,16),(13,30,27),(17,48,44),(18,53,51),(19,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,1),(2,2,9),(10,9,14),(11,20,26),(14,45,46),(15,54,55),(4,55,12),(5,30,38),(7,20,23),(8,21,23),(9,19,20),(16,17,18),(12,1,12),(6,54,21),(13,32,36),(17,19,22),(18,54,55),(19,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,1),(2,4,3),(10,12,18),(11,23,29),(14,12,16),(15,7,15),(4,3,16),(5,33,40),(7,20,2),(8,12,23),(9,5,7),(16,4,7),(12,51,10),(6,13,47),(13,34,50),(17,38,46),(18,4,10),(19,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(10,5,2),(11,25,21),(14,17,25),(15,12,21),(4,5,53),(5,34,25),(7,0,18),(8,14,5),(9,31,3),(16,21,31),(12,49,41),(6,19,14),(13,35,14),(17,31,47),(18,7,13),(19,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(10,23,6),(11,36,9),(14,6,30),(15,31,10),(4,18,33),(5,37,50),(7,20,12),(8,1,23),(9,15,1),(16,30,11),(12,38,2),(6,8,43),(13,41,26),(17,55,50),(18,19,31),(19,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,1),(2,2,9),(10,19,14),(11,11,2),(14,5,11),(15,4,9),(4,32,19),(5,42,32),(7,9,16),(8,8,13),(9,19,22),(16,14,18),(12,28,15),(6,6,52),(13,44,2),(17,45,27),(18,29,6),(19,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(10,16,2),(11,17,35),(14,23,34),(15,17,29),(4,34,6),(5,45,19),(7,20,14),(8,30,23),(9,31,4),(16,19,31),(12,24,44),(6,25,36),(13,45,40),(17,3,54),(18,33,18),(19,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,1),(2,4,3),(10,12,18),(11,23,29),(14,39,16),(15,25,47),(4,39,48),(5,46,5),(7,0,11),(8,20,5),(9,5,21),(16,22,7),(12,20,27),(6,45,29),(13,48,20),(17,20,29),(18,37,25),(19,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,1),(2,10,13),(10,5,2),(11,25,21),(14,1,25),(15,28,3),(4,40,35),(5,47,41),(7,9,29),(8,26,13),(9,31,12),(16,9,31),(12,17,9),(6,1,46),(13,49,33),(17,13,30),(18,38,28),(19,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,1),(2,4,3),(10,1,18),(11,30,15),(14,19,7),(15,36,24),(4,45,28),(5,49,31),(7,20,26),(8,16,23),(9,5,32),(16,10,7),(12,11,39),(6,22,33),(13,51,12),(17,26,1),(18,42,36),(19,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,1),(2,6,11),(10,4,21),(11,33,19),(14,28,22),(15,41,35),(4,49,31),(5,52,36),(7,20,6),(8,9,23),(9,24,18),(16,32,25),(12,8,37),(6,32,12),(13,52,31),(17,43,32),(18,46,41),(19,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,1),(2,2,9),(10,15,14),(11,34,32),(14,31,26),(15,44,38),(4,50,47),(5,53,48),(7,9,30),(8,24,13),(9,19,16),(16,23,18),(12,7,4),(6,35,18),(13,53,39),(17,15,2),(18,48,44),(19,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,1),(2,12,7),(10,23,6),(11,36,9),(14,35,30),(15,46,40),(4,51,17),(5,55,18),(7,0,24),(8,11,5),(9,15,10),(16,15,11),(12,6,23),(6,39,26),(13,54,43),(17,39,33),(18,49,45),(19,0,26),(0,0,0)]
] = true := by decide +kernel

private lemma column21 : ∀ r ∈ list21,
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 :=
  checkRows21_sound orbitTable_ok col21_ok

private lemma route (q : ℕ) (hq : q % 9450 ∈ ([1818, 3708, 5598] : List ℕ)) :
    q % 198450 ∈ list21 ∨ q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([1818, 3708, 5598] : List ℕ), ∀ j : Fin 231,
      (r0 + 9450 * j.val) % 198450 ∈ list21 ∨ r0 + 9450 * j.val ∈ list22 ∨
      r0 + 9450 * j.val ∈ list23 ∨ r0 + 9450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 9450) hq ⟨(q / 9450) % 231, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 9450 + 9450 * (q / 9450 % 231) = q % 2182950 := by omega
  have h2 : (q % 9450 + 9450 * (q / 9450 % 231)) % 198450 = q % 198450 := by omega
  rwa [h2, h1] at h

def H1 : Prop :=
  ∀ r ∈ ([20718, 30168, 33948, 39618, 52848, 67968, 86868, 115218, 117108, 124668, 126558, 134118, 137898, 147348, 156798, 164358, 183258, 228618, 239958, 251298, 260748, 266418, 270198, 279648, 285318, 287208, 332568, 336348, 343908, 345798, 362808, 372258, 379818, 381708, 430848, 436518, 438408, 447858, 449748, 464868, 485658, 512118, 521568, 531018, 534798, 551808, 561258, 563148, 570708, 578268, 580158, 616068, 636858, 646308, 653868, 657648, 663318, 667098, 676548, 684108, 685998, 703008, 710568, 714348, 729468, 731358, 733248, 738918, 752148, 759708, 761598, 769158, 833418, 846648, 854208, 856098, 861768, 880668, 884448, 901458, 912798, 937368, 958158, 960048, 1026198, 1031868, 1043208, 1045098, 1050768, 1063998, 1109358, 1118808, 1126368, 1130148, 1139598, 1149048, 1166058, 1175508, 1211418, 1249218, 1251108, 1252998, 1262448, 1277568, 1279458, 1298358, 1305918, 1309698, 1315368, 1336158, 1338048, 1355058, 1428768, 1430658, 1440108, 1441998, 1447668, 1449558, 1457118, 1460898, 1476018, 1513818, 1515708, 1523268, 1525158, 1532718, 1534608, 1555398, 1572408, 1608318, 1627218, 1629108, 1646118, 1659348, 1668798, 1674468, 1695258, 1702818, 1704708, 1712268, 1721718, 1723608, 1733058, 1742508, 1751958, 1753848, 1768968, 1770858, 1816218, 1827558, 1837008, 1844568, 1857798, 1876698, 1893708, 1901268, 1910718, 1912608, 1922058, 1929618, 1931508, 1940958, 1967418, 2005218, 2026008, 2035458, 2052468, 2065698, 2073258, 2092158, 2099718, 2101608, 2111058, 2118618, 2120508, 2129958, 2141298, 2148858, 2150748, 2165868] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

def H2 : Prop :=
  ∀ r ∈ ([60408, 62298, 71748, 81198, 88758, 90648, 107658, 143568, 154908, 166248, 181368, 219168, 232398, 289098, 306108, 317448, 325008, 342018, 427068, 455418, 457308, 468648, 478098, 504558, 514008, 553698, 625518, 629298, 682218, 712458, 740808, 742698, 750258, 778608, 814518, 823968, 844758, 852318, 874998, 909018, 910908, 918468, 927918, 929808, 931698, 948708, 967608, 975168, 1022418, 1033758, 1054548, 1060218, 1073448, 1079118, 1081008, 1082898, 1111248, 1128258, 1135818, 1137708, 1147158, 1156608, 1173618, 1220868, 1230318, 1232208, 1241658, 1243548, 1271898, 1281348, 1307808, 1317258, 1324818, 1326708, 1328598, 1334268, 1345608, 1347498, 1356948, 1372068, 1373958, 1451448, 1477908, 1479798, 1504368, 1506258, 1508148, 1536498, 1553508, 1640448, 1648008, 1649898, 1678248, 1706598, 1725498, 1744398, 1806768, 1825668, 1846458, 1848348, 1867248, 1903158, 1905048, 1920168, 1933398, 1950408, 2014668, 2043018, 2056248, 2075148, 2128068, 2139408] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

def H3 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([41508, 50958, 58518, 118998, 136008, 145458, 173808, 238068, 249408, 256968, 258858, 313668, 315558, 323118, 334458, 353358, 355248, 364698, 417618, 459198, 483768, 487548, 515898, 523458, 532908, 540468, 542358, 544248, 634968, 648198, 655758, 720018, 721908, 776718, 827748, 835308, 865548, 882558, 920358, 939258, 941148, 950598, 977058, 1012968, 1052658, 1099908, 1107468, 1116918, 1158498, 1224648, 1258668, 1364508, 1409868, 1419318, 1423098, 1470348, 1496808, 1527048, 1544058, 1545948, 1562958, 1570518, 1617768, 1621548, 1638558, 1655568, 1676358, 1714158, 1731168, 1734948, 1761408, 1819998, 1838898, 1854018, 1872918, 1874808, 1923948, 1942848, 1952298, 1959858, 1969308, 2018448, 2024118, 2037348, 2044908, 2046798, 2071368, 2103498, 2109168, 2122398, 2131848, 2158308, 2167758] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2705)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2705)).choose k) = true

theorem main : H1 → H2 → H3 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro h22 h23 hrem q hq
  have hq' : q % 9450 ∈ ([1818, 3708, 5598] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 2705) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h
  · exact witness _ 21 (by decide) (by omega) (lift21 q (column21 _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22 _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
