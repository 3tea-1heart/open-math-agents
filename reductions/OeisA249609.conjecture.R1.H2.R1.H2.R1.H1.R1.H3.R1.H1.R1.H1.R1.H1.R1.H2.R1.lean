import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Tactic

/- Column-21 shared-orbit binary long-division proof and column-22/23 reduction
   for OeisA249609 progression 3240*q + 2705 on 3 classes mod 9450.
   Unconditionally proves 29/63 mod-198450 lifts via column 21 inline, and reduces the rest to
   H1 (195 finite column-22 checks), H2 (81 finite column-23 checks), and H3 (98 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1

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
private def orb4 : Orbit := (97987168125, 91762365446, [
  (705695,58961386678,0), (1020600,88962732071,1), (1215995,33764686303,1), (1530900,38569331321,0), (1556195,82291664803,0), (1701000,87096309821,1), 
  (2066495,57094964428,0), (2381400,85229887571,0), (2406695,7634774803,0), (3087095,6701563678,0), (3231900,33903275696,1), (3257195,30965052928,0), 
  (3402000,82430254196,1), (4082400,80563831946,0), (4107695,54295331053,0), (4422600,79630620821,0), (4617995,29098630678,1), (4788095,53362119928,0), 
  (5273100,28304008946,0), (5468495,52428908803,0), (5638595,76692398053,0), (5783400,75897776321,0), (5808695,2968719178,1), (6318995,75759186928,0), 
  (6489095,2035508053,1), (6974100,23637953321,1), (7169495,1102296928,0), (8190095,48696064303,0), (9040595,72026342428,1), (9210695,96289831678,0), 
  (9525600,65632453946,0), (9720995,71093131303,0), (11056500,12439419821,0), (11736900,10572997571,1), (11907000,59099976071,1), (12077100,9639786446,0), 
  (12442595,67360286803,0), (12587400,57233553821,0), (12612695,91623776053,0), (12757500,7773364196,0), (13437900,5906941946,1), (13608000,54433920446,1), 
  (13778100,4973730821,1), (13973495,89757353803,0), (14143595,16033674928,1), (14313695,40297164178,1), (14628600,51634287071,0), (14823995,15100463803,1), 
  (15138900,1240886321,1), (15164195,63627442303,1), (15844595,62694231178,0), (15989400,47901442571,1), (16159500,96428421071,0), (16329600,46968231446,0), 
  (17010000,45101809196,0), (17690400,43235386946,1), (17715695,35631108553,0), (17860500,91762365446,1)
])
private lemma orb4_ok : OrbitValid orb4 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (97987168125, 7220694053, [
  (365495,59873091904,1), (510300,24018494303,1), (535595,95335114654,1), (850500,67879417178,0), (1190700,13753171928,1), (1701000,30550972178,0), 
  (2041200,74411895053,0), (2066495,22544646904,1), (2211300,47348772428,0), (2891700,37083450053,0), (2916995,3880424404,0), (3937595,20678224654,1), 
  (4617995,64539147529,0), (4762800,33350605553,1), (4958195,37476024904,0), (5638595,81336947779,0), (5953500,39883083428,1), (6293700,83744006303,0), 
  (6318995,27210702529,0), (6804000,2554638428,1), (7314300,19352438678,1), (7339595,44008502779,1), (7509695,79470525529,1), (7994700,9087116303,1), 
  (8164800,80011161803,0), (8190095,25344280279,0), (8360195,60806303029,0), (8505000,25884916553,0), (8845200,69745839428,0), (9695700,32417394428,0), 
  (9720995,50540980654,1), (10061195,23477858029,0), (10546200,93076117553,1), (10911695,4813635529,0), (11566800,28684549928,0), (11592095,48674558404,0), 
  (11762195,84136581154,1), (12272495,92535481279,1), (12417300,89343273053,0), (12442595,30010335904,0), (12612695,65472358654,0), (13122995,73871258779,0), 
  (13463195,46808136154,0), (13973495,55207036279,0), (14143595,90669059029,1), (14458500,58547305928,1), (14798700,4421060678,1), (14968800,75345106178,1), 
  (15164195,9479691154,1), (15309000,21218860928,1), (15649200,65079783803,1), (15674495,17878591279,0), (15819300,38016661178,1), (16499700,27751338803,1), 
  (16524995,97201536904,1), (16695095,34676391529,0), (17010000,44549139053,0), (17860500,7220694053,0)
])
private lemma orb5_ok : OrbitValid orb5 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (141537020625, 57364597001, [
  (18900,22317334751,1), (44195,67158392293,0), (63095,49634761168,0), (81995,32111130043,1), (94500,23665306376,0), (157595,103553626168,1), 
  (170100,25013278001,0), (176495,86029995043,0), (264600,132851008001,0), (327695,87377966668,0), (359100,99151717376,1), (422195,141296831668,1), 
  (453600,65452426751,1), (459995,106249569418,1), (516695,53678676043,0), (535595,36155044918,0), (548100,31753136126,0), (554495,18631413793,0), 
  (585900,103195632251,0), (611195,107597541043,0), (648995,72550278793,1), (680400,69496341626,1), (705695,19979385418,1), (724595,2455754293,0), 
  (743495,126469143793,1), (756000,70844313251,1), (774900,35797051001,0), (800195,73898250418,1), (913595,110293484293,1), (945000,3445732001,0), 
  (989195,40198959793,0), (1026995,5151697543,0), (1058400,76236199751,0), (1115100,112631433626,1), (1152900,42536909126,1), (1228500,43884880751,0), 
  (1247400,8837618501,0), (1304100,45232852376,1), (1323000,10185590126,1), (1367195,114337399168,0), (1398600,11533561751,0), (1436400,82976057876,0), 
  (1480595,9195612418,1), (1499495,133209001918,0), (1512000,84324029501,0), (1593995,45590846293,1), (1606500,50624738876,0), (1625400,15577476626,0), 
  (1669595,117033342418,0), (1701000,16925448251,1), (1745195,46938817918,1), (1764095,29415186793,0), (1814400,89715916001,1), (1858595,83334051793,0), 
  (1908900,56016625376,1), (1934195,13239527293,1), (1965600,92411859251,0), (1984500,57364597001,1)
])
private lemma orb6_ok : OrbitValid orb6 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (293961504375, 36282132517, [
  (1726295,196080511106,0), (2746895,277269878981,1), (4277795,252073178606,1), (7849895,95293709606,0), (9380795,70097009231,1), (10401395,151286377106,1), 
  (14483795,182082344231,1), (15504395,263271712106,0), (17035295,238075011731,1), (17860500,232256468767,1), (20097095,187681610981,0), (22138295,56098842356,0), 
  (23158895,137288210231,0), (24689795,112091509856,0), (25200095,5705441606,0), (27241295,168084177356,1), (30303095,117690776606,1), (30813395,11304708356,0), 
  (32854595,173683444106,0), (35406095,229676111606,0), (35721000,134269300642,0), (35916395,123290043356,1), (38467895,179282710856,0), (43060595,103692609731,1), 
  (45101795,266071345481,1), (45612095,159685277231,0), (48163595,215677944731,0), (48673895,109291876481,1), (50204795,84095176106,1), (50715095,271670612231,0), 
  (52756295,140087843606,0), (53581500,36282132517,0)
])
private lemma orb7_ok : OrbitValid orb7 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (293961504375, 265256232761, [
  (3061800,4890328886,0), (5103000,125274564011,1), (9695700,175667964761,1), (12442595,249367092598,0), (12757500,209263565261,1), (13267800,18888495761,1), 
  (17350200,259656966011,0), (17860500,69281896511,0), (19901700,189666131636,0), (20922300,102877497011,0), (23473800,32886662636,1), (25004700,49684462886,0), 
  (26025300,256857332636,1), (27556200,273655132886,0), (28066500,83280063386,0), (30107700,203664298511,0), (30303095,151379924473,1), (31128300,116875663886,1), 
  (32659200,133673464136,1), (33169500,237259899011,1), (33679800,46884829511,0), (35210700,63682629761,0), (38272500,97278230261,1), (38782800,200864665136,1), 
  (40313700,217662465386,0), (40824000,27287395886,1), (43885800,60882996386,0), (46437300,284853666386,0), (48163595,53392756348,1), (51030000,41285562761,1), 
  (51540300,144871997636,1), (53581500,265256232761,1)
])
private lemma orb8_ok : OrbitValid orb8 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (881884513125, 299506552546, [
  (4277795,45172679978,1), (10401395,834669291728,1), (11932295,591101188103,1), (22648595,649893488978,0), (22963500,47539548796,0), (25710395,162757281728,0), 
  (30303095,313937483978,0), (34895795,465117686228,1), (41019395,372729784853,1), (42550295,129161681228,0), (45612095,523909987103,0), (45927000,677457058171,1), 
  (50204795,675090189353,1), (65513795,3178179353,0), (68890500,425490054421,0), (71637395,792674791103,0), (73168295,549106687478,0), (83884595,607898988353,0), 
  (86946395,120762781103,0), (88477295,759079190603,0), (91854000,173523050671,1), (106848095,481915486478,0), (109909895,876663792353,0), (111440795,633095688728,1), 
  (114502595,145959481478,0), (114817500,803440560046,0), (119095295,297139683728,1), (122157095,691887989603,0), (132873395,750680290478,0), (137781000,551473556296,0), 
  (140527895,414724285478,0), (149713295,717084689978,0), (152775095,229948482728,1), (155836895,624696788603,0), (160429595,775876990853,0), (160744500,299506552546,0)
])
private lemma orb9_ok : OrbitValid orb9 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (1273833185625, 12373973044, [
  (510300,48769206919,0), (2041200,157954908544,0), (2236595,471724485767,0), (2551500,194350142419,0), (3061800,230745376294,1), (4592700,339931077919,0), 
  (4788095,1199629163267,1), (5613300,412721545669,0), (7144200,521907247294,0), (7339595,653700655142,1), (7654500,558302481169,1), (8164800,594697715044,1), 
  (9695700,703883416669,1), (9891095,107772147017,0), (10206000,740278650544,1), (10716300,776673884419,0), (12247200,885859586044,1), (12442595,835676824517,0), 
  (12757500,922254819919,1), (13267800,958650053794,0), (14798700,1067835755419,1), (14994095,289748316392,1), (15309000,1104230989294,0), (17350200,1249811924794,1), 
  (17545595,1017652993892,1), (17860500,12373973044,1)
])
private lemma orb10_ok : OrbitValid orb10 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1273833185625, 1084535604367, [
  (195395,559553065406,0), (1020600,211049991367,0), (1530900,1048140370492,0), (1726295,1178272041281,1), (2236595,959900638031,1), (2551500,174654757492,0), 
  (2746895,741529234781,0), (3572100,575002330117,1), (4082400,138259523617,0), (4277795,86415025031,1), (4788095,1141876807406,0), (5103000,538607096242,0), 
  (5298395,923505404156,1), (6123600,938954668867,1), (6633900,502211862367,0), (6829295,268391194406,1), (7339595,50019791156,0), (7654500,902559434992,0), 
  (7849895,1105481573531,1), (8675100,29073821992,1), (9185400,866164201117,1), (9380795,450367363781,1), (9891095,231995960531,1), (10206000,1266511773742,1), 
  (11226600,393026160742,0), (11736900,1230116539867,0), (11932295,632343533156,0), (12442595,413972129906,1), (12952895,195600726656,1), (13778100,756978499492,0), 
  (14288400,320235692992,0), (14483795,814319702531,1), (14994095,595948299281,0), (15309000,720583265617,0), (15504395,377576896031,1), (16839900,684188031742,0), 
  (17035295,996295871906,1), (17860500,1084535604367,1)
])
private lemma orb11_ok : OrbitValid orb11 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1273833185625, 1037767273373, [
  (170100,212808638873,1), (535595,900027274789,1), (850500,734473657748,1), (1386095,111463874164,1), (1530900,1256138676623,1), (1701000,431180042123,1), 
  (1871100,880054593248,1), (1896395,147859108039,1), (2721600,576760977623,0), (2746895,633128893039,1), (3231900,649551445373,0), (3427295,257044809664,0), 
  (3597395,1118398678039,1), (3937595,293440043539,1), (4082400,346257829748,0), (4252500,795132380873,1), (4277795,742314594664,0), (4422600,1244006931998,1), 
  (5103000,491838765248,0), (5273100,940713316373,1), (5638595,1263979613539,1), (5783400,1013503784123,0), (5953500,188545149623,0), (5978795,439020979039,0), 
  (6123600,637419700748,0), (6804000,1159084719623,0), (8334900,103622937248,0), (8700395,208517831164,1), (9550895,693787616164,0), (10401395,1179057401164,1), 
  (10886400,467575275998,0), (11081795,802973317789,0), (11592095,839368551664,1), (11932295,14409917164,1), (12077100,1062030762623,0), (12102395,875763785539,1), 
  (12442595,50805151039,1), (12587400,1134821230373,1), (12782795,499679702164,1), (13437900,831527614748,1), (13633295,984949487164,1), (13778100,455443531373,1), 
  (13803395,572470169914,1), (14458500,977108550248,1), (14483795,196386086539,0), (14628600,152149915748,0), (14994095,232781320414,1), (15479100,1122689485748,1), 
  (15504395,269176554289,0), (15844595,718051105414,1), (16159500,370521318998,0), (16184795,1166925656539,1), (16329600,819395870123,1), (16354895,754446339289,0), 
  (16695095,1203320890414,1), (16839900,892186337873,1), (17205395,1239716124289,1), (17860500,1037767273373,1)
])
private lemma orb12_ok : OrbitValid orb12 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (3821499556875, 1786294223858, [
  (195395,2823175472644,0), (1530900,3642451151483,1), (1726295,1840504158019,1), (2551500,3606055917608,1), (2746895,3733056319519,1), (3572100,3569660683733,1), 
  (4277795,2750385004894,1), (4788095,3696661085644,0), (5103000,1604318054483,0), (6123600,1567922820608,0), (6633900,3460474982108,0), (7849895,1731318456394,0), 
  (8675100,3387684514358,1), (9380795,748647141769,0), (9891095,1694923222519,1), (12952895,3551080150144,1), (14288400,1276760949608,0), (17860500,3060127409483,1), 
  (18055895,1549342287019,1), (18881100,3023732175608,0), (20412000,1058389546358,0), (20607395,2459223133894,0), (21942900,2914546473983,0), (23158895,3369103980769,0), 
  (23984100,2841756006233,0), (24494400,912808610858,1), (24689795,2386432666144,0), (25515000,876413376983,0), (26535600,840018143108,1), (27241295,3296313513019,0), 
  (27751595,421090036894,1), (29087100,2659779836858,0), (30303095,1330970883769,0), (30813395,2277246964519,0), (31638600,658041973733,1), (32344295,1294575649894,0), 
  (33364895,3187127811394,1), (34700400,548856272108,0), (35916395,275509101394,0), (37251900,2368617965858,1), (37957595,239113867519,0), (40509095,1148994714394,0), 
  (43060595,2058875561269,0), (43375500,2150246562608,0), (44396100,2113851328733,0), (44906400,184903933358,1), (45927000,148508699483,1), (46947600,112113465608,0), 
  (47457900,2004665627108,0), (47653295,2932361174269,1), (48163595,57137698144,0), (49499100,1931875159358,0), (50204795,20742464269,1), (50715095,967018545019,0), 
  (51030000,3788032086983,0), (51225395,1913294625769,1), (52756295,930623311144,0), (53581500,1786294223858,1)
])
private lemma orb13_ok : OrbitValid orb13 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (11464498670625, 4214627432014, [
  (1530900,502313576764,0), (7654500,8582055497014,1), (13778100,5197298746639,0), (16524995,7773616407602,0), (21117695,2205145624727,0), (21432600,9564726811639,0), 
  (29087100,2467656206014,0), (30303095,2532702729602,0), (36741600,6835084271014,0), (39488495,2860259834477,1), (44081195,8756287722227,0), (44396100,11202512336014,1), 
  (47457900,3777884625514,0), (53266595,9083844827102,1), (55112400,8145312690514,1), (61236000,4760555940139,1), (62451995,9411401931977,1), (62766900,1048242084889,0), 
  (67044695,3842931149102,0), (76230095,4170488253977,0), (76545000,2030913399514,0), (85415495,4498045358852,0), (85730400,2686027609264,0), (90008195,10394073246602,0), 
  (90323100,3013584714139,1), (93384900,7053455674264,1), (99193595,10721630351477,1), (99508500,3668698923889,1), (101039400,11420883739264,1), (105632100,283942173514,1), 
  (107163000,8036126988889,1), (108378995,11049187456352,0), (112971695,5480716673477,0), (113286600,4651370238514,0), (116348400,8691241198639,1), (122157095,5808273778352,1), 
  (122472000,5306484448264,0), (130126500,9673912513264,1), (131342495,6135830883227,0), (131657400,5961598658014,1), (137781000,2576841907639,1), (145120595,894917205227,1), 
  (146966400,3231956117389,1), (154305995,1222474310102,0), (154620900,7599384182389,0), (158898695,7118502197852,1), (159213600,7926941287264,0), (160744500,4214627432014,1)
])
private lemma orb14_ok : OrbitValid orb14 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (11464498670625, 8683025606687, [
  (1215995,926988148666,0), (7339595,2128030866541,0), (10716300,7154425783937,1), (16524995,9661844278666,0), (18370800,4424783243312,1), (24179495,2564773673041,0), 
  (27556200,8027911396937,1), (28772195,599431043791,1), (30303095,3765816390916,1), (30618000,9228954114812,0), (31833995,6932201738041,1), (37957595,8133244455916,1), 
  (38272500,6499311574187,0), (42865200,2568626315687,1), (44081195,9334287173791,0), (50519700,11303482445687,1), (51735695,2237216568166,1), (53581500,1040026492937,1), 
  (56643300,2241069210812,0), (58174200,8573839905062,1), (59390195,6604644633166,0), (61236000,9774882622937,1), (65828700,5844197364437,1), (67044695,10972072698166,0), 
  (68890500,7045240082312,1), (73483200,3114554823812,1), (74699195,3875002092541,1), (77760995,10207772786791,1), (79606800,5516640259562,1), (81137700,384912283187,0), 
  (84199500,1585955001062,0), (85415495,3110702181166,0), (87261300,2786997718937,0), (91539095,4311744899041,1), (93069995,7478130246166,1), (94915800,57355178312,0), 
  (102570300,8792211308312,0), (104101200,3660483331937,0), (106848095,1582102358416,0), (111755700,930840791312,0), (116033495,9115915770541,0), (120626195,7150573141291,1), 
  (123687995,2018845164916,0), (125533800,603283686437,1), (127064700,6936054380687,0), (129811595,3219887882791,0), (130126500,8137097098562,1), (131342495,6386273229916,0), 
  (133188300,9338139816437,0), (135935195,4420930600666,0), (137466095,7587315947791,0), (143589695,8788358665666,1), (145435500,2677812017312,1), (146651495,3656630689291,0), 
  (152775095,4857673407166,1), (157682700,7481982888812,1), (160429595,9225101472166,0), (160744500,8683025606687,0)
])
private lemma orb15_ok : OrbitValid orb15 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (11464498670625, 10373625607139, [
  (7339595,3367806283102,1), (12247200,3058183598264,1), (15309000,9827697099014,0), (27556200,2512255090139,1), (30303095,92235234352,0), (30618000,9281768590889,0), 
  (35210700,7971540171389,1), (41334300,10046068502264,0), (48988800,4040854912889,0), (50519700,7425611663264,0), (53266595,8281162856227,0), (56643300,9500139994139,0), 
  (71952300,8954211486014,0), (73483200,874469565764,1), (76230095,5005591807477,0), (79606800,2948997896639,0), (94915800,2403069388514,0), (99193595,1730020758727,0), 
  (99508500,1092840969014,0), (104101200,11247111220139,0), (107163000,6552126050264,0), (110224800,1857140880389,1), (111755700,5241897630764,1), (114817500,546912460889,0), 
  (117879300,7316425961639,0), (122157095,9918948380602,0), (122472000,6006197542139,1), (125533800,1311212372264,1), (127064700,4695969122639,1), (133188300,6770497453514,0), 
  (145120595,6643377331852,0), (145435500,10919554115264,1), (148497300,6224568945389,1), (150028200,9609325695764,1), (153090000,4914340525889,1), (160744500,10373625607139,1)
])
private lemma orb16_ok : OrbitValid orb16 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (64965492466875, 8154252661523, [
  (705695,11179167424864,0), (4082400,16197599347898,1), (5103000,1967062902773,0), (5808695,8085572545489,0), (13973495,16128919231864,1), (14288400,3823219830398,1), 
  (19391400,62601522538523,0), (20097095,38402802363364,0), (21117695,63770280374239,0), (24179495,9941729473114,1), (25515000,42183796334648,1), (26220695,60676685494864,0), 
  (26535600,27953259889523,0), (29597400,50227143021023,0), (30303095,32215612604614,1), (30618000,35996606575898,1), (35406095,29122017725239,1), (36426695,54489495736114,1), 
  (36741600,15578880372023,0), (39803400,37852763503523,1), (40824000,23622227058398,1), (41844600,9391690613273,0), (44591495,62532842422489,1), (44906400,31665573744773,1), 
  (46947600,3204500854523,1), (50715095,19841233087114,1), (51030000,11247847540898,0), (52050600,61982803562648,1), (54797495,56345652663739,0), (55112400,19291194227273,1), 
  (55818095,16747638207739,0), (56838695,42115116218614,0), (57153600,55795613803898,1), (60215400,13104004468523,1), (61941695,39021521339239,0), (65003495,50158462904989,0), 
  (65318400,6916814709773,0), (67359600,43421234286398,1), (71442000,51464580972773,0), (72462600,37234044527648,1), (75209495,43971273146239,0), (76230095,4373258690239,1), 
  (77250695,29740736701114,1), (80627400,53320737900398,0), (81333095,1279663810864,0), (81648000,39090201455273,1), (85415495,37784083387489,1), (86436095,63151561398364,1), 
  (87456695,23553546942364,1), (87771600,18672475251398,0), (90518495,34690488508114,0), (92559695,20459952062989,0), (96957000,20528632179023,0), (101039400,28571978865398,1), 
  (101745095,53870776760239,1), (102765695,14272762304239,0), (105827495,25409703869989,0), (107163000,8154252661523,1)
])
private lemma orb17_ok : OrbitValid orb17 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (194896477400625, 94719308658797, [
  (18370800,155972487270422,0), (24179495,78819030058771,0), (27556200,89150837875922,0), (30303095,186476131861021,1), (30618000,1911462277547,1), (42865200,42746914685297,0), 
  (51735695,173483033367646,0), (58174200,191239468895297,1), (61236000,104000093296922,1), (67044695,52832833072021,1), (73483200,144835545704672,0), (79606800,165253271908547,0), 
  (85415495,180907661078146,0), (91539095,93668285479771,0), (94915800,118849348717922,1), (104101200,52027699323422,1), (106848095,167914562584771,1), (116033495,134503737887521,0), 
  (125533800,26041502336672,0), (131342495,13853537591896,1), (137466095,121510639394146,0), (143589695,34271263795771,1), (146651495,88099814696896,0), (152775095,860439098521,1), 
  (161960495,162346091801896,1), (168084095,75106716203521,0), (171460800,81726210165422,1), (177269495,41695891506271,1), (189516695,62113617710146,1), (192578495,115942168611271,0), 
  (198702095,28702793012896,0), (199017000,76157739382547,1), (204825695,136359894815146,1), (211264200,116993191790297,1), (214326000,29753816191922,1), (217387800,137410917994172,1), 
  (220134695,15709694519521,0), (226573200,70589268599672,0), (229635000,178246370401922,1), (235443695,89955971624521,1), (238505495,143784522525646,0), (241882200,24185345409047,1), 
  (244944000,131842447211297,1), (248005800,44603071612922,0), (253814495,23134322230021,1), (263314800,193095625822922,1), (272500200,126273976428422,1), (281370695,117798325538896,0), 
  (284432495,171626876440021,0), (287809200,79870053237797,1), (290556095,84387500841646,0), (290871000,187527155040047,0), (293932800,100287779441672,1), (296679695,192044602643896,1), 
  (306180000,141123231849422,1), (318427200,181958684257172,0), (321174095,37983577651021,0), (321489000,94719308658797,1)
])
private lemma orb18_ok : OrbitValid orb18 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (194896477400625, 1, [
  (2746895,61006342234793,1), (14994095,140821090122668,0), (27241295,25739360609918,0), (30303095,94417166932043,0), (48673895,116691050063543,0), (57859295,127827991629293,1), 
  (60921095,1609320550793,1), (73168295,81424068438668,0), (88477295,35020145248043,0), (91539095,103697951570168,0), (103786295,183512699458043,0), (109909895,125971834701668,0), 
  (125218895,79567911511043,0), (134404295,90704853076793,0), (155836895,181656542530418,1), (201763895,42444772958543,1), (229320095,75855597655793,1), (241567295,155670345543668,0), 
  (244629095,29451674465168,1), (247690895,98129480787293,1), (256876295,109266422353043,1), (259938095,177944228675168,0), (272185295,62862499162418,0), (275247095,131540305484543,1), 
  (278308895,5321634406043,1), (293617895,153814188616043,1), (302803295,164951130181793,1), (318112295,118547206991168,1), (321174095,187225013313293,1), (321489000,1,1)
])
private lemma orb19_ok : OrbitValid orb19 := checkOrbit_sound (by decide +kernel)

private def orbitTable : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19]

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  valid_cons orb0_ok (valid_cons orb1_ok (valid_cons orb2_ok (valid_cons orb3_ok (valid_cons orb4_ok (valid_cons orb5_ok (valid_cons orb6_ok (valid_cons orb7_ok (valid_cons orb8_ok (valid_cons orb9_ok (valid_cons orb10_ok (valid_cons orb11_ok (valid_cons orb12_ok (valid_cons orb13_ok (valid_cons orb14_ok (valid_cons orb15_ok (valid_cons orb16_ok (valid_cons orb17_ok (valid_cons orb18_ok (valid_cons orb19_ok (fun _ h => nomatch h))))))))))))))))))))

private def list21 : List ℕ := [9352, 15022, 18802, 22582, 28252, 32032, 33922, 41482, 62272, 75502, 79282, 84952, 90622, 98182, 100072, 103852, 107632, 117082, 126532, 137872, 147322, 170002, 173782, 175672, 179452, 183232, 185122, 192682, 198352]
private def list22 : List ℕ := [5572, 43372, 47152, 66052, 69832, 71722, 88732, 94402, 118972, 128422, 132202, 141652, 151102, 154882, 160552, 164332, 166222, 194572, 204022, 222922, 236152, 241822, 251272, 292852, 307972, 317422, 326872, 334432, 340102, 343882, 349552, 359002, 387352, 402472, 434602, 440272, 444052, 447832, 457282, 462952, 466732, 478072, 485632, 506422, 515872, 525322, 538552, 542332, 548002, 557452, 563122, 585802, 591472, 608482, 619822, 642502, 646282, 648172, 651952, 655732, 665182, 684082, 689752, 704872, 714322, 718102, 737002, 755902, 784252, 806932, 850402, 859852, 882532, 907102, 922222, 926002, 929782, 935452, 939232, 944902, 950572, 954352, 958132, 960022, 982702, 988372, 1005382, 1029952, 1035622, 1039402, 1043182, 1045072, 1048852, 1062082, 1063972, 1073422, 1080982, 1086652, 1101772, 1105552, 1111222, 1133902, 1143352, 1147132, 1149022, 1152802, 1156582, 1196272, 1215172, 1228402, 1234072, 1243522, 1247302, 1260532, 1271872, 1300222, 1319122, 1336132, 1347472, 1351252, 1355032, 1385272, 1394722, 1402282, 1413622, 1426852, 1432522, 1440082, 1449532, 1460872, 1470322, 1483552, 1498672, 1508122, 1511902, 1517572, 1521352, 1525132, 1549702, 1553482, 1578052, 1583722, 1593172, 1600732, 1630972, 1634752, 1638532, 1644202, 1659322, 1682002, 1700902, 1716022, 1723582, 1733032, 1751932, 1753822, 1782172, 1810522, 1829422, 1836982, 1838872, 1846432, 1852102, 1855882, 1857772, 1867222, 1880452, 1895572, 1899352, 1908802, 1922032, 1940932, 1946602, 1950382, 1952272, 1974952, 1990072, 1997632, 2022202, 2031652, 2037322, 2065672, 2078902, 2097802, 2107252, 2112922, 2120482, 2126152, 2129932, 2139382, 2145052, 2148832, 2150722, 2173402, 2179072]
private def list23 : List ℕ := [37702, 52822, 56602, 60382, 81172, 122752, 202132, 245602, 264502, 311752, 321202, 362782, 364672, 393022, 400582, 421372, 491302, 510202, 519652, 529102, 676522, 731332, 746452, 750232, 759682, 797482, 837172, 844732, 846622, 854182, 865522, 888202, 912772, 948682, 1016722, 1058302, 1115002, 1158472, 1181152, 1186822, 1203832, 1237852, 1241632, 1304002, 1309672, 1326682, 1345582, 1379602, 1392832, 1441972, 1445752, 1455202, 1458982, 1530802, 1540252, 1544032, 1545922, 1668772, 1706572, 1710352, 1719802, 1738702, 1776502, 1791622, 1823752, 1833202, 1842652, 1905022, 1914472, 1927702, 1931482, 1942822, 1988182, 2035432, 2041102, 2073232, 2094022, 2103472, 2116702, 2135602, 2141272]
private def listRem : List ℕ := [3682, 13132, 24472, 50932, 109522, 113302, 135982, 145432, 156772, 188902, 211582, 249382, 255052, 258832, 268282, 270172, 279622, 287182, 330652, 353332, 355222, 410032, 449722, 453502, 468622, 532882, 551782, 553672, 561232, 599032, 600922, 633052, 638722, 661402, 667072, 708652, 723772, 727552, 740782, 752122, 761572, 789922, 799372, 818272, 831502, 840952, 863632, 874972, 903322, 916552, 995932, 997822, 1052632, 1120672, 1124452, 1128232, 1137682, 1194382, 1251082, 1256752, 1262422, 1279432, 1285102, 1313452, 1322902, 1332352, 1341802, 1356922, 1436302, 1477882, 1502452, 1534582, 1555372, 1591282, 1612072, 1625302, 1640422, 1647982, 1653652, 1657432, 1676332, 1697122, 1729252, 1742482, 1744372, 1748152, 1789732, 1799182, 1874782, 1918252, 1937152, 1980622, 2008972, 2027872, 2044882, 2050552, 2054332, 2056222]

private lemma col21_ok : checkRows21 orbitTable list21 [
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,13),(10,0,18),(11,0,28),(14,0,8),(15,0,9),(4,0,37),(5,0,40),(7,0,17),(8,0,17),(9,0,7),(16,0,5),(12,0,37),(6,0,16),(13,0,33),(17,0,15),(18,0,4),(19,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,7),(10,2,22),(11,3,32),(14,9,22),(15,5,24),(4,2,44),(5,2,43),(7,0,28),(8,22,17),(9,21,31),(16,14,26),(12,56,34),(6,13,44),(13,2,53),(17,19,47),(18,1,10),(19,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,3),(10,23,7),(11,6,23),(14,16,36),(15,10,34),(4,6,29),(5,4,26),(7,10,15),(8,26,29),(9,12,22),(16,3,15),(12,51,21),(6,26,6),(13,4,15),(17,11,48),(18,5,14),(19,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,13),(10,16,18),(11,8,13),(14,23,46),(15,14,41),(4,8,15),(5,5,11),(7,21,1),(8,28,4),(9,0,17),(16,25,5),(12,48,57),(6,33,28),(13,6,24),(17,6,49),(18,6,18),(19,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,7),(10,19,22),(11,12,17),(14,37,14),(15,22,55),(4,13,21),(5,6,12),(7,21,11),(8,15,4),(9,21,4),(16,6,26),(12,44,55),(6,45,52),(13,9,43),(17,27,17),(18,9,24),(19,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,3),(10,12,7),(11,14,7),(14,43,24),(15,26,4),(4,14,1),(5,7,55),(7,0,29),(8,21,17),(9,12,32),(16,30,15),(12,42,30),(6,53,12),(13,10,5),(17,20,18),(18,11,28),(19,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,1),(10,21,25),(11,15,22),(14,47,32),(15,29,8),(4,16,27),(5,9,15),(7,21,23),(8,3,4),(9,5,29),(16,20,11),(12,40,52),(6,57,25),(13,11,14),(17,50,51),(18,12,29),(19,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,7),(10,8,22),(11,20,1),(14,13,5),(15,38,28),(4,22,50),(5,10,38),(7,10,25),(8,10,29),(9,21,14),(16,33,26),(12,35,13),(6,19,2),(13,13,39),(17,37,52),(18,16,41),(19,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,13),(10,9,18),(11,31,4),(14,6,17),(15,3,17),(4,31,48),(5,14,32),(7,21,13),(8,12,4),(9,0,9),(16,34,5),(12,27,41),(6,9,46),(13,17,3),(17,33,23),(18,27,7),(19,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,13),(10,0,18),(11,0,28),(14,31,8),(15,18,51),(4,35,25),(5,17,3),(7,10,27),(8,8,29),(9,0,18),(16,21,5),(12,23,2),(6,39,54),(13,18,51),(17,39,55),(18,35,21),(19,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,9),(10,20,3),(11,2,19),(14,40,19),(15,23,1),(4,38,5),(5,18,42),(7,21,14),(8,11,4),(9,26,13),(16,9,31),(12,20,36),(6,48,15),(13,20,12),(17,34,56),(18,38,25),(19,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,3),(10,23,7),(11,6,23),(14,2,36),(15,31,12),(4,42,10),(5,20,45),(7,21,24),(8,2,4),(9,12,35),(16,27,15),(12,16,33),(6,5,43),(13,21,31),(17,53,26),(18,43,31),(19,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,11),(10,24,10),(11,9,27),(14,12,4),(15,37,27),(4,47,17),(5,21,49),(7,21,4),(8,25,4),(9,30,23),(16,7,1),(12,11,32),(6,17,14),(13,23,50),(17,13,57),(18,46,40),(19,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,3),(10,12,7),(11,14,7),(14,26,24),(15,45,43),(4,52,39),(5,24,13),(7,10,7),(8,31,29),(9,12,10),(16,16,15),(12,7,54),(6,35,51),(13,25,22),(17,2,1),(18,50,49),(19,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,1),(10,21,25),(11,15,22),(14,30,32),(15,49,50),(4,54,3),(5,25,34),(7,0,2),(8,14,17),(9,5,6),(16,10,11),(12,5,17),(6,38,4),(13,26,30),(17,28,29),(18,53,54),(19,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,11),(10,15,10),(11,18,11),(14,38,42),(15,53,57),(4,55,45),(5,28,16),(7,10,19),(8,20,29),(9,30,33),(16,35,1),(12,3,50),(6,47,24),(13,28,42),(17,21,31),(18,55,57),(19,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,7),(10,8,22),(11,20,1),(14,45,5),(15,56,6),(4,56,30),(5,29,1),(7,21,5),(8,24,4),(9,21,27),(16,17,26),(12,1,29),(6,55,40),(13,29,1),(17,14,32),(18,56,2),(19,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,11),(10,5,10),(11,25,35),(14,15,33),(15,7,32),(4,4,23),(5,30,44),(7,0,3),(8,13,17),(9,30,8),(16,22,1),(12,53,10),(6,22,31),(13,32,37),(17,30,4),(18,3,13),(19,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,1),(10,1,25),(11,30,29),(14,35,11),(15,20,54),(4,11,9),(5,33,31),(7,10,31),(8,6,29),(9,5,24),(16,28,11),(12,46,43),(6,42,20),(13,35,16),(17,44,35),(18,8,23),(19,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,3),(10,6,7),(11,36,37),(14,7,44),(15,36,21),(4,19,20),(5,35,37),(7,10,22),(8,16,29),(9,12,2),(16,23,15),(12,38,39),(6,11,18),(13,38,57),(17,25,36),(18,15,37),(19,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,7),(10,2,22),(11,3,32),(14,25,22),(15,44,42),(4,26,7),(5,39,23),(7,21,18),(8,7,4),(9,21,19),(16,29,26),(12,31,24),(6,34,8),(13,40,36),(17,40,5),(18,19,48),(19,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,11),(10,15,10),(11,18,11),(14,21,42),(15,13,39),(4,33,28),(5,46,36),(7,21,30),(8,30,4),(9,30,11),(16,19,1),(12,26,14),(6,30,3),(13,44,8),(17,3,8),(18,32,17),(19,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,7),(10,8,22),(11,20,1),(14,29,5),(15,16,48),(4,34,12),(5,47,19),(7,0,16),(8,1,17),(9,21,3),(16,8,26),(12,25,49),(6,37,23),(13,45,19),(17,54,9),(18,34,20),(19,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,5),(10,17,14),(11,21,16),(14,34,10),(15,19,52),(4,36,32),(5,48,41),(7,21,8),(8,19,4),(9,15,34),(16,2,18),(12,22,12),(6,41,32),(13,46,27),(17,22,41),(18,36,22),(19,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,1),(10,11,25),(11,24,5),(14,41,20),(15,25,2),(4,40,18),(5,50,22),(7,0,26),(8,23,17),(9,5,28),(16,24,11),(12,19,47),(6,50,49),(13,47,41),(17,16,42),(18,39,26),(19,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,11),(10,5,10),(11,25,35),(14,1,33),(15,30,11),(4,41,57),(5,51,8),(7,10,12),(8,27,29),(9,30,20),(16,12,1),(12,18,28),(6,1,10),(13,48,56),(17,7,43),(18,42,30),(19,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,9),(10,13,3),(11,26,10),(14,3,39),(15,33,15),(4,43,24),(5,53,27),(7,0,6),(8,9,17),(9,26,16),(16,4,31),(12,15,45),(6,7,21),(13,49,7),(17,38,10),(18,44,33),(19,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,1),(10,1,25),(11,30,29),(14,18,11),(15,40,35),(4,49,46),(5,54,52),(7,21,9),(8,18,4),(9,5,1),(16,13,11),(12,9,8),(6,27,56),(13,52,34),(17,24,12),(18,47,45),(19,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,9),(10,4,3),(11,34,33),(14,28,27),(15,47,46),(4,53,51),(5,57,56),(7,21,20),(8,5,4),(9,26,25),(16,32,31),(12,6,4),(6,36,29),(13,55,54),(17,46,45),(18,52,51),(19,0,29),(0,0,0)]
] = true := by decide +kernel

private lemma column21 : ∀ r ∈ list21,
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 :=
  checkRows21_sound orbitTable_ok col21_ok

private lemma route (q : ℕ) (hq : q % 9450 ∈ ([3682, 5572, 9352] : List ℕ)) :
    q % 198450 ∈ list21 ∨ q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([3682, 5572, 9352] : List ℕ), ∀ j : Fin 231,
      (r0 + 9450 * j.val) % 198450 ∈ list21 ∨ r0 + 9450 * j.val ∈ list22 ∨
      r0 + 9450 * j.val ∈ list23 ∨ r0 + 9450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 9450) hq ⟨(q / 9450) % 231, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 9450 + 9450 * (q / 9450 % 231) = q % 2182950 := by omega
  have h2 : (q % 9450 + 9450 * (q / 9450 % 231)) % 198450 = q % 198450 := by omega
  rwa [h2, h1] at h

private lemma split22 (r : ℕ) (h : r ∈ list22) : r ∈ ([5572, 43372, 47152, 66052, 69832, 71722, 88732, 94402, 118972, 128422, 132202, 141652, 151102, 154882, 160552, 164332, 166222, 194572, 204022, 222922, 236152, 241822, 251272, 292852, 307972, 317422, 326872, 334432, 340102, 343882, 349552, 359002, 387352, 402472, 434602, 440272, 444052, 447832, 457282, 462952, 466732, 478072, 485632, 506422, 515872, 525322, 538552, 542332, 548002, 557452, 563122, 585802, 591472, 608482, 619822, 642502, 646282, 648172, 651952, 655732, 665182, 684082, 689752, 704872, 714322, 718102, 737002, 755902, 784252, 806932, 850402, 859852, 882532, 907102, 922222, 926002, 929782, 935452, 939232, 944902, 950572, 954352, 958132, 960022, 982702, 988372, 1005382, 1029952, 1035622, 1039402, 1043182, 1045072, 1048852, 1062082, 1063972, 1073422, 1080982] : List ℕ) ∨ r ∈ ([1086652, 1101772, 1105552, 1111222, 1133902, 1143352, 1147132, 1149022, 1152802, 1156582, 1196272, 1215172, 1228402, 1234072, 1243522, 1247302, 1260532, 1271872, 1300222, 1319122, 1336132, 1347472, 1351252, 1355032, 1385272, 1394722, 1402282, 1413622, 1426852, 1432522, 1440082, 1449532, 1460872, 1470322, 1483552, 1498672, 1508122, 1511902, 1517572, 1521352, 1525132, 1549702, 1553482, 1578052, 1583722, 1593172, 1600732, 1630972, 1634752, 1638532, 1644202, 1659322, 1682002, 1700902, 1716022, 1723582, 1733032, 1751932, 1753822, 1782172, 1810522, 1829422, 1836982, 1838872, 1846432, 1852102, 1855882, 1857772, 1867222, 1880452, 1895572, 1899352, 1908802, 1922032, 1940932, 1946602, 1950382, 1952272, 1974952, 1990072, 1997632, 2022202, 2031652, 2037322, 2065672, 2078902, 2097802, 2107252, 2112922, 2120482, 2126152, 2129932, 2139382, 2145052, 2148832, 2150722, 2173402, 2179072] : List ℕ) := by
  have h0 : list22 = ([5572, 43372, 47152, 66052, 69832, 71722, 88732, 94402, 118972, 128422, 132202, 141652, 151102, 154882, 160552, 164332, 166222, 194572, 204022, 222922, 236152, 241822, 251272, 292852, 307972, 317422, 326872, 334432, 340102, 343882, 349552, 359002, 387352, 402472, 434602, 440272, 444052, 447832, 457282, 462952, 466732, 478072, 485632, 506422, 515872, 525322, 538552, 542332, 548002, 557452, 563122, 585802, 591472, 608482, 619822, 642502, 646282, 648172, 651952, 655732, 665182, 684082, 689752, 704872, 714322, 718102, 737002, 755902, 784252, 806932, 850402, 859852, 882532, 907102, 922222, 926002, 929782, 935452, 939232, 944902, 950572, 954352, 958132, 960022, 982702, 988372, 1005382, 1029952, 1035622, 1039402, 1043182, 1045072, 1048852, 1062082, 1063972, 1073422, 1080982] : List ℕ) ++ ([1086652, 1101772, 1105552, 1111222, 1133902, 1143352, 1147132, 1149022, 1152802, 1156582, 1196272, 1215172, 1228402, 1234072, 1243522, 1247302, 1260532, 1271872, 1300222, 1319122, 1336132, 1347472, 1351252, 1355032, 1385272, 1394722, 1402282, 1413622, 1426852, 1432522, 1440082, 1449532, 1460872, 1470322, 1483552, 1498672, 1508122, 1511902, 1517572, 1521352, 1525132, 1549702, 1553482, 1578052, 1583722, 1593172, 1600732, 1630972, 1634752, 1638532, 1644202, 1659322, 1682002, 1700902, 1716022, 1723582, 1733032, 1751932, 1753822, 1782172, 1810522, 1829422, 1836982, 1838872, 1846432, 1852102, 1855882, 1857772, 1867222, 1880452, 1895572, 1899352, 1908802, 1922032, 1940932, 1946602, 1950382, 1952272, 1974952, 1990072, 1997632, 2022202, 2031652, 2037322, 2065672, 2078902, 2097802, 2107252, 2112922, 2120482, 2126152, 2129932, 2139382, 2145052, 2148832, 2150722, 2173402, 2179072] : List ℕ) := rfl
  rw [h0, List.mem_append] at h; exact h

def H1 : Prop :=
  ∀ r ∈ ([5572, 43372, 47152, 66052, 69832, 71722, 88732, 94402, 118972, 128422, 132202, 141652, 151102, 154882, 160552, 164332, 166222, 194572, 204022, 222922, 236152, 241822, 251272, 292852, 307972, 317422, 326872, 334432, 340102, 343882, 349552, 359002, 387352, 402472, 434602, 440272, 444052, 447832, 457282, 462952, 466732, 478072, 485632, 506422, 515872, 525322, 538552, 542332, 548002, 557452, 563122, 585802, 591472, 608482, 619822, 642502, 646282, 648172, 651952, 655732, 665182, 684082, 689752, 704872, 714322, 718102, 737002, 755902, 784252, 806932, 850402, 859852, 882532, 907102, 922222, 926002, 929782, 935452, 939232, 944902, 950572, 954352, 958132, 960022, 982702, 988372, 1005382, 1029952, 1035622, 1039402, 1043182, 1045072, 1048852, 1062082, 1063972, 1073422, 1080982] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

def H2 : Prop :=
  ∀ r ∈ ([1086652, 1101772, 1105552, 1111222, 1133902, 1143352, 1147132, 1149022, 1152802, 1156582, 1196272, 1215172, 1228402, 1234072, 1243522, 1247302, 1260532, 1271872, 1300222, 1319122, 1336132, 1347472, 1351252, 1355032, 1385272, 1394722, 1402282, 1413622, 1426852, 1432522, 1440082, 1449532, 1460872, 1470322, 1483552, 1498672, 1508122, 1511902, 1517572, 1521352, 1525132, 1549702, 1553482, 1578052, 1583722, 1593172, 1600732, 1630972, 1634752, 1638532, 1644202, 1659322, 1682002, 1700902, 1716022, 1723582, 1733032, 1751932, 1753822, 1782172, 1810522, 1829422, 1836982, 1838872, 1846432, 1852102, 1855882, 1857772, 1867222, 1880452, 1895572, 1899352, 1908802, 1922032, 1940932, 1946602, 1950382, 1952272, 1974952, 1990072, 1997632, 2022202, 2031652, 2037322, 2065672, 2078902, 2097802, 2107252, 2112922, 2120482, 2126152, 2129932, 2139382, 2145052, 2148832, 2150722, 2173402, 2179072] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

def H3 : Prop :=
  ∀ r ∈ ([37702, 52822, 56602, 60382, 81172, 122752, 202132, 245602, 264502, 311752, 321202, 362782, 364672, 393022, 400582, 421372, 491302, 510202, 519652, 529102, 676522, 731332, 746452, 750232, 759682, 797482, 837172, 844732, 846622, 854182, 865522, 888202, 912772, 948682, 1016722, 1058302, 1115002, 1158472, 1181152, 1186822, 1203832, 1237852, 1241632, 1304002, 1309672, 1326682, 1345582, 1379602, 1392832, 1441972, 1445752, 1455202, 1458982, 1530802, 1540252, 1544032, 1545922, 1668772, 1706572, 1710352, 1719802, 1738702, 1776502, 1791622, 1823752, 1833202, 1842652, 1905022, 1914472, 1927702, 1931482, 1942822, 1988182, 2035432, 2041102, 2073232, 2094022, 2103472, 2116702, 2135602, 2141272] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

def H4 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([3682, 13132, 24472, 50932, 109522, 113302, 135982, 145432, 156772, 188902, 211582, 249382, 255052, 258832, 268282, 270172, 279622, 287182, 330652, 353332, 355222, 410032, 449722, 453502, 468622, 532882, 551782, 553672, 561232, 599032, 600922, 633052, 638722, 661402, 667072, 708652, 723772, 727552, 740782, 752122, 761572, 789922, 799372, 818272, 831502, 840952, 863632, 874972, 903322, 916552, 995932, 997822, 1052632, 1120672, 1124452, 1128232, 1137682, 1194382, 1251082, 1256752, 1262422, 1279432, 1285102, 1313452, 1322902, 1332352, 1341802, 1356922, 1436302, 1477882, 1502452, 1534582, 1555372, 1591282, 1612072, 1625302, 1640422, 1647982, 1653652, 1657432, 1676332, 1697122, 1729252, 1742482, 1744372, 1748152, 1789732, 1799182, 1874782, 1918252, 1937152, 1980622, 2008972, 2027872, 2044882, 2050552, 2054332, 2056222] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2705)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2705)).choose k) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h22a h22b h23 hrem q hq
  have hq' : q % 9450 ∈ ([3682, 5572, 9352] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 2705) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h
  · exact witness _ 21 (by decide) (by omega) (lift21 q (column21 _ h))
  · rcases split22 _ h with ha | hb
    · exact witness _ 22 (by decide) (by omega) (lift22 q (h22a _ ha))
    · exact witness _ 22 (by decide) (by omega) (lift22 q (h22b _ hb))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
