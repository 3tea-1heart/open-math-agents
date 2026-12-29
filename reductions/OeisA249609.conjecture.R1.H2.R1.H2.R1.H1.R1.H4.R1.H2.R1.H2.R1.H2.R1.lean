import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- Column-21 shared-orbit binary long-division proof and column-22/23 reduction
   for OeisA249609 progression 3240*q + 2801 on 8 classes mod 9450.
   Unconditionally proves 85/168 mod-198450 lifts via column 21 inline, and reduces the rest to
   H1 (0 finite column-22 checks), H2 (0 finite column-23 checks), and H3 (0 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1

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
private def orb2 : Orbit := (3564636075, 1514373628, [
  (2351,2797045544,0), (2520,3551308528,0), (4871,250876919,0), (5040,2023607353,1), (7391,1269344369,1), (7560,495906178,0), 
  (9911,2287811819,0), (10080,2532841078,1), (12431,3306279269,1), (12600,1005139903,1), (14951,760110644,0), (15120,3042074803,0), 
  (17471,1778578094,0), (17640,1514373628,0)
])
private lemma orb2_ok : OrbitValid orb2 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (19249034805, 6383855824, [
  (22680,17383304284,0), (45360,9133717939,0), (68040,884131594,1), (90720,11883580054,1), (113400,3633993709,0), (125831,15465191642,0), 
  (136080,14633442169,0), (158760,6383855824,0)
])
private lemma orb3_ok : OrbitValid orb3 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (26723773125, 5157126872, [
  (250571,2259596956,0), (930971,16088089081,0), (1984500,19013898122,0), (2235071,280058206,1), (2461871,13797479956,0), (3312371,24402151831,1), 
  (5013371,18887722456,1), (5353571,12440081956,0), (5953500,20003667497,0), (8585471,4635043456,1), (10116371,2344434331,1), (10456571,22620566956,0), 
  (11136971,9725285956,0), (11930771,3588715831,1), (11987471,20329957831,0), (12441071,20641028206,0), (12667871,7434676831,1), (13518371,18039348706,0), 
  (14538971,25420200331,1), (15219371,12524919331,0), (15559571,6077278831,0), (16069871,23129591206,1), (16239971,19905770956,0), (17033771,13769200831,0), 
  (17090471,3786669706,1), (17860500,22972975622,1), (18111071,11167521331,0), (18621371,1496060581,1), (19845000,10105973747,1), (20322371,22705404331,1), 
  (21172871,6586303081,0), (21626471,6897373456,1), (22136771,23949685831,0), (22193471,13967154706,1), (22873871,1071873706,0), (23214071,21348006331,0), 
  (23724371,11676545581,1), (23814000,11095743122,1), (23894471,8452725331,1), (24744971,19057397206,0), (25198571,19368467581,0), (25425371,6162116206,0), 
  (26729471,17077858456,0), (27296471,24147639706,1), (27976871,11252358706,0), (28827371,21857030581,0), (28997471,18633210331,1), (29280971,22168100956,1), 
  (30301571,2825179456,0), (31548971,23723452831,0), (31832471,534570331,0), (32399471,7604351581,1), (32853071,7915421956,0), (33079871,21432843706,1), 
  (33420071,14985203206,1), (33930371,5313742456,1), (34383971,5624812831,1), (34950971,12694594081,1), (35631371,26523086206,1), (35721000,14065051247,0), 
  (35971571,20075445706,0), (37445771,1043594581,1), (37705500,1198049372,1), (37956071,18095906956,1), (38182871,4889555581,1), (39033371,15494227456,1), 
  (39203471,12270407206,1), (39486971,15805297831,0), (39997271,6133837081,1), (40053971,22875079081,1), (40507571,23186149456,1), (40734371,9979798081,1), 
  (41074571,3532157581,0), (41674500,2187818747,0), (43059071,1552618831,0), (43626071,8622400081,1), (44306471,22450892206,1), (44589971,25985782831,1), 
  (45100271,16314322081,0), (45837371,20160283081,1), (46177571,13712642581,1), (46687871,4041181831,0), (47141471,4352252206,0), (47651771,21404564581,0), 
  (49239371,9131424331,1), (49692971,9442494706,1), (50259971,16512275956,0), (50713571,16823346331,1), (50940371,3616994956,0), (51960971,10997846581,1), 
  (52754771,4861276456,1), (52811471,21602518456,0), (53265071,21913588831,0), (53581500,5157126872,0)
])
private lemma orb4_ok : OrbitValid orb4 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (32662389375, 17589991322, [
  (119700,12440048447,0), (137171,27054752806,1), (245700,27647933447,1), (289800,6840781697,0), (302400,14894048072,1), (382871,15752529181,0), 
  (403200,13995400322,1), (459900,1241514947,0), (472500,9294781322,0), (477371,21455486056,0), (483671,4415742181,1), (552971,12952895806,0), 
  (567000,20700695072,0), (573300,8396133572,0), (585900,16449399947,1), (623700,7946809697,0), (704171,28610104681,0), (743400,2796866822,1), 
  (760871,5901967306,0), (767171,21524612806,1), (850500,22256046947,0), (869400,18004751822,0), (893171,7353629056,0), (907200,9502161572,1), 
  (949871,17307881056,0), (993971,28679231431,1), (1039500,12405485072,0), (1044371,23010837931,1), (1050671,5971094056,1), (1096200,32313989072,1), 
  (1134000,23811398822,0), (1152900,19560103697,0), (1164071,25879598056,1), (1277471,13125712681,1), (1310400,5907570572,0), (1323000,13960836947,0), 
  (1403471,31617118306,0), (1417500,25366750697,0), (1460171,8908980931,1), (1474200,12612865322,1), (1516871,18863232931,0), (1554671,14611937806,0), 
  (1560971,30234583306,0), (1606500,15516188822,0), (1611371,24566189806,0), (1617671,7526445931,1), (1663200,2762303447,0), (1686971,16063599556,0), 
  (1731071,27434949931,1), (1743671,26017851556,0), (1757700,14168217197,1), (1800371,3309714181,0), (1820700,21772159697,1), (1890000,17071540697,1), 
  (1894871,9012671056,0), (1970471,510080806,1), (2083871,20418584806,1), (2104200,23327511572,1), (2121671,16167289681,0), (2173500,18626892572,1), 
  (2184671,9081797806,1), (2230200,5873007197,1), (2286900,25781511197,0), (2298071,28990301806,1), (2310671,27573203431,1), (2324700,17278920947,1), 
  (2367371,4865066056,0), (2387700,24882863447,0), (2405171,613770931,1), (2411471,16236416431,1), (2444400,12128978072,1), (2457000,20182244447,1), 
  (2461871,10568022931,0), (2468171,26190668431,0), (2513700,7428359072,1), (2537471,2065432681,1), (2551500,31588158197,1), (2570400,27336863072,0), 
  (2594171,12019684681,0), (2650871,21973936681,0), (2694971,682897681,1), (2727900,13684329947,1), (2751671,10637149681,1), (2820971,19174303306,0), 
  (2835000,481120697,0), (2841300,20838948572,0), (2853900,28892214947,1), (2877671,29128555306,1), (2891700,20389624697,0), (2978471,17791768306,0), 
  (3011400,15239681822,1), (3024000,23292948197,0), (3028871,12123374806,1), (3035171,27746020306,0), (3080700,10539062822,0), (3118500,2036472572,1), 
  (3124800,22394300447,1), (3175200,21944976572,0), (3238200,29548919072,0), (3255671,19277993431,0), (3402000,3591824447,1), (3444671,30683907181,1), 
  (3539171,3724474681,0), (3545471,19347120181,0), (3578400,18350385572,0), (3595871,13678726681,1), (3602171,29301372181,0), (3685500,5147176322,0), 
  (3715571,16547486806,0), (3728171,15130388431,0), (3784871,25084640431,0), (3828971,3793601431,1), (3879371,30787597306,1), (3931200,15205118447,0), 
  (3954971,22285007056,0), (4011671,32239259056,0), (4025700,26611032197,0), (4158000,29514355697,1), (4162871,15234078556,0), (4214700,16760470322,1), 
  (4252500,8257880072,0), (4258800,28615707947,1), (4271400,4006584947,0), (4282571,18102838681,1), (4389671,22388697181,1), (4395971,5348953306,1), 
  (4441500,31069707572,1), (4446371,32342949181,1), (4498200,18315822197,0), (4521971,23840358931,0), (4536000,9813231947,1), (4542300,30171059822,0), 
  (4554900,5561936822,1), (4566071,2549319931,0), (4635371,11086473556,1), (4781700,19871174072,1), (4805471,8286840181,1), (4819500,11368583822,0), 
  (4825800,31726411697,0), (4918871,28195344181,0), (4956671,23944049056,0), (4995900,26127144947,0), (5013371,1235911681,1), (5065200,21426525947,1), 
  (5103000,12923935697,0), (5121900,8672640572,1), (5133071,4104671806,0), (5159700,170050322,1), (5222700,7773992822,1), (5279400,27682496822,1), 
  (5296871,18344782306,0), (5372471,9842192056,1), (5386500,14479287572,0), (5416571,21213542431,1), (5429171,19796444056,1), (5506200,9329344697,0), 
  (5580371,2791263556,0), (5676300,3730077947,0), (5688900,11783344322,1), (5712671,4242925306,1), (5726700,3280754072,1), (5769371,14197177306,1), 
  (5789700,10884696572,1), (5807171,9945882181,1), (5813471,25568527681,0), (5846400,30793200572,1), (5859000,6184077572,0), (5863871,19900134181,1), 
  (5939471,11397543931,1), (5953500,17589991322,0)
])
private lemma orb5_ok : OrbitValid orb5 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (97987168125, 74699673208, [
  (42671,43424316134,0), (250571,50475244634,0), (302400,12070837708,1), (307271,7858603259,1), (567000,6264190708,1), (642600,88594149958,0), 
  (812700,28868637958,0), (850500,70033617583,1), (907200,82787502958,0), (1063271,60222116384,0), (1327871,24656403509,0), (1493100,83928094333,1), 
  (1587600,39859791208,1), (1611371,7547532884,0), (1668071,62918059634,1), (1701000,65367561958,0), (1757700,78121447333,0), (1871100,5642049958,1), 
  (1913771,8895504509,0), (2008271,3192547634,1), (2438100,35193735583,0), (2518571,11591447759,1), (2551500,60701506333,1), (2608200,73455391708,0), 
  (2764271,55556060759,1), (2802071,92469745259,0), (2853900,96059838958,0), (3028871,19990347884,1), (3118500,90253191958,0), (3312371,2881477259,0), 
  (3364200,14870471083,0), (3369071,58252004009,0), (3402000,56035450708,1), (3458700,68789336083,0), (3652571,41143133384,0), (3709271,96513660134,1), 
  (3879371,66650904134,1), (4044600,69929927458,0), (4162871,49542033509,1), (4214700,10204415458,0), (4252500,51369395083,0), (4554900,86727727708,0), 
  (4729871,15324292259,1), (4819500,80921080708,0), (5013371,96202589759,1), (5065200,5538359833,1), (5103000,46703339458,0), (5145671,29426149259,1), 
  (5159700,59457224833,0), (5315771,97550561384,1), (5353571,36477077759,1), (5580371,61984848509,1), (5840100,16529513083,1), (5863871,44875977884,0), 
  (5915700,872304208,0), (6166271,46223949509,0), (6260771,40520992634,0), (6430871,10658236634,0), (6520500,71588969458,1), (6676571,54622849634,1), 
  (6766200,94193416708,1), (6846671,24760093634,0), (6860700,50125113583,1), (6974100,75632884333,1), (7016771,92884505759,0), (7111271,87181548884,0), 
  (7371000,66922913833,0), (7446600,51265704958,1), (7527071,3296237759,1), (7564871,40209922259,1), (7616700,89527361083,1), (7621571,95580449009,1), 
  (7654500,32705172583,1), (7824600,70966828708,1), (7905071,78471578384,1), (7956900,68063505208,1), (7961771,35854937009,1), (8221500,62256858208,1), 
  (8297100,46599649333,1), (8377571,49956794009,0), (8391600,2531346208,0), (8415371,86870478509,0), (8472071,44253837134,1), (8505000,28039116958,1), 
  (8547671,20094038009,0), (8561700,40793002333,0), (8717771,88218450134,1), (9265871,35543866634,1), (9355500,23373061333,0), (9412200,36126946708,0), 
  (9525600,61634717458,1), (9568271,36891838259,0), (9606071,73805522759,1), (9657900,58731393958,1), (9662771,31188881384,1), (9832871,1326125384,0), 
  (9922500,52924746958,1), (10078571,45290738384,1), (10116371,82204422884,1), (10206000,18707005708,0), (10376100,56968661833,0), (10456571,22478910884,0), 
  (10513271,77849437634,1), (11269271,32225782634,0), (11779571,40624682759,1), (11793600,81854291833,1), (11817371,77538367259,1), (11874071,34921725884,0), 
  (12077100,47636550583,1), (12384371,43320626009,0), (12474000,38926580083,0), (12549600,23269371208,0), (12630071,87285239009,0), (12644100,77188236208,0), 
  (12667871,26211755384,1), (12800171,57422483009,1), (13008071,64473411509,1), (13234871,89981182259,0), (13324500,34260524458,0), (13480571,35958627134,0), 
  (13494600,72522180583,0), (13518371,72872311634,1), (13570200,56864971708,1), (13575071,30255670259,1), (13608000,42783208,1), (13664700,12796668583,0), 
  (13858571,13146799634,1), (13915271,68517326384,0), (14175000,29594468833,1), (14250600,13937259958,0), (14331071,82619183384,1), (14345100,67856124958,1), 
  (14425571,76916226509,0), (14458500,93363895708,1), (14501171,52756427384,1), (14515200,8130612958,1), (14628600,33638383708,1), (14760900,30735060208,1), 
  (15101100,9271204333,1), (15195600,63190069333,0), (15219371,68206256009,1), (15309000,88697840083,0), (15351671,1429815509,1), (15365700,3464557333,0), 
  (15479100,28972328083,0), (15521771,69554227634,1), (15611400,26069004583,0), (15616271,63851270759,0), (15786371,33988514759,0), (15951600,4605148708,0), 
  (16032071,77953127759,0), (16046100,58524013708,0), (16069871,16879644134,0), (16126571,72250170884,0), (16159500,84031784458,1), (16329600,24306272458,1), 
  (16410071,55141300259,0), (16461900,21402948958,0), (16466771,12524658884,0), (16726500,15596301958,1), (16972200,38200749208,0), (16977071,20923559009,1), 
  (17052671,94750928009,0), (17180100,19640216833,1), (17487371,29322459134,0), (17747100,49191902458,1), (17770871,12213588509,1), (17822700,33534693583,0), 
  (17827571,67584115259,1), (17860500,74699673208,0)
])
private lemma orb6_ok : OrbitValid orb6 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (115803016875, 1891887182, [
  (420671,20667549586,1), (510300,77991012557,1), (1020600,38287121057,1), (1271171,26181978961,0), (1441271,96766674961,0), (1781471,6330033211,0), 
  (2041200,74682354932,1), (2291771,102281104336,0), (2461871,57062783461,1), (2551500,34978463432,1), (3061800,111077588807,1), (3572100,71373697307,0), 
  (3822671,42725267086,0), (3992771,113309963086,0), (4332971,22873321336,1), (4592700,107768931182,1), (4843271,3021375586,0), (5013371,73606071586,1), 
  (5103000,68065039682,0), (5523671,53754125836,0), (5613300,28361148182,1), (6123600,104460273557,0), (6374171,59268555211,0), (6544271,14050234336,0), 
  (6884471,39416609461,0), (7144200,25052490557,1), (7394771,19564663711,1), (7564871,90149359711,0), (7654500,101151615932,0), (8164800,61447724432,1), 
  (8675100,21743832932,0), (8925671,75811843336,1), (9095771,30593522461,1), (9435971,55959897586,0), (9695700,58139066807,1), (9946271,36107951836,1), 
  (10116371,106692647836,0), (10206000,18435175307,1), (10626671,86840702086,1), (10716300,94534300682,0), (11226600,54830409182,0), (11647271,47136810586,0), 
  (12667871,7432919086,0), (12757500,51521751557,1), (13178171,103383990211,1), (13267800,11817860057,0), (13778100,87916985432,0), (14028671,108898419586,1), 
  (14198771,63680098711,1), (14538971,89046473836,1), (14798700,8509202432,0), (15219371,23976207211,1), (15309000,84608327807,1), (15729671,4124261461,1), 
  (15819300,44904436307,1), (16329600,5200544807,1), (16580171,9638690836,0), (16750271,80223386836,0), (17600771,85737816211,1), (17770871,40519495336,1), 
  (17860500,1891887182,0)
])
private lemma orb7_ok : OrbitValid orb7 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (115803016875, 6036486749, [
  (113400,91326327749,0), (151200,3953257874,0), (193871,30367046902,1), (283500,103458072374,1), (340200,30299975999,0), (623700,11918544749,1), 
  (741971,82080140152,1), (850500,66695209874,0), (1044371,2794900027,1), (1190700,90958699124,0), (1341900,88875470249,0), (1554671,78894025402,1), 
  (1592471,54507993277,1), (1611371,100216485652,0), (1701000,11550916124,1), (2022300,21599431874,1), (2121671,60512594152,0), (2192400,33731176499,0), 
  (2324700,17432974124,0), (2442971,26935846402,1), (2461871,72644338777,1), (2551500,72209639249,0), (2664900,41696463374,1), (2702700,70126410374,1), 
  (2872800,82258154999,1), (2915471,11617987027,1), (3175200,78091697249,0), (3312371,45072191902,0), (3463571,63331080277,1), (3515400,102355186499,1), 
  (3553200,14982116624,0), (3595871,35881476277,1), (3685500,114486931124,1), (3723300,27113861249,0), (3742200,41328834749,0), (3765971,99848857027,1), 
  (3822671,5368300402,0), (3893400,39245605874,0), (4025700,22947403499,1), (4162871,17500045027,0), (4252500,77724068624,1), (4314071,35758933402,0), 
  (4365900,47210892749,0), (4403700,75640839749,0), (4592700,101987557874,0), (4673171,93599170402,0), (4743900,99904328999,1), (4956671,84408454777,0), 
  (5103000,22579774874,0), (5216400,107869615874,1), (5334671,72154167277,0), (5466971,44704563277,1), (5594400,44760035249,1), (5807171,56836307902,1), 
  (5844971,32450275777,0), (5863871,78158768152,1), (6015071,96417656527,0), (6066900,52725322124,1), (6104700,81155269124,1), (6237000,64857066749,0), 
  (6293700,107501987249,0), (6317471,17132416402,0), (6577200,89120555999,0), (6804000,28094204249,0), (6865571,68845509652,1), (6997871,41395905652,1), 
  (7035671,17009873527,1), (7087500,9712772999,1), (7167971,105363286402,1), (7224671,10882729777,0), (7564871,23014474402,1), (7654500,88752927374,0), 
  (7848371,13823758777,0), (7886171,105240743527,1), (8278200,94634985374,1), (8566571,13701215902,0), (8618400,3095457749,0), (8698871,102054628777,0), 
  (8736671,77668596652,0), (8845200,57872122874,1), (8925671,71541452902,0), (9265871,83673197527,1), (9355500,94267356749,0), (9468900,63754180874,1), 
  (9506700,92184127874,1), (9549371,74482481902,1), (9587171,50096449777,1), (9719471,22646845777,1), (10059671,34778590402,0), (10097471,10392558277,1), 
  (10116371,56101050652,0), (10206000,39123062999,0), (10399871,46910335027,0), (10489500,20741631749,1), (10546200,63386552249,0), (10697400,61303323374,1), 
  (10910171,7206443527,1), (11056500,99781786124,1), (11169900,69268610249,0), (11288171,110755172902,1), (11340000,81400354874,0), (11377800,109830301874,1), 
  (11396700,8242258499,1), (11420471,83305568902,1), (11477171,104628029152,1), (11680200,105663844124,1), (11760671,95437313527,0), (11798471,71051281402,1), 
  (11817371,956756902,1), (12020400,14124316499,0), (12100871,107569058152,1), (12190500,26256061124,0), (12327671,77055882277,0), (12398400,66817752749,1), 
  (12530700,50519550374,1), (12648971,43479134527,1), (12667871,89187626902,0), (12757500,105296215499,0), (12819071,107446515277,1), (12908700,103212986624,1), 
  (12989171,55610879152,1), (13041000,86914784249,1), (13097700,13756687874,0), (13121471,28161275152,1), (13248900,11673458999,0), (13381200,111178273499,1), 
  (13461671,40293019777,0), (13518371,61615480027,1), (13608000,50151921749,0), (13801871,52424764402,0), (13839671,28038732277,0), (13891500,31770490499,0), 
  (13929300,60200437499,0), (13948200,74415410999,0), (14099400,72332182124,1), (14231700,56033979749,0), (14312171,12720872902,1), (14349971,104137857652,0), 
  (14520071,52302221527,0), (14609700,108727415999,0), (14690171,466585402,1), (14779800,5056143749,0), (14822471,88819998277,1), (14879171,110142458527,1), 
  (15082200,889685999,1), (15162671,100951742902,0), (15200471,76565710777,1), (15219371,6471186277,1), (15422400,25153175249,0), (15502871,113083487527,0), 
  (15592500,37284919874,1), (15672971,61247851402,1), (15729671,82570311652,1), (16050971,48993563902,1), (16069871,94702056277,1), (16159500,522057374,0), 
  (16221071,112960944652,1), (16310700,114241845374,0), (16480800,10570573124,1), (16863671,45807449152,0), (16920371,67129909402,1), (17010000,61180780499,1), 
  (17293500,42799349249,0), (17331300,71229296249,1), (17373971,6103557652,0), (17430671,27426017902,0), (17501400,83361040874,1), (17714171,18235302277,0), 
  (17770871,39557762527,1), (17860500,6036486749,1)
])
private lemma orb8_ok : OrbitValid orb8 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (293961504375, 185224417226, [
  (760871,176471505148,0), (850500,259881307226,1), (963900,152250957476,1), (1360800,69506237726,1), (1530900,202022217476,1), (2381400,276679107476,0), 
  (2551500,115233582851,1), (2745371,67596873898,0), (3005100,272635192601,0), (3402000,189890472851,1), (4082400,132031383101,0), (5046300,99057923351,1), 
  (5103000,45242748476,1), (5556600,202644358226,0), (6066900,12269288726,1), (6463800,223486073351,1), (6633900,62040548726,1), (7484400,136697438726,0), 
  (7597800,29067088976,0), (7654500,269213418476,1), (8505000,49908804101,1), (9015300,153495238976,0), (10035900,66706604351,0), (10149300,253037758976,1), 
  (10206000,199222584101,1), (11056500,273879474101,1), (11169900,166249124351,0), (12667871,111146726398,1), (13608000,203888639726,1), (13721400,96258289976,0), 
  (14118300,13513570226,1), (14288400,146029549976,0), (15138900,220686439976,0), (15252300,113056090226,1), (15309000,59240915351,1), (18314100,146651690726,0), 
  (18621371,78484337023,1), (18824400,250238125601,1), (19221300,167493405851,1), (19391400,6047881226,1), (20241900,80704771226,1), (20355300,267035925851,1), 
  (20412000,213220750976,1), (20605871,263571210148,1), (21262500,287877640976,0), (21942900,230018551226,0), (24324300,27511737101,0), (25344900,234684606851,0), 
  (25458300,127054257101,1), (25515000,73239082226,1), (26365500,147895972226,1), (26478900,40265622476,0), (27896400,164693772476,0), (28009800,57063422726,1), 
  (28066500,3248247851,0), (28520100,160649857601,0), (28917000,77905137851,0), (29597400,20046048101,1), (30447900,94702938101,1), (30528371,13159558273,1), 
  (30618000,227218917851,0), (31468500,7914303476,0), (31581900,194245458101,0), (31978800,111500738351,0), (33112800,211043258351,0), (33169500,157228083476,1), 
  (34530300,41509903976,1), (35550900,248682773726,0), (36174600,244638858851,0), (36481871,274458673273,0), (37081800,265480573976,0), (38215800,71061589601,0), 
  (38272500,17246414726,1), (38466371,165584042023,0), (39123000,91903304726,0), (41277600,104657190101,1), (41674500,21912470351,0), (42184800,125498905226,0), 
  (43205400,38710270601,1), (43375500,171226250351,1), (44339400,138252790601,1), (44736300,55508070851,0), (44906400,188024050601,0), (45756900,262680940601,1), 
  (45927000,101235415976,1), (46380600,258637025726,0), (46890900,68261956226,1), (48388871,209133894523,1), (48932100,188646191351,0), (50009400,48042381851,1), 
  (51030000,255215251601,1), (52560900,272013051851,1), (53524800,239039592101,1), (53581500,185224417226,1)
])
private lemma orb9_ok : OrbitValid orb9 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (881884513125, 626172801196, [
  (3482471,849141397208,0), (4503071,392801157083,1), (5013371,605573293583,0), (6033971,149233053458,0), (10456571,229489210208,1), (12157571,56845152083,1), 
  (12667871,269617288583,0), (15049271,380669412458,1), (15309000,164233294321,0), (18791471,177229387208,1), (19641971,531849614708,1), (20322371,815545796708,1), 
  (21342971,359205556583,0), (22963500,374205797446,1), (27466571,266817655208,1), (27976871,479589791708,0), (28997471,23249551583,1), (30528371,661565961083,1), 
  (33420071,103505708333,1), (34100471,387201890333,1), (34950971,741822117833,0), (35121071,812746163333,1), (38182871,325609956083,1), (38272500,794150803696,0), 
  (41074571,649434216458,0), (41754971,51245885333,0), (45667271,800614418708,1), (45837371,871538464208,0), (45927000,122238793696,0), (50940371,353606289833,0), 
  (53491871,535582459208,0), (56383571,859406719583,0), (57063971,261218388458,0), (58084571,686762661458,1), (58594871,17650284833,1), (59615471,443194557833,1), 
  (61236000,542183799946,1), (64038071,523450714583,0), (64718471,807146896583,0), (65568971,279882610958,0), (65739071,350806656458,1), (67269971,107238552833,1), 
  (68630771,674630916833,1), (68800871,745554962333,0), (68890500,752156303071,0), (71692571,187494709583,0), (73223471,825811119083,0), (73393571,14850651458,0), 
  (73903871,227622787958,0), (74924471,653167060958,0), (81048071,560779159583,0), (81558371,773551296083,1), (83939771,2718906833,1), (84199500,290216796196,0), 
  (87681971,681163394708,1), (88702571,224823154583,0), (91594271,548647414958,0), (91764371,619571460458,1), (91854000,500189299321,1), (94656071,61511207708,1), 
  (96186971,699827617208,1), (97887971,527183559083,1), (99418871,283615455458,1), (102310571,607439715833,1), (103841471,363871612208,0), (104521871,647567794208,1), 
  (105542471,191227554083,1), (107073371,829543963583,1), (107163000,38249792446,0), (109965071,271483710833,1), (111666071,98839652708,0), (112176371,311611789208,1), 
  (113196971,737156062208,1), (114727871,493587958583,0), (114817500,248222295571,0), (122382371,157631953583,1), (127485371,521584292333,0), (128505971,65244052208,0), 
  (129866771,632636416208,1), (130126500,668167301821,1), (133608971,429196390958,0), (134629571,854740663958,0), (135139871,185628287333,1), (137781000,878139804946,1), 
  (140583071,691428717083,1), (142113971,447860613458,1), (142794371,731556795458,1), (145175771,842608919333,0), (148917971,639168894083,1), (149768471,111904608458,1), 
  (150448871,395600790458,0), (152830271,506652914333,1), (153000371,577576959833,0), (153090000,416200298071,1), (156572471,303212889083,1), (157422971,657833116583,0), 
  (158103371,59644785458,1), (159123971,485189058458,1), (160744500,626172801196,0)
])
private lemma orb10_ok : OrbitValid orb10 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1273833185625, 223827868879, [
  (170100,1085181737254,0), (510300,260223102754,0), (680400,1121576971129,1), (1530900,333013570504,1), (2211300,1230762672754,0), (2461871,332605153142,0), 
  (2551500,405804038254,1), (2721600,1267157906629,0), (3061800,442199272129,1), (3231900,29719954879,1), (4082400,514989739879,0), (5013371,1060509830642,0), 
  (5103000,587780207629,0), (5613300,624175441504,1), (6633900,696965909254,0), (7314300,320881825879,1), (7564871,514581322517,0), (7654500,769756377004,1), 
  (7824600,357277059754,0), (9185400,878942078629,1), (9865800,502857995254,1), (10116371,1242486000017,0), (10206000,951732546379,0), (10716300,988127780254,0), 
  (10886400,575648463004,0), (11736900,1060918248004,1), (12417300,684834164629,1), (12667871,696557491892,0), (12757500,1133708715754,0), (12927600,721229398504,1), 
  (13437900,757624632379,0), (14288400,1242894417379,1), (14968800,866810334004,0), (15219371,150628983767,0), (15309000,41851699504,0), (15479100,903205567879,0), 
  (15819300,78246933379,1), (15989400,939600801754,1), (16839900,151037401129,1), (17520300,1048786503379,1), (17770871,878533661267,1), (17860500,223827868879,1)
])
private lemma orb11_ok : OrbitValid orb11 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1273833185625, 943442325838, [
  (137171,98236335749,1), (226800,551182582963,1), (307271,110368080374,0), (359100,3906103213,0), (477371,122499824999,1), (529200,28169592463,0), 
  (609671,273472646999,1), (699300,52433081713,0), (737100,623973050713,1), (850500,1064759772088,1), (987671,158895058874,0), (1077300,672500029213,1), 
  (1119971,309867880874,1), (1157771,171026803499,0), (1327871,183158548124,1), (1360800,1137550239838,0), (1379700,149487038713,0), (1838171,219553781999,1), 
  (2008271,231685526624,1), (2060100,246540995713,0), (2178371,243817271249,1), (2211300,1258867686088,0), (2310671,394790093249,1), (2438100,866607943213,1), 
  (2461871,1113258969374,0), (2551500,33561478963,1), (2778300,915134921713,1), (2820971,431185327124,0), (2858771,292344249749,1), (3061800,106351946713,1), 
  (3142271,1161785947874,0), (3250800,416385420463,0), (3312371,1173917692499,1), (3331271,467580560999,0), (3402000,154878925213,1), (3671471,491844050249,0), 
  (3761100,489175888213,0), (3879371,365134717499,1), (3912300,227669392963,0), (3931200,513439377463,1), (3969000,1084979346463,0), (4139100,1109242835713,1), 
  (4162871,1234576415624,0), (4181771,528239284124,1), (4611600,610493334463,0), (4762800,348986839213,1), (4781700,634756823713,0), (4819500,1206296792713,0), 
  (4843271,9270208499,1), (4951800,659020312963,1), (4989600,1230560281963,1), (5013371,21401953124,0), (5032271,588898007249,1), (5103000,397513817713,0), 
  (5240171,462188674499,1), (5712671,637424985749,1), (5802300,780337759213,0), (5863871,82060676249,0), (5882771,649556730374,1), (6090671,522847397624,1), 
  (6180300,126571521088,1), (6260771,534979142249,0), (6312600,853128226963,1), (6463800,591621731713,1), (6482700,877391716213,0), (6563171,698083708874,0), 
  (6690600,199361988838,1), (6733271,710215453499,0), (6804000,640148710213,1), (6941171,583506120749,1), (7030800,247888967338,0), (7281371,607769609999,1), 
  (7371000,296415945838,1), (7394771,191246377874,1), (7413671,758742431999,0), (7503300,1022972651713,0), (7564871,203378122499,1), (7654500,761466156463,0), 
  (8013600,1095763119463,0), (8131871,668428333124,1), (8183700,1120026608713,0), (8221500,417733392088,0), (8245271,251905100999,0), (8415371,264036845624,1), 
  (8505000,882783602713,0), (8812271,716955311624,1), (9072000,539050838338,0), (9114671,880059878249,0), (9204300,1265607544213,0), (9265871,324695568749,1), 
  (9355500,1004101048963,0), (9582300,611841306088,1), (9714600,64564826338,0), (9946271,373222547249,0), (10092600,684631773838,1), (10116371,385354291874,1), 
  (10475471,977113835249,0), (10513271,838272757874,0), (10565100,185882272588,1), (10735200,210145761838,0), (10773000,781685730838,1), (10796771,433881270374,0), 
  (10943100,805949220088,0), (10966871,446013014999,1), (10985771,1013509069124,1), (11056500,1246735941463,0), (11193671,886799736374,1), (11283300,854476198588,1), 
  (11325971,1037772558374,0), (11415600,307199718838,0), (11566800,45693223588,1), (11755800,355726697338,0), (11836271,1074167792249,0), (12044171,947458459499,1), 
  (12133800,975793644838,1), (12214271,959590204124,0), (12384371,971721948749,0), (12497771,555198716624,1), (12606300,477044143588,1), (12644100,1048584112588,1), 
  (12667871,567330461249,1), (12686771,1134826515374,0), (12757500,215537648338,1), (12984300,1097111091088,1), (13064771,1020248927249,0), (13116600,549834611338,0), 
  (13324500,1145638069588,1), (13367171,1183353493874,0), (13494600,1169901558838,1), (13745171,1068775905749,0), (14085371,1093039394999,1), (14118300,409645562338,1), 
  (14137200,695415546838,1), (14175000,1266955515838,1), (14198771,676516162874,1), (14217671,1244012216999,1), (14345100,17385819463,0), (14368871,688647907499,1), 
  (14458500,458172540838,1), (14685300,65912797963,1), (14727971,6574265249,0), (14765771,1141566373499,1), (14968800,530963008588,1), (15025500,114439776463,1), 
  (15049271,737174885999,0), (15219371,749306630624,1), (15238271,42969499124,1), (15309000,579489987088,0), (15446171,1190093351999,1), (15578471,67232988374,1), 
  (15786371,1214356841249,0), (15918671,91496477624,1), (16069871,809965353749,0), (16159500,700807433338,1), (16386300,308547690463,0), (16428971,127891711499,1), 
  (16636871,1182378749,1), (16669800,773597901088,0), (16726500,357074668963,1), (16858800,1083631374838,0), (16896600,381338158213,1), (16920371,870624076874,1), 
  (17010000,822124879588,0), (17147171,37577612624,1), (17317271,49709357249,1), (17487371,61841101874,1), (17577000,478392115213,0), (17600771,919151055374,0), 
  (17619671,212813923874,1), (17860500,943442325838,1)
])
private lemma orb12_ok : OrbitValid orb12 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (3821499556875, 137131091423, [
  (453600,1394788617548,1), (510300,2029683252923,0), (850500,2017551508298,1), (1271171,50778325579,0), (1360800,88604112923,0), (1724771,42690495829,1), 
  (1871100,1981156274423,0), (2291771,1943330487079,1), (2461871,984922661704,0), (2494800,1321998149798,0), (3005100,3214550311298,1), (3765971,6295261954,1), 
  (3992771,2251347079,0), (4276271,952571342704,1), (4422600,3800917968173,1), (5013371,1894803508579,1), (5046300,3141759843548,0), (5103000,3776654478923,1), 
  (5613300,1847707083548,0), (5863871,924263938579,1), (6374171,1870540019329,0), (6463800,3728127500423,0), (6544271,912132193954,0), (6827771,1862452189579,0), 
  (7564871,2804684355454,0), (7597800,1140021980423,1), (7654500,1774916615798,1), (8164800,3667468777298,0), (8415371,1834144785454,0), (8868971,1826056955704,1), 
  (9095771,1822013040829,0), (9128700,2996178908048,0), (10116371,3714565202329,1), (10149300,2959783674173,1), (10206000,3594678309548,1), (10966871,2744025632329,0), 
  (11477171,3690301713079,1), (11566800,3546151331048,1), (11647271,2731893887704,1), (11680200,994441044923,1), (11930771,3682213883329,1), (12497771,1761354317704,1), 
  (12667871,802946492329,1), (12757500,1592940446423,1), (13211100,2850597972548,1), (13267800,3485492607923,1), (13608000,3473360863298,1), (15309000,3412702140173,1), 
  (15819300,1483754744798,0), (16013171,3609423415579,1), (16159500,1471623000173,1), (16523471,734199939454,0), (16580171,1688563849954,1), (16783200,812464875548,1), 
  (17180100,1435227766298,0), (17770871,2622708186079,1), (18314100,2668621803173,0), (18564671,697804705579,1), (18621371,1652168616079,1), (19131671,2598444696829,1), 
  (19221300,1362437298548,0), (19301771,1640036871454,0), (19731600,3254989460048,0), (20152271,669497301454,0), (20322371,3532589032954,1), (20412000,3230725970798,0), 
  (20865600,666883940048,0), (21116171,1607685552454,1), (21626471,2553961633204,0), (21683171,3508325543704,1), (22283100,1253251596923,1), (22873871,620970322954,0), 
  (22963500,1228988107673,0), (23473800,3121540269173,1), (23667671,2517566399329,0), (23724371,3471930309829,1), (24177971,3463842480079,1), (24234671,596706833704,1), 
  (24404771,3459798565204,1), (24437700,2450250399923,1), (24688271,588619003954,0), (25425371,1530851169829,1), (25515000,3048749801423,0), (25968600,484907770673,1), 
  (26219171,3427447246204,0), (26275871,560311599829,1), (26365500,1107670661423,0), (26729471,552223770079,0), (26956271,548179855204,0), (26989200,448512536798,0), 
  (27239771,1498499850829,1), (28009800,412117302923,1), (28066500,1047011938298,0), (28576800,2939564099798,0), (28770671,515828536204,0), (28827371,1470192446704,0), 
  (29427300,998484959798,1), (29540700,2268274230548,1), (30358271,487521132079,1), (30618000,2866773632048,1), (31071600,302931601298,0), (31468500,925694492048,0), 
  (31978800,2818246653548,1), (32059271,2367941548954,1), (32489100,889299258173,0), (32909771,1397401978954,0), (33623100,2122693295048,0), (33930371,3289954140454,0), 
  (34020000,2745456185798,0), (34440671,414730664329,0), (34530300,816508790423,0), (34610771,3277822395829,1), (35040600,2709060951923,1), (35631371,1348875000454,0), 
  (35664300,2049902827298,0), (36425171,3245471076829,1), (36571500,743718322673,0), (36992171,1324611511204,0), (37081800,2636270484173,0), (37445771,1316523681454,0), 
  (37592100,707323088798,1), (38012771,3217163672704,1), (38182871,2258755847329,1), (38215800,48164964173,1), (38782800,2575611761048,0), (38976671,333852366829,1), 
  (39033371,1288216277329,0), (39123000,2563480016423,0), (39543671,2234492358079,1), (39633300,634532621048,1), (39746700,1904321891798,1), (40143600,2527084782548,1), 
  (40734371,3168636694204,0), (40767300,1867926657923,0), (40824000,2502821293298,1), (41528171,1243733213704,0), (41674500,561742153298,0), (42038471,2190009294454,1), 
  (42298200,3724083585548,1), (43115771,1215425809579,0), (43285871,257017984204,0), (43375500,501083430173,0), (44226000,2381503847048,0), (45100271,224666665204,0), 
  (45246600,2345108613173,0), (45667271,2125306656454,1), (45927000,2320845123923,1), (46380600,3578502650048,0), (46437300,391897728548,1), (46687871,196359261079,0), 
  (47141471,188271431329,0), (47287800,2272318145423,0), (47651771,1134547512079,1), (48218771,3035187503329,1), (48478500,319107260798,0), (48988800,2211659422298,0), 
  (49329000,2199527677673,1), (49919771,1094108363329,0), (50349600,2163132443798,1), (50770271,123568793329,0), (50940371,2986660524829,1), (51483600,3396526480673,1), 
  (51734171,1061757044329,0), (51790871,2016120954829,1), (52301171,2962397035579,0), (52390800,2090341976048,1), (53321771,1033449640204,0), (53491871,75041814829,1), 
  (53524800,3323736012923,1), (53581500,137131091423,1)
])
private lemma orb13_ok : OrbitValid orb13 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (11464498670625, 420996168319, [
  (680400,2592578456194,0), (3482471,5637822794012,0), (3742200,6632449416319,1), (5103000,10975613992069,0), (7654500,4788424233319,1), (8075171,69352011137,0), 
  (9695700,11303171096944,1), (11396700,10999877481319,0), (12247200,5115981338194,0), (12667871,5965379898887,1), (12757500,3878543386444,0), (15309000,9155852298319,0), 
  (17260571,396909116012,0), (20412000,8245971451444,1), (22963500,2058781692694,0), (26445971,724466220887,0), (29597400,8901085661194,0), (30618000,6426209757694,0), 
  (31038671,6620494108637,0), (32659200,1476457950694,1), (32829300,4885478190319,0), (34360200,1173164335069,0), (35210700,6753766862569,0), (35631371,1052023325762,1), 
  (37251900,1804015055569,1), (38272500,10793637822694,1), (40224071,6948051213512,1), (40483800,9252906255319,0), (42014700,5540592400069,1), (42865200,11121194927569,0), 
  (43375500,9883756975819,0), (44906400,6171443120569,1), (45927000,3696567217069,1), (48138300,2155835649694,1), (49409471,7275608318387,0), (50519700,4024124321944,1), 
  (52560900,10538871185569,0), (54002171,1707137535512,0), (54261900,10235577569944,0), (58174200,8391552386944,1), (58594871,7603165423262,1), (58684500,7154114435194,0), 
  (63187571,2034694640387,0), (63277200,7481671540069,0), (63447300,10890691779694,0), (64978200,7178377924444,1), (67869900,7809228644944,0), (68890500,5334352741444,1), 
  (70931700,384600934444,0), (72372971,2362251745262,0), (76545000,9701780806444,1), (76965671,8258279633012,0), (78586200,4752028999444,1), (81137700,10029337911319,1), 
  (81558371,2689808850137,0), (81648000,8791899959569,1), (83178900,5079586104319,0), (84199500,2604710200819,0), (84879900,4776292488694,0), (86151071,8585836737887,0), 
  (86240700,9119457064444,1), (86410800,1063978633444,0), (91854000,6972138265819,0), (92534400,9143720553694,1), (93895200,2022386458819,0), (95336471,8913393842762,0), 
  (95596200,1719092843194,0), (96957000,6062257418944,1), (98487900,2349943563694,0), (99929171,3344923059887,0), (100188900,2046649948069,1), (101549700,6389814523819,0), 
  (101719800,9798834763444,1), (103250700,6086520908194,1), (104521871,9240950947637,0), (106142400,6717371628694,0), (109114571,3672480164762,0), (112266000,3332614878319,0), 
  (116858700,3660171983194,0), (118299971,4000037269637,1), (119920500,7700042943319,1), (122472000,1512853184569,0), (122892671,9896065157387,0), (123152400,3684435472444,0), 
  (127064700,1840410289444,1), (127485371,4327594374512,1), (127575000,602972337694,0), (130126500,5880281249569,1), (130806900,8051863537444,1), (132167700,930529442569,0), 
  (132337800,4339549682194,1), (134719200,6207838354444,0), (137781000,10247709314569,0), (138461400,954792931819,0), (139822200,5297957507569,1), (141263471,10551179367137,0), 
  (141523200,4994663891944,1), (142884000,9337828467694,1), (144414900,5625514612444,0), (145435500,3150638708944,1), (145856171,4982708584262,0), (146115900,5322220996819,0), 
  (147646800,1609907141569,0), (150028200,3478195813819,1), (150448871,10878736472012,0), (152069400,9992942677444,1), (153770400,9689649061819,0), (156832200,2265021351319,0), 
  (157682700,7845623878819,0), (159723900,2895872071819,0), (160744500,420996168319,1)
])
private lemma orb14_ok : OrbitValid orb14 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (11464498670625, 1287762674357, [
  (1951571,2165928068611,0), (2461871,10864388964736,0), (2551500,8020880941232,1), (3992771,2566275641236,1), (6123600,3689848110107,0), (6204071,9687609736111,1), 
  (7654500,10022618804357,0), (7994700,6334568438357,1), (9606071,6533356133611,0), (10206000,5291238400607,0), (11647271,6933703706236,1), (12587400,2403883179857,0), 
  (12667871,1401628157236,0), (14798700,1360553142107,0), (15309000,7292976263732,1), (15649200,3604925897732,0), (16329600,7693323836357,1), (17180100,9937696591982,1), 
  (17770871,8134746424111,1), (20241900,11138739309857,0), (20322371,5769056222236,1), (21432600,9695061699482,0), (22363571,6169403794861,0), (22453200,10095409272107,0), 
  (22963500,4563333723107,1), (23303700,875283357107,0), (24834600,7208054051357,0), (24915071,3803713592986,0), (26956271,4204061165611,0), (27636671,8159009913361,0), 
  (27976871,10136484287236,1), (29087100,6965419158857,0), (29167571,11325395260486,1), (30018071,10536831859861,1), (31638600,2234038755107,1), (32489100,4478411510732,0), 
  (35291171,1061939307736,1), (35631371,3039413681611,0), (36822071,4228324654861,0), (37672571,3439761254236,0), (38272500,10568547312482,0), (39293100,10968894885107,1), 
  (40734371,9772531948486,0), (40824000,5837166908732,0), (42265271,1474418624986,0), (42945671,5429367372736,0), (43205400,2949811687982,1), (43285871,7406841746611,1), 
  (45327071,7807189319236,1), (45927000,7838904771857,0), (46947600,8239252344482,0), (47798100,10483625100107,1), (47878571,5441499117361,1), (48478500,3107524368107,1), 
  (49069271,6630410090611,0), (50859900,220169147357,1), (50940371,309771140986,0), (52981571,710118713611,0), (53071200,10641337780232,1), (53921700,1421211865232,1), 
  (55533071,9808927182361,0), (56043371,7042889407861,1), (56133000,377881827482,0), (57574271,10209274754986,1), (58254671,2699724832111,1), (58514400,8955025277357,1), 
  (58594871,4677199205986,0), (59785571,5866110179236,0), (60636071,5077546778611,1), (61236000,2379619690607,1), (63187571,2711856576736,0), (63787500,9112737957482,0), 
  (65228771,3112204149361,1), (67359600,4781705126357,0), (68890500,11114475820607,0), (69230700,7426425454607,1), (69911100,50324722607,1), (70842071,7079284641736,1), 
  (71352371,4313246867236,1), (71442000,6383095416857,0), (75014100,2052062585732,1), (75945071,2347904237986,1), (76034700,2452410158357,0), (76885200,4696782913982,0), 
  (78416100,11029553608232,1), (79006871,8680674932236,0), (79687271,1171125009361,1), (81218171,4337510356486,1), (81558371,6314984730361,0), (84199500,5655190739357,1), 
  (85220100,6055538311982,0), (86661371,1583604326611,0), (86751000,923810335607,0), (87341771,5538553074361,0), (89212871,10682412795361,1), (90403571,406825097986,0), 
  (91254071,11082760367986,0), (91854000,2925548198732,1), (92194200,10701996503357,0), (93805571,8717070166111,1), (94996271,9905981139361,0), (96527171,1607867815861,1), 
  (96867371,3585342189736,1), (97977600,5327633634482,1), (98058071,4774253162986,1), (98908571,3985689762361,0), (98998200,5727981207107,0), (99508500,195905658107,1), 
  (99848700,7972353962732,1), (101970371,10318460456611,0), (102060000,6929023924982,1), (103501271,2020347133111,0), (104521871,7952770254736,0), (105632100,2597991093857,1), 
  (106652700,2998338666482,1), (107503200,5242711422107,0), (109034100,110983445732,0), (109714500,4199381384357,0), (111155771,6387775198111,0), (114307200,268696125857,1), 
  (114817500,6201119247482,1), (115838100,6601466820107,0), (117959771,79267993111,0), (118810271,10755203263111,0), (120941100,8603204683232,0), (121961700,9003552255857,1), 
  (122472000,3471476706857,0), (123492600,3871824279482,0), (124343100,6116197035107,0), (124933871,491747310361,1), (125614271,4446696058111,0), (127145171,7613081405236,1), 
  (127404900,7317239752982,0), (129526571,9990903351736,0), (129616200,6273909715232,0), (131147100,1142181738857,1), (132588371,4859175375361,1), (133268771,8814124123111,0), 
  (135139871,2493485173486,0), (136330571,3682396146736,0), (138801600,9877037868857,1), (139652100,656911953857,1), (139732571,528142544236,1), (140242871,9226603440361,1), 
  (140332500,4745309892482,1), (140923271,1717053517486,1), (142454171,4883438864611,0), (142794371,6860913238486,0), (143904600,414277061357,0), (145435500,6747047755607,1), 
  (146456100,7147395328232,1), (147387071,4895570609236,0), (148577771,6084481582486,0), (149428271,5295918181861,0), (150368400,10592810801732,1), (150448871,11228341303486,0), 
  (151639571,952753606111,0), (152490071,164190205486,1), (152579700,9549480763982,0), (153090000,4017405214982,0), (153430200,329354848982,0), (154961100,6662125543232,1), 
  (156232271,10451909647486,1), (157082771,9663346246861,1), (158022900,7863168261107,1), (158103371,4131270697861,1), (159213600,6419490650732,0), (159294071,5320181671111,0), 
  (160234200,6819838223357,0), (160744500,1287762674357,0)
])
private lemma orb15_ok : OrbitValid orb15 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (11464498670625, 2045592321749, [
  (510300,3173844571874,0), (680400,11192927768999,1), (1530900,5430349072124,0), (5013371,3967665081277,1), (7654500,7504877402999,0), (9865800,8572470929999,0), 
  (12667871,6697307621902,1), (12927600,3877485760124,0), (14288400,10707657983999,1), (15819300,2627916063749,0), (15989400,10646999260874,1), (16839900,4884420563999,1), 
  (17520300,2567257340624,1), (22963500,6958948894874,0), (23473800,8087201144999,1), (25174800,8026542421874,1), (27976871,692094032527,1), (28066500,6776972725499,0), 
  (29597400,10161729475874,1), (30618000,953735305499,1), (35631371,3421736573152,1), (37251900,4156515886499,0), (38782800,7541272636874,1), (39803400,9797777137124,0), 
  (45927000,407806797374,0), (47457900,3792563547749,1), (48138300,1475400324374,1), (50940371,8881021654402,0), (51030000,225830627999,1), (51200100,8244913825124,0), 
  (52560900,3610587378374,0), (54091800,6995344128749,1), (55792800,6934685405624,0), (58594871,146165524402,1), (58684500,5685115709249,1), (60215400,9069872459624,1), 
  (61236000,11326376959874,1), (62766900,3246635039624,0), (63447300,929471816249,0), (66509100,7698985316999,1), (67869900,3064658870249,0), (69400800,6449415620624,1), 
  (73903871,5605450605652,1), (74163600,1693771727624,0), (76545000,10780448451749,1), (78756300,383543308124,0), (81558371,8335093146277,0), (81648000,10598472282374,0), 
  (83178900,2518730362124,1), (84199500,4775234862374,1), (85730400,8159991612749,1), (86410800,5842828389374,1), (89472600,1147843219499,1), (90833400,7978015443374,1), 
  (91854000,10234519943624,1), (92364300,11362772193749,1), (92534400,7917356720249,0), (96867371,2329879556902,1), (96957000,10052543774249,0), (97127100,6607128300749,1), 
  (98487900,1972801853999,1), (99508500,4229306354249,1), (100018800,5357558604374,1), (100188900,1912143130874,1), (101039400,7614063104624,0), (101719800,5296899881249,0), 
  (104521871,5059522097527,1), (107673300,10816843685624,1), (107843400,7371428212124,0), (108693900,1608849515249,0), (112266000,9506615266124,0), (114817500,3683377846124,1), 
  (119830871,10518807178777,1), (122472000,9142662927374,0), (122982300,10270915177499,0), (123152400,6825499703999,0), (127485371,1783951048777,0), (127575000,8960686757999,1), 
  (130126500,3137449337999,0), (130636800,4265701588124,0), (131657400,6522206088374,0), (135229500,2955473168624,1), (136760400,6340229918999,0), (137781000,8596734419249,0), 
  (138461400,6279571195874,0), (139311900,516992498999,0), (139992300,9664327946249,0), (142794371,7243236130027,0), (142884000,8414758249874,1), (143054100,4969342776374,1), 
  (144414900,335016329624,1), (146115900,274357606499,0), (150448871,9972878670652,1), (150538500,2409544660499,1), (153090000,8050805911124,0), (153770400,5733642687749,1), 
  (158193000,7868829741749,0), (158363100,4423414268249,1), (160744500,2045592321749,0)
])
private lemma orb16_ok : OrbitValid orb16 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (64965492466875, 18212298219083, [
  (113400,9412739451083,1), (760871,60793083956134,1), (2041200,54716717795708,0), (2461871,59761885663009,1), (2915471,20507603971384,1), (3936071,45875081982259,1), 
  (4956671,6277067526259,0), (5103000,12025108460333,1), (5523671,5933334761884,0), (7144200,48529528036958,0), (7564871,56668290783634,1), (8018471,17414009092009,1), 
  (9298800,11268896378708,1), (12667871,53574695904259,1), (13381200,19312243065083,1), (14028671,777343296259,1), (14401800,5081706619958,0), (15162671,89877767509,1), 
  (15309000,64616221409708,1), (15649200,38217545105708,0), (17090471,11914284862009,1), (17350200,36155148519458,1), (17690400,9756472215458,0), (17770871,50481101024884,0), 
  (18484200,13125053306333,1), (19131671,62649240883759,1), (19245071,36594297344134,1), (20412000,58429031650958,1), (20752200,32030355346958,0), (20832671,61618042590634,0), 
  (22793400,3569282456708,0), (22873871,47387506145509,1), (23327471,8133224453884,0), (23814000,54304238478458,0), (24234671,59555646004384,0), (24607800,57672819569333,0), 
  (25935671,58524447711259,1), (26275871,45325109559259,0), (27976871,44293911266134,1), (28430471,5039629574509,1), (28917000,48117048719708,1), (30471671,55774585596259,1), 
  (30618000,46054652133458,1), (30731400,37255093365458,1), (32399471,2633500223884,0), (32999400,56160395406083,0), (33079871,41200316386759,1), (33533471,1946034695134,1), 
  (34813800,45298440051833,0), (35574671,52680990716884,1), (36061200,13468786070708,0), (36141671,52337257952509,0), (38102400,49973205647333,1), (38182871,38106721507384,1), 
  (39657071,24219917826634,1), (40677671,49587395837509,1), (40824000,33680272615958,0), (40937400,24880713847958,1), (41244671,49243663073134,0), (43205400,43786015888583,1), 
  (43285871,35013126628009,0), (43739471,60724337403259,0), (43999200,47154596979458,0), (44226000,29555479443458,0), (44646671,47181266486884,0), (45927000,27493082857208,0), 
  (46267200,1094406553208,1), (46687871,32950730041759,1), (47708471,58318208052634,1), (47968200,63997502433833,1), (48842471,57630742523884,0), (49329000,23368289684708,0), 
  (49749671,44087671607509,0), (50122800,26736870775583,0), (51030000,21305893098458,0), (51143400,12506334330458,0), (51370200,59872709261333,1), (51450671,43056473314384,0), 
  (51790871,29857135162384,1), (52811471,55224613173259,0), (53491871,28825936869259,0), (54205200,34780217461958,1), (54432000,17181099925958,1), (54966071,14939133188509,1), 
  (56133000,15118703339708,1), (56246400,6319144571708,0), (56473200,53685519502583,1), (56893871,26763540283009,1), (57914471,52131018293884,1), (58514400,25224446612333,0), 
  (58594871,25732341989884,1), (59955671,37900481848759,0), (60069071,11845538309134,1), (61656671,36869283555634,0), (61996871,23669945403634,0), (63017471,49037423414509,0), 
  (63277200,45435933157583,1), (64151471,48349957885759,1), (64638000,4806720408458,0), (65058671,34806886969384,1), (66192671,34119421440634,1), (66339000,2744323822208,1), 
  (66452400,58910257521083,1), (66679200,41311139985083,1), (66759671,33775688676259,0), (67099871,20576350524259,0), (68120471,45943828535134,0), (68380200,39248743398833,1), 
  (68720400,12850067094833,1), (69514200,16218648185708,0), (70275071,5658348550384,0), (70534800,1988111740583,0), (71295671,31025826561259,1), (71862671,30682093796884,0), 
  (73903871,16451557351759,1), (76545000,55335436771583,1), (76658400,46535878003583,1), (76885200,28936760467583,0), (78586200,26874363881333,1), (78926400,475687577333,1), 
  (79006871,13357962472384,1), (79720200,3844268668208,1), (79947000,51210643599083,0), (82068671,24494904038134,0), (82408871,11295565886134,0), (83429471,36663043897009,0), 
  (84563471,35975578368259,0), (84823200,62622571376333,0), (85050000,45023453840333,0), (85470671,22432507451884,1), (86604671,21745041923134,0), (86751000,42961057254083,0), 
  (86864400,34161498486083,0), (87091200,16562380950083,0), (88532471,33569449017634,0), (89132400,53066800526708,0), (89212871,7170772713634,0), (90153000,38836264081583,0), 
  (91707671,18651447043759,1), (91854000,36773867495333,0), (91967400,27974308727333,1), (92194200,10375191191333,0), (92614871,5108376127384,1), (93895200,8312794605083,1), 
  (94235400,46879610767958,0), (94315871,4077177834259,0), (95029200,50248191858833,0), (95676671,16245317693134,1), (95790071,55155866620384,1), (96049800,36017655413708,0), 
  (96957000,30586677736583,0), (97070400,21787118968583,0), (97717871,2014781248009,0), (98738471,27382259258884,1), (98998200,2125604846333,0), (100359000,26461884564083,1), 
  (100779671,13151722813759,0), (100893071,52062271741009,1), (101152800,29830465654958,1), (102060000,24399487977833,0), (102400200,62966304140708,0), (102820871,63886678835509,1), 
  (103841471,24288664379509,0), (104101200,60903907554458,0), (104441400,34505231250458,0), (104975471,23601198850759,0), (105235200,37873812341333,1), (105462000,20274694805333,0), 
  (105882671,10058127934384,1), (107163000,18212298219083,0)
])
private lemma orb17_ok : OrbitValid orb17 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (194896477400625, 129882399851117, [
  (6123600,150300126054992,1), (7144200,121220334188867,0), (7484400,176492562700367,0), (9606071,28727441456716,1), (10546200,89253187101992,0), (11647271,194544126991216,1), 
  (12667871,82555992357841,1), (13348271,7897235935591,0), (15309000,83478476660492,0), (16329600,54398684794367,1), (16410071,61725786836716,0), (17770871,107304751392841,0), 
  (21432600,103896202864367,1), (22453200,74816410998242,0), (24915071,102973718561716,1), (25855200,42849263911367,1), (27976871,156802269462841,1), (31638600,7994761603742,1), 
  (33079871,181551028497841,0), (35040600,170924091917492,1), (38102400,83684716319117,1), (41164200,191341818121367,1), (42265271,148140203800591,0), (43285871,36152069167216,1), 
  (45327071,7072277301091,0), (45927000,185567107679867,1), (47028071,15321863646091,1), (50349600,124520168726867,1), (53071200,176905042017617,1), (53151671,122978965448341,1), 
  (55533071,56569795371091,1), (56133000,89665666419242,1), (57574271,27490003504966,0), (58594871,110398346272216,1), (61236000,139163184489242,0), (65658600,78116245536242,1), 
  (67359600,159580910693117,0), (68380200,130501118826992,1), (68720400,185773347338492,1), (70842071,130816072476091,1), (71782200,98533971740117,0), (75945071,155564831511091,0), 
  (77646071,163814417856091,1), (87091200,52130048549492,1), (89212871,63994423081591,0), (91254071,34914631215466,0), (91854000,46355338107992,1), (92874600,17275546241867,1), 
  (94315871,88743182116591,0), (96276600,180204876555617,0), (97977600,66773064311867,1), (99078671,150821319362716,0), (102060000,145350374247992,1), (104521871,138240700186591,1), 
  (105202271,63581943764341,0), (106563071,109160908320466,1), (108264071,117410494665466,1), (109624871,162989459221591,0), (114387671,30171119067091,0), (117369000,98946451057367,1), 
  (117709200,154218679568867,1), (118810271,129578634524341,0), (122472000,148443969127367,1), (123492600,119364177261242,0), (124933871,42339258925966,0), (126894600,87397030174367,0), 
  (129616200,139781903465117,0), (135139871,91836776995966,1), (135820271,17178020573716,0), (138801600,72960254070617,1), (140242871,116585536030966,0), (142203600,40993106983742,1), 
  (143904600,122457772140617,1), (145005671,178663673277091,1), (145265400,148650208785992,0), (147387071,112254503199841,0), (150448871,166083054100966,1), (151129271,91424297678716,1), 
  (152490071,137003262234841,1), (153090000,55636122746117,1), (154191071,145252848579841,0), (155551871,190831813135966,1), (157512600,189485661193742,0), (159213600,76053848949992,1), 
  (160234200,46974057083867,1), (160314671,58013472981466,1), (162696071,186500780304841,1), (163296000,154631158886117,1), (164737271,157420988438716,0), (166438271,165670574783716,1), 
  (168399000,9232199555492,0), (169419600,175048885089992,1), (169500071,24602648284216,1), (172821600,143081738003117,0), (175543200,570133893242,1), (175883400,55842362404742,1), 
  (181066871,119679130910341,0), (183108071,90599339044216,1), (183708000,157724753765492,0), (184728600,128644961899367,0), (184809071,98848925389216,0), (186169871,144427889945341,1), 
  (189831600,178142479969367,1), (191192400,9438439214117,0), (193914000,61823312504867,0), (194254200,117095541016367,1), (196375871,193925408015341,0), (199017000,111320830574867,1), 
  (200037600,82241038708742,1), (203439600,50273891621867,1), (206161200,102658764912617,0), (206241671,85855826895841,1), (208623071,19446656818591,0), (210664271,185263342353091,0), 
  (211684871,73275207719716,0), (215427071,52445002198591,1), (216787871,98023966754716,1), (221550671,160102104000841,0), (221810400,111527070233492,0), (223932071,93692933923591,1), 
  (224532000,163911943524242,1), (225973271,64613142057466,1), (227674271,72862728402466,0), (229635000,18512984193617,1), (230655600,184329669728117,1), (232096871,172270243859716,1), 
  (235758600,38930710397492,1), (236779200,9850918531367,0), (236859671,39451903705216,0), (237119400,65123147042867,0), (241282271,138859419162466,0), (242302871,26871284529091,1), 
  (244344071,192687970063591,1), (244944000,167005538403617,0), (245964600,137925746537492,1), (254550071,47289010732966,1), (255150000,71104097142992,1), (255490200,126376325654492,0), 
  (256591271,18209218866841,0), (257611871,101117561634091,1), (258292271,26458805211841,0), (259653071,72037769767966,0), (260253000,120601615212992,1), (261273600,91521823346867,0), 
  (266376600,141019341416867,1), (267397200,111939549550742,1), (270459000,24700173952367,1), (270799200,79972402463867,0), (271900271,92455495971841,1), (273601271,100705082316841,1), 
  (274962071,146284046872966,0), (275562000,74197692022367,0), (276663071,154533633217966,1), (281685600,94615418226242,0), (285768000,173192728162367,1), (286108200,33568479273242,0), 
  (290271071,25633846577341,0), (293332871,79462397478466,1), (300477071,75131364647341,0), (301077000,126788804971742,1), (303538871,128959915548466,0), (304219271,54301159126216,1), 
  (305580071,99880123682341,1), (306180000,176286323041742,1), (313324200,167624257379492,0), (316386000,80384881781117,0), (317827271,120297849886216,0), (318847871,8309715252841,1), 
  (319528271,128547436231216,0), (321489000,129882399851117,0)
])
private lemma orb18_ok : OrbitValid orb18 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (194896477400625, 1, [
  (7564871,121712902613348,0), (12667871,106244928216473,0), (18111071,141718149499973,0), (18791471,48704063460098,1), (22873871,75308979422723,0), (27976871,59841005025848,1), 
  (28997471,17768114666348,1), (33420071,95314226309348,1), (34100471,2300140269473,1), (35121071,155123727310598,1), (44306471,166260668876348,0), (48729071,48910303118723,1), 
  (58594871,161929636045223,1), (65739071,62315880929348,0), (68800871,130993687251473,1), (73903871,115525712854598,0), (74924471,73452822495098,0), (80027471,57984848098223,0), 
  (81048071,15911957738723,0), (90233471,27048899304473,0), (91594271,35917204625348,0), (94656071,104595010947473,0), (99418871,38185840870223,1), (104521871,22717866473348,1), 
  (105542471,175541453514473,1), (109965071,58191087756848,0), (110645471,160073479117598,1), (111666071,118000588758098,0), (119150471,69328029322598,0), (122212271,138005835644723,1), 
  (125274071,11787164566223,0), (130036871,140274471889598,0), (134459471,22924106131973,0), (135139871,124806497492723,1), (136160471,82733607133223,0), (142284071,25192742376848,0), 
  (149768471,171416660341973,0), (151469471,36329683942598,0), (152830271,45197989263473,0), (155892071,113875795585598,0), (156572471,20861709545723,0), (160654871,47466625508348,1), 
  (165757871,31998651111473,0), (166778471,184822238152598,1), (171201071,67471872394973,0), (171881471,169354263755723,1), (172902071,127281373396223,0), (175963871,1062702317723,1), 
  (180386471,78608813960723,1), (181066871,180491205321473,1), (191272871,149555256527723,1), (196375871,134087282130848,1), (201819071,169560503414348,0), (202499471,76546417374473,0), 
  (206581871,103151333337098,1), (211004471,180697444980098,1), (211684871,87683358940223,0), (218829071,182966081224973,0), (221890871,56747410146473,0), (226313471,134293521789473,0), 
  (229375271,8074850710973,0), (234138071,136562158034348,1), (241622471,87889598598848,1), (242302871,189771989959598,0), (243323471,147699099600098,1), (248426471,132231125203223,1), 
  (249447071,90158234843723,0), (256931471,41485675408223,1), (257611871,143368066768973,1), (258632471,101295176409473,1), (259993271,110163481730348,1), (272920871,96964143578348,1), 
  (275302271,63759558539723,0), (278364071,132437364861848,0), (279044471,39423278821973,1), (280065071,192246865863098,1), (283126871,66028194784598,0), (287549471,143574306427598,1), 
  (288229871,50560220387723,0), (294353471,187915833031973,0), (295374071,145842942672473,1), (305920271,165848189559098,1), (318847871,152648851407098,1), (319868471,110575961047598,0), 
  (321229271,119444266368473,0), (321489000,1,1)
])
private lemma orb19_ok : OrbitValid orb19 := checkOrbit_sound (by decide +kernel)

private def orbitTable : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19]

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  valid_cons orb0_ok (valid_cons orb1_ok (valid_cons orb2_ok (valid_cons orb3_ok (valid_cons orb4_ok (valid_cons orb5_ok (valid_cons orb6_ok (valid_cons orb7_ok (valid_cons orb8_ok (valid_cons orb9_ok (valid_cons orb10_ok (valid_cons orb11_ok (valid_cons orb12_ok (valid_cons orb13_ok (valid_cons orb14_ok (valid_cons orb15_ok (valid_cons orb16_ok (valid_cons orb17_ok (valid_cons orb18_ok (valid_cons orb19_ok (fun _ h => nomatch h))))))))))))))))))))

set_option maxRecDepth 4096 in
private def list21 : List ℕ := [3909, 5589, 5799, 7059, 8949, 10839, 15039, 20289, 22809, 24699, 27849, 28269, 32259, 33939, 34149, 37719, 41499, 41709, 46749, 47169, 51159, 52839, 53049, 54309, 60609, 62289, 62499, 63759, 67539, 69849, 75099, 76989, 79299, 79509, 84969, 86439, 88749, 88959, 90849, 94419, 98409, 101559, 107859, 109539, 109749, 112899, 117309, 120459, 122349, 124239, 128439, 129909, 131799, 133689, 135999, 137889, 139359, 141249, 143139, 145449, 147339, 147549, 148809, 150699, 152589, 154899, 155109, 158259, 164349, 164559, 167709, 170019, 171489, 173799, 174009, 175899, 179049, 179469, 183459, 185139, 185349, 186609, 190389, 197949, 198369]
set_option maxRecDepth 4096 in
private def listSurvA : List ℕ := [1389, 3699, 9369, 13149, 13359, 15249, 16509, 18399, 18819, 22599, 24489, 25959, 29739, 32049, 35409, 37299, 39189, 43389, 43599, 44859, 48639, 50949, 56199, 56619, 58089, 60399, 65649, 66069, 70059, 71739, 71949, 73209, 75519, 81189, 81399, 82659, 84549, 90639, 92109, 93999, 95889]
set_option maxRecDepth 4096 in
private def listSurvB : List ℕ := [98199, 100089, 100299, 103449, 103869, 105339, 107649, 111009, 113319, 114789, 117099, 118989, 119199, 122769, 126549, 126759, 128649, 132219, 136209, 138099, 141669, 145659, 151119, 156789, 156999, 160149, 160569, 162039, 166239, 166449, 169599, 175689, 177159, 180939, 183249, 188499, 188919, 192699, 192909, 194589, 194799, 196059]

set_option maxRecDepth 4096 in
private lemma col21_ok : checkRows21 orbitTable list21 [
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,0,28),(7,0,43),(14,0,10),(15,0,13),(5,0,19),(6,0,115),(4,0,17),(9,0,28),(10,0,7),(16,0,7),(12,0,121),(8,0,117),(13,0,43),(17,0,14),(18,0,7),(19,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,21,22),(7,56,57),(14,71,80),(15,84,101),(5,18,26),(6,7,10),(4,63,4),(9,72,8),(10,9,19),(16,6,17),(12,4,7),(8,18,20),(13,57,116),(17,44,71),(18,138,150),(19,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,15,17),(7,2,5),(14,9,19),(15,5,28),(5,66,100),(6,109,117),(4,60,2),(9,58,88),(10,84,95),(16,81,93),(12,111,118),(8,103,113),(13,2,62),(17,70,105),(18,1,15),(19,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,13,22),(7,44,60),(14,87,105),(15,72,92),(5,167,140),(6,78,118),(4,38,82),(9,62,1),(10,45,58),(16,35,47),(12,73,117),(8,122,3),(13,3,76),(17,64,106),(18,60,71),(19,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,26,12),(7,46,24),(14,95,6),(15,77,106),(5,62,39),(6,21,124),(4,9,58),(9,18,70),(10,29,50),(16,19,34),(12,12,116),(8,63,168),(13,5,99),(17,142,16),(18,64,79),(19,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,2,41),(7,47,45),(14,106,16),(15,83,119),(5,133,115),(6,136,128),(4,74,36),(9,71,37),(10,14,34),(16,1,21),(12,120,114),(8,1,165),(13,7,118),(17,46,107),(18,67,89),(19,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,16,6),(7,3,48),(14,1,35),(15,116,163),(5,8,43),(6,71,25),(4,3,88),(9,49,44),(10,37,70),(16,16,43),(12,45,169),(8,53,7),(13,67,50),(17,86,166),(18,156,8),(19,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,37,22),(7,56,39),(14,37,80),(15,115,11),(5,123,130),(6,34,148),(4,9,27),(9,47,70),(10,45,82),(16,10,47),(12,161,107),(8,30,152),(13,15,53),(17,90,21),(18,85,122),(19,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,29,34),(7,19,28),(14,82,24),(15,70,139),(5,153,55),(6,125,153),(4,60,5),(9,55,88),(10,59,3),(16,20,67),(12,85,104),(8,64,82),(13,18,82),(17,75,24),(18,35,68),(19,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,4,22),(7,21,49),(14,92,38),(15,74,152),(5,51,125),(6,74,157),(4,26,77),(9,11,60),(10,45,89),(16,3,47),(12,22,102),(8,5,81),(13,19,104),(17,155,114),(18,37,76),(19,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,15,17),(7,2,5),(14,72,19),(15,136,69),(5,47,79),(6,152,162),(4,74,40),(9,68,37),(10,84,42),(16,36,93),(12,92,98),(8,126,137),(13,22,140),(17,51,26),(18,100,151),(19,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,1,6),(7,16,25),(14,62,13),(15,155,88),(5,139,33),(6,27,48),(4,63,33),(9,36,8),(10,37,92),(16,90,43),(12,133,156),(8,133,157),(13,80,30),(17,112,84),(18,3,52),(19,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,23,17),(7,29,18),(14,15,86),(15,98,38),(5,145,73),(6,23,167),(4,0,89),(9,35,28),(10,84,52),(16,25,93),(12,123,96),(8,92,71),(13,27,16),(17,116,115),(18,47,107),(19,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,5,12),(7,22,32),(14,84,50),(15,8,123),(5,166,81),(6,31,56),(4,63,71),(9,93,8),(10,94,64),(16,33,4),(12,126,152),(8,114,147),(13,84,95),(17,1,5),(18,16,69),(19,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,39,6),(7,30,42),(14,23,101),(15,104,53),(5,40,141),(6,137,2),(4,60,67),(9,83,88),(10,75,39),(16,12,77),(12,64,94),(8,35,70),(13,28,39),(17,22,30),(18,51,113),(19,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,36,28),(7,26,15),(14,103,77),(15,20,147),(5,132,49),(6,94,62),(4,3,24),(9,14,44),(10,69,43),(16,98,73),(12,6,150),(8,164,139),(13,90,138),(17,150,6),(18,21,86),(19,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,25,6),(7,30,59),(14,8,101),(15,36,6),(5,99,20),(6,150,69),(4,29,83),(9,27,74),(10,37,21),(16,64,43),(12,57,147),(8,44,131),(13,92,6),(17,128,7),(18,28,101),(19,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,18,41),(7,38,9),(14,58,41),(15,127,103),(5,138,93),(6,89,14),(4,26,80),(9,7,60),(10,14,97),(16,37,21),(12,163,90),(8,129,56),(13,35,123),(17,160,32),(18,63,140),(19,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,4,22),(7,21,49),(14,44,38),(15,35,23),(5,30,110),(6,106,22),(4,38,19),(9,23,1),(10,45,36),(16,54,47),(12,2,86),(8,19,97),(13,38,8),(17,134,35),(18,135,42),(19,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,30,12),(7,35,6),(14,34,27),(15,56,46),(5,122,64),(6,158,85),(4,29,14),(9,86,74),(10,94,88),(16,8,4),(12,47,141),(8,25,119),(13,98,69),(17,17,93),(18,39,118),(19,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,13,22),(7,44,60),(14,100,105),(15,160,166),(5,131,106),(6,155,30),(4,60,72),(9,80,88),(10,45,49),(16,45,47),(12,35,84),(8,162,40),(13,44,56),(17,28,121),(18,80,168),(19,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,33,17),(7,41,13),(14,59,66),(15,76,87),(5,150,112),(6,161,92),(4,29,49),(9,54,74),(10,54,60),(16,52,58),(12,37,136),(8,11,108),(13,101,136),(17,76,12),(18,44,141),(19,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,26,12),(7,46,24),(14,109,6),(15,167,9),(5,24,2),(6,101,35),(4,26,47),(9,40,60),(10,29,33),(16,26,34),(12,143,83),(8,95,37),(13,46,79),(17,108,37),(18,84,4),(19,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,23,17),(7,29,18),(14,78,86),(15,63,79),(5,127,52),(6,59,37),(4,9,31),(9,45,70),(10,84,93),(16,82,93),(12,101,80),(8,112,86),(13,47,96),(17,99,38),(18,147,65),(19,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,7,6),(7,53,52),(14,33,55),(15,25,67),(5,121,119),(6,47,45),(4,0,59),(9,61,28),(10,75,91),(16,55,77),(12,78,77),(8,22,21),(13,48,161),(17,66,39),(18,99,34),(19,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,27,41),(7,47,4),(14,102,16),(15,109,146),(5,142,126),(6,55,104),(4,63,41),(9,34,8),(10,80,5),(16,66,88),(12,79,128),(8,47,90),(13,107,68),(17,117,98),(18,61,169),(19,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,20,34),(7,55,14),(14,40,70),(15,32,78),(5,16,17),(6,164,51),(4,60,39),(9,17,88),(10,59,81),(16,38,67),(12,16,74),(8,134,17),(13,49,13),(17,144,124),(18,103,40),(19,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,18,41),(7,38,9),(14,11,41),(15,93,137),(5,118,67),(6,119,52),(4,38,22),(9,21,1),(10,14,44),(16,94,21),(12,144,72),(8,151,73),(13,51,29),(17,138,125),(18,160,102),(19,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,9,17),(7,41,54),(14,25,66),(15,107,164),(5,87,37),(6,17,57),(4,74,81),(9,31,37),(10,84,22),(16,56,93),(12,24,70),(8,23,69),(13,55,70),(17,120,126),(18,165,114),(19,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,10,34),(7,55,36),(14,22,70),(15,129,33),(5,68,74),(6,6,113),(4,29,51),(9,52,74),(10,24,65),(16,92,28),(12,8,122),(8,140,79),(13,115,153),(17,82,101),(18,72,27),(19,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,26,12),(7,46,24),(14,61,6),(15,128,49),(5,3,155),(6,132,72),(4,38,92),(9,48,1),(10,29,78),(16,83,34),(12,124,62),(8,115,54),(13,61,154),(17,87,130),(18,10,142),(19,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,2,41),(7,47,45),(14,69,16),(15,135,64),(5,78,56),(6,86,77),(4,9,73),(9,4,70),(10,14,71),(16,68,21),(12,67,60),(8,58,52),(13,63,4),(17,165,45),(18,14,149),(19,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,3,17),(7,2,27),(14,67,19),(15,162,96),(5,58,94),(6,68,131),(4,63,43),(9,30,8),(10,54,11),(16,2,58),(12,50,113),(8,2,67),(13,124,91),(17,122,18),(18,94,57),(19,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,35,12),(7,10,37),(14,5,75),(15,90,21),(5,108,151),(6,8,82),(4,60,42),(9,13,88),(10,29,87),(16,74,34),(12,154,58),(8,83,161),(13,66,33),(17,151,47),(18,134,97),(19,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,8,22),(7,7,34),(14,91,60),(15,12,132),(5,97,134),(6,76,143),(4,63,79),(9,89,8),(10,9,79),(16,44,17),(12,40,109),(8,159,57),(13,131,151),(17,13,111),(18,104,74),(19,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,37,22),(7,56,39),(14,110,80),(15,169,124),(5,63,76),(6,144,95),(4,38,61),(9,78,1),(10,45,15),(16,75,47),(12,103,55),(8,84,36),(13,71,110),(17,31,135),(18,29,6),(19,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,38,41),(7,11,17),(14,108,83),(15,27,157),(5,53,107),(6,130,151),(4,3,32),(9,3,44),(10,80,61),(16,11,88),(12,89,105),(8,31,51),(13,134,24),(17,167,113),(18,110,93),(19,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,29,34),(7,19,28),(14,48,24),(15,121,89),(5,101,168),(6,73,99),(4,0,30),(9,85,28),(10,59,35),(16,84,67),(12,26,52),(8,118,148),(13,73,141),(17,19,137),(18,152,132),(19,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,4,22),(7,21,49),(14,54,38),(15,125,100),(5,161,69),(6,18,102),(4,60,10),(9,46,88),(10,45,26),(16,70,47),(12,132,49),(8,61,144),(13,74,158),(17,97,52),(18,154,136),(19,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,1,6),(7,16,25),(14,21,13),(15,47,30),(5,86,147),(6,138,163),(4,3,69),(9,69,44),(10,37,27),(16,53,43),(12,81,97),(8,16,42),(13,139,88),(17,49,27),(18,119,112),(19,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,23,17),(7,29,18),(14,88,86),(15,150,148),(5,96,10),(6,134,107),(4,26,20),(9,66,60),(10,84,83),(16,95,93),(12,69,43),(8,156,128),(13,83,72),(17,57,54),(18,164,161),(19,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,35,12),(7,10,37),(14,68,75),(15,54,62),(5,92,135),(6,44,110),(4,74,85),(9,26,37),(10,29,31),(16,29,34),(12,134,38),(8,101,9),(13,87,108),(17,129,143),(18,53,58),(19,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,18,41),(7,38,9),(14,18,41),(15,15,48),(5,85,28),(6,33,122),(4,60,11),(9,43,88),(10,14,30),(16,5,21),(12,106,33),(8,15,109),(13,93,9),(17,102,146),(18,9,24),(19,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,40,34),(7,31,23),(14,89,2),(15,99,131),(5,105,34),(6,40,19),(4,29,93),(9,12,74),(10,24,46),(16,13,28),(12,110,88),(8,38,13),(13,148,85),(17,152,33),(18,148,162),(19,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,32,28),(7,40,33),(14,30,52),(15,22,61),(5,148,103),(6,145,127),(4,26,90),(9,90,60),(10,0,20),(16,86,7),(12,46,31),(8,123,105),(13,94,31),(17,10,59),(18,13,31),(19,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,4,22),(7,21,49),(14,7,38),(15,91,134),(5,144,50),(6,53,133),(4,74,52),(9,53,37),(10,45,73),(16,22,47),(12,115,29),(8,75,160),(13,97,64),(17,77,148),(18,70,98),(19,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,13,22),(7,44,60),(14,63,105),(15,50,113),(5,77,45),(6,100,141),(4,0,7),(9,20,28),(10,45,77),(16,14,47),(12,148,25),(8,49,91),(13,100,114),(17,140,61),(18,26,54),(19,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,23,17),(7,29,18),(14,42,86),(15,118,19),(5,72,162),(6,5,149),(4,38,66),(9,75,1),(10,84,28),(16,48,93),(12,48,21),(8,4,150),(13,102,150),(17,41,153),(18,88,126),(19,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,39,6),(7,30,42),(14,49,101),(15,122,34),(5,136,65),(6,114,154),(4,9,44),(9,33,70),(10,75,17),(16,31,77),(12,155,19),(8,106,146),(13,103,167),(17,118,65),(18,92,133),(19,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,14,34),(7,31,1),(14,57,2),(15,126,45),(5,32,137),(6,63,159),(4,74,21),(9,82,37),(10,59,6),(16,15,67),(12,95,18),(8,50,143),(13,105,21),(17,23,154),(18,95,139),(19,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,27,41),(7,47,4),(14,64,16),(15,161,94),(5,91,70),(6,168,50),(4,3,75),(9,65,44),(10,80,38),(16,27,88),(12,20,75),(8,96,154),(13,162,126),(17,58,40),(18,5,55),(19,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,18,41),(7,38,9),(14,81,41),(15,145,86),(5,60,6),(6,67,165),(4,74,56),(9,51,37),(10,14,76),(16,59,21),(12,87,15),(8,33,130),(13,109,86),(17,83,68),(18,105,158),(19,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,32,28),(7,40,33),(14,90,52),(15,151,97),(5,129,88),(6,13,169),(4,38,34),(9,6,1),(10,0,67),(16,41,7),(12,27,14),(8,145,127),(13,111,106),(17,161,157),(18,109,163),(19,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,9,17),(7,41,54),(14,99,66),(15,159,112),(5,22,152),(6,126,4),(4,9,12),(9,64,70),(10,84,56),(16,23,93),(12,137,11),(8,77,124),(13,113,129),(17,60,69),(18,111,167),(19,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,10,34),(7,55,36),(14,97,70),(15,18,140),(5,7,11),(6,112,60),(4,63,86),(9,81,8),(10,24,96),(16,57,28),(12,119,68),(8,24,141),(13,169,41),(17,25,42),(18,20,81),(19,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,21,22),(7,56,57),(14,107,80),(15,26,153),(5,82,90),(6,61,65),(4,29,64),(9,42,74),(10,9,85),(16,39,17),(12,63,66),(8,135,138),(13,1,58),(17,103,127),(18,22,90),(19,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,13,22),(7,44,60),(14,14,105),(15,10,144),(5,54,25),(6,129,11),(4,9,46),(9,29,70),(10,45,23),(16,71,47),(12,127,5),(8,68,111),(13,117,20),(17,123,162),(18,121,19),(19,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,26,12),(7,46,24),(14,20,6),(15,17,158),(5,120,102),(6,81,15),(4,74,25),(9,79,37),(10,29,13),(16,49,34),(12,71,3),(8,6,107),(13,119,42),(17,29,73),(18,125,25),(19,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,2,41),(7,47,45),(14,32,16),(15,24,4),(5,15,169),(6,24,20),(4,38,8),(9,39,1),(10,14,2),(16,32,21),(12,9,1),(8,110,104),(13,121,60),(17,109,163),(18,128,33),(19,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,3,17),(7,2,27),(14,29,19),(15,52,39),(5,1,29),(6,12,80),(4,3,78),(9,63,44),(10,54,47),(16,69,58),(12,160,59),(8,59,121),(13,10,144),(17,63,131),(18,36,116),(19,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,16,6),(7,3,48),(14,39,35),(15,60,55),(5,71,104),(6,123,87),(4,63,53),(9,19,8),(10,37,32),(16,46,43),(12,99,56),(8,167,116),(13,11,163),(17,141,48),(18,41,123),(19,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,11,41),(7,11,58),(14,85,83),(15,149,143),(5,117,164),(6,64,26),(4,60,50),(9,92,88),(10,14,10),(16,24,21),(12,39,168),(8,80,46),(13,125,112),(17,3,78),(18,73,159),(19,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,7,6),(7,53,52),(14,56,55),(15,44,43),(5,44,41),(6,29,28),(4,38,37),(9,2,1),(10,75,74),(16,78,77),(12,167,166),(8,94,93),(13,128,127),(17,168,79),(18,137,49),(19,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,20,34),(7,55,14),(14,65,70),(15,51,58),(5,114,116),(6,140,32),(4,9,15),(9,59,70),(10,59,62),(16,61,67),(12,108,165),(8,39,89),(13,130,146),(17,67,169),(18,144,56),(19,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,37,22),(7,56,39),(14,76,80),(15,59,73),(5,5,12),(6,90,36),(4,74,1),(9,16,37),(10,45,51),(16,42,47),(12,51,164),(8,149,88),(13,132,165),(17,145,80),(18,146,62),(19,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,38,41),(7,11,17),(14,74,83),(15,85,105),(5,163,46),(6,79,98),(4,29,68),(9,38,74),(10,80,90),(16,76,88),(12,32,53),(8,85,100),(13,17,81),(17,110,50),(18,50,153),(19,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,29,34),(7,19,28),(14,12,24),(15,7,31),(5,38,113),(6,16,39),(4,26,65),(9,25,60),(10,59,72),(16,50,67),(12,139,162),(8,8,28),(13,135,25),(17,132,81),(18,91,17),(19,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,0,28),(7,0,43),(14,98,10),(15,80,110),(5,36,57),(6,97,43),(4,74,28),(9,77,37),(10,0,18),(16,89,7),(12,41,157),(8,132,78),(13,137,59),(17,34,2),(18,155,82),(19,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,31,22),(7,21,8),(14,3,38),(15,117,168),(5,156,61),(6,139,105),(4,63,57),(9,15,8),(10,9,40),(16,85,17),(12,76,44),(8,120,87),(13,26,14),(17,147,139),(18,66,11),(19,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,23,17),(7,29,18),(14,51,86),(15,41,95),(5,31,128),(6,84,54),(4,60,54),(9,91,88),(10,84,16),(16,62,93),(12,10,153),(8,41,14),(13,142,133),(17,8,4),(18,108,45),(19,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,35,12),(7,10,37),(14,31,75),(15,111,2),(5,27,80),(6,160,58),(4,9,18),(9,57,70),(10,29,68),(16,97,34),(12,82,151),(8,163,66),(13,143,164),(17,72,88),(18,166,117),(19,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,36,28),(7,26,15),(14,28,77),(15,133,37),(5,14,109),(6,147,116),(4,63,91),(9,76,8),(10,69,8),(16,30,73),(12,65,36),(8,102,76),(13,32,77),(17,36,55),(18,75,30),(19,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,24,28),(7,12,20),(14,47,96),(15,120,29),(5,159,48),(6,49,66),(4,38,76),(9,67,1),(10,0,48),(16,63,7),(12,129,149),(8,43,62),(13,145,37),(17,53,89),(18,2,131),(19,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,25,6),(7,30,59),(14,46,101),(15,142,68),(5,149,83),(6,38,120),(4,3,48),(9,87,44),(10,37,86),(16,96,43),(12,112,34),(8,158,74),(13,34,120),(17,15,56),(18,83,43),(19,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,18,41),(7,38,9),(14,93,41),(15,75,156),(5,21,143),(6,142,70),(4,0,45),(9,73,28),(10,14,66),(16,72,21),(12,54,146),(8,72,169),(13,147,65),(17,43,91),(18,124,77),(19,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,32,28),(7,40,33),(14,104,52),(15,81,1),(5,98,42),(6,91,75),(4,60,23),(9,32,88),(10,0,55),(16,51,7),(12,158,145),(8,10,166),(13,149,89),(17,119,9),(18,127,87),(19,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,4,22),(7,21,49),(14,79,38),(15,141,82),(5,95,160),(6,166,83),(4,9,87),(9,84,70),(10,45,4),(16,91,47),(12,61,142),(8,136,48),(13,152,122),(17,20,92),(18,18,157),(19,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,30,12),(7,35,6),(14,73,27),(15,165,102),(5,4,124),(6,42,135),(4,3,84),(9,56,44),(10,94,57),(16,40,4),(12,100,28),(8,142,65),(13,40,12),(17,74,149),(18,96,59),(19,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,13,22),(7,44,60),(14,26,105),(15,108,57),(5,13,157),(6,41,88),(4,26,35),(9,50,60),(10,45,12),(16,79,47),(12,91,138),(8,98,155),(13,155,168),(17,85,11),(18,143,115),(19,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,33,17),(7,41,13),(14,94,66),(15,16,138),(5,35,165),(6,46,146),(4,3,16),(9,24,44),(10,54,25),(16,87,58),(12,93,23),(8,125,55),(13,45,75),(17,133,62),(18,106,78),(19,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,26,12),(7,46,24),(14,36,6),(15,114,71),(5,89,59),(6,156,93),(4,0,13),(9,5,28),(10,29,1),(16,65,34),(12,30,135),(8,45,153),(13,156,23),(17,164,94),(18,145,120),(19,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,23,17),(7,29,18),(14,4,86),(15,3,130),(5,9,111),(6,111,96),(4,74,6),(9,10,37),(10,84,63),(16,18,93),(12,159,131),(8,60,32),(13,157,36),(17,156,95),(18,32,12),(19,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,14,34),(7,31,1),(14,17,2),(15,14,154),(5,146,84),(6,9,103),(4,9,55),(9,22,70),(10,59,41),(16,80,67),(12,42,130),(8,99,26),(13,159,78),(17,136,96),(18,38,23),(19,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,32,28),(7,40,33),(14,53,52),(15,42,40),(5,75,23),(6,121,108),(4,74,70),(9,41,37),(10,0,98),(16,9,7),(12,140,125),(8,27,12),(13,166,160),(17,104,100),(18,48,46),(19,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,19,17),(7,51,50),(14,45,43),(15,66,65),(5,158,154),(6,3,1),(4,63,62),(9,9,8),(10,54,53),(16,60,58),(12,17,13),(8,34,29),(13,54,52),(17,159,158),(18,130,129),(19,0,85),(0,0,0)]
] = true := by decide +kernel

private lemma column21 : ∀ r ∈ list21,
    (Nat.digits 2 ((2 ^ (3240 * r + 2801)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 :=
  checkRows21_sound orbitTable_ok col21_ok

set_option maxRecDepth 4096 in
private lemma route21 (q : ℕ) (hq : q % 9450 ∈ ([1389, 3699, 3909, 5589, 5799, 7059, 8949, 9369] : List ℕ)) :
    q % 198450 ∈ list21 ∨ q % 198450 ∈ listSurvA ∨ q % 198450 ∈ listSurvB := by
  have hfin : ∀ r0 ∈ ([1389, 3699, 3909, 5589, 5799, 7059, 8949, 9369] : List ℕ), ∀ j : Fin 21,
      r0 + 9450 * j.val ∈ list21 ∨ r0 + 9450 * j.val ∈ listSurvA ∨ r0 + 9450 * j.val ∈ listSurvB := by decide +kernel
  have h := hfin (q % 9450) hq ⟨(q / 9450) % 21, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 9450 + 9450 * (q / 9450 % 21) = q % 198450 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ q : ℕ, q % 198450 ∈ ([1389, 3699, 9369, 13149, 13359, 15249, 16509, 18399, 18819, 22599, 24489, 25959, 29739, 32049, 35409, 37299, 39189, 43389, 43599, 44859, 48639, 50949, 56199, 56619, 58089, 60399, 65649, 66069, 70059, 71739, 71949, 73209, 75519, 81189, 81399, 82659, 84549, 90639, 92109, 93999, 95889] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2801)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2801)).choose k) = true

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ q : ℕ, q % 198450 ∈ ([98199, 100089, 100299, 103449, 103869, 105339, 107649, 111009, 113319, 114789, 117099, 118989, 119199, 122769, 126549, 126759, 128649, 132219, 136209, 138099, 141669, 145659, 151119, 156789, 156999, 160149, 160569, 162039, 166239, 166449, 169599, 175689, 177159, 180939, 183249, 188499, 188919, 192699, 192909, 194589, 194799, 196059] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2801)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2801)).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro hA hB q _ hq
  have hq' : q % 9450 ∈ ([1389, 3699, 3909, 5589, 5799, 7059, 8949, 9369] : List ℕ) := hq
  have bound : 21 ≤ 2 ^ (3240 * q + 2801) :=
    le_trans (by decide : 21 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route21 q hq' with h | h | h
  · exact witness _ 21 (by decide) (by omega) (lift21 q (column21 _ h))
  · exact hA q h
  · exact hB q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
