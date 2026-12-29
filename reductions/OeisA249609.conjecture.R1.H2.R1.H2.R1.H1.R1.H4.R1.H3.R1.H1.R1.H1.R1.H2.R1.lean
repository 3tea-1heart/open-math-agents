import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
import Mathlib.Tactic

/- Column-21 shared-orbit binary long-division proof and column-22/23 reduction
   for OeisA249609 progression 3240*q + 2801 on 3 classes mod 9450.
   Unconditionally proves 32/63 mod-198450 lifts via column 21 inline, and reduces the rest to
   H1 (176 finite column-22 checks), H2 (93 finite column-23 checks), and H3 (72 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1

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
private def orb2 : Orbit := (3564636075, 495906178, [
  (2351,2287811819,0), (2520,2532841078,1), (4871,3306279269,1), (5040,1005139903,1), (7391,760110644,0), (7560,3042074803,0), 
  (9911,1778578094,0), (10080,1514373628,0), (12431,2797045544,0), (12600,3551308528,0), (14951,250876919,0), (15120,2023607353,1), 
  (17471,1269344369,1), (17640,495906178,0)
])
private lemma orb2_ok : OrbitValid orb2 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (19249034805, 14633442169, [
  (22680,6383855824,0), (45360,17383304284,0), (68040,9133717939,0), (90720,884131594,1), (113400,11883580054,1), (136080,3633993709,0), 
  (148511,15465191642,0), (158760,14633442169,0)
])
private lemma orb3_ok : OrbitValid orb3 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (26723773125, 16572466997, [
  (1361891,5017754281,1), (1872191,22070066656,0), (4933991,17488848406,0), (6464891,15198239281,1), (6975191,5526778531,0), (9526691,10617021031,1), 
  (11567891,25378724281,1), (12078191,15707263531,1), (12588491,6035802781,0), (14119391,3745193656,1), (14629691,20797506031,0), (15139991,11126045281,1), 
  (16670891,8835436156,1), (17181191,25887748531,1), (17860500,7664542622,0), (19222391,13925678656,0), (19732691,4254217906,1), (20242991,21306530281,1), 
  (22794491,26396772781,1), (26876891,2472633031,0), (27387191,19524945406,0), (29428391,7562875531,0), (32490191,2981657281,0), (35551991,25124212156,1), 
  (35721000,25480391372,0), (37082891,22833603031,0), (38103491,3490681531,1), (40144691,18252384781,0), (43206491,13671166531,1), (44737391,11380557406,0), 
  (45247691,1709096656,1), (45757991,18761409031,0), (47799191,6799339156,1), (53412491,7308363406,0), (53581500,16572466997,0)
])
private lemma orb4_ok : OrbitValid orb4 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (32662389375, 31065099122, [
  (56700,18311213747,1), (57791,3888074656,0), (170100,25465832372,0), (171191,23796578656,0), (283500,32620450997,0), (340200,19866565622,1), 
  (341291,20996945281,1), (511391,18197311906,0), (624791,5443426531,1), (737100,28576536122,1), (738191,25351930531,0), (794891,2643793156,1), 
  (850500,3068765372,0), (1020600,30131887997,0), (1021691,9798411781,0), (1190700,24532621247,1), (1191791,6998778406,0), (1645391,21308015656,0), 
  (1701000,7734820997,0), (1757700,27643324997,0), (1871100,2135554247,0), (1928891,5754496906,1), (2042291,25663000906,1), (2212391,22863367531,1), 
  (2268000,10845524747,0), (2325791,10109482156,1), (2439191,30017986156,1), (2495891,7309848781,0), (2551500,12400876622,1), (2721600,6801609872,0), 
  (2722691,14464467406,1), (2835000,13956228497,1), (2891700,1202343122,0), (2892791,11664834031,1), (3005100,8356961747,0), (3062891,8865200656,1), 
  (3118500,15511580372,0), (3288600,9912313622,0), (3289691,16019819281,1), (3458700,4313046872,0), (3573191,466300531,0), (3629891,10420552531,1), 
  (3685500,18622284122,0), (3743291,30329056531,0), (4252500,21732987872,1), (4309200,8979102497,1), (4310291,31884408406,0), (4422600,16133721122,1), 
  (4423691,19130523031,1), (4592700,10534454372,0), (4706100,17689072997,0), (4763891,13531256281,0), (4990691,20685874906,0), (5159700,13645158122,0), 
  (5160791,17886241531,1), (5273100,20799776747,0), (5443200,15200509997,1), (5444291,2332722781,1), (5556600,22355128622,1), (5614391,32195478781,1), 
  (5727791,19441593406,0), (5840100,23910480497,1), (5841191,6687708031,1), (5953500,31065099122,1)
])
private lemma orb5_ok : OrbitValid orb5 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (97987168125, 62478063808, [
  (1091,77275685609,0), (170100,2752551808,1), (510300,79275864058,0), (511391,85674585734,1), (850500,57812008183,1), (851591,25949073734,0), 
  (1360800,74609808433,0), (1531991,4485217859,1), (2382491,51145774109,1), (2552591,21283018109,0), (2721600,86741553058,0), (3061800,65277697183,1), 
  (3232991,97806330359,1), (3402000,43813841308,1), (3403091,67943574359,1), (3572100,82075497433,1), (3913391,76342474484,0), (4083491,46479718484,1), 
  (4933991,93140274734,1), (5103000,34481730058,1), (5613300,51279530308,1), (5784491,41813662859,0), (6123600,68077330558,1), (6463800,46613474683,1), 
  (6464891,20349806984,0), (7314300,41947419058,1), (7485491,37147607234,1), (7655591,7284851234,0), (7824600,58745219308,1), (8164800,37281363433,0), 
  (8506091,53945407484,0), (8675100,54079163683,1), (9016391,62344307609,0), (9865800,27949252183,0), (9866891,11017695734,0), (10036991,79142107859,0), 
  (10206000,6485396308,0), (10207091,49279351859,1), (10887491,27815495984,0), (11056500,1819340683,1), (11057591,95939908109,1), (11226600,40080996808,0), 
  (12418391,53012196359,1), (12588491,23149440359,0), (12757500,90474397558,0), (12927600,30748885558,0), (13267800,9285029683,0), (13268891,1685584484,0), 
  (13609091,39947240609,1), (14119391,48346140734,0), (14458500,81142286308,0), (14969891,95006696984,0), (15139991,65143940984,1), (15309000,76476230683,1), 
  (15310091,35281184984,1), (15479100,16750718683,0), (15819300,93274030933,1), (16329600,12084663058,0), (16669800,88607975308,1), (16670891,90340641359,1), 
  (16840991,60477885359,0), (17010000,67144119433,1), (17520300,83941919683,1), (17860500,62478063808,0)
])
private lemma orb6_ok : OrbitValid orb6 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (115803016875, 41375201507, [
  (341291,49930788136,1), (510300,1671310007,0), (851591,30078842386,0), (1361891,10226896636,1), (1530900,38066543882,0), (2551500,74461777757,1), 
  (2892791,66474076261,1), (3061800,34757886257,1), (3403091,46622130511,1), (3913391,26770184761,0), (4082400,71153120132,1), (5444291,83017364386,0), 
  (5613300,67844462507,1), (5954591,63165418636,0), (6464891,43313472886,0), (6633900,104239696382,0), (7654500,24831913382,1), (7995791,99560652511,1), 
  (8164800,100931038757,0), (8506091,79708706761,0), (9185400,21523255757,1), (10206000,57918489632,1), (10547291,300923761,0), (10716300,18214598132,1), 
  (11057591,96251994886,1), (11567891,76400049136,1), (11736900,54609832007,0), (12757500,91005065882,1), (13098791,16844211886,0), (13267800,51301174382,0), 
  (13609091,112795283011,0), (14119391,92943337261,1), (14288400,87696408257,1), (15309000,8288625257,1), (15650291,33387500011,0), (15819300,84387750632,1), 
  (16160591,13535554261,0), (16670891,109486625386,1), (16839900,4979967632,0), (17860500,41375201507,0)
])
private lemma orb7_ok : OrbitValid orb7 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (115803016875, 90623748599, [
  (171191,107879500102,1), (340200,114887237849,0), (341291,56043863977,0), (511391,4208227852,1), (1020600,47611199474,0), (1361891,92439097852,0), 
  (1701000,96138177974,0), (1871100,108269922599,1), (1872191,52735206352,1), (2041200,4598650349,0), (2551500,40993884224,1), (2722691,25163059477,0), 
  (2891700,65257373474,0), (2892791,89130440227,1), (3913391,9722657227,0), (4592700,70771802849,0), (4593791,33986146477,0), (5103000,107167036724,0), 
  (5443200,15627509099,1), (5444291,6413999602,1), (6123600,64154487599,1), (6294791,94644869602,1), (6464891,42809233477,1), (6974100,9010193849,1), 
  (6975191,3105341977,0), (7144200,21141938474,0), (7145291,67072722727,1), (7654500,57537172349,0), (7824600,69668916974,0), (7825691,91336211977,0), 
  (7995791,39500575852,1), (8505000,2392878599,0), (8675100,14524623224,0), (8846291,11928428977,1), (9355500,63051601724,1), (9526691,36191918227,0), 
  (9695700,87315090974,0), (9866891,48323662852,0), (10376100,20039052599,0), (10377191,8619771352,1), (11226600,80697775724,0), (11397791,45015005227,1), 
  (11567891,108982385977,1), (12077100,25553481974,1), (12928691,41706347602,0), (13097700,98343949724,0), (13098791,105673728352,0), (13268891,53838092227,0), 
  (13778100,31067911349,0), (14119391,26265945352,0), (14458500,79594889849,1), (14629691,102365070727,0), (14969891,114496815352,1), (15309000,24450596099,1), 
  (15479100,36582340724,0), (15649200,48714085349,0), (15650291,22957287727,0), (15820391,86924668477,0), (16159500,85109319224,1), (16329600,97241063849,1), 
  (17181191,19648630102,0), (17350200,54228514724,1), (17351291,83616010852,1), (17860500,90623748599,1)
])
private lemma orb8_ok : OrbitValid orb8 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (293961504375, 56793828401, [
  (1530900,73591628651,0), (4082400,3600794276,0), (4592700,107187229151,0), (5103000,210773664026,1), (7654500,140782829651,1), (9185400,157580629901,1), 
  (11736900,87589795526,0), (12247200,191176230401,0), (12757500,801160901,1), (14119391,275910335023,1), (17350200,51194561651,1), (19901700,275165231651,1), 
  (20412000,84790162151,0), (22453200,205174397276,1), (22963500,14799327776,0), (24494400,31597128026,0), (25004700,135183562901,1), (27045900,255567798026,0), 
  (27556200,65192728526,1), (30107700,289163398526,1), (30618000,98788329026,1), (31979891,177923166898,1), (32148900,115586129276,1), (33169500,28797494651,1), 
  (34700400,45595294901,1), (35210700,149181729776,0), (37762200,79190895401,1), (38272500,182777330276,1), (40313700,9200061026,1), (47457900,283564131776,1), 
  (48478500,196775497151,1), (49840391,79935998773,1), (50009400,213573297401,1), (50519700,23198227901,1), (53581500,56793828401,1)
])
private lemma orb9_ok : OrbitValid orb9 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (881884513125, 620573534446, [
  (4933991,452091170558,1), (9526691,603271372808,1), (12588491,116135165558,0), (14119391,754451575058,0), (22963500,368606530696,0), (24835691,813243875933,0), 
  (27897491,326107668683,0), (32490191,477287870933,0), (35551991,872036176808,1), (37082891,628468073183,0), (40144691,141331865933,1), (44737391,292512068183,1), 
  (45927000,116639526946,0), (50860991,200124166808,1), (52391891,838440576308,1), (55453691,351304369058,0), (68890500,746557036321,1), (70762691,561276872183,1), 
  (91854000,494590032571,0), (93726191,435293370308,0), (98318891,586473572558,1), (101380691,99337365308,0), (104442491,494085671183,0), (105973391,250517567558,0), 
  (109035191,645265873433,0), (114817500,242623028821,1), (119751491,704058174308,1), (124344191,855238376558,0), (127405991,368102169308,1), (128936891,124534065683,1), 
  (136591391,670462573808,0), (137781000,872540538196,1), (142714991,578074672433,0), (144245891,334506568808,1), (147307691,729254874683,0), (150369491,242118667433,1), 
  (151900391,880435076933,0), (154962191,393298869683,1), (160744500,620573534446,0)
])
private lemma orb10_ok : OrbitValid orb10 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1273833185625, 1062535813954, [
  (1361891,514581322517,1), (1530900,1171721515579,0), (2041200,1208116749454,0), (2551500,1244511983329,0), (3913391,1242486000017,1), (4082400,79864499329,0), 
  (4592700,116259733204,1), (5103000,152654967079,0), (6464891,696557491892,1), (6633900,261840668704,1), (7144200,298235902579,1), (7654500,334631136454,1), 
  (9016391,150628983767,1), (9185400,443816838079,0), (9695700,480212071954,0), (10206000,516607305829,1), (11567891,878533661267,0), (11736900,625793007454,0), 
  (12247200,662188241329,0), (14119391,332605153142,0), (14288400,807769176829,1), (14798700,844164410704,1), (15309000,880559644579,0), (16670891,1060509830642,0), 
  (16839900,989745346204,0), (17350200,1026140580079,0), (17860500,1062535813954,1)
])
private lemma orb11_ok : OrbitValid orb11 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1273833185625, 13521634138, [
  (510300,86312101888,1), (680400,110575591138,0), (851591,52225570949,0), (1361891,88620804824,0), (1530900,231893037388,0), (1701000,256156526638,1), 
  (1702091,112884294074,1), (2042291,137147783324,0), (2211300,328946994388,0), (2381400,353210483638,1), (2552591,173543017199,1), (2892791,197806506449,1), 
  (3061800,450264440638,0), (3062891,209938251074,0), (3231900,474527929888,0), (3913391,270596974199,1), (4082400,595845376138,0), (4593791,319123952699,0), 
  (4762800,692899333138,0), (4763891,331255697324,1), (4932900,717162822388,0), (5103000,741426311638,0), (5444291,379782675824,1), (5613300,814216779388,0), 
  (5614391,391914420449,0), (5954591,416177909699,0), (6633900,959797714888,1), (6804000,984061204138,1), (6805091,476836632824,0), (7145291,501100122074,0), 
  (7315391,513231866699,1), (7654500,1105378650388,0), (7995791,561758845199,0), (8506091,598154079074,1), (9016391,634549312949,1), (9185400,49916868013,0), 
  (9356591,658812802199,0), (9865800,146970825013,1), (10206000,195497803513,1), (10207091,719471525324,1), (10547291,743735014574,1), (10716300,268288271263,1), 
  (11056500,316815249763,1), (11057591,780130248449,0), (11736900,413869206763,0), (12248291,865052460824,0), (12417300,510923163763,0), (12758591,901447694699,1), 
  (13267800,632240610013,0), (13608000,680767588513,1), (13609091,962106417824,0), (14119391,998501651699,1), (14969891,1059160374824,1), (15138900,899138991763,0), 
  (15309000,923402481013,1), (15650291,1107687353324,0), (15989400,1020456438013,0), (16159500,1044719927263,0), (16160591,1144082587199,1), (16670891,1180477821074,0), 
  (16839900,1141773884263,0), (17351291,1229004799574,1), (17520300,1238827841263,1), (17860500,13521634138,1)
])
private lemma orb12_ok : OrbitValid orb12 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (3821499556875, 1831261829723, [
  (1530900,3687418757348,0), (2892791,3310443309154,0), (3913391,1381495913779,0), (4082400,1685680894223,0), (5613300,3541837821848,1), (5954591,1345100679904,1), 
  (7995791,1308705446029,0), (9185400,1503704724848,0), (10547291,2218586292904,0), (10716300,3359861652473,1), (11057591,3164862373654,0), (11567891,289638897529,0), 
  (11736900,3323466418598,0), (13609091,253243663654,0), (14119391,1199519744404,0), (14288400,1321728555473,1), (15309000,1285333321598,0), (16160591,1163124510529,1), 
  (16670891,2109400591279,1), (16839900,3141490249223,1), (18201791,1126729276654,1), (18370800,1176147619973,1), (18712091,2073005357404,1), (20412000,1103357152223,1), 
  (20922300,2995909313723,0), (21773891,107662728154,1), (21942900,2959514079848,1), (23304791,2946490970404,1), (24325391,1017543575029,1), (24494400,957776216723,0), 
  (25515000,921380982848,0), (26025300,2813933144348,0), (26366591,981148341154,1), (28066500,2741142676598,0), (28576800,812195281223,1), (29428391,2837305268779,1), 
  (30618000,739404813473,1), (30959291,1854633954154,1), (31469591,2800910034904,0), (33169500,2559166507223,1), (33510791,2764514801029,1), (33679800,630219111848,1), 
  (34021091,3710790881779,0), (34531391,835567405654,1), (34700400,593823877973,0), (36231300,2449980805598,0), (36572591,799172171779,0), (37082891,1745448252529,0), 
  (37251900,2413585571723,1), (38272500,2377190337848,1), (38613791,762776937904,1), (39124091,1709053018654,1), (39803400,411847708598,1), (41675591,2618933865529,0), 
  (43885800,266266773098,0), (45927000,193476305348,1), (46268291,3492419478529,1), (47457900,2049633232973,1), (48819791,580800768529,0), (48988800,84290603723,0), 
  (49330091,1527076849279,0), (51030000,11500135973,0), (52391891,3383233776904,0), (53581500,1831261829723,1)
])
private lemma orb13_ok : OrbitValid orb13 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (11464498670625, 854503842919, [
  (341291,4567802918087,1), (4592700,1182060947794,1), (7654500,5221931907919,1), (9526691,4895360022962,0), (13778100,1837175157544,1), (14119391,10791387910712,1), 
  (19901700,9916917077794,0), (21432600,6204603222544,1), (23304791,11118945015587,1), (29087100,10572031287544,1), (30618000,6859717432294,1), (32490191,11446502120462,1), 
  (36741600,3474960681919,1), (42865200,90203931544,1), (44396100,7842388746919,0), (45927000,4130074891669,0), (46268291,6205588442462,0), (50519700,4457631996544,1), 
  (55453691,6533145547337,0), (59705100,5112746206294,1), (60046391,964674764462,0), (65828700,1727989455919,1), (69231791,1292231869337,1), (78417191,1619788974212,0), 
  (82668600,6750531730669,1), (83009891,7515816861962,1), (88792200,3365774980294,0), (90323100,11117959795669,1), (91854000,7405645940419,0), (92195291,7843373966837,0), 
  (96446700,7733203045294,1), (97977600,4020889190044,1), (99508500,308575334794,1), (101380691,8170931071712,1), (105632100,8388317255044,0), (105973391,2602460288837,0), 
  (114817500,9043431464794,0), (115158791,2930017393712,0), (119410200,9370988569669,1), (120941100,5658674714419,0), (124344191,3257574498587,0), (128936891,9153602386337,1), 
  (130126500,6313788924169,0), (134719200,6641346029044,0), (137781000,10681216989169,0), (138122291,9481159491212,1), (142373700,11008774094044,0), (147307691,9808716596087,1), 
  (151559100,199389633169,1), (151900391,4240245813212,1), (153090000,7951574448544,0), (160744500,854503842919,1)
])
private lemma orb14_ok : OrbitValid orb14 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (11464498670625, 3725434561007, [
  (4933991,6071541054886,0), (6464891,9237926402011,0), (10716300,2196834738257,1), (14119391,2140855796386,1), (15309000,9730648150382,0), (18370800,10931690868257,1), 
  (18712091,175513167136,0), (21432600,668234915507,0), (21773891,6508283861386,1), (22963500,7001005609757,1), (27897491,7709326579261,1), (34021091,8910369297136,1), 
  (35551991,612255973636,0), (41334300,2742763246382,0), (43206491,4979684038636,1), (44396100,3943805964257,1), (44737391,8146069385761,0), (45927000,10276576658507,1), 
  (48988800,13120705757,1), (50860991,9347112103636,0), (56984591,10548154821511,0), (58515491,2250041498011,0), (59705100,9949019553632,1), (60046391,5416426845136,1), 
  (64639091,3451084215886,1), (67359600,7219377013007,0), (68890500,2087649036632,0), (73824491,10984897628011,1), (76545000,10822505166632,0), (79948091,721441675261,0), 
  (82668600,1760091931757,1), (84199500,8092862626007,0), (87261300,9293905343882,0), (90323100,10494948061757,0), (94915800,6564262803257,1), (96787991,1158184481761,0), 
  (102570300,3834620262632,0), (102911591,2359227199636,1), (104442491,5525612546761,0), (105632100,5035662980507,1), (105973391,8691997893886,1), (110224800,1104977722007,1), 
  (110566091,6726655264636,0), (112096991,9893040611761,1), (113286600,2306020439882,1), (113627891,1594927288261,1), (119751491,2795970006136,0), (125533800,7110191311382,0), 
  (128595600,8311234029257,0), (128936891,10329783418261,1), (130126500,3179506052882,0), (133188300,4380548770757,1), (133529591,8364440789011,1), (135060491,66327465511,1), 
  (137781000,449863512257,1), (140842800,1650906230132,1), (144245891,7600140877636,0), (145435500,9184719642257,1), (148838591,5634798248386,1), (151559100,122306407382,0), 
  (151900391,503070272011,0), (156151800,7656119819507,1), (156493091,10002226313386,1), (160744500,3725434561007,0)
])
private lemma orb15_ok : OrbitValid orb15 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (11464498670625, 7607592840824, [
  (1530900,10992349591199,0), (4592700,6297364421324,1), (7654500,1602379251449,0), (9185400,4987136001824,0), (14119391,2038717685902,1), (22963500,1056450743324,1), 
  (24494400,4441207493699,0), (27556200,11210720994449,0), (32148900,9900492574949,1), (35210700,5205507405074,1), (37082891,10227645307777,0), (38272500,510522235199,0), 
  (50519700,4659578896949,1), (60046391,6952074259027,0), (68890500,10883163889574,0), (70421400,2803421969324,1), (73483200,9572935470074,0), (78075900,8262707050574,0), 
  (83009891,3676503210277,0), (88792200,9027006961949,1), (91854000,4332021792074,0), (93384900,7716778542449,1), (101039400,1711564953074,0), (105973391,400932161527,1), 
  (111755700,2475864864449,0), (114817500,9245378365199,1), (119410200,7935149945699,1), (122472000,3240164775824,1), (124002900,6624921526199,0), (127064700,1929936356324,0), 
  (128936891,8589859783402,0), (134719200,7389221437574,0), (139311900,6078993018074,0), (142373700,1384007848199,0), (145435500,8153521348949,1), (150028200,6843292929449,1), 
  (151900391,5314288734652,1), (153090000,2148307759574,0), (160744500,7607592840824,0)
])
private lemma orb16_ok : OrbitValid orb16 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (64965492466875, 23290376924783, [
  (6123600,2872650720908,0), (7144200,53607606742658,0), (7995791,28051392373534,1), (10206000,10915997407283,1), (12247200,47420416983908,0), (14119391,50325275505034,0), 
  (18201791,21864202614784,0), (23304791,18770607735409,1), (26535600,43089384152783,0), (28407791,15677012856034,0), (29428391,41044490866909,1), (30618000,51132730839158,1), 
  (31638600,36902194394033,1), (32490191,52181432432659,0), (34531391,37950895987534,1), (36741600,30715004635283,0), (37762200,16484468190158,0), (38613791,9489823097284,0), 
  (39634391,34857301108159,1), (40824000,38758351321658,1), (42696191,45994242673909,0), (42865200,10297278431408,0), (44737391,31763706228784,1), (45927000,32571161562908,1), 
  (46947600,18340625117783,0), (47799191,42900647794534,1), (48819791,3302633338534,0), (52050600,12153435359033,1), (53071200,62888391380783,1), (53922791,209038459159,1), 
  (57153600,5966245600283,1), (58005191,36713458035784,0), (58174200,56701201622033,1), (60046391,22482921590659,1), (61236000,14009592286658,1), (62256600,64744548308408,0), 
  (63108191,33619863156409,1), (65149391,19389326711284,1), (66339000,7822402527908,0), (67359600,58557358549658,1), (69231791,55893746287909,1), (72462600,52370168790908,0), 
  (73314191,27432673397659,0), (78417191,24339078518284,0), (79437791,49706556529159,1), (81648000,54226325718533,0), (82668600,39995789273408,0), (83689200,25765252828283,1), 
  (84540791,46612961649784,0), (88623191,18151888759534,0), (88792200,19578063069533,1), (89643791,43519366770409,0), (91854000,41851946201033,0), (93726191,15058293880159,0), 
  (95767391,827757435034,0), (96957000,35664756442283,1), (97977600,21434219997158,0), (98998200,7203683552033,1), (100870391,62699655022534,1), (103932191,8871104121409,1), 
  (104101200,1016493793283,1), (104952791,34238582132284,0), (105973391,59606060143159,0), (107163000,23290376924783,0)
])
private lemma orb17_ok : OrbitValid orb17 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (194896477400625, 193912939198892, [
  (4933991,16861786430491,0), (14119391,178347439133866,0), (15309000,147509016008267,0), (18370800,60269640409892,0), (21432600,167926742212142,0), (35551991,165354340640491,1), 
  (44737391,131943515943241,1), (45927000,54701169627017,0), (48988800,162358271429267,0), (50860991,44704140344866,1), (56984591,152361242147116,1), (60046391,11293315647616,1), 
  (67359600,28714972640267,1), (76545000,156789800646392,1), (82668600,177207526850267,0), (94915800,23146501857392,0), (96787991,72546494259241,0), (102911591,180203596061491,0), 
  (105973391,39135669561991,1), (110224800,171639056067392,1), (112096991,146792771364241,1), (113286600,84399680469017,0), (125533800,125235132876767,0), (128595600,37995757278392,0), 
  (133529591,133799672870866,1), (137781000,166070585284517,0), (140842800,78831209686142,1), (148838591,13149472575241,1), (151900391,66978023476366,0), (156151800,32427286495517,0), 
  (167209391,141224300581366,0), (171460800,180919840705517,1), (179456591,161642026785241,0), (182518391,20574100285741,1), (183708000,26858815712642,0), (188641991,128231202087991,1), 
  (194765591,40991826489616,1), (202078800,88111994324267,1), (203950991,7581001792366,0), (205140600,872618725892,1), (219259991,81827278897366,1), (220449600,149365172935892,0), 
  (225383591,189484380699616,0), (229635000,82543523541392,0), (234568991,156073556002366,0), (240692591,68834180403991,1), (244944000,36139600350767,0), (248005800,143796702153017,0), 
  (251067600,56557326554642,1), (263314800,97392778962392,0), (265186991,109669632811741,1), (266376600,10153403364017,0), (271310591,22430257213366,1), (274372391,76258808114491,0), 
  (280495991,183915909916741,0), (289681391,150505085219491,1), (290871000,91824308179517,1), (293932800,4584932581142,1), (295804991,63265709621116,0), (304990391,29854884923866,1), 
  (306180000,45420384988892,0), (312303600,65838111192767,0), (317237591,50272611127741,0), (321489000,193912939198892,0)
])
private lemma orb18_ok : OrbitValid orb18 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (194896477400625, 1, [
  (4933991,91574413832948,0), (14119391,102711355398698,1), (29428391,56307432208073,1), (32490191,124985238530198,0), (35551991,193663044852323,1), (60046391,158396063227448,1), 
  (63108191,32177392148948,0), (81478991,54451275280448,0), (90664391,65588216846198,0), (96787991,8047352089823,1), (109035191,87862099977698,0), (124344191,41458176787073,0), 
  (127405991,110135983109198,1), (139653191,189950730997073,1), (142714991,63732059918573,1), (151900391,74869001484323,1), (154962191,143546807806448,0), (170271191,97142884615823,1), 
  (185580191,50738961425198,1), (197827391,130553709313073,0), (216198191,152827592444573,1), (219259991,26608921366073,0), (234568991,175101475576073,1), (243754391,186238417141823,0), 
  (259063391,139834493951198,0), (262125191,13615822872698,0), (265186991,82293629194823,0), (277434191,162108377082698,1), (280495991,35889706004198,1), (304990391,622724379323,0), 
  (308052191,69300530701448,1), (320299391,149115278589323,0), (321489000,1,1)
])
private lemma orb19_ok : OrbitValid orb19 := checkOrbit_sound (by decide +kernel)

private def orbitTable : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19]

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  valid_cons orb0_ok (valid_cons orb1_ok (valid_cons orb2_ok (valid_cons orb3_ok (valid_cons orb4_ok (valid_cons orb5_ok (valid_cons orb6_ok (valid_cons orb7_ok (valid_cons orb8_ok (valid_cons orb9_ok (valid_cons orb10_ok (valid_cons orb11_ok (valid_cons orb12_ok (valid_cons orb13_ok (valid_cons orb14_ok (valid_cons orb15_ok (valid_cons orb16_ok (valid_cons orb17_ok (valid_cons orb18_ok (valid_cons orb19_ok (fun _ h => nomatch h))))))))))))))))))))

set_option maxRecDepth 4096 in
private def list21 : List ℕ := [4357, 10027, 19477, 25147, 38377, 44047, 47827, 57277, 61057, 66727, 72397, 79957, 81847, 85627, 95077, 98857, 100747, 108307, 110197, 117757, 127207, 129097, 132877, 138547, 142327, 146107, 151777, 166897, 174457, 180127, 185797, 193357]
set_option maxRecDepth 4096 in
private def list22 : List ℕ := [6247, 15697, 23257, 28927, 32707, 42157, 53497, 76177, 91297, 104527, 155557, 165007, 170677, 176347, 189577, 195247, 212257, 214147, 233047, 251947, 261397, 268957, 302977, 335107, 354007, 359677, 363457, 369127, 374797, 382357, 388027, 393697, 397477, 410707, 412597, 439057, 450397, 459847, 467407, 488197, 510877, 516547, 520327, 533557, 554347, 561907, 567577, 580807, 586477, 592147, 595927, 601597, 609157, 624277, 648847, 665857, 671527, 684757, 699877, 718777, 732007, 743347, 750907, 756577, 760357, 766027, 779257, 790597, 794377, 807607, 809497, 817057, 826507, 835957, 845407, 847297, 856747, 864307, 883207, 885097, 907777, 917227, 941797, 949357, 951247, 955027, 964477, 977707, 989047, 992827, 1006057, 1007947, 1024957, 1026847, 1034407, 1045747, 1062757, 1068427, 1096777, 1106227, 1140247, 1149697, 1157257, 1162927, 1168597, 1176157, 1191277, 1196947, 1204507, 1219627, 1223407, 1225297, 1232857, 1242307, 1261207, 1280107, 1310347, 1314127, 1327357, 1351927, 1361377, 1374607, 1402957, 1418077, 1423747, 1442647, 1478557, 1493677, 1503127, 1512577, 1550377, 1554157, 1559827, 1565497, 1573057, 1578727, 1588177, 1601407, 1620307, 1622197, 1639207, 1650547, 1658107, 1678897, 1707247, 1724257, 1743157, 1748827, 1763947, 1786627, 1792297, 1818757, 1837657, 1839547, 1862227, 1900027, 1909477, 1934047, 1941607, 1943497, 1962397, 1969957, 1990747, 2000197, 2019097, 2036107, 2047447, 2073907, 2075797, 2089027, 2098477, 2140057, 2149507, 2155177, 2168407, 2179747]
set_option maxRecDepth 4096 in
private def list23 : List ℕ := [577, 51607, 62947, 70507, 119647, 123427, 147997, 157447, 183907, 204697, 221707, 227377, 250057, 312427, 318097, 321877, 346447, 473077, 544897, 552457, 558127, 573247, 611047, 618607, 629947, 646957, 709327, 784927, 822727, 828397, 898327, 930457, 970147, 983377, 998497, 1043857, 1081657, 1111897, 1115677, 1128907, 1147807, 1153477, 1187497, 1206397, 1244197, 1253647, 1295227, 1304677, 1338697, 1346257, 1380277, 1395397, 1412407, 1421857, 1440757, 1452097, 1465327, 1508797, 1525807, 1537147, 1546597, 1603297, 1641097, 1663777, 1677007, 1692127, 1752607, 1777177, 1799857, 1801747, 1809307, 1820647, 1828207, 1856557, 1890577, 1922707, 1956727, 1975627, 1981297, 1985077, 1998307, 2013427, 2017207, 2037997, 2055007, 2060677, 2104147, 2107927, 2132497, 2141947, 2145727, 2160847, 2174077]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [13807, 34597, 89407, 113977, 136657, 161227, 199027, 231157, 240607, 274627, 287857, 289747, 355897, 403147, 420157, 425827, 429607, 431497, 448507, 486307, 501427, 628057, 637507, 658297, 686647, 714997, 752797, 771697, 800047, 869977, 913447, 958807, 1015507, 1021177, 1055197, 1083547, 1181827, 1213957, 1266877, 1281997, 1348147, 1355707, 1367047, 1385947, 1389727, 1404847, 1431307, 1459657, 1480447, 1544707, 1584397, 1593847, 1610857, 1616527, 1629757, 1701577, 1711027, 1735597, 1745047, 1758277, 1771507, 1782847, 1814977, 1848997, 1875457, 1877347, 1905697, 1947277, 1951057, 2007757, 2026657, 2121157]

set_option maxRecDepth 4096 in
private lemma col21_ok : checkRows21 orbitTable list21 [
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,5),(11,0,20),(7,0,32),(14,0,6),(15,0,4),(5,0,24),(6,0,50),(4,0,10),(9,0,10),(10,0,4),(16,0,5),(12,0,52),(8,0,50),(13,0,15),(17,0,6),(18,0,2),(19,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,13),(11,3,24),(7,5,37),(14,13,23),(15,6,20),(5,14,44),(6,3,53),(4,0,23),(9,26,10),(10,19,28),(16,17,24),(12,61,51),(8,60,47),(13,1,43),(17,16,41),(18,4,10),(19,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,3),(11,26,13),(7,11,31),(14,32,1),(15,19,44),(5,10,47),(6,26,61),(4,15,21),(9,14,22),(10,32,11),(16,20,37),(12,15,48),(8,8,42),(13,4,14),(17,36,7),(18,9,21),(19,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,2,17),(7,13,35),(14,44,19),(15,26,59),(5,20,63),(6,29,1),(4,15,32),(9,2,22),(10,17,36),(16,1,19),(12,9,46),(8,2,40),(13,5,41),(17,58,43),(18,13,28),(19,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,19,17),(7,21,20),(14,20,9),(15,42,28),(5,3,58),(6,12,9),(4,0,14),(9,34,10),(10,17,8),(16,27,19),(12,45,44),(8,33,31),(13,8,33),(17,1,8),(18,20,45),(19,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,5),(11,21,20),(7,24,23),(14,31,24),(15,49,43),(5,16,15),(6,16,15),(4,0,24),(9,23,10),(10,0,33),(16,9,5),(12,42,41),(8,26,25),(13,10,57),(17,22,44),(18,24,53),(19,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,15,5),(7,27,14),(14,40,38),(15,56,54),(5,62,2),(6,34,18),(4,15,8),(9,27,22),(10,26,25),(16,32,31),(12,57,40),(8,44,22),(13,13,6),(17,13,45),(18,27,59),(19,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,5),(11,11,20),(7,33,9),(14,8,17),(15,3,13),(5,59,9),(6,59,22),(4,25,5),(9,17,32),(10,0,6),(16,36,5),(12,10,37),(8,55,17),(13,16,52),(17,31,10),(18,32,6),(19,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,4,5),(7,34,38),(14,16,26),(15,10,24),(5,45,60),(6,20,25),(4,0,26),(9,21,10),(10,26,37),(16,21,31),(12,32,35),(8,11,15),(13,17,63),(17,24,11),(18,35,12),(19,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,9),(11,7,9),(7,39,3),(14,25,46),(15,14,36),(5,56,17),(6,21,27),(4,0,2),(9,8,10),(10,13,22),(16,2,14),(12,27,34),(8,5,14),(13,20,23),(17,47,49),(18,38,17),(19,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,3),(11,10,13),(7,2,7),(14,39,12),(15,23,53),(5,6,31),(6,23,31),(4,0,18),(9,30,10),(10,32,14),(16,18,37),(12,24,33),(8,62,9),(13,22,51),(17,5,14),(18,42,25),(19,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,9),(11,23,9),(7,6,26),(14,3,36),(15,32,9),(5,43,12),(6,5,35),(4,25,20),(9,4,32),(10,13,34),(16,28,14),(12,58,31),(8,35,4),(13,24,12),(17,56,15),(18,47,34),(19,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,7),(11,6,1),(7,8,1),(14,7,41),(15,34,12),(5,1,39),(6,46,38),(4,15,12),(9,25,22),(10,5,29),(16,22,11),(12,38,30),(8,13,1),(13,25,21),(17,17,50),(18,49,37),(19,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,3),(11,26,13),(7,11,31),(14,15,1),(15,37,22),(5,51,26),(6,7,39),(4,25,31),(9,29,32),(10,32,20),(16,10,37),(12,54,29),(8,29,63),(13,27,39),(17,9,52),(18,50,41),(19,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,7),(11,22,1),(7,16,25),(14,35,30),(15,52,47),(5,48,34),(6,30,44),(4,0,28),(9,19,10),(10,5,2),(16,13,11),(12,5,26),(8,41,57),(13,30,11),(17,28,18),(18,58,55),(19,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,3),(11,16,13),(7,17,15),(14,43,42),(15,58,57),(5,37,22),(6,51,48),(4,15,13),(9,24,22),(10,32,31),(16,38,37),(12,28,25),(8,59,53),(13,31,29),(17,20,19),(18,61,60),(19,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,25,5),(7,19,29),(14,47,48),(15,60,63),(5,57,49),(6,32,49),(4,0,3),(9,6,10),(10,26,27),(16,29,31),(12,1,23),(8,37,52),(13,32,38),(17,51,54),(18,62,63),(19,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,7),(11,12,1),(7,22,10),(14,11,21),(15,5,17),(5,32,28),(6,14,52),(4,25,7),(9,13,32),(10,5,15),(16,3,11),(12,43,20),(8,7,48),(13,34,3),(17,39,55),(18,3,7),(19,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,5),(11,21,20),(7,24,23),(14,14,24),(15,8,21),(5,54,53),(6,56,55),(4,15,34),(9,33,22),(10,0,9),(16,33,5),(12,19,18),(8,46,45),(13,35,9),(17,2,21),(18,5,11),(19,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,8,17),(7,28,4),(14,29,50),(15,18,41),(5,29,36),(6,37,60),(4,0,4),(9,5,10),(10,17,30),(16,6,19),(12,55,16),(8,18,43),(13,37,48),(17,53,23),(18,8,19),(19,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,4,5),(7,34,38),(14,51,26),(15,29,2),(5,25,42),(6,62,4),(4,15,1),(9,31,22),(10,26,12),(16,12,31),(12,6,14),(8,32,38),(13,40,19),(17,4,59),(18,14,31),(19,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,13),(11,14,24),(7,36,12),(14,2,34),(15,31,7),(5,50,4),(6,42,6),(4,0,29),(9,16,10),(10,19,7),(16,4,24),(12,49,12),(8,10,36),(13,42,28),(17,33,26),(18,15,33),(19,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,9),(11,7,9),(7,39,3),(14,10,46),(15,35,15),(5,38,55),(6,63,8),(4,15,17),(9,20,22),(10,13,38),(16,25,14),(12,2,11),(8,24,34),(13,45,47),(17,25,27),(18,16,39),(19,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,3),(11,10,13),(7,2,7),(14,22,12),(15,45,30),(5,46,11),(6,2,10),(4,15,27),(9,7,22),(10,32,23),(16,7,37),(12,63,8),(8,19,30),(13,46,2),(17,48,60),(18,22,46),(19,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,13),(11,3,24),(7,5,37),(14,28,23),(15,48,39),(5,35,61),(6,24,13),(4,25,11),(9,11,32),(10,19,18),(16,30,24),(12,21,7),(8,39,27),(13,49,18),(17,42,62),(18,23,51),(19,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,9),(11,23,9),(7,6,26),(14,37,36),(15,55,50),(5,19,52),(6,45,17),(4,0,30),(9,15,10),(10,13,10),(16,15,14),(12,39,4),(8,54,23),(13,50,36),(17,35,63),(18,26,56),(19,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,3),(11,26,13),(7,11,31),(14,49,1),(15,62,1),(5,30,7),(6,47,19),(4,0,6),(9,3,10),(10,32,35),(16,34,37),(12,36,3),(8,49,20),(13,53,61),(17,57,30),(18,30,1),(19,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,25,5),(7,19,29),(14,27,48),(15,16,38),(5,40,27),(6,11,28),(4,15,19),(9,18,22),(10,26,3),(16,16,31),(12,47,62),(8,56,12),(13,55,59),(17,29,32),(18,40,18),(19,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,7),(11,12,1),(7,22,10),(14,45,21),(15,27,61),(5,13,8),(6,54,33),(4,0,22),(9,28,10),(10,5,24),(16,26,11),(12,22,60),(8,28,6),(13,56,26),(17,12,34),(18,44,29),(19,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,15,5),(7,27,14),(14,5,38),(15,33,11),(5,21,23),(6,57,36),(4,0,33),(9,12,10),(10,26,16),(16,8,31),(12,17,59),(8,21,3),(13,58,54),(17,40,3),(18,48,36),(19,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,9),(11,18,9),(7,30,18),(14,18,4),(15,40,25),(5,33,41),(6,58,41),(4,0,9),(9,1,10),(10,13,1),(16,23,14),(12,13,56),(8,16,61),(13,60,7),(17,61,37),(18,52,43),(19,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,4,5),(7,34,38),(14,33,26),(15,51,46),(5,5,18),(6,40,43),(4,25,16),(9,9,32),(10,26,21),(16,35,31),(12,50,53),(8,51,58),(13,62,44),(17,46,38),(18,57,54),(19,0,30),(0,0,0)]
] = true := by decide +kernel

private lemma column21 : ∀ r ∈ list21,
    (Nat.digits 2 ((2 ^ (3240 * r + 2801)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 :=
  checkRows21_sound orbitTable_ok col21_ok

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 9450 ∈ ([577, 4357, 6247] : List ℕ)) :
    q % 198450 ∈ list21 ∨ q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([577, 4357, 6247] : List ℕ), ∀ j : Fin 231,
      (r0 + 9450 * j.val) % 198450 ∈ list21 ∨ r0 + 9450 * j.val ∈ list22 ∨
      r0 + 9450 * j.val ∈ list23 ∨ r0 + 9450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 9450) hq ⟨(q / 9450) % 231, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 9450 + 9450 * (q / 9450 % 231) = q % 2182950 := by omega
  have h2 : (q % 9450 + 9450 * (q / 9450 % 231)) % 198450 = q % 198450 := by omega
  rwa [h2, h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([6247, 15697, 23257, 28927, 32707, 42157, 53497, 76177, 91297, 104527, 155557, 165007, 170677, 176347, 189577, 195247, 212257, 214147, 233047, 251947, 261397, 268957, 302977, 335107, 354007, 359677, 363457, 369127, 374797, 382357, 388027, 393697, 397477, 410707, 412597, 439057, 450397, 459847, 467407, 488197, 510877, 516547, 520327, 533557, 554347, 561907, 567577, 580807, 586477, 592147, 595927, 601597, 609157, 624277, 648847, 665857, 671527, 684757, 699877, 718777, 732007, 743347, 750907, 756577, 760357, 766027, 779257, 790597, 794377, 807607, 809497, 817057, 826507, 835957, 845407, 847297, 856747, 864307, 883207, 885097, 907777, 917227, 941797, 949357, 951247, 955027, 964477, 977707, 989047, 992827, 1006057, 1007947, 1024957, 1026847, 1034407, 1045747, 1062757, 1068427, 1096777, 1106227, 1140247, 1149697, 1157257, 1162927, 1168597, 1176157, 1191277, 1196947, 1204507, 1219627, 1223407, 1225297, 1232857, 1242307, 1261207, 1280107, 1310347, 1314127, 1327357, 1351927, 1361377, 1374607, 1402957, 1418077, 1423747, 1442647, 1478557, 1493677, 1503127, 1512577, 1550377, 1554157, 1559827, 1565497, 1573057, 1578727, 1588177, 1601407, 1620307, 1622197, 1639207, 1650547, 1658107, 1678897, 1707247, 1724257, 1743157, 1748827, 1763947, 1786627, 1792297, 1818757, 1837657, 1839547, 1862227, 1900027, 1909477, 1934047, 1941607, 1943497, 1962397, 1969957, 1990747, 2000197, 2019097, 2036107, 2047447, 2073907, 2075797, 2089027, 2098477, 2140057, 2149507, 2155177, 2168407, 2179747] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2801)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ r ∈ ([577, 51607, 62947, 70507, 119647, 123427, 147997, 157447, 183907, 204697, 221707, 227377, 250057, 312427, 318097, 321877, 346447, 473077, 544897, 552457, 558127, 573247, 611047, 618607, 629947, 646957, 709327, 784927, 822727, 828397, 898327, 930457, 970147, 983377, 998497, 1043857, 1081657, 1111897, 1115677, 1128907, 1147807, 1153477, 1187497, 1206397, 1244197, 1253647, 1295227, 1304677, 1338697, 1346257, 1380277, 1395397, 1412407, 1421857, 1440757, 1452097, 1465327, 1508797, 1525807, 1537147, 1546597, 1603297, 1641097, 1663777, 1677007, 1692127, 1752607, 1777177, 1799857, 1801747, 1809307, 1820647, 1828207, 1856557, 1890577, 1922707, 1956727, 1975627, 1981297, 1985077, 1998307, 2013427, 2017207, 2037997, 2055007, 2060677, 2104147, 2107927, 2132497, 2141947, 2145727, 2160847, 2174077] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 2801)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H3 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([13807, 34597, 89407, 113977, 136657, 161227, 199027, 231157, 240607, 274627, 287857, 289747, 355897, 403147, 420157, 425827, 429607, 431497, 448507, 486307, 501427, 628057, 637507, 658297, 686647, 714997, 752797, 771697, 800047, 869977, 913447, 958807, 1015507, 1021177, 1055197, 1083547, 1181827, 1213957, 1266877, 1281997, 1348147, 1355707, 1367047, 1385947, 1389727, 1404847, 1431307, 1459657, 1480447, 1544707, 1584397, 1593847, 1610857, 1616527, 1629757, 1701577, 1711027, 1735597, 1745047, 1758277, 1771507, 1782847, 1814977, 1848997, 1875457, 1877347, 1905697, 1947277, 1951057, 2007757, 2026657, 2121157] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2801)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2801)).choose k) = true

theorem main : H1 → H2 → H3 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro h22 h23 hrem q _ hq
  have hq' : q % 9450 ∈ ([577, 4357, 6247] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 2801) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h
  · exact witness _ 21 (by decide) (by omega) (lift21 q (column21 _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22 _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
