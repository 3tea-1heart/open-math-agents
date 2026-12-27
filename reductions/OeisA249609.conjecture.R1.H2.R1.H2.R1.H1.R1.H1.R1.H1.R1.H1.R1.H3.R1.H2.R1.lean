import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and column-23 reduction
   for OeisA249609 progression 3240*q + 209 on 46 classes mod 198450.
   Unconditionally proves 245/506 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (132 finite column-23 checks) and H2 (129 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1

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

private def twoPow (e : ℕ) : ℕ := (1 : ℕ) <<< e

private lemma twoPow_eq (e : ℕ) : twoPow e = 2 ^ e := by
  unfold twoPow
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem segmentQM {d a e r p : ℕ} (hd : 0 < d) (ha : a < d)
    (h : checkSegQM d (twoPow exp22 / d) (twoPow exp22 % d) a e = (r, p)) : run d a e = (r, p) := by
  rw [← h, twoPow_eq]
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
    checkSegQM d (twoPow exp22 / d) (twoPow exp22 % d) s.2.1 (t.1 - s.1) = (t.2.1, (s.2.2 + t.2.2) % 2)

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
    checkPathQM d (twoPow exp22 / d) (twoPow exp22 % d) s ts = true → Path d s ts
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

private def checkOrbitW (w : ℕ) (o : Orbit) : Bool :=
  let base := twoPow w
  decide (0 < o.1) && decide (o.2.1 < o.1) &&
    ((pick o.2.1 o.2.2 o.2.2.length).2.1 == o.2.1) &&
    checkPathQM o.1 (base / o.1) (base % o.1) (0, o.2.1, 0) o.2.2

private theorem checkOrbitW_sound {o : Orbit} (h : checkOrbitW exp22 o = true) : OrbitValid o := by
  unfold checkOrbitW at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  exact ⟨h1, h2, checkPathQM_sound h4, h3⟩

private def checkOrbitsW (w : ℕ) : List Orbit → Bool
  | [] => true
  | o :: os => checkOrbitW w o && checkOrbitsW w os

private theorem checkOrbitsW_sound : ∀ {os : List Orbit}, checkOrbitsW exp22 os = true → ∀ o ∈ os, OrbitValid o
  | [], _, _, h => by cases h
  | o :: os, h, x, hx => by
    simp only [checkOrbitsW, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact checkOrbitW_sound h.1
    · exact checkOrbitsW_sound h.2 x hx'

private lemma forall_append {α : Type} {xs ys : List α} {P : α → Prop}
    (hx : ∀ j ∈ xs, P j) (hy : ∀ j ∈ ys, P j) : ∀ j ∈ xs ++ ys, P j := by
  intro j h
  rcases List.mem_append.mp h with h | h
  · exact hx j h
  · exact hy j h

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

private theorem expandCol22 (w : ℕ) : word w spec22 = (2 ^ (w + 90)).descFactorial 22 := by
  rw [pow_add]; exact falling22 (2 ^ w) (2 ^ 90) (by positivity) (by decide)

private def checkRow22 (orbs : List Orbit) (w : ℕ) (ws : List StepRef) : Bool :=
  match checkSteps orbs 2143861251406875 w spec22 ws with | some (_, 0) => true | _ => false

private theorem checkRow22_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {w : ℕ} {ws : List StepRef} (h : checkRow22 orbs w ws = true) :
    (Nat.digits 2 ((2 ^ (w + 90)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
  unfold checkRow22 at h
  cases hcs : checkSteps orbs 2143861251406875 w spec22 ws with
  | none => rw [hcs] at h; cases h
  | some sp => rcases sp with ⟨s, p⟩; rw [hcs] at h; cases p with
    | zero => have hst := checkSteps_sound horbs (by decide : 0 < 2143861251406875) hcs;
              have hpar : wt (word w spec22 / 2143861251406875) % 2 = 0 := congrArg Prod.snd hst;
              rw [expandCol22] at hpar; exact hpar
    | succ _ => cases h

private lemma lift22 (q : ℕ)
    (hc : (Nat.digits 2 ((2 ^ (3240 * (q % 2182950) + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose 22) = true := by
  apply (periodic_column (t := 90) (l := 3536379000) (d := 2143861251406875) (z := 19)
    (ds := spec22) (by omega) (by decide) period22 (by decide)
    (fun e => by rw [pow_add]; exact falling22 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (3240 * q + 209 - 90) % (3536379000 + 3536379000) + 90 = 3240 * (q % 2182950) + 209 by omega]
  exact hc

private lemma lift23 (q : ℕ)
    (hc : (Nat.digits 2 ((2 ^ (3240 * (q % 2182950) + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose 23) = true := by
  apply (periodic_column (t := 90) (l := 3536379000) (d := 49308808782358125) (z := 19)
    (ds := spec23) (by omega) (by decide) period23 (by decide)
    (fun e => by rw [pow_add]; exact falling23 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (3240 * q + 209 - 90) % (3536379000 + 3536379000) + 90 = 3240 * (q % 2182950) + 209 by omega]
  exact hc

private def checkRows22 (orbs : List Orbit) : List ℕ → List (List StepRef) → Bool
  | [], [] => true
  | r :: rs, ws :: wss => checkRow22 orbs (3240 * r + 209 - 90) ws && checkRows22 orbs rs wss
  | _, _ => false

private theorem checkRows22_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)}, checkRows22 orbs rs wss = true →
      ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0
  | [], [], _, _, hr => by cases hr
  | r0 :: rs, ws :: wss, h, r, hr => by
    simp only [checkRows22, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have h1 := checkRow22_sound horbs h.1
      rwa [show 3240 * r + 209 - 90 + 90 = 3240 * r + 209 by omega] at h1
    · exact checkRows22_sound horbs h.2 r hr'
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h

set_option maxRecDepth 4096 in
private def orb0 : Orbit := (11, 6, [
  (9,3,1), (10,6,1)
])

set_option maxRecDepth 4096 in
private def orb1 : Orbit := (3556553, 3100366, [
  (360,2453720,1), (720,1807074,0), (1080,1160428,1), (1440,513782,1), (1800,3423689,0), (1919,2945577,0), 
  (2160,2777043,0), (2520,2130397,0), (2880,1483751,0), (3240,837105,1), (3600,190459,0), (3960,3100366,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 1284301901, [
  (6480,8748213356,0), (6599,6610140478,0), (7560,4950784721,1), (14040,2331868421,1), (14159,8443381888,1), (15120,8617267541,1), 
  (21600,5998351241,1), (21719,193795543,1), (22680,2200922606,0), (29160,9664834061,1), (29279,2027036953,0), (30240,5867405426,0), 
  (36720,3248489126,0), (36839,3860278363,0), (37800,9533888246,0), (44280,6914971946,1), (44399,5693519773,1), (45360,3117543311,1), 
  (51840,498627011,0), (51959,7526761183,0), (52920,6784026131,1), (59400,4165109831,0), (59519,9360002593,0), (60480,367681196,1), 
  (66960,7831592651,0), (67079,1110416248,1), (68040,4034164016,0), (74520,1415247716,1), (74639,2943657658,0), (75600,7700646836,1), 
  (82080,5081730536,1), (82199,4776899068,0), (83160,1284301901,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 257017912306, [
  (1757700,164318940556,1), (3175200,193870626181,0), (3685500,190137781681,0), (3703439,144347748353,0), (3986939,183231545228,1), (4252500,345672969181,0), 
  (4592700,223422311806,0), (4724039,140614903853,0), (5120939,338766732728,1), (5953500,93705965431,0), (6538439,173899433978,0), (7559039,170166589478,0), 
  (7842539,209050386353,0), (8239439,47915932103,1), (8976539,5299290728,0), (9260039,44183087603,1), (9639000,26825834806,1), (9656939,242334916478,0), 
  (10546200,60110364931,1), (11056500,56377520431,0), (11357939,116351414603,0), (11396700,293413146181,0), (12474000,85929206056,1), (12775439,310770398978,0), 
  (13796039,307037554478,1), (14192939,145903100228,1), (14930039,103286458853,1), (15213539,142170255728,1), (16499700,256084701181,1), (17010000,252351856681,0), 
  (18048539,171721941353,0), (18427500,281903542306,1), (18728939,49471283978,1), (18767700,159652884931,0), (19278000,155920040431,0), (19466039,6854642603,0), 
  (20146439,243890268353,0), (21167039,240157423853,0), (21847439,117906766478,0), (22584539,75290125103,0), (23264939,312325750853,1), (24381000,118591595431,0), 
  (24398939,108574655228,0), (24721200,355627221181,1), (25231500,351894376681,0), (25419539,104841810728,1), (25571700,229643719306,0), (26099939,341877436478,0), 
  (26837039,299260795103,0), (27120539,338144591978,0), (27517439,177010137728,1), (28538039,173277293228,0), (28917000,285014246056,1), (28934939,12142838978,1), 
  (30352439,206561823353,0), (30674700,192315274306,1), (31185000,188582429806,0), (31373039,202828978853,1), (32053439,80578321478,1), (32092200,221866959931,1), 
  (32790539,37961680103,1), (33470939,274997305853,0), (33754439,313881102728,0), (34020000,247685801056,0), (34360200,125435143681,0), (35171939,149013803978,0), 
  (35210700,358737924931,0), (36288000,151253984806,0), (37138500,25270482931,1), (37478700,262306108681,0), (38006939,178565489603,0), (38556000,54822168556,0), 
  (39027539,174832645103,0), (39406500,288124949806,1), (40445039,9965346353,1), (40841939,208117175228,1), (41125439,247000972103,1), (41164200,195425978056,1), 
  (41862539,204384330728,1), (42241500,347228321056,0), (42581700,224977663681,1), (43092000,221244819181,1), (43999200,254529349306,1), (44849700,128545847431,1), 
  (45360000,124813002931,0), (45927000,280348190431,1), (46267200,158097533056,1), (46777500,154364688556,1), (47117700,32114031181,1), (47816039,302371498853,0), 
  (48195000,183916374181,0), (48212939,141237044603,0), (48535200,61665716806,0), (49385700,294968498056,0), (49952700,91217402431,1), (50934539,11520698228,0), 
  (51313500,320787339181,1), (51331439,209672527103,0), (51614939,248556323978,0), (52220700,354071869306,1), (52352039,205939682603,1), (52731000,350339024806,0), 
  (52748939,44805228353,1), (53032439,83689025228,0), (53581500,224355522931,0), (54148500,20604427306,0), (54488700,257640053056,1), (55187039,235491368228,0), 
  (55339200,131656551181,1), (55470539,274375165103,1), (56416500,283458894181,0), (56888039,109507866353,1), (57834000,313010579806,0), (58174200,190759922431,1), 
  (58684500,187027077931,0), (58985939,181676193353,1), (59024700,64776420556,1), (59535000,61043576056,1), (61424039,13076050103,0), (61820939,211227878978,0), 
  (61859700,123879791806,1), (62558039,168611237603,0), (62710200,357182573056,1), (64259039,42627735728,1), (64638000,23715131056,0), (64655939,240779564603,1), 
  (64939439,279663361478,1), (65488500,257017912306,0)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 172149560893, [
  (301439,306783767984,1), (1644300,164061731143,1), (2778300,307154103643,1), (3912300,90960193018,1), (4819500,61719577768,1), (4894139,345045424109,1), 
  (5046300,234052565518,1), (5329800,269825658643,1), (5744639,219061922234,0), (6237000,240585043393,1), (6254939,143471821109,0), (6311639,254835015359,1), 
  (6463800,53631748018,0), (7597800,196724120518,1), (8505000,167483505268,0), (9639000,310575877768,0), (9865800,123622582393,0), (10847639,181733477234,0), 
  (11283300,302488048018,0), (11641439,303673064234,0), (12190500,273247432768,0), (12208439,339446157359,1), (14458500,200145894643,1), (14685300,13192599268,1), 
  (15592500,343238267143,0), (16744439,266344619234,0), (17010000,162817449643,1), (17027939,104588024234,1), (17084639,215951218484,1), (17311439,302117712359,1), 
  (17935139,89967716609,1), (18144000,305909822143,0), (18370800,118956526768,0), (19278000,89715911518,0), (21546000,16614373393,0), (22680000,159706745893,1), 
  (22754639,214395866609,1), (22963500,195479839018,1), (22981439,300562360484,0), (23321639,250168959734,1), (23605139,88412364734,0), (23831939,174578858609,0), 
  (23888639,285942052859,1), (24097500,338572211518,0), (25458300,294711288643,0), (26365500,265470673393,0), (28651439,299007008609,0), (28917000,228142228393,0), 
  (28934939,137250413609,1), (28991639,248613607859,0), (29143800,41188933018,0), (29275139,86857012859,1), (29501939,173023506734,1), (29558639,284386700984,1), 
  (29767500,335461507768,0), (29785439,11266911734,0), (29842139,122630105984,0), (30068939,208796599859,0), (30125639,320159794109,1), (30277800,184281305518,1), 
  (32319000,298133062768,0), (33679800,254272139893,0), (34587000,225031524643,1), (34870500,260804617768,1), (34945139,85301660984,0), (35097300,73851322393,0), 
  (35228639,282831349109,0), (35455439,9711559859,0), (35721000,8837614018,1), (35738939,207241247984,0), (36022439,45484652984,1), (36231300,216943694893,0), 
  (36305939,243014341109,0), (37365300,749784268,0), (38272500,330795452143,1), (40558439,331669397984,0), (40767300,70740618643,1), (40841939,169912802984,0), 
  (40898639,281275997234,1), (41408939,205685896109,1), (41692439,43929301109,0), (41749139,155292495359,1), (41958000,77273096518,1), (42032639,352822183484,1), 
  (42184800,249606084268,0), (42259439,79702394234,0), (44452800,176504546143,0), (45360000,147263930893,0), (46720800,103403008018,0), (46795439,6600856109,1), 
  (47135639,315493738484,1), (47362439,42373949234,1), (47645939,239903637359,0), (48138300,282268473643,0), (48212939,275676730484,0), (51313500,179926320268,0), 
  (51540300,352259308018,0), (52447500,323018692768,0), (52465439,5045504234,0), (52748939,202575192359,1), (52805639,313938386609,1), (53089139,152181791609,0), 
  (53865000,142597875268,0), (53939639,26198289734,0), (54091800,314930863018,0), (54166439,112364783609,1), (55225800,98736952393,1), (56133000,69496337143,0), 
  (58401000,355681082143,0), (58475639,312383034734,1), (58627800,168727786768,0), (58702439,39263245484,1), (58759139,150626439734,1), (59042639,348156127859,1), 
  (59269439,75036338609,0), (59535000,139487171518,0), (59609639,24642937859,0), (59818500,175260264643,1), (59893139,222172625984,0), (60952500,318352637143,1), 
  (61179300,131399341768,0), (62086500,102158726518,1), (63447300,58297803643,0), (64581300,201390176143,1), (64712639,346600775984,0), (64939439,73480986734,0), 
  (65222939,271010674859,0), (65488500,172149560893,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 358129938706, [
  (5159,29610839528,0), (216119,225527899328,0), (354719,220585336703,0), (499619,264411696203,0), (567000,154378843081,1), (640080,327721081381,1), 
  (767700,267603521956,0), (1083600,128421748456,0), (1417500,28395341206,0), (1422659,224029823903,0), (1633619,60660600578,1), (2055719,94601834828,1), 
  (2057580,357272767006,0), (2274419,350434998953,0), (2501100,157973434081,1), (2557919,30032512703,0), (2840159,59162525153,0), (2908080,231289265131,0), 
  (3010500,260068706206,1), (3035700,171171705706,0), (3334619,293963381828,1), (3473219,289020819203,1), (3475080,27538169506,0), (3685500,291249808081,1), 
  (4541159,292465306403,0), (4769100,61541617831,0), (5103000,320801493706,0), (5176080,134857448881,0), (5386619,10815276203,0), (5670119,49699073078,1), 
  (5743080,290392636381,0), (5845500,319172077456,1), (5953500,194817991831,1), (6154200,308042670706,1), (6169619,323515067453,1), (6453119,3112581203,1), 
  (6520500,350353179331,1), (6593580,164409134506,0), (6696000,193188575581,0), (6721200,104291575081,1), (6804119,205234260578,1), (7037100,324396084706,1), 
  (7087619,244118057453,0), (7093919,292886979578,0), (7371000,224369677456,1), (7376159,322016992028,1), (7587119,158647768703,0), (7659659,1614505778,0), 
  (7725719,153705206078,0), (8011080,193960820131,0), (8227919,89135883953,0), (8454600,353947770331,0), (8505119,79250758703,1), (8788500,253921363081,0), 
  (8793659,157149693278,0), (8861580,67977318256,0), (8964000,96756759331,1), (8989200,7859758831,0), (9143219,348124190453,0), (9426719,27721704203,1), 
  (9428580,223512505756,0), (9645419,283554868328,0), (9928919,322438665203,1), (10155600,101980766581,0), (10206119,312553539953,0), (10211159,351568677653,0), 
  (10279080,97529003881,0), (10381500,126308444956,0), (11056500,157489546831,1), (11257200,270714225706,1), (11340119,108802444328,0), (11573100,131532452206,1), 
  (11623619,147686241203,0), (11696580,127080689506,0), (11799000,155860130581,0), (11907000,31506044956,0), (12123119,62215952453,1), (12261719,57273389828,1), 
  (12406619,101099749328,1), (12474000,187041232456,0), (12547080,1097187631,1), (12674700,300265911331,0), (12757619,303221428703,0), (12763919,351990350828,0), 
  (13041119,342105225578,0), (13329659,60717877028,1), (13525200,174282409456,0), (13841100,35100635956,0), (13962719,290576171078,1), (14181419,187123052078,0), 
  (14458619,177237926828,0), (14464919,226006848953,1), (14742000,90609416206,0), (14917500,292731095581,0), (14942700,203834095081,0), (15030659,294020658278,0), 
  (15241619,130651434953,1), (15258600,64652321581,0), (15382080,60200558881,1), (15592500,323912197456,0), (15598919,22255753328,1), (16164659,90269562653,0), 
  (16335000,322282781206,0), (17010000,353463883081,1), (17083080,167519838256,1), (17293619,206789612453,1), (17526600,327506788456,1), (17865659,323572343903,1), 
  (18061200,340705060081,1), (18076619,160203120578,0), (18215219,155260557953,1), (18427500,23729285581,0), (18500580,197071523881,1), (18628200,136953964456,0), 
  (18717419,90691235828,1), (18944100,357058474081,1), (19000919,129575032703,0), (19278000,257032066831,1), (19566659,197588842028,1), (19794600,231074972206,1), 
  (19916219,29277056078,0), (20361600,27323876581,0), (20695500,286583752456,1), (20871000,129419148706,1), (21195119,228638603078,1), (21546000,160600250581,0), 
  (21552419,120242921453,1), (21829619,110357796203,0), (22113000,316135438081,1), (22118159,188256730778,1), (22186080,130191393256,0), (22288500,158970834331,1), 
  (22401659,227140527653,0), (22629600,290178343456,1), (22751219,58828741703,0), (22963500,190151936206,0), (23247119,304776780578,1), (23530619,343660577453,1), 
  (24014700,177393113206,0), (24168719,253247726078,0), (24454080,33759577006,0), (24556500,62539018081,0), (24581700,332928300706,1), (24664619,139909481828,1), 
  (24670919,188678403953,1), (24948119,178793278703,1), (24954419,227562200828,1), (25231500,93720119956,0), (25236659,256692213278,1), (25432200,206944798831,0), 
  (25869719,127264224203,1), (26088419,23811105203,0), (26649000,123271805581,0), (26722080,296614043881,1), (26824500,325393484956,0), (27148619,326625771203,0), 
  (27165600,97314710956,0), (27287219,321683208578,0), (27505919,218230089578,0), (27700200,110512982581,1), (27789419,257113886453,1), (28016100,330617492206,0), 
  (28071659,286243898903,1), (28139580,326165729506,1), (28355159,325127695778,1), (28566119,161758472453,1), (28583100,126866396581,0), (28990080,200182227631,1), 
  (29117700,140064668206,1), (29200619,43477665578,1), (29206919,92246587703,1), (29484119,82361462453,0), (29557080,355717415131,1), (29983619,356177456828,1), 
  (30122219,351234894203,0), (30267119,35774970578,0), (30618119,237896649953,0), (30851100,30434580331,0), (30901619,276780446828,1), (31401119,191310158078,1), 
  (31473659,34276895153,1), (31684619,230193954953,0), (31701600,263737361581,0), (31823219,225251392328,1), (32041919,121798273328,0), (32319119,111913148078,1), 
  (32607659,189812082653,1), (32778000,162081538081,0), (33453000,193262639956,0), (33459419,316217257703,1), (33736619,306332132453,1), (33742919,355101054578,1), 
  (34020000,348797827456,1), (34020119,345215929328,0), (34093080,162853782631,0), (34195500,191633223706,1), (34519619,259745640578,1), (34536600,322840732831,0), 
  (34658219,254803077953,0), (35046000,65649721831,1), (35071200,336039004456,1), (35154119,141464833703,0), (35613000,221184909331,1), (35726159,258247565153,0), 
  (35937119,94878341828,0), (36361080,66421966381,0), (36488700,6304406956,0), (36855119,15481331828,1), (36861419,64250253953,1), (37339200,239607188206,0), 
  (37638119,328181123078,1), (37655100,100425414706,0), (37881000,124753093081,0), (37995419,219785441453,0), (38278919,258669238328,0), (38556000,155934194956,1), 
  (38561159,287799250778,0), (38731500,358055874331,0), (38756700,269158873831,1), (38844659,326683047653,1), (38910719,119487464828,0), (39055619,163313824328,0), 
  (39072600,129977100331,0), (39194219,158371261703,1), (39406500,29950693081,0), (39607200,143175371956,0), (39690119,45033017453,1), (39923100,3993598456,0), 
  (39973500,185485880581,0), (39973619,83916814328,1), (40149000,28321276831,0), (40262159,161815748903,1), (40473119,357732808703,1), (40999500,261624058081,1), 
  (41024700,172727057581,0), (41107619,239452001828,1), (41340600,33545284081,1), (41566500,57872962456,0), (41890619,192865509953,1), (42029219,187922947328,0), 
  (42174119,231749306828,1), (42241500,89054064331,0), (42442200,202278743206,0), (42808619,113468499953,0), (42814919,162237422078,0), (43097159,191367434528,1), 
  (43292700,76295241331,0), (43446719,23055648578,1), (43730219,61939445453,1), (43732080,291947988256,0), (44175600,92648655331,0), (44582580,165964486381,1), 
  (44685000,194743927456,1), (44864219,217474632953,1), (45149580,321499673881,0), (45560700,339149708206,1), (45643619,143020185578,1), (45649919,191789107703,1), 
  (45876600,199967934706,1), (45927000,22173933706,0), (46102500,224295613081,0), (46215659,259802917028,0), (46565219,91491131078,1), (46850580,69532670131,1), 
  (46953000,98312111206,0), (47067419,26921808953,0), (47344619,17036683703,0), (47520000,253847298706,1), (47628000,129493213081,0), (47828700,242717891956,1), 
  (47844119,290852678078,1), (47982719,285910115453,0), (48127619,329736474953,0), (48268080,99084355756,0), (48395700,38966796331,1), (48478619,172571871203,0), 
  (48762119,211455668078,1), (49050659,289354602653,0), (49246200,272269577581,1), (49261619,125985379328,0), (49400219,121042816703,1), (49562100,133087804081,1), 
  (49683719,159926613578,0), (49685580,128636041381,0), (50463000,188596584331,0), (50536080,2652539506,0), (50751659,163371100778,1), (50817719,315461801078,1), 
  (50962619,1877453,1), (51101219,354345597953,0), (51103080,158187727006,0), (51313500,62613082456,0), (51603419,289776275828,1), (52056000,60983666206,0), 
  (52518719,189478299203,1), (52804080,265507006381,1), (52906500,294286447456,0), (53473500,90535351831,0), (53782200,79405945081,1), (53797619,29553563078,1), 
  (54081119,68437359953,1), (54148500,121716453706,1), (54221580,295058692006,0), (54324000,323838133081,0), (54438419,319327961453,1), (54665100,95759359081,1), 
  (54999000,355019234956,0), (55004159,28055487653,1), (55199700,108957630706,0), (55215119,223972547453,1), (55287659,66939284528,1), (55353719,219029984828,0), 
  (55515600,329062140331,1), (55637219,257913781703,0), (55639080,324610377631,0), (55741500,353389818706,0), (56082600,125311044706,1), (56133119,144575537453,1), 
  (56416500,25284637456,1), (56592000,227406316831,1), (56705159,261358268903,1), (57267000,258587418706,0), (57550619,338994521828,0), (57783600,232630324081,1), 
  (57834119,18592035578,1), (57839159,57607173278,1), (59201100,262182009706,1), (59251619,213011019953,1), (59324580,257730247006,1), (59427000,286509688081,1), 
  (59535000,162155602456,1), (59540159,290909954528,0), (59751119,127540731203,1), (60302700,71629185706,0), (60618600,291733695331,1), (60669119,48143721203,0), 
  (60952500,191707288081,1), (60957659,126042655778,1), (61153200,304931966956,1), (61241159,164926452653,0), (61590719,355900949828,1), (61592580,161298430756,0), 
  (62092919,291331627703,1), (62370000,221258973706,1), (62375159,320461640153,1), (62545500,64094369956,0), (62570700,334483652581,0), (62658659,59153903,1), 
  (62724719,152149854203,0), (62869619,195976213703,0), (63421200,208500150706,1), (63504119,77695406828,1), (63510419,126464328953,1), (63792659,155594341403,0), 
  (64076159,194478138278,1), (64425719,26166352328,0), (64711080,298169395756,0), (64813500,326948836831,0), (64838700,238051836331,0), (64927919,320883313328,1), 
  (65278080,94418300131,0), (65488500,358129938706,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 117355419568, [
  (283500,153128512693,0), (485219,340939624334,0), (567119,62669892209,1), (582300,169160981068,0), (736319,115546918334,0), (850619,260199580334,0), 
  (1303319,151320011459,0), (1562400,66996582193,1), (1586819,348849699584,1), (1845900,102769675318,0), (1971119,65706531584,0), (2145899,209384506409,0), 
  (2254619,263236219709,0), (2538119,101479624709,1), (2551500,80026974568,1), (2696400,210088954693,1), (2821619,299009312834,1), (3064500,178976979568,0), 
  (3685500,223119347068,1), (4113900,29668137193,1), (5332500,105875441443,0), (5386619,187098042209,0), (5401800,58730997943,1), (5670119,25341447209,1), 
  (5953500,150017808943,1), (6237000,185790902068,1), (6398399,298039563284,0), (6466500,248967813943,0), (6520619,258644228459,0), (6535800,201823370443,1), 
  (6689819,311521254584,1), (6722219,15871082459,1), (6750000,284740907068,1), (6804119,96887633459,1), (7289219,51644175584,1), (7371000,328883274568,0), 
  (7532399,10299466409,1), (7540319,185537752709,1), (7799400,135432064693,1), (7815899,207829154534,0), (7823819,23781157709,1), (7856219,87417268709,0), 
  (7883820,267443419168,1), (7924619,261680867834,1), (8099399,46072559534,1), (8107319,221310845834,1), (8139719,284946956834,1), (8167320,303216512293,0), 
  (8491619,297453960959,1), (8505000,112689363943,0), (8775119,135697365959,0), (8933400,278524437193,1), (9017820,51249508543,1), (9018000,211639368943,0), 
  (9639000,255781736443,1), (10067400,62330526568,1), (10435320,230114974168,0), (10773000,39587825818,0), (11056500,75360918943,0), (11071800,55620294193,0), 
  (11355300,91393387318,1), (11623619,221315783459,1), (11907119,59559188459,1), (12335400,348515271568,0), (12351899,134727616409,1), (12420000,281630203318,0), 
  (12703320,157013436043,0), (12703500,317403296443,0), (12757619,292861969709,0), (12959219,50088823709,0), (13202399,8744114534,1), (13210319,183982400834,1), 
  (13311119,62595827834,1), (13324500,2259380818,1), (13469400,132321360943,1), (13485899,206273802659,1), (13493819,22225805834,0), (13526219,85861916834,1), 
  (13623300,18291849193,0), (13809719,283391604959,1), (13837500,101209385818,1), (14445119,134142014084,0), (15254820,119684991043,0), (16020900,94992915943,0), 
  (16388820,262777363543,0), (16726500,72250215193,0), (17010000,108023308318,0), (17239500,171200220193,1), (17293619,219760431584,0), (17308800,124055776693,1), 
  (17860619,255533524709,1), (18144119,93776929709,1), (18305399,330701952659,1), (18373500,314292592693,0), (18427619,291306617834,0), (18442800,267148149193,1), 
  (18588899,168945357659,1), (18596819,344183643959,0), (18656820,189675825418,1), (18711119,129550022834,0), (18880319,182427048959,0), (18912719,246063159959,0), 
  (19196219,84306564959,0), (19264619,258570164084,1), (19278000,34921770193,1), (19447319,218200142084,1), (19479719,281836253084,0), (19576800,50954238568,1), 
  (19730819,56443547084,0), (19790820,332768197918,1), (20006399,78734948909,0), (20014319,253973235209,1), (20046719,317609346209,0), (20074320,9255007918,1), 
  (20398619,330116350334,0), (20556900,308076122818,0), (20682119,168359755334,1), (20710800,194046611068,0), (20840400,343849215943,1), (20924820,116574287293,1), 
  (21208320,152347380418,1), (21844800,337138983568,1), (21974400,127655305318,1), (22059000,60770237068,0), (22342320,295439752918,1), (22963500,140685697693,0), 
  (22978800,120945072943,0), (23193000,203862609568,1), (23262300,156718166068,1), (23476320,79245842293,1), (23530619,253978172834,0), (23814000,248004977068,0), 
  (23814119,92221577834,0), (24097619,289751265959,1), (24299219,46978119959,0), (24381119,127994670959,0), (24542399,5633410784,1), (24550319,180871697084,1), 
  (24582719,244507808084,0), (24610320,222338214793,0), (24610500,23441792068,1), (24825899,203163098909,1), (24866219,82751213084,0), (25109399,41406503909,1), 
  (25218119,95258217209,0), (25231500,67584159568,0), (25376400,197646139693,0), (25392899,238936192034,0), (25676399,77179597034,0), (25684319,252417883334,0), 
  (25967819,90661288334,1), (26000219,154297399334,0), (26027820,41917397293,0), (26352119,166804403459,0), (26510400,340738512193,0), (26664300,226709000443,0), 
  (26878320,149236676668,1), (26878500,309626537068,0), (27499500,353768904568,0), (28633500,137574993943,0), (28917119,54893132834,1), (29146500,236524998943,0), 
  (29200619,252422820959,0), (29215800,189380555443,0), (29429820,111908231668,0), (29767500,280667366443,1), (29767619,288195914084,1), (30051119,126439319084,0), 
  (30349800,332472927943,1), (30495899,201607747034,1), (30503819,17559750209,1), (30536219,81195861209,0), (30563820,255000604168,0), (30779399,39851152034,1), 
  (30819719,278725549334,1), (31062899,237380840159,1), (31070819,53332843334,1), (31171619,291232553459,0), (31185000,100246548943,1), (31329900,230308529068,0), 
  (31346399,75624245159,0), (31483800,116279017318,1), (31629899,273153933284,0), (31697820,38806693543,0), (31738619,327005646584,1), (31913399,111397338284,1), 
  (32022119,165249051584,0), (32305619,3492456584,0), (32831820,181899066043,1), (33115320,217672159168,1), (33453000,27145010818,1), (33881400,192980084068,0), 
  (34587000,170237383318,0), (34885800,186269851693,0), (35100000,269187388318,1), (35154119,89110874084,1), (35169300,222042944818,1), (35383320,144570621043,1), 
  (35437619,286640562209,1), (35721000,313329755818,1), (36004500,349102848943,1), (36004619,322413655334,0), (36149400,119878545943,0), (36206219,79640509334,1), 
  (36234000,52993477693,0), (36288119,160657060334,0), (36303300,5849034193,0), (36449399,38295800159,1), (36457319,213534086459,1), (36489719,277170197459,1), 
  (36517320,287662993543,0), (36517500,88766570818,1), (36732899,235825488284,1), (37016399,74068893284,1), (37024319,249307179584,0), (37125119,127920606584,1), 
  (37138500,132908938318,0), (37299899,271598581409,0), (37307819,87550584584,0), (37408619,325450294709,0), (37437300,148941406693,0), (37623719,348716383709,1), 
  (37651500,231858943318,1), (37692119,163693699709,1), (37907219,186959788709,1), (38259119,199466792834,1), (38272500,276001310818,1), (38571300,292033779193,0), 
  (38785500,15665032693,0), (39834900,225642473443,0), (40202820,34140637918,1), (40540500,202899772693,0), (40824119,87555522209,1), (40839300,218932241068,1), 
  (41053500,301849777693,1), (41107619,285085210334,1), (41122800,254705334193,1), (41391119,123328615334,0), (41958000,22478955193,0), (42187500,85655867068,1), 
  (42241619,356631396584,0), (42410819,50222139584,1), (42470820,320325382918,1), (42471000,121428960193,1), (42686399,72513541409,0), (42694319,247751827709,1), 
  (42726719,311387938709,0), (42977819,85995232709,1), (43092000,165571327693,0), (43253399,108286634534,1), (43293719,347161031834,1), (43520400,331406400943,0), 
  (43544819,121768325834,0), (43577219,185404436834,0), (43604820,104131472293,0), (43645619,381752834,1), (43888320,139904565418,1), (44212619,36154845959,1), 
  (44226000,308663700193,0), (44370900,79439397193,1), (44524800,324696168568,0), (44738820,247223844793,1), (44739000,48327422068,1), (45360000,92469789568,0), 
  (45658800,108502257943,1), (45873000,191419794568,0), (46156320,66803027293,1), (46777619,283529858459,0), (46922400,42110952193,0), (47007000,334512167068,1), 
  (47061119,121773263459,1), (47344619,319302951584,0), (47911619,355076044709,0), (48056400,185203324693,1), (48072899,232714784534,0), (48113219,112302898709,0), 
  (48364319,246196475834,0), (48424500,154091349568,0), (48639899,268487877659,1), (48647819,84439880834,0), (49032119,160582995959,0), (49190400,328295697193,1), 
  (49206899,304260970784,1), (49214819,120212973959,1), (49344300,214266185443,0), (49473900,4782507193,0), (49490399,142504375784,1), (49773899,340034063909,0), 
  (49781819,155986067084,0), (49882619,34599494084,0), (50478300,357358557943,1), (50607900,147874879693,1), (50692320,279886234168,0), (50975820,315659327293,1), 
  (51612300,141164647318,0), (52109820,99465416668,1), (52447500,268224551443,0), (52731000,303997644568,1), (52731119,120217911584,0), (52875900,74773341568,0), 
  (52960500,7888273318,1), (53029800,320030112943,0), (53865000,87803733943,1), (53865119,191764097834,1), (54026399,69402837659,0), (54066719,308277234959,0), 
  (54148619,30007502834,1), (54309899,266932525784,1), (54377820,26363878543,0), (54378000,186753738943,0), (54432119,227537190959,0), (54593399,105175930784,1), 
  (54601319,280414217084,1), (54633719,344050328084,1), (54985619,356557332209,1), (55143900,1671803443,1), (55269119,194800737209,1), (55443899,338478712034,0), 
  (55484219,218066826209,1), (55511820,169456251043,0), (55552619,33044142209,1), (55727399,176722117034,1), (55735319,351960403334,1), (55767719,56310231209,1), 
  (55795320,205229344168,0), (56119619,68817235334,0), (56403119,266346923459,1), (56431800,30734664193,0), (56561400,180537269068,1), (56646000,113652200818,1), 
  (56929320,348321716668,1), (58401000,300886940818,1), (58699800,316919409193,0), (58829400,107435730943,1), (58914000,40550662693,1), (59251619,351965340959,1), 
  (59818500,120466123318,1), (59963400,250528103443,1), (60271319,278858865209,1), (60331320,59026267918,1), (60554819,117102270209,0), (60870719,18981786209,0), 
  (60952500,263558495818,1), (61113899,336923360159,0), (61121819,152875363334,0), (61154219,216511474334,0), (61380900,70107285943,0), (61437719,54754879334,1), 
  (61506119,229018478459,1), (62073119,264791571584,0), (62231400,177426565318,0), (62356619,103034976584,1), (62385300,63397053568,0), (62599500,146314590193,1), 
  (63220500,190456957693,0), (63519300,206489426068,1), (63733500,289406962693,0), (64867500,73213052068,1), (64936800,26068608568,1), (65150820,307882567918,0), 
  (65205119,188653394084,1), (65488500,117355419568,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 65867532074, [
  (6480,315319309649,1), (22680,409600296449,1), (29160,659052074024,1), (29279,720039385237,1), (45360,753333060824,0), (51840,1002784838399,0), 
  (68040,38368910924,1), (74520,287820688499,0), (90720,382101675299,1), (97200,631553452874,1), (113400,725834439674,0), (119880,975286217249,0), 
  (119999,348807999712,0), (136080,10870289774,1), (142560,260322067349,1), (158760,354603054149,1), (165240,604054831724,1), (181440,698335818524,0), 
  (188039,335058689137,0), (204120,1042068582899,0), (210600,232823446199,0), (226800,327104432999,1), (233280,576556210574,1), (249480,670837197374,1), 
  (255960,920288974949,0), (278759,1022524217887,1), (294840,299605811849,1), (301320,549057589424,1), (324000,892790353799,1), (340200,987071340599,1), 
  (346680,177826203899,0), (346799,1008774907312,1), (362880,272107190699,1), (369360,521558968274,1), (385560,615839955074,0), (392040,865291732649,0), 
  (408240,959572719449,0), (414720,150327582749,0), (430920,244608569549,0), (437400,494060347124,0), (437519,637543521787,0), (453600,588341333924,0), 
  (460080,837793111499,0), (476280,932074098299,0), (498960,217109948399,0), (505440,466561725974,0), (505559,623794211212,0), (521640,560842712774,1), 
  (528120,810294490349,0), (544320,904575477149,1), (550800,95330340449,0), (567000,189611327249,1), (573480,439063104824,1), (596160,782795869199,0), 
  (596279,252562825687,0), (612360,877076855999,0), (618840,67831719299,1), (635040,162112706099,0), (641520,411564483674,0), (657720,505845470474,1), 
  (664200,755297248049,0), (664319,238813515112,1), (680400,849578234849,0), (686880,40333098149,0), (703080,134614084949,0), (709560,384065862524,0), 
  (725760,478346849324,0), (732240,727798626899,0), (748440,822079613699,0), (754920,12834476999,1), (755039,926279043862,0), (800280,700300005749,0), 
  (816480,794580992549,0), (822960,1044032770124,0), (823079,912529733287,1), (839160,79616842649,0), (861840,423349607024,0), (868320,672801384599,0), 
  (884520,767082371399,0), (891000,1016534148974,0), (913680,301569999074,1), (913799,541298347762,0), (929880,395850985874,1), (936360,645302763449,1), 
  (959040,989035527824,0), (975240,24619600349,0), (981720,274071377924,1), (981839,527549037187,0), (997920,368352364724,1), (1004400,617804142299,0), 
  (1027080,961536906674,0), (1043280,1055817893474,0), (1065960,340853743574,0), (1072440,590305521149,1), (1072559,156317651662,1), (1088640,684586507949,0), 
  (1095120,934038285524,1), (1111320,1028319272324,1), (1117800,219074135624,1), (1134000,313355122424,0), (1140480,562806899999,1), (1140599,142568341087,1), 
  (1156680,657087886799,0), (1179360,1000820651174,1), (1202040,285856501274,1), (1208520,535308278849,0), (1224720,629589265649,0), (1231200,879041043224,1), 
  (1231319,830033869837,0), (1247400,973322030024,1), (1253880,164076893324,0), (1270080,258357880124,0), (1276560,507809657699,1), (1292760,602090644499,0), 
  (1299240,851542422074,1), (1299359,816284559262,0), (1315440,945823408874,1), (1321920,136578272174,0), (1338120,230859258974,0), (1344600,480311036549,0), 
  (1360800,574592023349,1), (1367280,824043800924,1), (1383480,918324787724,0), (1389960,109079651024,0), (1390079,445053173737,0), (1406160,203360637824,1), 
  (1428840,547093402199,0), (1435320,796545179774,0), (1451520,890826166574,1), (1458000,81581029874,1), (1458119,431303863162,0), (1474200,175862016674,0), 
  (1480680,425313794249,0), (1496880,519594781049,0), (1503360,769046558624,1), (1519560,863327545424,1), (1526040,54082408724,0), (1542240,148363395524,0), 
  (1548720,397815173099,1), (1548839,60072477637,0), (1564920,492096159899,0), (1571400,741547937474,0), (1594080,26583787574,0), (1610280,120864774374,0), 
  (1616760,370316551949,1), (1616879,46323167062,0), (1632960,464597538749,1), (1639440,714049316324,0), (1655640,808330303124,1), (1662120,1057782080699,1), 
  (1678320,93366153224,0), (1684800,342817930799,0), (1701000,437098917599,1), (1707480,686550695174,1), (1707599,733788695812,1), (1723680,780831681974,1), 
  (1730160,1030283459549,0), (1746360,65867532074,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 392853221524, [
  (113400,38544064399,0), (234900,813775877524,1), (235019,403368746162,1), (1265339,456775085687,1), (1401419,890904901037,0), (1595700,873501389524,0), 
  (1935900,888432767524,0), (2285939,479172152687,0), (2422019,913301968037,1), (3816839,512767753187,1), (4837439,535164820187,1), (5103000,616823891524,0), 
  (5216400,262514734399,0), (5337900,1037746547524,1), (6066900,299843179399,0), (6504419,1002890236037,0), (7038900,34544588149,0), (7379219,560148215162,1), 
  (7388939,591157487687,0), (7481279,346816151987,1), (7525019,1025287303037,0), (7767900,374500069399,1), (7889519,571346748662,1), (8618400,411828514399,0), 
  (9930719,616140882662,1), (9940439,647150155187,0), (10032779,402808819487,1), (10076519,3421121162,1), (10206000,840794561524,0), (11169900,523813849399,1), 
  (11471339,680745755687,0), (12141900,258515258149,0), (12584279,458801486987,0), (12992519,683332083662,0), (14353200,355569215149,1), (15033719,728126217662,0), 
  (15043439,759135490187,1), (15135779,514794154487,1), (15309000,1064765231524,1), (16272900,747784519399,0), (17585219,784118885162,1), (17860500,98891717149,1), 
  (17973900,822441409399,0), (18095519,795317418662,0), (18824400,859769854399,0), (19125839,848723758187,0), (19261919,204994724162,0), (19456200,579539885149,1), 
  (20282519,227391791162,0), (20646900,631799708149,1), (20647019,851310086162,0), (21813419,260987391662,0), (22688219,896104220162,1), (22697939,927113492687,1), 
  (22834019,283384458662,1), (22963500,322862387149,1), (23076900,1046412079399,0), (23198519,907302753662,1), (23927400,5881675024,0), (24228839,960709093187,0), 
  (24364919,316980059162,0), (24899400,818441933149,1), (25385519,339377126162,1), (25628400,80538565024,1), (25749900,855770378149,1), (26478900,117867010024,1), 
  (26916419,372972726662,0), (27110700,915495890149,0), (27450900,930427268149,0), (27791219,1008089555162,0), (27893279,794757491987,0), (28066500,546833057149,0), 
  (28301400,967755713149,0), (28301519,1019288088662,0), (29662200,1027481225149,0), (30002400,1042412603149,1), (30342719,1064082222662,1), (30444779,850750159487,1), 
  (30618000,658818392149,0), (31581900,341837680024,0), (33169500,770803727149,0), (33282900,416494570024,1), (33404400,113867533774,1), (33404519,53414574287,0), 
  (34133400,453823015024,1), (34434839,106820913812,1), (34570919,540950729162,1), (34765200,173593045774,1), (35105400,188524423774,0), (35721000,882789062149,1), 
  (35834400,528479905024,1), (35956019,109407241787,0), (37122419,596943396662,0), (37316700,285578380774,0), (37656900,300509758774,0), (38272500,994774397149,1), 
  (38385900,640465240024,0), (38507400,337838203774,1), (38507519,165399909287,0), (39537839,218806248812,1), (39673919,652936064162,1), (39868200,397563715774,0), 
  (40650779,1074720829487,0), (40694519,675333131162,0), (40824000,28900882774,0), (40937400,752450575024,1), (41058900,449823538774,0), (42419700,509549050774,0), 
  (42759900,524480428774,1), (43100219,266186710787,1), (43109939,297195983312,1), (43202279,52854647612,1), (43246019,731325798662,0), (43488900,864435910024,0), 
  (45311400,636465763774,0), (45661439,353188650812,0), (45753779,108847315112,0), (45927000,252871552774,1), (46162019,333377911787,0), (47522700,733519720774,0), 
  (47862900,748451098774,1), (48212939,409181318312,1), (48478500,364856887774,1), (48713519,389370579287,1), (49879919,876906734162,1), (50764439,465173985812,0), 
  (51030000,476842222774,1), (51265019,445363246787,0), (52431419,932899401662,0), (52625700,957490390774,1), (53306219,490157380787,0), (54545400,271846845649,1), 
  (54846839,554762253812,0), (54982919,988892069162,0), (55517400,6548254399,0), (56003519,1011289136162,1), (56133000,700812892774,1), (57534419,1044884736662,0), 
  (57728700,103602211399,1), (58555019,1067281803662,0), (58797900,458489070649,0), (58919400,155862034399,0), (58919519,613341249287,1), (59648400,495817515649,0), 
  (59949839,666747588812,0), (60970439,689144655812,0), (61062779,444803320112,1), (61106519,45415621787,0), (61471019,669333916787,0), (62501339,722740256312,0), 
  (62831700,327572881399,0), (63521939,745137323312,0), (63658019,101408289287,1), (63787500,1036768897774,0), (65723400,454489594399,1), (66165779,556788655112,0), 
  (66339000,70895383399,0), (66452400,794445075649,0), (67302900,831773520649,1), (67740419,190996557287,1), (67934700,551543551399,1), (68274900,566474929399,0), 
  (68615219,826113385787,0), (68717279,612781322612,0), (68890500,182880718399,0), (69125400,603803374399,1), (70826400,678460264399,0), (71166719,882106053287,0), 
  (71555400,1018415745649,1), (72405900,1055744190649,1), (72707339,946710926312,1), (72843419,302981892287,0), (73377900,790445599399,0), (73718219,938098720787,1), 
  (73727939,969107993312,0), (73820279,724766657612,1), (73864019,325378959287,0), (73993500,406851388399,1), (75589200,887499556399,0), (76658400,164527566274,1), 
  (77508900,201856011274,0), (77946419,414967227287,1), (78140700,999484891399,1), (78480900,1014416269399,0), (78923279,836751992612,1), (79209900,276512901274,1), 
  (79331400,1051744714399,1), (80497919,470959894787,1), (80692200,33611377024,0), (81032400,48542755024,0), (81474779,892744660112,0), (81518519,493356961787,1), 
  (81648000,742807393399,1), (82611900,425826681274,0), (82913339,92822746937,0), (83924219,84210541412,0), (84070019,549349629287,0), (84199500,854792728399,0), 
  (84312900,500483571274,1), (84434400,197856535024,1), (85795200,257582047024,0), (86751000,966778063399,0), (86986019,151401742412,0), (87714900,649797351274,1), 
  (89027219,196195876412,0), (89415900,724454241274,0), (89537519,207394409912,0), (90703919,694930564787,1), (90898200,481552717024,1), (91238400,496484095024,0), 
  (91578719,252188543912,1), (91588439,283197816437,0), (91724519,717327631787,0), (91967400,836439576274,0), (93255419,750923232287,1), (93449700,593538052024,1), 
  (94139939,339190483937,0), (94232279,94849148237,0), (94276019,773320299287,0), (94518900,948424911274,0), (94640519,319379744912,0), (95369400,985753356274,1), 
  (95806919,806915899787,0), (96001200,705523387024,1), (96341400,720454765024,1), (96681719,364173878912,0), (96691439,395183151437,1), (96783779,150841815737,1), 
  (96827519,829312966787,0), (96957000,336860554024,1), (97920900,19879841899,1), (98222339,428778751937,1), (98358419,862908567287,1), (98892900,832440100024,1), 
  (99242939,451175818937,0), (99335279,206834483237,0), (99508500,448845889024,1), (99743400,869768545024,0), (99743519,431365079912,0), (100773839,484771419437,0), 
  (101104200,929494057024,0), (101784719,476159213912,1), (101794439,507168486437,0), (102060000,560831224024,0), (102173400,206522066899,0), (102295019,487357747412,1), 
  (103023900,243850511899,0), (103461419,974893902287,1), (103995900,1056410770024,0), (104336219,532151881412,0), (104345939,563161153937,1), (104611500,672816559024,1), 
  (104846519,543350414912,1), (105876839,596756754437,0), (106207200,75605877649,1), (106547400,90537255649,0), (106887719,588144548912,1), (106897439,619153821437,0), 
  (106989779,374812485737,1), (107276400,430492736899,1), (107398019,599343082412,0), (109585019,31417454912,1), (109714500,896787229024,0), (109949400,239851035649,0), 
  (110979839,708742089437,0), (111310200,299576547649,0), (111990719,700129883912,0), (112092779,486797820737,0), (112136519,87410122412,1), (112266000,1008772564024,0), 
  (112379400,654463406899,1), (112501019,711328417412,0), (113229900,691791851899,0), (113667419,121005722912,0), (113861700,411561882649,0), (115052400,463821705649,1), 
  (115052519,767321084912,0), (116082839,820727424437,1), (116218919,176998390412,0), (116413200,523547217649,1), (117103439,843124491437,0), (117195779,598783155737,0), 
  (117239519,199395457412,0), (117369000,154884384649,0), (117604019,823313752412,1), (118332900,915762521899,1), (119645219,868107886412,0), (119747279,654775823237,0), 
  (119791019,255388124912,1), (119920500,266869719649,0), (120033900,990419411899,1), (120884400,1027747856899,0), (121516200,747517887649,0), (121856400,762449265649,1), 
  (122472000,378855054649,1), (123737339,988705426937,1), (123873419,344976392912,0), (124067700,859503222649,1), (124407900,874434600649,1), (124850279,766761158237,0), 
  (125136900,136531232524,0), (125258400,911763045649,0), (125258519,991291754912,0), (126959400,986419935649,0), (127401779,822753825737,1), (127445519,423366127412,0), 
  (127810019,1047284422412,0), (129170700,5615043274,0), (129510900,20546421274,1), (130126500,714811059649,0), (130361400,57874866274,1), (130361519,25418240537,0), 
  (131090400,397830347524,1), (131391839,78824580062,0), (131527919,512954395412,1), (132402719,70212374537,0), (132412439,101221647062,1), (132912900,169860201274,0), 
  (134273700,229585713274,0), (134613900,244517091274,1), (135229500,938781729649,0), (135464400,281845536274,1), (135464519,137403575537,0), (136494839,190809915062,1), 
  (137515439,213206982062,1), (137894400,696457907524,1), (138015900,393830871274,0), (138016019,193396243037,1), (138744900,733786352524,1), (139182419,680932397912,1), 
  (139376700,453556383274,0), (139716900,468487761274,1), (140159279,24858313862,0), (140203019,703329464912,0), (140567400,505816206274,1), (140567519,249388910537,0), 
  (141597839,302795250062,1), (141928200,565541718274,0), (142268400,580473096274,1), (142608719,294183044537,1), (142618439,325192317062,0), (142710779,80850981362,0), 
  (143847900,957757022524,0), (144149339,358787917562,1), (144285419,792917732912,1), (145306019,815314799912,0), (145435500,308864220274,1), (145548900,1032413912524,0), 
  (146700839,414780585062,1), (147371400,804443766274,0), (147711719,406168379537,1), (147721439,437177652062,0), (147813779,192836316362,1), (147857519,871307467412,0), 
  (147987000,420849555274,0), (148100400,66540398149,1), (148221900,841772211274,0), (148222019,417366913037,0), (148950900,103868843149,1), (149252339,470773252562,0), 
  (150409019,927300134912,0), (150538500,532834890274,0), (152134200,1013483058274,0), (152814719,518153714537,0), (152916779,304821651362,0), (154355339,582758587562,1), 
  (154685700,47609543899,1), (155468279,360814318862,0), (155512019,1039285469912,0), (155641500,756805560274,1), (155876400,99869366899,0), (155876519,585344915537,1), 
  (156605400,439824848149,0), (157927439,661148322062,0), (158019779,416806986362,1), (158427900,211854701899,1), (159594419,51014888537,1), (160128900,286511591899,1), 
  (160571279,472799653862,0), (160744500,980776230274,1), (160979400,323840036899,0), (160979519,697330250537,1), (161708400,663795518149,1), (162009839,750736590062,0), 
  (162145919,107007556037,0), (162680400,398496926899,1), (163122779,528792321362,0), (163166519,129404623037,0), (163296000,14902715899,1), (163530900,435825371899,1), 
  (164697419,163000223537,0), (165231900,510482261899,0), (165572219,798117052037,1), (165581939,829126324562,1), (165718019,185397290537,0), (165960900,850437743149,1), 
  (167112839,862721925062,1), (167248919,218992891037,0), (168123719,854109719537,1), (168133439,885118992062,1), (168225779,640777656362,0), (168269519,241389958037,1), 
  (168633900,659796041899,0), (168634019,865308253037,0), (169362900,999751523149,0), (169800419,274985558537,1), (169994700,719521553899,1), (170334900,734452931899,1), 
  (170684939,941111659562,1), (170821019,297382625537,0), (170950500,350858720899,0), (171185400,771781376899,0), (171914400,33878008774,1), (172215839,974707260062,0), 
  (172546200,831506888899,0), (172886400,846438266899,1), (173226719,966095054537,1), (173328779,752762991362,0), (173502000,462844055899,1), (173615400,108534898774,1), 
  (173736900,883766711899,0), (174465900,145863343774,1), (175097700,943492223899,0), (175778219,1022087722037,1), (175924019,409367960537,0), (176053500,574829390899,1), 
  (176166900,220520233774,0), (176288400,995752046899,0), (176288519,1033286255537,1), (177017400,257848678774,1), (177318839,8833745687,1), (177454919,442963561037,0), 
  (178431779,864748326362,0), (178605000,686814725899,0), (178840019,11420073662,1), (180006419,498956228537,0), (180200700,89604044524,0), (180540900,104535422524,1), 
  (180881219,56214207662,1), (180890939,87223480187,0), (180983279,920740993862,1), (181027019,521353295537,0), (181156500,798800060899,0), (181391519,67412741162,1), 
  (183092400,216520757524,1), (183534779,976733661362,1), (183708000,910785395899,0), (183821400,556476238774,1), (183942900,253849202524,1), (183943019,123405408662,0), 
  (184671900,593804683774,0), (185643900,328506092524,0), (185993939,199208815187,1), (186372900,668461573774,0), (187223400,705790018774,0), (187855200,425560049524,1), 
  (188195400,440491427524,0), (188535719,224192210162,1), (188545439,255201482687,0), (188637779,10860146987,0), (189045900,477819872524,0), (189046019,235390743662,0), 
  (189774900,817775353774,0), (190076339,288797083187,1), (191087219,280184877662,0), (191096939,311194150187,0), (191362500,168882551524,0), (191475900,892432243774,0), 
  (193638719,336177545162,1), (193648439,367186817687,1), (193740779,122845481987,1), (193914000,280867886524,0), (194148900,701790542524,1), (196465500,392853221524,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 1323993475351, [
  (244739,514642735688,0), (1731240,329522224501,0), (3143999,1461893503613,1), (4837439,1673690952938,1), (5484899,2052660584363,1), (8489999,2811050158613,0), 
  (10587899,106915388738,1), (11098080,314715274651,1), (13592999,865304962988,1), (14288400,2068695953101,0), (15043439,1015777109813,0), (15553739,1144560245063,1), 
  (15690780,2632811709151,0), (17845380,1564596041401,1), (18452999,2091811012988,1), (18695999,2153136315488,1), (20146439,2303608462313,0), (21247380,48127963276,1), 
  (23555999,146065817363,1), (28885799,1491134118863,0), (32148900,1382785776226,0), (33551280,1946901532276,0), (35705880,878685864526,1), (35721000,3185749669726,1), 
  (39107880,2595794334526,0), (43337819,1258062418463,1), (43757399,2010666083738,1), (44194799,2121051628238,1), (46762499,2769055657988,0), (46819080,2176471469026,0), 
  (48440819,2545893770963,0), (48723239,3048310940063,1), (51411780,1260991355401,0), (51622499,761985159863,0), (51865499,823310462363,1), (53315939,973782609188,1), 
  (53566380,192775687651,0), (53581500,2499839492851,0), (53963399,1352752240613,1), (54400799,1463137785113,0), (55312740,1505368242001,1), (56968380,1909884157651,1), 
  (56968499,2111141814863,0), (58418939,2261613961688,0), (61828499,104071316738,1), (64032239,444651901313,1), (64679580,1490561292151,0), (67174499,1453227971738,1), 
  (67869900,10965422476,0), (68624939,1603700118563,0), (69272280,575081178526,1), (71426880,2740442058901,0), (71442000,1813929315976,0), (72034499,2679734021738,1), 
  (73173240,819458065126,1), (76507319,3161813113463,0), (81610319,1216067917838,1), (82467299,2079057127613,0), (82540080,804651115276,1), (83933939,2233617627938,0), 
  (85730400,2558631793726,0), (87132780,3122747549776,0), (87132899,22926387488,0), (87570299,133311931988,0), (89287380,2054531882026,1), (89302500,1128019139101,0), 
  (91033740,133547888251,1), (91816319,558154074713,1), (92689380,538063803901,0), (96919319,1845985427213,1), (100400580,118740938401,0), (102022319,3133816779713,1), 
  (102441899,652843896863,1), (103590900,1872721616851,0), (104993280,2436837372901,0), (105203999,1349908168613,0), (106897439,1561705617938,0), (107147880,1368621705151,0), 
  (107407739,1690488753188,1), (107544899,1940675249363,1), (110306999,2637739521113,0), (110549880,3085730175151,1), (112647899,3228506601863,1), (115409999,691994325488,0), 
  (117613739,1032574910063,1), (120755999,2041150980488,0), (121451400,1186811439976,1), (122206439,2191623127313,0), (122716739,2320406262563,0), (124985819,2461904769713,1), 
  (125008380,682711528276,0), (125615999,34080482363,0), (130718999,1321911834863,1), (136048799,2666980136363,1), (139311900,500901263101,1), (140294819,3091822279088,1), 
  (140714280,1065017019151,0), (142868880,3230377899526,0), (142884000,2303865156601,0), (145397819,1146077083463,1), (145817399,1898680748738,0), (146254799,2009066293238,0), 
  (146270880,1713909821401,0), (150500819,2433908435963,0), (150783239,2936325605063,0), (153925499,711325127363,1), (155603819,488163240338,1), (155886239,990580409438,1), 
  (156023399,1240766905613,1), (158574780,379106842276,0), (158785499,1937831177363,1), (159028499,1999156479863,1), (160744500,1617954979726,1), (160989239,2278411761938,1), 
  (161126399,2528598258113,1), (162475740,623483728876,0), (169234499,1341242636738,1), (171195239,1620497918813,1), (171332399,1870684414988,0), (171842580,608676779026,1), 
  (175032900,2362657457476,1), (176435280,2926773213526,0), (178589880,1858557545776,1), (179197499,622003491113,1), (179440499,683328793613,0), (180336240,3171150100126,0), 
  (180890939,833800940438,0), (181991880,342089467651,0), (185993939,2121632292938,0), (188773319,2391913935338,0), (189630299,21326596988,1), (189703080,3156343150276,1), 
  (192893400,1676747280601,1), (194295780,2240863036651,0), (194295899,1198772404988,1), (196450380,1172647368901,0), (196465500,246134625976,1), (198196740,2485239923251,1), 
  (198979319,1734000092213,0), (199852380,2889755838901,1), (204082319,3021831444713,0), (204501899,540858561863,0), (204939299,651244106363,1), (207506999,1299248136113,0), 
  (207563580,2470432973401,1), (209185319,1076086249088,1), (209467739,1578503418188,1), (210753900,990837103726,1), (212156280,1554952859776,0), (212609999,2587079488613,1), 
  (214310880,486737192026,0), (214326000,2793800997226,1), (216057240,1799329746376,1), (217712880,2203845662026,1), (217712999,641334292988,1), (219163439,791806439813,1), 
  (222572999,1867840342988,0), (222815999,1929165645488,1), (224266439,2079637792313,0), (225424080,1784522796526,1), (227675999,3155671695488,0), (227918999,3216996997988,0), 
  (229369439,133892596688,0), (230016780,869042682901,1), (232171380,3034403563276,1), (232186500,2107890820351,1), (232778999,1209926499863,1), (233917740,1113419569501,0), 
  (235573380,1517935485151,0), (237251819,1692005591588,1), (242354819,2979836944088,0), (243211799,609249605738,0), (243284580,1098612619651,1), (244678439,763810106063,1), 
  (247877280,183132506026,1), (248314799,1897080958238,1), (250031880,2348493386401,0), (250047000,1421980643476,1), (251778240,427509392626,1), (252560819,2321923100963,1), 
  (253417799,3184912310738,0), (253433880,832025308276,1), (255985499,599339792363,0), (257663819,376177905338,0), (257946239,878595074438,0), (258083399,1128781570613,1), 
  (258520799,1239167115113,1), (261145080,412702442776,1), (263049239,2166426426938,0), (264335400,2166683121226,1), (265948499,3113677194863,1), (266191499,3175002497363,1), 
  (267892380,1662583209526,0), (267907500,736070466601,1), (268726799,581253271988,1), (269638740,2975175763876,0), (272744939,1379729448563,1), (276154499,2455763351738,1), 
  (278358239,2796343936313,1), (278495399,3046530432488,0), (279005580,2960368814026,1), (282950939,721815605438,0), (283598280,2044888700401,1), (285752880,976673032651,1), 
  (285768000,50160289726,1), (286603499,1859174811113,0), (287499240,2289265587001,0), (288053939,2009646957938,0), (289154880,2693781502651,1), (291463499,3085680861113,1), 
  (296866080,2274458637151,1), (300056400,794862767476,0), (301039319,1622014757213,0), (301458780,1358978523526,0), (303613380,290762855776,1), (303628500,2597826660976,0), 
  (305359740,1603355410126,0), (306999299,539258771363,1), (307015380,2007871325776,1), (312102299,1827090123863,0), (316630739,2754349435688,0), (317205299,3114921476363,0), 
  (319319280,673068346651,0), (319772999,529348957988,0), (321223439,679821104813,0), (321489000,1911916484101,1), (323220240,917445233251,0), (324875880,1321961148901,1), 
  (326326439,1967652457313,0), (326836739,2096435592563,1), (326973899,2346622088738,0), (329978999,3105011662988,1), (331429439,21907261688,0), (334838999,1097941164863,1), 
  (335081999,1159266467363,0), (335777400,2656618961851,1), (337042739,1438521749438,1), (339311819,1580020256588,0), (339334380,2152519050151,0), (339349500,1226006307226,0), 
  (339941999,2385772517363,1), (340184999,2447097819863,0), (341080740,231535056376,1), (341635439,2597569966688,1), (342736380,636050972026,0), (346738439,651824771063,0), 
  (349517819,922106413463,0), (350447580,216728106526,1), (353637900,1970708784976,0), (355040280,2534824541026,0), (357194880,1466608873276,1), (357210000,540096130351,0), 
  (359723819,264192570338,0), (360596880,3183717343276,1), (365246399,2304627588113,0), (365683799,2415013132613,1), (368251499,3063017162363,0), (368308080,2764394477776,0), 
  (370212239,108695896313,0), (370786799,469267936988,1), (373354499,1117271966738,1), (374804939,1267744113563,1), (375055380,780698696401,0), (375070500,3087762501601,1), 
  (375315239,1396527248813,1), (376801740,2093291250751,1), (378457380,2497807166401,1), (378457499,2405103319238,0), (383560499,459358123613,1), (385658399,988799901863,0), 
  (389358900,598888431226,1), (390113939,1897661622938,0), (390624239,2026444758188,0), (390761280,1163004187276,1), (392893319,2167943265338,1), (392915880,94788519526,0), 
  (393523499,2973695526113,0), (394662240,1407381073876,0), (397996319,222198069713,1), (398626499,1027950330488,0), (400319939,1239747779813,1), (403099319,1510029422213,0), 
  (403956299,2373018631988,0), (405422939,2527579132313,1), (407219400,3146554802476,0), (408202319,2797860774713,0), (408621780,477094010401,0), (408621899,316887891863,1), 
  (409059299,427273436363,0), (410776380,2642454890776,0), (412522740,721470897001,0), (413305319,852115579088,1), (413724899,1604719244363,1), (414178380,1125986812651,0), 
  (416729999,2363108818613,0), (421832999,417363622988,0), (421889580,706663947151,0), (423511319,194201735963,0), (423930899,946805401238,0), (425079900,2460644625601,0), 
  (426692999,1643869672988,0), (428636880,1956544713901,1), (428652000,1030031970976,0), (428896739,1984450257563,0), (429471299,2345022298238,0), (430383240,35560720126,1), 
  (432038880,440076635776,0), (433489439,3143498474813,0), (433999739,38705061938,0), (434136899,288891558113,0), (436898999,985955829863,1), (439102739,1326536414438,1), 
  (439750080,20753770276,1), (442001999,2273787182363,1), (442244999,2335112484863,1), (442940400,1774734448726,1), (444205739,2614367766938,0), (447104999,328041986738,1), 
  (448243740,2583227091376,0), (448798439,539839436063,0), (449899380,2987743007026,0), (451577819,810121078463,0), (457537799,2960941640738,0), (457610580,2568420141526,0), 
  (460800900,1088824271851,1), (461783819,152207235338,1), (462203399,904810900613,0), (462640799,1015196445113,1), (464357880,584724360151,0), (464373000,2891788165351,1), 
  (466104240,1897316914501,1), (466886819,1440038587838,0), (467743799,2303027797613,0), (467759880,2301832830151,0), (472272239,3230287109438,0), (472846799,357282601988,0), 
  (475414499,1005286631738,1), (477949799,1645113954488,0), (478661400,402914094976,0), (480063780,967029851026,1), (480274499,2231792681738,1), (482233500,2205877988476,0), 
  (483052799,2932945306988,1), (485620380,1615922653276,1), (485620499,347372788613,1), (487070939,497844935438,1), (487581239,626628070688,1), (487718399,876814566863,1), 
  (490480499,1573878838613,0), (490723499,1635204141113,1), (492821399,2164645919363,1), (497276939,3073507640438,0), (497924280,281119674151,1), (500056319,110212734713,0), 
  (500078880,2446480554526,1), (500094000,1519967811601,1), (500686499,915964995488,0), (500929499,977290297988,1), (503480880,930012476401,1), (507482939,2415593797313,1), 
  (510262319,2685875439713,0), (511119299,315288101363,1), (511192080,510689610901,0), (512585939,469848601688,0), (514382400,2264670289351,1), (515784780,2828786045401,0), 
  (515784899,1492733909363,1), (516222299,1603119453863,1), (517954500,834057634726,1), (519685740,3073162932001,0), (520887899,2780565261863,1), (521325299,2890950806363,1), 
  (521341380,244102299526,0), (523892999,305378287988,1), (525990899,834820066238,1), (529052580,3058355982151,1), (530674319,1370047753463,1), (534098999,2881040992988,0), 
  (535799880,1074660200776,0), (535815000,148147457851,0), (536059739,3160296275063,1), (536196899,176906223113,1), (536634299,287291767613,1), (537546240,2387252755126,1), 
  (541299899,1464737575613,1), (544061999,2161801847363,0), (546913080,2372445805276,0), (549407999,277381954238,0), (550103400,892849935601,0), (551505780,1456965691651,0), 
  (553637819,698135743463,0), (553660380,388750023901,1), (553675500,2695813829101,1), (554267999,1503888004238,1), (555406740,1701342578251,1), (557062380,2105858493901,1), 
  (558740819,1985967095963,0), (559370999,2791719356738,0), (561064439,3003516806063,0), (564700799,903211110113,1), (564773580,1686535628401,0), (567963900,206939758726,1), 
  (569366280,771055514776,0), (571520880,2936416395151,1), (573267240,1015432401376,0), (574049819,2615884605338,1), (574469399,134911722488,0), (577474499,893301296738,1), 
  (579435239,1172556578813,1), (579572399,1422743074988,0), (580009799,1533128619488,0), (584538239,2460387931313,0), (585112799,2820959971988,1), (587226780,85145337901,1), 
  (587437499,174062151113,0), (587680499,235387453613,1), (589381380,2250506218276,1), (589396500,1323993475351,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 3227803741024, [
  (2895480,3207750070849,1), (3389699,56614273262,1), (4353599,2028178310012,0), (5347739,1512776174687,1), (9433919,1349236109537,0), (10206000,2751866067274,1), 
  (11202840,596883087124,0), (12491939,1669555643687,0), (13595580,1800289939849,1), (15309000,2513897230399,0), (18941580,627110239849,0), (19391400,383376232024,1), 
  (21250199,448562945762,0), (23208239,1904724847187,1), (24044580,389141402974,1), (25515000,2037959556649,1), (29755199,1867043855762,0), (30352439,2061504316187,1), 
  (30961980,282133193974,1), (34250580,3146780277349,0), (36064980,44164357099,0), (39110699,840511618262,1), (41068739,2296673519687,0), (41167980,3039772068349,1), 
  (43136280,1608359518474,0), (44372340,666873921499,1), (45154919,2133133454537,0), (47615699,2258992528262,1), (48212939,2453452988687,1), (48239280,1370390681599,1), 
  (49475340,428905084624,0), (51811499,759944391137,1), (54578340,190936247749,1), (56476980,2325865557724,0), (56971080,1394343100474,1), (56971199,1232460290762,0), 
  (57935099,3204024327512,0), (58684500,2107950391024,0), (58929239,2688622192187,1), (59681340,3186543958999,0), (62074080,1156374263599,0), (63015419,2525082127037,0), 
  (65476199,2650941200762,0), (68890500,1632012717274,0), (69671999,1151893063637,1), (72280080,680436589849,0), (74831699,1624408963262,1), (76789739,3080570864687,0), 
  (77383080,442467752974,1), (77626080,2740833437974,1), (80875919,2917030799537,1), (81408780,1440381515974,0), (83178900,2259130593274,0), (83336699,3042889873262,0), 
  (83933939,3773785562,1), (86511780,1202412679099,0), (87532499,1543841736137,0), (87747840,260927082124,0), (87832080,2264895764224,1), (91614780,964443842224,0), 
  (92692199,2016357635762,0), (92935080,2026926927349,1), (93656099,754345124387,1), (94650239,238942989062,1), (94749480,2157887555224,0), (98038080,1788958090474,0), 
  (98736419,75402923912,1), (99852480,1919918718349,0), (101794439,395722458062,1), (105392999,1935790408637,1), (107163000,1464034714774,1), (110058480,1443981044599,1), 
  (110552699,2408306308262,1), (111245400,2567090264524,1), (116348400,2329121427649,0), (116596919,467351596412,1), (117369000,988097041024,0), (119057699,593210670137,0), 
  (119654939,787671130562,0), (120758580,36520913599,0), (122472000,750128204149,1), (123253499,2327739081137,1), (126104580,2096917761724,0), (128413199,2800254980762,1), 
  (129377099,1538242469387,0), (129887280,796465839724,0), (131207580,1858948924849,1), (131657400,1615214917024,0), (132678000,274190530399,0), (134457419,859300268912,0), 
  (136310580,1620980087974,1), (136918199,985159342637,1), (137515439,1179619803062,1), (137781000,36221693524,1), (141329340,2612619117124,0), (141413580,1383011251099,0), 
  (146432340,2374650280249,0), (147237599,1930191141887,0), (148231739,1414789006562,1), (148330980,1276003042099,0), (150299280,3078167040349,1), (151535340,2136681443374,1), 
  (153433980,1038034205224,0), (154778699,1377108015137,1), (155375939,1571568475562,0), (155402280,2840198203474,1), (156638340,1898712606499,0), (158974499,3111636426137,0), 
  (159031080,3102119459224,1), (160505280,2602229366599,0), (161741340,1660743769624,1), (163639980,562096531474,0), (164134080,2864150622349,0), (164826900,1685205751399,0), 
  (165098099,2322139814387,1), (165847500,344181364774,1), (166092239,1806737679062,0), (166844340,1422774932749,0), (169237080,2626181785474,1), (170178419,1643197613912,0), 
  (174340080,2388212948599,0), (175032900,1209268077649,1), (176834999,270008550512,0), (183468780,3148157874724,1), (184789080,977064411724,1), (188038919,2035146286412,0), 
  (188571780,2910189037849,1), (189892080,739095574849,0), (190341900,495361567024,0), (190499699,2161005360137,0), (191096939,2355465820562,1), (194995080,501126737974,1), 
  (199855199,1134473122637,1), (201813239,2590635024062,0), (203880780,2196282527224,1), (205116840,1254796930249,1), (205201080,25189064224,1), (205899419,2427094958912,1), 
  (207015480,156149692099,0), (207509580,2458203782974,1), (208360199,2552954032637,1), (208957439,2747414493062,0), (212555999,1053905895512,0), (212612580,2220234946099,0), 
  (214086780,1720344853474,0), (214326000,2933842236649,0), (217221480,2913788566474,1), (217715580,1982266109224,1), (217715699,1526421795137,0), (219429000,2695873399774,1), 
  (219673739,2982583696562,1), (224532000,2457904562899,1), (226220699,2944902705137,1), (229635000,2219935726024,0), (230416499,1445854568012,1), (233267580,333148735474,0), 
  (233717400,89414727649,0), (235576199,1918370467637,1), (236540099,656357956262,0), (237050280,2266273361599,1), (237534239,140955820937,0), (238127580,1030390761724,0), 
  (238370580,95179898599,0), (238820400,3085022438899,0), (241620419,3210992303912,0), (244081199,103274829512,0), (244678439,297735289937,1), (247256280,1790335687849,0), 
  (248276999,1837803240512,0), (248576580,2852818772974,0), (252359280,1552366850974,0), (253595340,610881253999,1), (254400599,1048306628762,0), (255493980,2745810563974,0), 
  (257462280,1314398014099,0), (258698340,372912417124,0), (261091080,1576319269849,0), (261941699,495223502012,0), (263801340,134943580249,1), (265699980,2269872890224,0), 
  (266137499,2229751913012,0), (266194080,1338350432974,0), (268904340,3130551291499,0), (270802980,2031904053349,1), (271297080,1100381596099,0), (271297199,2702267812637,0), 
  (272261099,1440255301262,0), (273010500,1813988886649,1), (273255239,924853165937,0), (274007340,2892582454624,0), (276400080,862412759224,0), (277341419,761313100787,0), 
  (279802199,887172174512,0), (280399439,1081632634937,1), (283216500,1338051212899,0), (286606080,386475085474,1), (288319500,1100082376024,0), (289157699,3094216485137,0), 
  (290121599,1832203973762,0), (291115739,1316801838437,1), (291952080,2446871933599,0), (292401900,2203137925774,0), (295201919,1153261773287,1), (297662699,1279120847012,1), 
  (298259939,1473581307437,0), (298869480,2339863724599,0), (302073840,3200542125874,1), (303972480,2101894887724,1), (307018199,252588609512,0), (307176840,2962573288999,0), 
  (307982099,2224152646262,0), (308976239,1708750510937,0), (312364080,1494996586099,0), (313062419,1545210445787,1), (315523199,1671069519512,0), (316120439,1865529979937,1), 
  (319718999,172021382387,0), (321249780,3190152375349,0), (322485840,2248666778374,0), (324384480,1150019540224,1), (324878580,218497082974,1), (324878699,644537282012,0), 
  (325571400,2273128760149,0), (325842599,2616101318762,1), (326592000,932104373524,1), (326836739,2100699183437,1), (327588840,2010697941499,1), (330674400,2035159923274,0), 
  (331695000,694135536649,1), (332691840,1772729104624,1), (333980939,2257478652437,0), (335084580,2976135957349,1), (335777400,1797191086399,1), (336798000,456166699774,1), 
  (337579499,563970054887,1), (340187580,2738167120474,0), (340430580,1802956257349,1), (340880400,1559222249524,1), (342739199,1036485954512,0), (343703099,3008049991262,1), 
  (345290580,2500198283599,1), (345533580,1564987420474,1), (345983400,1321253412649,1), (347004000,3213805574149,1), (348783419,2329107790787,0), (349316280,264535498474,1), 
  (351244199,2454966864512,0), (352107000,2975836737274,0), (352450980,1457979211474,0), (354419280,26566661599,0), (355439999,955918727387,0), (355655340,2318657612749,1), 
  (355739580,1089049746724,1), (360599699,1428434627012,1), (360842580,851080909849,1), (362557739,2884596528437,1), (364625280,2784205535974,1), (365945580,613112072974,0), 
  (366643919,2721056463287,1), (368254080,3046126791724,1), (369104699,2846915537012,1), (369701939,3041375997437,0), (372862980,506103863974,1), (373300499,1347867399887,1), 
  (378460199,1820383299512,0), (379152900,1391244247024,0), (379424099,558370788137,1), (380418239,42968652812,1), (381170340,1128813428374,0), (383563080,2332220281099,1), 
  (384255900,1153275410149,1), (384504419,3113005135787,1), (386273340,890844591499,1), (386965199,5287661387,0), (387562439,199748121812,1), (388666080,2094251444224,1), 
  (390379500,2807858734774,1), (391160999,1739816072387,1), (394012080,921071744224,0), (394461900,677337736399,1), (396320699,2212331972012,1), (399115080,683102907349,1), 
  (399564900,439368899524,1), (400585500,2331921061024,0), (402897780,2616227533474,1), (404667900,201400062649,0), (404825699,397236333887,1), (405422939,591696794312,0), 
  (406032480,576094698349,1), (408000780,2378258696599,1), (409021499,2131764744887,1), (409236840,1436773099624,1), (411135480,338125861474,1), (414181199,2604280644512,0), 
  (414339840,1198804262749,0), (415145099,1342268133137,0), (416139239,826865997812,1), (416238480,100157024599,0), (418206780,1902321022849,0), (419442840,960835425874,0), 
  (419527080,2964804107974,1), (420225419,663325932662,0), (422686199,789185006387,0), (426444480,2857795898974,1), (426938580,1926273441724,1), (429648840,484897752124,0), 
  (431547480,2619827062099,1), (432041699,2996229317012,1), (433005599,1734216805637,1), (437837400,271390897024,0), (438858000,2163943058524,0), (439854840,8960078374,0), 
  (440546699,1181133678887,1), (442247580,1212366931099,1), (442940400,33422060149,1), (444742499,2915662089887,0), (447350580,974398094224,1), (448043400,3029029771399,0), 
  (450866099,2126165478137,1), (451376280,1972311857224,0), (452453580,736429257349,0), (454167000,1450036547899,1), (455946419,1447223277662,1), (456479280,1734343020349,0), 
  (457799580,2796826105474,0), (458249400,2553092097649,0), (458407199,1573082351387,1), (459004439,1767542811812,1), (459613980,2927786733349,1), (462602999,74034214262,1), 
  (466685280,1258405346599,1), (467762699,546550113887,0), (469720739,2002712015312,0), (469819980,2451849059599,0), (473024340,78950912749,1), (473108580,2082919594849,1), 
  (475417080,1282357765474,0), (476267699,1965031023887,1), (476864939,2159491484312,1), (476891280,782467672849,0), (478127340,3074558623999,1), (480025980,1975911385849,1), 
  (480463499,465982886762,0), (480520080,1044388928599,1), (482233500,1757996219149,0), (485128980,1737942548974,0), (485623199,938498786387,1), (486315900,2861051768899,0), 
  (491667419,2231120622662,1), (493436340,2360652113374,0), (494128199,2356979696387,0), (495829080,330482417974,1), (500932080,92513581099,0), (501624900,2147145258274,1), 
  (504447599,68434947512,0), (504957780,1090427344099,1), (505441739,2786609360312,1), (506278080,2152910429224,0), (506727900,1909176421399,1), (507748500,568152034774,0), 
  (509527919,2623069295162,0), (510060780,852458507224,1), (511988699,2748928368887,0), (512585939,2943388829312,1), (512851500,330183197899,1), (516184499,1249880231762,1), 
  (522308099,460383620012,0), (523302239,3178558032812,1), (523401480,1569964546474,1), (526605840,2430642947749,1), (526690080,1201035081724,1), (527388419,3015017967662,0), 
  (528504480,1331995709599,1), (529849199,3140877041387,0), (530446439,101760953687,0), (530472780,3134159707849,0), (534044999,1641828904262,0), (534101580,162504415474,1), 
  (535575780,2896190870974,1), (536811840,1954705273999,0), (539204580,3158112126724,0), (539204699,2114344803887,0), (540168599,852332292512,1), (541162739,336930157187,1), 
  (545000400,1741198418899,0), (545248919,173390092037,0), (547709699,299249165762,0), (548306939,493709626187,1), (549410580,2682174452974,0), (551905499,2033777576762,0), 
  (554513580,2444205616099,1), (556227000,3157812906649,1), (557065199,2506293476387,1), (558029099,1244280965012,0), (559859580,1271025916099,1), (560309400,1027291908274,0), 
  (561330000,2919844069774,1), (563109419,565338764537,1), (566167439,885658298687,0), (566433000,2681875232899,1), (569765999,2425726249262,0), (569981340,2024696108374,0), 
  (570065580,795088242349,0), (571879980,926048870224,1), (575084340,1786727271499,1), (575889599,1636229637512,0), (576883739,1120827502187,1), (580187340,1548758434624,0), 
  (580969919,957287437037,1), (582085980,450111196474,0), (582580080,2752165287349,1), (583430699,1083146510762,1), (584027939,1277606971187,0), (587188980,212142359599,1), 
  (587626499,2817674921762,0), (587683080,2514196450474,0), (589157280,2014306357849,0), (589396500,3227803741024,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 10942331952949, [
  (89939,10731806098712,0), (1858860,5131637087974,0), (3402000,6332268995449,0), (3486420,11199974262874,1), (3680939,12969438996212,1), (3788820,1448747527624,0), 
  (4252500,5179753256074,1), (4342439,844434229337,0), (4436939,3115766417462,0), (4531439,5387098605587,1), (5287439,9545591068712,1), (5381939,11816923256837,1), 
  (5687939,9163023883712,0), (6111360,13381223432974,1), (6123600,2644218629449,0), (6137820,267346681999,1), (6137939,1963250678087,0), (6742620,8789223295249,1), 
  (6988439,8393075329337,1), (7082939,10664407517462,1), (8505000,13429339601074,1), (8589420,4284879826624,0), (8648939,10270607235587,1), (8891820,8545818133249,0), 
  (9026939,5343770946212,1), (9877439,11773595597462,0), (9940439,13287817056212,1), (10349939,9118091496212,1), (10363860,7618644736099,1), (10376100,10893804974449,0), 
  (10790939,5705476665587,0), (10995120,3026644598374,0), (11214360,6466128996724,0), (11226600,9741289235074,0), (11240820,7364417287624,0), (11641439,12135301316837,0), 
  (11991420,13686981910999,1), (12293820,3935755175749,1), (12491939,4552960926212,0), (13144320,2783239436374,0), (14642820,2754354330124,0), (17094420,6771887474749,0), 
  (17860500,751666467949,1), (17950439,5636473356212,0), (18800939,12066298007462,0), (19651439,4483957616837,1), (19840439,9026621993087,0), (20501939,10913782268087,1), 
  (20596439,13185114456212,1), (20690939,1444281602462,0), (21352439,3331441877462,0), (21446939,5602774065587,0), (21541439,7874106253712,0), (21649320,5270247084499,1), 
  (22113000,9001252812949,1), (22697939,11650031531837,0), (23147939,4450258326212,1), (23548439,4067691141212,0), (23971860,3190557947974,1), (23984100,6465718186324,1), 
  (23998320,4088846238874,0), (23998439,10880082977462,0), (24808439,6327790232462,0), (24834600,5313202446949,1), (24943439,5569074774962,1), (25186439,1400953943087,0), 
  (25249439,2915175401837,0), (25453620,11458207112749,0), (25599420,9258895122874,0), (26036939,7830778594337,1), (26099939,9345000053087,0), (26365500,3238674116074,1), 
  (26449920,8106379383499,1), (26752320,12367317690124,1), (27359939,11605099144337,0), (27737939,6678262854962,1), (27800939,8192484313712,0), (28224360,11440144292974,1), 
  (28250820,12338432583874,0), (28588439,13108087506212,0), (28651439,610143923087,1), (28855620,6848144155249,1), (29087100,13562788791949,1), (29438939,5525747115587,1), 
  (29706120,5695628415874,0), (29851920,3496316425999,1), (30154320,7757254732624,0), (30352439,13469793225587,1), (30618000,11488260461074,0), (30702420,2343800686624,1), 
  (31004820,6604738993249,1), (32503320,6575853886999,1), (33108120,1085565458374,1), (33958620,13945214760874,0), (35721000,4573166024824,0), (35810939,541140613712,1), 
  (36661439,6970965264962,1), (37511939,13400789916212,0), (37579860,12774636201724,1), (37606320,13672924492624,1), (38362439,5818449525587,0), (38551439,10361113901837,1), 
  (39123000,13975268109199,0), (39212939,12248274176837,1), (39307439,507441323087,1), (39401939,2778773511212,1), (39509820,9091746641374,1), (39707939,124874138087,1), 
  (40063439,4665933786212,0), (40157939,6937265974337,1), (40558439,6554698789337,0), (41408939,12984523440587,1), (41858939,5784750234962,0), (42668939,1232457489962,0), 
  (42695100,9134702003824,1), (42709320,6757830056374,0), (42709439,12214574886212,1), (43046939,10317786242462,1), (43109939,11832007701212,1), (43375500,8212689412324,0), 
  (43519439,7662282141212,1), (43960439,4249667310587,0), (44369939,79941750587,1), (45661439,3097151571212,1), (46070939,12939591053087,1), (46084860,1249478807974,1), 
  (46448939,8012754763712,1), (46511939,9526976222462,1), (46716120,10669643712124,1), (46921439,5357250662462,1), (46935360,96963068599,0), (46961820,995251359499,0), 
  (47299439,430414373087,1), (47566620,9517127972749,1), (47712420,7317815982874,1), (48212939,8374460483087,0), (48478500,1297594976074,1), (48865320,10426238550124,0), 
  (50968620,4907065015249,0), (51187860,8346549413599,0), (51819120,3754549275874,0), (52731000,9547181321074,1), (53117820,4663659853249,0), (53671439,9457972913087,0), 
  (54521939,1875632522462,0), (55372439,8305457173712,0), (55452600,5859130955074,1), (55466820,3482259007624,0), (55561439,12848121549962,1), (56222939,723116783087,1), 
  (56317439,2994448971212,0), (56411939,5265781159337,1), (56983500,3784602624199,1), (57167939,9424273622462,1), (57370320,12913246198249,0), (58018439,1841933231837,1), 
  (58418939,1459366046837,0), (59692860,10833557061724,0), (59705100,96552258199,0), (59719320,11731845352624,1), (59813939,2960749680587,0), (60569820,10579329613249,0), 
  (60569939,7119242143712,1), (60664439,9390574331837,0), (60907439,5222453499962,0), (60970439,6736674958712,1), (61174620,5089041184624,1), (61820939,13166499609962,0), 
  (62230439,8996774049962,1), (62608439,4069937760587,1), (63931439,7844258310587,0), (63945360,5070978364849,0), (63971820,5969266655749,1), (64781939,261917919962,0), 
  (64795860,3918462625474,0), (64822320,4816750916374,0), (65572920,11139315539749,0), (65875320,1388088804499,0), (66073439,3279127740587,1), (66339000,5119094532949,1), 
  (66725820,235573065124,1), (68224320,206687958874,0), (69048360,12168048970474,0), (69060600,1431044166949,0), (70675920,4224221103499,1), (72382439,10792464821837,1), 
  (72450360,7557986012974,1), (73300860,6405470273599,1), (73313100,9680630511949,0), (73327320,7303758564499,0), (74083439,9639949082462,1), (74177939,11911281270587,0), 
  (74844000,7606102181074,0), (74928420,12473807448499,1), (75028439,4328940879962,0), (75122939,6600273068087,1), (75428939,3946373694962,1), (75878939,10758765531212,1), 
  (76823939,5447757328712,1), (77579820,1541179867624,0), (77579939,9606249791837,0), (77674439,11877581979962,0), (77980439,9223682606837,1), (78184620,10063056480874,0), 
  (78416100,2765536075699,1), (78430320,388664128249,0), (78767939,127120757462,0), (79035120,8910540741499,0), (79096500,1843523484199,1), (79681439,8071166867462,1), 
  (80090939,3901441307462,1), (80468939,12986770059962,0), (80941439,10331265958712,1), (81319439,5404429669337,1), (81382439,6918651128087,1), (81791939,2748925568087,1), 
  (81805860,8892477921724,0), (82642439,9178750219337,1), (83287620,3147962044624,1), (83433420,948650054749,1), (83735820,5209588361374,0), (84199500,8940594089824,1), 
  (84586320,4057072621999,0), (86058360,3129899224849,1), (86689620,12550064128999,1), (86921100,5252543723824,1), (86935320,2875671776374,0), (88536420,8045720660374,1), 
  (88541939,6849647818712,0), (90242939,5697132079337,0), (90310860,11379485569849,0), (91161360,10226969830474,1), (91173600,13502130068824,0), (91187820,11125258121374,1), 
  (91282439,2657456064962,0), (91943939,4544616339962,1), (92038439,6815948528087,1), (92788920,2283141963499,0), (92794439,10974440991212,0), (93091320,6544080270124,0), 
  (93289439,12863205994337,0), (93644939,3392100600587,1), (95440320,5362679424499,0), (95440439,4510917049337,1), (96290820,4210163685124,0), (96290939,10940741700587,1), 
  (96628439,9043953056837,1), (97041420,10532728308499,1), (97141439,3358401309962,1), (97478939,1461612666212,0), (97891920,9380212569124,1), (97951439,12818273606837,1), 
  (98329439,7891437317462,0), (98392439,9405658776212,1), (99242939,1823318385587,1), (99652439,11665757867462,1), (99666360,12713977478599,0), (100030439,6738921578087,1), 
  (100297620,8121977340874,1), (100502939,4083417476837,1), (100516860,11561461739224,1), (100529100,824456935699,1), (100543320,12459750030124,1), (100943939,670802646212,0), 
  (101148120,6969461601499,0), (101293920,4770149611624,0), (101596320,9031087918249,1), (102446820,7878572178874,0), (104795820,6697171333249,0), (105400620,1206882904624,1), 
  (106396920,11867220217249,1), (106402439,1754315076212,0), (107252939,8184139727462,0), (108103439,601799336837,1), (108171360,1188820084849,1), (109021860,36304345474,1), 
  (109142939,11574288364337,1), (109653120,9456469249624,0), (110649420,6104641520374,0), (110654939,5879108248712,1), (110843939,10421772624962,0), (110951820,10365579826999,1), 
  (111415500,84420513574,0), (111505439,12308932899962,1), (111599939,568100046212,0), (112000439,185532861212,1), (113286600,11561050928824,0), (113395439,1686916494962,1), 
  (113905620,3693890552749,1), (114110939,8875456603712,0), (114137100,10408535189449,0), (114245939,8116741146212,1), (114488939,3948620314337,0), (114551939,5462841773087,1), 
  (114756120,2541374813374,1), (114817500,9486522597949,1), (114901920,342062823499,0), (115339439,10378444965587,0), (115752420,13201712125999,1), (117040439,9225929226212,0), 
  (117512939,6570425124962,0), (117539100,5798472231949,1), (118377360,1370796254224,1), (118403820,2269084545124,1), (118741439,8073413486837,0), (118804439,9587634945587,1), 
  (119456820,12852587475124,1), (120004920,7439133429124,0), (122410620,6180898200874,0), (122629860,9620382599224,1), (124257420,1676554732249,0), (126882360,3857803902349,0), 
  (126894600,7132964140699,1), (127664939,8366115896837,0), (128812320,174914341999,1), (129010439,2672540509337,0), (129276000,3905920070449,1), (129460439,9484932345587,1), 
  (129554939,11756264533712,0), (130405439,4173924143087,1), (130711439,1520024769962,1), (131147100,1370385443824,1), (131161320,13005678538249,0), (131255939,10603748794337,1), 
  (131561939,7949849421212,0), (131971439,3780123861212,0), (132011820,11853162798874,1), (132011939,750076215587,0), (132412439,367509030587,1), (132762420,4163562380374,1), 
  (132862439,7179900866837,1), (133064820,8424500686999,1), (133199939,5283112223087,1), (133915320,7271984947624,0), (134963939,5644817942462,1), (135373439,1475092382462,0), 
  (135413820,7243099841374,1), (136223939,7904917033712,1), (136601939,2978080744337,1), (136664939,4492302203087,0), (137014920,12413148725374,0), (137317320,2661921990124,1), 
  (137781000,6392927718574,0), (138167820,1509406250749,0), (139639860,582232853599,0), (140502600,2704877352574,1), (140516820,328005405124,1), (142117920,5498054289124,0), 
  (142420320,9758992595749,0), (144742860,7679303459224,0), (144755100,10954463697574,0), (144863939,1383622879337,1), (145374120,3087303321499,1), (146286000,8879935366699,1), 
  (146470439,11971939993712,0), (147226439,2118267414962,1), (147320939,4389599603087,0), (147721439,4007032418087,0), (148571939,10436857069337,1), (149007600,5191885000699,1), 
  (149422439,2854516678712,1), (149626620,11336889666499,1), (149831939,12696956160587,1), (149872439,9666908514962,0), (150209939,7770119871212,1), (150272939,9284341329962,1), 
  (150538500,3117356669824,0), (150622920,7985061937249,0), (150722939,2084568124337,0), (151060439,187779480587,0), (151123439,1702000939337,0), (151389000,1964840930449,0), 
  (151473420,6832546197874,1), (151973939,8131825590587,1), (152761439,13047428783087,0), (153233939,10391924681837,0), (153260100,13441471345699,1), (153274320,11064599398249,0), 
  (154110600,12288955606324,1), (154124820,9912083658874,1), (154875420,2222483240374,1), (156028320,5330905807624,1), (157500360,4403732410474,1), (158377320,4149504961999,1), 
  (158982120,12671381575249,0), (159983939,480481890587,0), (161752860,12653318755474,0), (162615600,763798212574,0), (163385939,12187615453712,0), (163574939,2718114788087,0), 
  (164146500,12701434923574,1), (164230920,3556975149124,1), (164236439,4605275063087,0), (165086939,11035099714337,0), (165181439,13306431902462,0), (165275939,1565599048712,0), 
  (165581939,12923864717462,1), (166031939,5724091511837,0), (166432439,5341524326837,0), (166882320,6636512610124,1), (166976939,413083309337,0), (167487120,1146224181499,0), 
  (167692439,7601623418087,1), (167827439,6842907960587,0), (168070439,2674787128712,0), (168337620,14005873483999,1), (168583439,11001400423712,1), (168983939,10618833238712,0), 
  (169249500,5786340487324,1), (169393439,6449107678712,1), (169636320,902819019499,1), (169771439,1522271389337,0), (170243939,12878932329962,1), (170621939,7952096040587,0), 
  (171094439,5296591939337,0), (171120600,3250805860699,1), (171134820,873933913249,1), (171535439,1883977108712,0), (171958860,12835294924849,0), (171985320,13733583215749,0), 
  (172590120,8243294787124,0), (172735920,6043982797249,1), (173502000,23761790449,1), (173586420,4891467057874,1), (173888820,9152405364499,0), (175360860,8225231967349,0), 
  (176211360,7072716227974,1), (176237820,7971004518874,1), (177838920,13141053402874,0), (177844439,9397314189962,0), (178605000,7120832396074,1), (179613360,2462653270474,0), 
  (180395939,662458059962,1), (180463860,1310137531099,0), (181095120,10730302435249,1), (181246439,7092282711212,1), (182007000,2510769438574,1), (182191439,1781274508712,1), 
  (182285939,4052606696837,0), (182857500,1358253699199,1), (183442439,7828531974962,1), (183892439,628758769337,0), (183986939,2900090957462,1), (184716360,9559723876099,1), 
  (184728600,12834884114449,1), (184742820,10458012166999,0), (184742939,7058583420587,1), (184837439,9329915608712,1), (185347620,4967723738374,1), (185552939,2506290675587,0), 
  (185579100,11682368375074,1), (185593439,13488408071837,0), (185930939,11591619428087,0), (185993939,13105840886837,1), (186403439,8936115326837,1), (186443939,5906067681212,1), 
  (186646320,5876834315749,0), (186844439,5523500496212,0), (187110000,9607840044199,0), (187253939,1353774936212,1), (187496820,4724318576374,0), (188482439,2856763298087,0), 
  (188545439,4370984756837,1), (188954939,201259196837,0), (188995320,4695433470124,1), (189332939,9286587949337,0), (189395939,10800809408087,1), (189831600,5919789678199,0), 
  (190183439,1704247558712,1), (190246439,3218469017462,1), (190450620,12064794343999,1), (191362500,3845261347324,1), (191446920,8712966614749,0), (191749320,12973904921374,0), 
  (193221360,12046731524224,0), (193247820,12945019815124,0), (193852620,7454731386499,1), (194071860,10894215784849,1), (194098320,11792504075749,1), (195615000,12094847692324,1), 
  (195704939,4301981447462,0), (196001820,7211326224499,1), (196465500,10942331952949,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 11871845027528, [
  (871319,6453353978314,0), (1306019,1193568697564,0), (1389179,4817455614214,0), (2285939,4225015666114,1), (2551500,4956750591278,1), (2774819,3873913990189,1), 
  (3136439,3072499926739,1), (3517200,7010224889153,1), (5123700,2656276540403,0), (5569200,1448879099153,1), (5641679,13067041959214,1), (5709600,1068365966153,0), 
  (5947200,424420664153,0), (5974200,351245061653,0), (6560100,12775499529278,0), (6797700,12131554227278,1), (6824700,12058378624778,0), (7027319,12123500335189,1), 
  (7270200,10850981183528,1), (8085719,6018536845564,1), (9376319,8940361626439,0), (11279819,6360921638314,1), (11907000,7625734408778,1), (12022200,11984240185403,1), 
  (12321839,4637494983364,1), (12338219,255958148689,0), (12757500,5320702930028,0), (13628700,7630291836653,0), (13628819,3177782929564,1), (14479319,2025267190189,1), 
  (14914019,10777646951314,1), (15065100,3737349783653,1), (15302700,3093404481653,0), (15329700,3020228879153,0), (15764519,9625131211939,0), (15847679,13249018128589,0), 
  (15893939,13809093919864,1), (17003700,12495506566028,0), (17441219,7353028754314,0), (17881319,11427369274564,0), (18711000,3197647620653,0), (18731819,10274853535189,1), 
  (19249679,8638955171089,1), (19784819,8847929286439,0), (20017019,3862552515064,0), (20100179,7486439431714,0), (20635319,7695413547064,0), (20996939,6893999483614,1), 
  (22133819,5664790577689,1), (22719600,11016396558653,0), (23429700,9091878212903,1), (23502179,2876376474214,1), (23570100,8711365079903,0), (23807700,8067419777903,1), 
  (24269519,12112138860064,0), (24280200,6786846734153,1), (24352679,1723860734839,0), (24420600,6406333601153,1), (24658200,5762388299153,0), (24685200,5689212696653,0), 
  (25079339,1361923934614,0), (25249439,1131420786739,0), (25508700,3457356820403,0), (25946219,9840036402439,0), (26796719,8687520663064,0), (27236819,12761861183314,1), 
  (28066500,5866631438153,1), (28522019,6349560163189,0), (28605179,9973447079839,1), (28917000,3561599959403,1), (29331839,9611510279614,1), (29372519,5197044423814,0), 
  (30198719,4077457705564,1), (30352439,8228491392364,1), (30733200,3310042778528,0), (31489319,6999282486439,1), (31583700,1005011299778,1), (32339700,12968259471653,1), 
  (32339819,5846766747064,1), (32434200,12712144862903,1), (33163200,10736403595403,0), (33190200,10663227992903,1), (33754439,3618428434864,0), (33776100,9075317418653,0), 
  (34013700,8431372116653,1), (34604939,2465912695489,1), (34864200,6126340637903,1), (37027019,8836567811314,0), (37110179,12460454727964,1), (37645319,12669428843314,1), 
  (37960679,11307938988589,1), (38495819,11516913103939,1), (38687339,10946002188364,1), (38857439,10715499040489,1), (39123000,3925552298153,1), (39238200,8284058074778,0), 
  (39554219,5411949614314,0), (39973500,1620520819403,0), (40088700,5979026596028,0), (40844700,3930109726028,1), (40844819,8333774395189,1), (41290200,2722712284778,0), 
  (42140700,417680806028,1), (42213179,5545360291714,0), (42518700,13405387412903,0), (42939839,5183423491489,1), (43109939,4952920343614,1), (43131600,11744301236153,0), 
  (45097319,2571195698314,1), (46465679,13794946636714,1), (46777500,11204599073153,0), (47000819,14003920752064,0), (47362439,13202506688614,1), (48042839,12280494097114,0), 
  (48059219,7898957262439,1), (48212939,12049990949239,1), (48478500,6594536115653,0), (48909719,6746441523064,0), (49349700,8904125022278,1), (49349819,10820782043314,1), 
  (49795200,7696727581028,1), (50200200,6599093543528,1), (50200319,9668266303939,1), (50718179,8032367939839,0), (51050700,4294062064778,0), (51568679,6879852200464,1), 
  (51614939,7439927991739,0), (51901200,1989030586028,1), (52465439,6287412252364,1), (52724700,13769339751653,0), (53162219,983862826189,0), (53581500,6776512285028,1), 
  (54452819,3905687607064,1), (55282500,2166449327528,0), (55505819,2478763358314,0), (56133000,13873582890653,0), (56356319,1326247618939,1), (56547839,755336703364,1), 
  (56717939,524833555489,0), (56983500,11568551411903,0), (57098700,1914892146653,1), (58440600,12290229744278,0), (58705319,12155273952064,1), (59150700,10365711398528,1), 
  (59291100,9985198265528,0), (59555700,9268077361028,1), (59990519,5742972931939,0), (60001200,8060679919778,0), (60141600,7680166786778,0), (60406200,6963045882278,0), 
  (60800339,9004923048364,0), (60851700,5755648441028,0), (60992100,5375135308028,0), (62937000,9445496102528,0), (63787500,7140464623778,0), (64243019,13992559276939,1), 
  (64326179,3604281151714,1), (64638000,4835433145028,1), (64861319,3813255267064,1), (65603700,6888907442903,1), (66073439,1859325464239,1), (66339000,225370187528,1), 
  (66770219,10567941079939,1), (67304700,2278844485403,0), (68155200,13985978048528,0), (68578679,11853867496714,0), (68646600,12654182083028,0), (69497100,10349150604278,1), 
  (69761700,9632029699778,0), (70155839,10339414957114,0), (70325939,10108911809239,1), (70585200,7400173823528,0), (72292500,12114479920028,0), (72313319,7727187163939,0), 
  (73366319,6300262915189,1), (73598519,1314886143814,0), (73993500,7504416962528,0), (74578439,4346333112364,0), (74959200,9557891260403,1), (75275219,13054948728064,1), 
  (75694500,2894354005028,1), (76565700,5203942911653,0), (76660200,4947828302903,1), (77011200,3996545470403,1), (77151600,3616032337403,0), (77389200,2972087035403,1), 
  (77934179,13188359405464,0), (78830939,12595919457364,0), (79090200,12374189119778,1), (80378219,6139854291814,0), (80797500,3076330174403,0), (82103519,3801893791939,1), 
  (82721819,7634754823939,1), (82913339,7063843908364,1), (82954019,2649378052564,1), (83763839,5911328168989,1), (83780219,1529791334314,1), (83933939,5680825021114,1), 
  (85070819,4451616115189,1), (85165200,9921843599153,0), (85516200,8970560766653,0), (85656600,8590047633653,1), (85921200,7872926729153,1), (85921319,3299100375814,1), 
  (86366700,6665529287903,0), (86439179,1663202011714,1), (86771700,5567895250403,1), (86974319,1872176127064,1), (87165839,1301265211489,1), (87206519,10898964397564,1), 
  (87289679,510686272339,1), (87335939,1070762063614,1), (87824819,719660387689,0), (88445700,1031007895403,1), (88883219,8626861939939,1), (89323319,12701202460189,1), 
  (91003500,3440282513153,0), (91226819,10121762472064,1), (91542179,8760272617339,1), (91588439,9320348408614,1), (91854000,1135251034403,0), (92077319,8969246732689,0), 
  (92704500,12842384597528,0), (92819700,3188725332278,1), (94426319,5786108023939,0), (94871700,11639544584153,0), (95012100,11259031451153,1), (95711519,13385972045689,1), 
  (96100200,8310054670403,1), (96329819,3206668035814,1), (96521339,2635757120239,0), (96572700,7029481626653,1), (96691439,2405253972364,0), (96713100,6648968493653,0), 
  (96950700,6005023191653,1), (97388219,11113869588064,0), (98238719,9961353848689,1), (99508500,8414297809403,1), (99964019,7623393348814,1), (100047179,11247280265464,1), 
  (100773839,10885343465239,1), (100943939,10654840317364,1), (101324700,8162740628528,1), (101640719,5351290891189,0), (102491219,4198775151814,1), (102931200,3808792279778,0), 
  (103376700,2601394838528,0), (103517100,2220881705528,0), (103781700,1503760801028,0), (104299679,5484701568589,0), (104632200,13210894364153,1), (105067019,708298912564,1), 
  (105150179,4332185829214,1), (105196439,4892261620489,0), (105218100,11622983789903,0), (105455700,10979038487903,0), (105482700,10905862885403,0), (107163000,1681179542528,0), 
  (107183819,2510536975189,1), (108013500,13388313105653,1), (108034319,1358021235814,0), (108469019,10110400996939,1), (109402679,12581772174214,0), (109714500,8778250148153,0), 
  (109937819,12790746289564,1), (110129339,12219835373989,1), (110565000,6473218669403,1), (112286700,6477776097278,0), (112286819,9607607580814,1), (112732200,5270378656028,1), 
  (112804679,7971709216714,0), (112872600,4889865523028,0), (113137200,4172744618528,1), (113582700,2965347177278,0), (113655179,6819193477339,0), (113723100,2584834044278,0), 
  (113960700,1940888742278,1), (113987700,1867713139778,0), (114381839,6457256677114,1), (114433200,660315698528,0), (114551939,6226753529239,1), (114573600,279802565528,1), 
  (114811200,13648022305403,1), (116518500,4350163360028,1), (117369000,2045131881278,1), (117824519,11444892905689,0), (118219500,13752265444403,0), (118634339,694677980239,0), 
  (119501219,9172790448064,1), (120791700,11451791393528,1), (120791819,12094615228939,1), (121377600,9863880819278,1), (121736700,8890645306028,1), (122077019,5682314208814,1), 
  (122087700,7939362473528,1), (122160179,9306201125464,1), (122492700,6841728436028,1), (122886839,8944264325239,0), (123056939,8713761177364,0), (123078600,5253817861778,1), 
  (123316200,4609872559778,0), (123545819,8362659501439,1), (123737339,7791748585864,0), (125044319,6332036532064,1), (125874000,7019147177528,0), (125894819,5179520792689,0), 
  (126412679,3543622428589,0), (127309439,2951182480489,1), (127575000,2409084220028,0), (127798319,2600080804564,0), (128540700,4462558517903,1), (129391200,2157527039153,0), 
  (129882600,825731073653,1), (130147319,13429107137689,1), (130241700,13864660602278,1), (130592700,12913377769778,1), (130665179,11793208773589,0), (131443200,10608346291028,1), 
  (131515679,10640693034214,1), (131848200,9510712253528,0), (132242339,10278756233989,0), (132293700,8303314812278,0), (132412439,10048253086114,1), (134379000,11993162473778,0), 
  (136080000,7383099516278,0), (136535519,101711681314,0), (137045700,9436573814153,1), (137361719,12994290004939,1), (137781000,2773036558778,1), (138652319,1903949743939,0), 
  (138746700,4826510856653,1), (139238100,3494714891153,1), (139597200,2521479377903,1), (139937519,9503813765689,0), (140020679,13127700682339,1), (140326200,545738110403,1), 
  (140555819,13336674797689,1), (140747339,12765763882114,0), (140788019,8351298026314,1), (140798700,13277330108528,0), (140871179,11975184942964,0), (141406319,12184159058314,0), 
  (142027200,9947840194778,0), (142464719,6079195568689,1), (142884000,2955012728153,0), (142904819,10153536088939,1), (144190019,3741235068814,0), (145040519,2588719329439,1), 
  (145658819,6421580361439,0), (146286000,7747051855028,1), (146717219,316616871814,1), (147136500,5442020376278,0), (147157319,4390957392064,1), (147251700,9800526152903,0), 
  (147743100,8468730187403,0), (148007700,7751609282903,0), (148007819,3238441652689,0), (148102200,7495494674153,0), (148453200,6544211841653,0), (148525679,1602543288589,1), 
  (148593600,6163698708653,0), (148831200,5519753406653,0), (149376179,450027549214,0), (149444100,3858667229903,1), (149681700,3214721927903,1), (149708700,3141546325403,1), 
  (149911319,659001664564,1), (150154200,1934148884153,1), (153090000,3318965066903,1), (154163819,8908588009564,1), (154355339,8337677093989,1), (154791000,12721067151278,1), 
  (155205839,7185161354614,0), (155222219,2803624519939,1), (155641500,10416035672528,1), (155756700,762376407278,1), (156512700,12725624579153,1), (156512819,5725449300814,0), 
  (156607200,12469509970403,1), (156958200,11518227137903,1), (157098600,11137714004903,0), (157363200,10420593100403,0), (157457700,10164478491653,0), (157798019,13325313322564,0), 
  (157808700,9213195659153,1), (157949100,8832682526153,0), (158648519,12172797583189,0), (158731679,1784519457964,1), (159064200,5810530142903,1), (159266819,1993493573314,0), 
  (159458339,1422582657739,1), (159628439,1192079509864,0), (159887700,3578674266653,1), (160325219,9900695125564,0), (161595000,8292980363153,0), (161615819,12822519906439,0), 
  (162050519,7562734625689,0), (162668819,11395595657689,1), (162901019,6410218886314,1), (162984179,10034105802964,1), (163030439,10594181594239,0), (163519319,10243079918314,0), 
  (164146500,1377885926903,1), (164577719,4138116428689,1), (165017819,8212456948939,1), (165603600,2099564259278,0), (165868200,1382443354778,1), (166718700,13089576917903,1), 
  (167164200,11882179476653,1), (167236679,4271527106089,0), (167304600,11501666343653,1), (168392700,8552689562903,0), (168830219,12387702773689,0), (169680719,11235187034314,1), 
  (170950500,10961964180653,1), (171801000,8656932701903,1), (172024319,12730087566439,1), (172215839,12159176650864,0), (172256519,7744710795064,0), (172651500,6351901223153,0), 
  (172766700,10710406999778,0), (173082719,6625124076814,1), (173502000,4046869744403,1), (173617200,8405375521028,0), (174373319,9546948857689,1), (174467700,6100344042278,0), 
  (175809600,2463516598028,0), (176047200,1819571296028,0), (176074200,1746395693528,1), (176468339,6396597953989,1), (176519700,538998252278,1), (176660100,158485119278,1), 
  (176897700,13526704859153,1), (177127319,5814993130189,0), (177318839,5244082214614,0), (177488939,5013579066739,0), (177748200,11221673380403,1), (178185719,13722194682439,0), 
  (178625819,3784370160814,0), (179994179,995956057339,0), (180529319,1204930172689,0), (181156500,11325916519403,1), (181379819,52414433314,0), (182438219,7959615985564,1), 
  (182857500,6715853561903,0), (182878319,12033956505814,1), (183464100,9742563373028,1), (183728700,9025442468528,1), (183823200,8769327859778,0), (184174200,7818045027278,0), 
  (184314600,7437531894278,1), (184552200,6793586592278,1), (185024700,5513013548528,1), (185097179,8093026662964,1), (185402700,4488555113528,0), (185875200,3207982069778,1), 
  (185993939,7500586714864,0), (186015600,2827468936778,0), (186690719,2197037288689,0), (187541219,1044521549314,1), (187960500,6897829731278,1), (187981319,5118862069564,0), 
  (188811000,4592798252528,1), (189266519,12718726091314,1), (189661500,2287766773778,0), (189884819,2539422081439,0), (190076339,1968511165864,0), (190117019,11566210351939,1), 
  (190926839,815995426489,0), (191362500,11689868858153,1), (191477700,2036209592903,1), (191793719,9294107894314,0), (192679200,12792060323528,1), (193084200,11694426286028,1), 
  (193084319,12215932675189,0), (193934700,9389394807278,0), (194369519,5803631655064,1), (194498939,9987594362989,1), (194758200,7157538931028,1), (195179339,9065581771489,1), 
  (195608700,4852507452278,1), (196046219,3531529197439,0), (196465500,11871845027528,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 4382684431357, [
  (4327139,6153701203766,1), (10450739,12814029002891,0), (11941020,17747014310257,1), (16533720,15126557471257,0), (20860859,11525637723716,0), (22963500,16502297311732,0), 
  (24494400,7221512673607,1), (26025300,23162625110857,0), (29087100,4601055834607,1), (30618000,20542168271857,0), (33414239,6262886905391,0), (36476039,22203999342641,0), 
  (42559020,8684601075382,0), (42599639,3642430066391,0), (44089920,24625713512632,1), (45620820,15344928874507,0), (45661439,19583542503641,0), (48682620,22005256673632,1), 
  (48723239,10302757865516,1), (49947959,11634823425341,0), (56643300,14100211875982,1), (59133359,9014366586341,0), (61236000,11479755036982,1), (71686739,3751615768016,1), 
  (74707920,15563300277757,0), (74748539,19692728205266,0), (76238820,6282515639632,0), (80831520,3662058800632,0), (80872139,1131158929016,0), (82096859,2463224488841,0), 
  (85158659,18404336926091,0), (94344059,15783880087091,0), (94915800,9077669601232,0), (106897439,10521129268766,1), (108387720,13161214842007,0), (109918620,3880430203882,0), 
  (109959239,1240344630641,0), (111183959,2572410190466,1), (113021039,17181457067891,1), (114511320,1259973364882,1), (116082839,7900672429766,1), (117307559,9232737989591,0), 
  (119410200,11916497843482,0), (120369359,25173850426841,1), (120941100,2635713205357,1), (123431159,15893065788716,0), (124002900,9296041004482,1), (128595600,6675584165482,1), 
  (139005720,4098801607132,1), (143332859,18622708329341,0), (143598420,1478344768132,0), (145169939,8009858131391,0), (146394659,9341923691216,1), (149456459,61139053091,0), 
  (155580059,6721466852216,0), (157682700,6893955568732,1), (158641859,22662579289466,0), (159213600,22835068005982,1), (162009839,20020285310141,1), (165071639,10739500672016,1), 
  (171154620,10977500809507,0), (171195239,17399828471141,0), (172685520,1696716171382,0), (174216420,17637828608632,0), (174257039,8119043833016,1), (178543559,170324754716,1), 
  (178809120,15017371769632,1), (180380639,14779371632141,0), (181605359,16111437191966,0), (184667159,6830652553841,1), (185238900,16393111610107,0), (187728959,22771764991091,0), 
  (188300700,23053439409232,1), (189831600,13772654771107,0), (190790759,13490980352966,1), (203344139,8228229534641,1), (206365320,24516527811007,0), (209427120,5954958534757,0), 
  (209467739,14888557333766,0), (210692459,16220622893591,1), (210958020,21896070972007,0), (215856900,7330698375232,0), (220449600,4710241536232,0), (223511400,11370569335357,1), 
  (225042300,2089784697232,1), (229369439,17618199874391,0), (235493039,24278527673516,0), (236983320,15454114576132,0), (238554839,14997743035391,0), (242841359,7049023957091,0), 
  (244678439,21658070834516,0), (245903159,22990136394341,0), (249536700,4928612939482,0), (252598500,11588940738607,1), (255660300,18249268537732,0), (257191200,8968483899607,0), 
  (258456539,17727385576016,1), (261518339,8446600937891,1), (264580139,24387713375141,1), (269132220,22332813778507,0), (271928459,7158209658716,1), (272194020,3771244502257,0), 
  (275255820,10431572301382,0), (281113859,4537752819716,1), (281685600,11807312141857,1), (284747400,18467639940982,1), (286278300,9186855302857,0), (287237459,11198080618841,0), 
  (290605439,8555786639516,1), (293667239,24496899076766,1), (302812020,19930728342757,1), (304342920,10649943704632,1), (305873820,1369159066507,0), (307139159,13927723159466,0), 
  (307404720,17310271503757,0), (308976239,3314872961516,0), (312303600,2744898906982,1), (316324559,11307266320466,0), (316896300,124442067982,0), (319386359,2026481682341,0), 
  (325816139,15325300140266,0), (334960920,1587530469757,1), (335001539,12704843301266,0), (336226259,14036908861091,1), (345983400,342813471232,1), (347514300,16283925908482,1), 
  (349045200,7003141270357,1), (353637900,4382684431357,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 17474754852787, [
  (4354679,24773479746131,0), (5443319,20352672004781,1), (7416479,15492695108006,1), (9112500,15077868736162,1), (12174300,21738196535287,0), (13569120,9358964319937,0), 
  (14482919,20576242727156,0), (15100020,78179681812,0), (16558139,1114497999731,0), (16630920,16019292119062,1), (16767000,19117739696287,0), (17544719,11295458089031,0), 
  (19619939,17055610436981,0), (20173860,3909038013112,1), (20606519,2014673450906,1), (22963500,4372470657787,1), (23235660,10569365812237,1), (24256379,2281225211381,0), 
  (25743539,23715938236106,1), (26025300,11032798456912,1), (26730119,8675001250031,1), (28406819,13801529907281,1), (29791919,24616113687281,1), (30379979,8941553010506,0), 
  (32148900,24353454055162,0), (34530419,20461857706406,0), (36503579,15601880809631,0), (37592219,11181073068281,1), (39565379,6321096171506,1), (40654019,1900288430156,0), 
  (42656220,9577335723187,0), (43715819,17841400867406,1), (44187120,296551085062,1), (46631819,11404643790656,1), (47385000,10055326461412,0), (48707039,17164796138606,0), 
  (48915900,774541823287,0), (50310720,13617206683312,0), (54830639,23825123937731,0), (56643300,1970385222037,1), (57493919,13910715608906,1), (58174200,17911497659287,1), 
  (58879019,24725299388906,0), (59467079,9050738712131,1), (59705100,8630713021162,1), (59977260,14827608175612,0), (61236000,24571825458412,1), (65590679,15711066511256,0), 
  (68652479,6430281873131,1), (69741119,2009474131781,1), (72802919,17950586569031,0), (73410300,3613370065537,0), (74805120,16456034925562,1), (75864719,8669801930906,1), 
  (76336020,7175250287437,0), (76472100,10273697864662,1), (77866920,23116362724687,0), (79533900,16934025663787,1), (80855939,7993197202106,0), (82459620,20495905885687,1), 
  (84471660,17666436417862,1), (84904319,8893372653281,1), (86002560,8385651779737,1), (86979539,14653525001231,1), (88792200,8849084424412,1), (89064360,15045979578862,1), 
  (90041339,5372740363106,0), (91027919,15553700452406,0), (91615979,25101036851006,1), (91854000,15509412223537,1), (92126160,21706307377987,0), (93384900,6228627585412,0), 
  (94089719,6272915814281,0), (95766419,11399444471531,0), (96446700,12888955384537,1), (97739579,6539467574756,0), (98828219,2118659833406,0), (100801379,22480580012006,1), 
  (101890019,18059772270656,0), (104951819,8778987632531,1), (105559200,10492069267912,1), (106954020,23334734127937,1), (107090100,1211284629787,1), (110929619,18283342993031,1), 
  (111546720,20714277288937,1), (111682800,23812724866162,0), (113004839,24043495340981,0), (113213700,14531940228037,1), (114608520,2152708012687,1), (116620560,24545135620237,1), 
  (117053219,24943670792156,0), (117641279,9269110115381,1), (118151460,15264350982112,1), (119128439,5481926064731,0), (119410200,25008568264912,0), (119682360,5983566343987,0), 
  (120115019,15662886154031,0), (122190239,21423038501981,0), (122472000,6446998988662,1), (122744160,12643894143112,0), (123176819,6382101515906,1), (124275060,3363109504987,0), 
  (125533800,13107326787787,0), (127064700,3826542149662,1), (127915319,2227845535031,1), (128595600,19767654586912,0), (137708100,17370768470287,1), (139102920,4991536254937,0), 
  (139239000,8089983832162,1), (140769900,24031096269412,1), (142164720,11651864054062,1), (143831700,5469526993162,1), (145153739,14871896404481,0), (145362600,21410639430412,1), 
  (149202119,15772071855656,1), (151831260,12862265546362,0), (152263919,6491287217531,0), (153940619,11617815874781,0), (154339139,12251439565481,0), (154893060,19522593345487,0), 
  (155325719,22432399654781,1), (155913779,6757838978006,0), (157002419,2337031236656,1), (157400939,2970654927356,0), (158387519,13151615016656,0), (158975579,22698951415256,0), 
  (159213600,10705241352037,1), (160462739,18911767364606,1), (162037379,13418166777131,0), (163126019,8997359035781,1), (166187819,24938471473031,0), (168160979,20078494576256,0), 
  (171251820,11870235457312,0), (172782720,2589450819187,0), (172918800,5687898396412,1), (174313620,18530563256437,1), (174449700,21629010833662,1), (175227419,25162042195406,0), 
  (175844520,9249778618312,0), (175980600,12348226195537,0), (177302639,5700297467981,1), (178289219,15881257557281,1), (178906320,15910106417437,0), (180364439,21641409905231,1), 
  (181351019,6600472919156,0), (181939079,16147809317756,1), (182449260,3799852311487,1), (183426239,12360625267106,1), (185238900,4263284956162,1), (185511060,10460180110612,1), 
  (186769800,20204397393412,0), (187041960,1179395472487,1), (187474619,13260800718281,1), (188062679,22808137116881,0), (188300700,10923612755287,1), (189549839,19020953066231,1), 
  (189831600,1642828117162,0), (190103760,7839723271612,1), (191362500,17583940554412,0), (192213119,9106544737406,0), (197248079,20187680277881,0), (200309879,10906895639756,0), 
  (201398519,6486087898406,1), (204460319,22427200335656,0), (206598600,3285812960662,1), (207993420,16128477820687,0), (208129500,19226925397912,0), (209524320,6847693182562,1), 
  (213499919,22650771058031,0), (214087979,6976210381256,0), (215575139,3189026330606,0), (216129060,1397766875737,1), (217149779,22917322818506,0), (218636939,19130138767856,0), 
  (218918700,1861199520412,1), (219623519,4089201781781,1), (220211579,13636538180381,1), (221300219,9215730439031,1), (221980500,8521527319537,0), (222252660,14718422473987,1), 
  (222685319,20030314219031,0), (223511400,24462639756787,0), (224362019,25156842876281,0), (225042300,15181855118662,1), (230485619,6595273600031,1), (232458779,1735296703256,1), 
  (233547419,22536386037281,0), (234154800,12784969002037,1), (235549620,405736786687,0), (237080520,16346849223937,0), (237216600,19445296801162,0), (238611420,7066064585812,0), 
  (238747500,10164512163037,1), (240142320,23007177023062,0), (240278400,883727524912,1), (241600439,12578996670356,0), (241673220,13726392384937,0), (243204120,4445607746812,0), 
  (244662239,3298212032231,0), (245648819,13479172121531,0), (248005800,2079570923662,0), (248277960,8276466078112,1), (249536700,18020683360912,1), (250785839,9958539831356,0), 
  (251772419,20139499920656,0), (253449119,44131502531,1), (254401560,21597121676362,1), (255422279,20406051681131,0), (255660300,6119441883787,1), (256510919,15985243939781,1), 
  (256909439,16618867630481,0), (258484079,11125267043006,0), (261545879,1844482404881,0), (265696319,13364787100781,0), (267698520,7284435989062,0), (268758119,4084002462656,1), 
  (269365500,1102098928162,0), (271674119,22869142461281,1), (272291220,4663979150062,1), (272427300,7762426727287,0), (273749339,3407397733856,0), (273822120,20605091587312,0), 
  (273958200,23703539164537,0), (276811139,19348510171106,0), (277365060,8494837481362,0), (280154700,8958270126037,0), (281447579,4574124945506,0), (282536219,153317204156,1), 
  (282934739,786940894856,0), (283216500,15618597925162,1), (283921319,10967900984156,1), (284509379,20515237382756,0), (285019560,12534708441487,0), (285598019,16094429641406,1), 
  (285996539,16728053332106,1), (286550460,3253923803362,1), (287809200,12998141086162,1), (288659819,6813645003281,1), (289058339,7447268693981,1), (297845219,4193188164281,0), 
  (298452600,1320470331412,0), (299847420,14163135191437,0), (301378320,4882350553312,0), (301514400,7980798130537,1), (303823019,13697543524781,1), (304576200,14641125929662,1), 
  (308960039,10176911234606,0), (310534679,4683310647131,0), (311044860,6092752045612,1), (312575760,22033864482862,1), (313008419,11077086685781,1), (313834500,6556184690287,1), 
  (315365400,22497297127537,1), (316896300,13216512489412,0), (317168460,19413407643862,1), (318699360,10132623005737,0), (319958100,19876840288537,1), (320808719,22863943142156,0), 
  (321207239,23497566832856,1), (323870519,13583158504031,0), (330601500,8199169533787,0), (331996320,21041834393812,1), (333055919,10962701665031,1), (335971919,4525944588281,0), 
  (336589020,18421377554812,1), (336725100,21519825132037,1), (338047139,10286096936231,1), (341662860,22252235886112,0), (342683579,20733608786006,1), (345745379,11452824147881,1), 
  (345983400,13434883892662,0), (346255560,19631779047112,1), (346834019,7032016406531,0), (347514300,4154099254537,1), (347786460,10350994408987,1), (348219119,17846600186531,0), 
  (349317360,1070209770862,1), (349895819,22973128843781,0), (350294339,23606752534481,1), (350576100,10814427053662,0), (351280919,8565815548406,1), (352957619,13692344205656,0), 
  (353356139,14325967896356,1), (353637900,17474754852787,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 1184733440122, [
  (1530900,17125845877372,1), (5885579,3580777695611,1), (8947379,19521890132861,0), (12009179,10241105494736,0), (15070979,960320856611,0), (26025300,19964674119622,1), 
  (29087100,1403104843372,0), (32148900,8063432642497,1), (34972679,3689963397236,1), (47219879,17010618995486,0), (50281679,7729834357361,1), (53343479,23670946794611,1), 
  (59705100,17562588683872,1), (62766900,24222916482997,1), (64297800,14942131844872,1), (73245179,1178692259861,1), (79368779,7839020058986,1), (90323100,8500175448997,0), 
  (91854000,24441287886247,0), (96446700,21820831047247,1), (99270479,10568662599611,0), (108455879,7948205760611,1), (111517679,23889318197861,0), (124002900,6098090013247,0), 
  (125533800,22039202450497,1), (128595600,3477633174247,1), (130126500,19418745611497,0), (131419379,1397063663111,0), (131657400,10137960973372,0), (137542979,8057391462236,0), 
  (143666579,14717719261361,1), (146728379,5436934623236,0), (149790179,21378047060486,1), (157682700,3696004577497,1), (160744500,10356332376622,0), (162275400,1075547738497,0), 
  (163568279,17447361801986,1), (163806300,17016660175747,0), (166630079,8166577163861,1), (181939079,12206448123986,1), (191362500,1293919141747,0), (195717179,8275762865486,1), 
  (198778979,24216875302736,1), (201840779,14936090664611,0), (211026179,12315633825611,0), (214087979,3034849187486,1), (218918700,10793075183122,1), (220449600,1512290544997,1), 
  (221980500,17453402982247,0), (223511400,8172618344122,0), (225042300,24113730781372,1), (228104100,5552161505122,0), (230927879,15045276366236,1), (233989679,5764491728111,0), 
  (237051479,21705604165361,0), (240113279,12424819527236,0), (243175079,3144034889111,1), (251067600,17671774385497,1), (254129400,24332102184622,0), (260253000,12430860707497,1), 
  (272262179,3253220590736,1), (290871000,3368447472622,0), (292401900,19309559909872,1), (295225679,21923975568611,0), (298287479,12643190930486,0), (301349279,3362406292361,1), 
  (304411079,19303518729611,1), (307472879,10022734091486,0), (310534679,741949453361,0), (315365400,6207275714872,1), (319958100,3586818875872,0), (321489000,19527931313122,0), 
  (323019900,10247146674997,1), (324550800,966362036872,0), (342683579,16792247592236,1), (349045200,3805190279122,0), (350576100,19746302716372,0), (353637900,1184733440122,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 1242029493083, [
  (3087720,6759315867683,0), (6217560,12616522172633,0), (6489839,625682196829,0), (7000020,35099071311683,1), (7388939,9104038583329,0), (11592839,37384868410579,0), 
  (12564720,41204805070808,1), (13872060,38821090562633,1), (14144339,13727966391829,0), (14435820,40137211543808,1), (14654520,19267144576058,0), (15043439,22206322778329,1), 
  (15309000,11614671147458,0), (17424839,25348444636204,0), (18396720,17131957522058,1), (19757639,12126576101329,0), (21432600,15763727809208,1), (21526560,22989163827008,0), 
  (21798839,26830250586829,1), (22527839,20071135724329,0), (22697939,35308606973329,0), (26051220,1300030786433,1), (29087100,41968296199208,1), (29453339,39932534781829,0), 
  (30182339,33173419919329,1), (30352439,6374396042704,0), (34556339,34655225869954,0), (35066639,38331144491329,0), (35528220,35745519989558,0), (36835560,33361805481383,1), 
  (37107839,10998323851204,1), (37399320,34677926462558,1), (37618020,13807859494808,1), (37836839,4239208988704,1), (41360220,11672672440808,1), (42210839,5721014939329,0), 
  (44396100,10304442727958,1), (44762339,24100608046204,1), (45053820,18845999726933,0), (45272520,40012427884808,0), (45491339,17341493183704,1), (45661439,32578964432704,1), 
  (45927000,32359954456208,0), (48042839,35721086290579,1), (49014720,37877240830808,0), (49865339,18823299134329,1), (50375639,22499217755704,0), (52050600,36509011117958,1), 
  (52144560,1697952010133,0), (52708320,3014072991308,1), (53315939,3644753502079,1), (58491720,30286234908308,1), (59705100,20677084382333,0), (59799060,27902520400133,1), 
  (60362820,29218641381308,0), (60581520,8348574413558,0), (61236000,696100984958,1), (63351839,19889159554954,0), (64323720,6213387359558,1), (66146220,14454308172683,0), 
  (67725839,21370965505579,0), (72828839,16093656593704,1), (73339139,19769575215079,1), (75014100,31049726036708,1), (75380339,34473249700579,1), (75671820,39591283035683,0), 
  (75890520,18721216067933,1), (76109339,27714134838079,0), (76279439,915110961454,0), (76545000,11068742639333,1), (78660839,4057232819329,0), (80993639,32871859410079,1), 
  (81455220,24826949827058,1), (83763839,40816419033079,0), (83933939,14017395156454,1), (84199500,37273311029333,0), (86315339,17159517014329,0), (89109720,8995023091433,1), 
  (90689339,18641322964954,0), (90980820,7927429564433,0), (91199520,29093857722308,1), (91854000,21441384293708,1), (93969839,30261801209329,1), (95792339,13364014053079,0), 
  (98071560,32815876973258,0), (98343839,31743607159954,0), (99072839,24984492297454,0), (99242939,40221963546454,1), (99508500,5609457558083,1), (101624339,1327590278704,1), 
  (103446839,26466298248079,1), (106508520,39466499376683,0), (106727339,38086776492454,1), (110250720,37331312322683,1), (111101339,39568582443079,0), (111611639,1208005938829,0), 
  (114551939,24390036810829,0), (114817500,15982099212458,0), (117905220,21499385587058,0), (119266139,14310290133829,1), (119727720,29740306400183,0), (121035060,27356591892008,1), 
  (121598820,28672712873183,0), (122206439,37492321005829,1), (122472000,150172476833,0), (124587839,40634442863704,1), (126410339,23736655707454,1), (126920639,27412574328829,1), 
  (127382220,13908379664558,1), (128961839,79753688704,1), (129690839,35357133951829,0), (129860939,8558110075204,1), (130126500,26354740866833,0), (133214220,31872027241433,0), 
  (134064839,36838939902454,1), (135036720,40112948054558,0), (136250100,30503797528583,1), (137126520,18175287559808,0), (140868720,16040100505808,1), (142691220,24281021318933,0), 
  (143998560,21897306810758,0), (144562320,23213427791933,1), (145169939,34762678465204,0), (145435500,36727382521208,0), (147551339,37904800323079,0), (149884139,24682931788204,0), 
  (152216820,7381501056308,0), (152654339,32627491411204,0), (152824439,5828467534579,0), (160478939,18930751729579,0), (163832220,10580815424558,1), (164682839,5175086431204,0), 
  (165193139,8851005052579,1), (165654720,18821736237683,1), (166868100,9212585711708,1), (166962060,16438021729508,0), (167525820,17754142710683,1), (168133439,32033035924579,1), 
  (168399000,31268097439958,1), (172847639,21953289247579,1), (173309220,2989809502058,1), (174616560,606094993883,0), (175399020,23088644132933,0), (180963720,29194377892058,0), 
  (182271060,26810663383883,1), (182834820,28126784365058,0), (183053520,7256717397308,0), (183442439,16201109188954,1), (186795720,5121530343308,0), (187646339,2445443890579,1), 
  (188156639,6121362511954,0), (189831600,3753300630458,0), (189925560,10978736648258,1), (190926839,14065922134954,0), (191362500,25808812358708,0), (197486100,29957869020458,1), 
  (198143820,38499426019433,0), (198362520,17629359051683,1), (198751439,369182453329,0), (201132839,3511304311204,1), (202104720,15494171997683,1), (202955339,28650012280579,0), 
  (203465639,32325930901954,1), (205140600,14125942284833,0), (205234560,21351378302633,0), (205506839,4993110261829,0), (205798320,22667499283808,1), (206235839,40270490524954,0), 
  (208787339,16613588506204,0), (211120139,3391719971329,0), (211581720,7903166075183,1), (213671520,28002000706058,1), (214326000,20349527277458,1), (219236220,34107734465183,1), 
  (220449600,24498583939208,1), (220543560,31724019957008,1), (221714939,39676035038329,0), (221980500,4517600541833,1), (225068220,10034886916433,1), (225918839,25920369739954,1), 
  (226429139,29596288361329,1), (228198060,15892093221383,0), (228470339,2263467721204,0), (229369439,10741824107704,1), (231750839,13883945965579,1), (236635020,22542715624808,1), 
  (236853839,8606637053704,1), (239405339,26986230160579,0), (241738139,13764361625704,1), (243507060,26264734875758,0), (243779339,28468036111204,1), (244508339,21708921248704,0), 
  (244678439,36946392497704,0), (244944000,41094810586208,1), (247059839,40088514355579,0), (248882339,23190727199329,0), (249392639,26866645820704,0), (249854220,12816522648308,1), 
  (254714339,11154303424954,1), (255686220,30780170225183,0), (256536839,36293011394329,1), (257047139,39968930015704,0), (258722100,29411940512333,1), (258816060,36637376530133,0), 
  (259088339,12636109375579,0), (259379820,37953497511308,0), (259817339,5876994513079,1), (259987439,21114465762079,0), (263340720,14948243489558,0), (264701639,11034719085079,0), 
  (265163220,23189164302683,0), (266470560,20805449794508,0), (266742839,25738393570579,1), (267471839,18979278708079,0), (267641939,34216749957079,1), (271845839,20461084658704,1), 
  (272817720,7357237567058,1), (274688820,6289644040058,1), (275296439,5282539026454,0), (275562000,19803598769333,1), (277677839,8424660884329,0), (278649720,25320885143933,0), 
  (279500339,33563368853704,0), (280472220,33561805957058,1), (281779560,31178091448883,1), (282950939,18384823221454,0), (283216500,3971672033708,0), (285332339,21526945079329,1), 
  (286304220,9488958408308,0), (287665139,8305076544454,0), (289997820,16662285694433,1), (290435339,16249636167454,1), (290605439,31487107416454,0), (290871000,30176240423708,1), 
  (292986839,34629229274329,1), (293958720,35693526798308,0), (300641339,5695018343704,1), (304743060,25718806367633,0), (305015339,7176824294329,1), (305306820,27034927348808,0), 
  (310628639,5575434003829,0), (312303600,2661443614208,1), (312397560,9886879632008,0), (312961320,11203000613183,1), (313180020,32369428771058,1), (313398839,13519993626829,1), 
  (313568939,28757464875829,1), (316922220,30234241717058,0), (318744720,38475162530183,1), (319958100,28866012004208,1), (320052060,36091448022008,1), (321053339,26622277821829,1), 
  (325427339,28104083772454,1), (328877939,12925538140204,1), (329143500,35089596996833,1), (333592139,2845791463204,1), (334053720,6811309058933,0), (335633339,17549465948704,1), 
  (338913839,29169944193079,0), (339885720,24774956635808,0), (340736339,12272157036829,1), (343579320,31948283921933,0), (343798020,11078216954183,1), (344186939,39130106530204,1), 
  (344452500,3425743525583,1), (347540220,8943029900183,1), (348390839,25374441231829,0), (349362720,17183950713308,0), (350670060,14800236205133,1), (350942339,1717539213079,1), 
  (351452520,37282785344183,0), (352107000,29630311915583,1), (354222839,13338017457454,0), (355194720,35147598290183,0), (357017220,1352023977683,0), (358230600,33779368577333,1), 
  (358324560,41004804595133,1), (358888320,284430450683,0), (359761500,13798385179958,1), (361877339,26440301652454,0), (363699839,9542514496204,0), (365885100,17947441841708,1), 
  (366251339,27922107603079,0), (366542820,26488998840683,1), (366761520,5618931872933,1), (366980339,21162992740579,0), (367150439,36400463989579,0), (369531839,39542585847454,1), 
  (371354339,22644798691204,0), (371864639,26320717312579,0), (374197320,10657072105058,0), (374416020,31823500262933,1), (374634839,34265276935579,1), (374804939,7466253058954,0), 
  (375070500,24171026834333,1), (378158220,29688313208933,1), (379519139,39423001507579,1), (379980720,37929234022058,0), (381194100,28320083496083,1), (381288060,35545519513883,0), 
  (381560339,12090180867454,0), (384840839,23710659111829,1), (386663339,6812871955579,1), (387635220,22097307286433,0), (389506320,21029713759433,0), (390113939,33670821448954,0), 
  (393467220,40060954863308,0), (394828139,23591074771954,1), (396503100,38692725150458,0), (396597060,3881666042633,1), (396869339,38294749257454,0), (397379520,26364215181683,1), 
  (397598339,31535634394954,0), (401121720,24229028127683,1), (404523839,9360538326829,1), (405034020,10532288446058,0), (405252839,2601423464329,0), (405422939,17838894713329,1), 
  (405688500,2879815017458,1), (408776220,8397101392058,1), (409626839,4083229414954,0), (410137139,7759148036329,0), (411906060,14254307697008,1), (412688520,36736856836058,1), 
  (415458839,34083300766204,0), (416430720,34601669782058,0), (417791639,20861432231329,1), (420343020,20904930100433,0), (420561839,28805991854329,0), (420731939,2006967977704,1), 
  (423113339,5149089835579,0), (424935839,30287797804954,0), (425446139,33963716426329,1), (427121100,17401513333583,1), (427487339,6630895786204,1), (427778820,25943070332558,0), 
  (427997520,5073003364808,0), (428386439,15109252172704,0), (428652000,39457025061833,1), (432590339,1353586874329,0), (433100639,5029505495704,0), (433562220,11178737123933,0), 
  (434775600,1569586597958,1), (434869560,8795022615758,0), (435141839,19733179981204,0), (435433320,10111143596933,1), (435652020,31277571754808,0), (435870839,12974065118704,1), 
  (436040939,28211536367704,0), (438422339,31353658225579,1), (439394220,29142384700808,0), (440244839,14455871069329,0), (441216720,37383305513933,1), (442796339,32835464176204,1), 
  (443087820,36315711986933,0), (443306520,15445645019183,1), (443961000,7793171590583,0), (447048720,13310457965183,0), (448409639,31234073885704,1), (450178560,19167664270133,1), 
  (450450839,3901253245579,0), (450742320,20483785251308,1), (451349939,12379609632079,1), (453731339,15521731489954,0), (454703220,39515026355183,1), (456064139,2299862955079,1), 
  (457833060,3335737534508,0), (458615520,25818286673558,1), (459004439,25481893827079,1), (459270000,18165813244958,1), (463208339,11726228528704,1), (464180220,31924020432683,0), 
  (465393600,22314869906708,1), (465487560,29540305924508,0), (466924500,2333886509333,0), (469040339,41726299879954,0), (470862839,24828512723704,1), (471373139,28504431345079,1), 
  (473048100,6482943171083,1), (473142060,13708379188883,0), (473705820,15024500170058,1), (474143339,36448990968079,1), (474313439,9649967091454,0), (477666720,34055741273933,0), 
  (478517339,37930796918704,1), (480702600,32687511561083,0), (481360320,41229068560058,0), (481797839,7514780037454,0), (481967939,22752251286454,1), (485321220,18223814538308,0), 
  (486682139,12672504609454,1), (487143720,26464735351433,1), (488723339,27376179094954,1), (489014820,25397141824433,1), (489233520,4527074856683,0), (489452339,20617064232454,1), 
  (489622439,35854535481454,0), (493826339,22098870183079,1), (494798220,10632808615808,0), (496377839,40478463289954,0), (496669320,9565215088808,0), (497276939,6920324550829,1), 
  (500630220,28596456192683,0), (501480839,35201154378079,0), (501991139,38877072999454,0), (504032339,11544252359329,0), (504761339,4785137496829,0), (504931439,20022608745829,1), 
  (505197000,7247243082458,1), (508284720,12764529457058,1), (510107220,21005450270183,1), (515939220,38969097847058,1), (517761720,5173523534558,1), (518975100,37600868134208,1), 
  (519069060,2789809026383,1), (519632820,4105930007558,0), (522621839,7332803868079,1), (524444339,32471511837454,1), (527287320,30310498397558,1), (527506020,9440431429808,1), 
  (527894939,17292966205204,1), (530276339,20435088063079,0), (532098839,3537300906829,1), (534378060,13162450680758,1), (535160520,35644999819808,0), (535379339,15157779151204,1), 
  (538902720,33509812765808,1), (539753339,16639585101829,1), (541938600,32141583052958,0), (542304839,35019178208704,0), (542815020,19813073084183,1), (543033839,28260063346204,1), 
  (543203939,1461039469579,0), (543469500,12160599655583,0), (545585339,4603161327454,0), (546557220,17677886030183,1), (547918139,33417787918204,1), (548379720,25918806843308,0), 
  (549687060,23535092335133,1), (550858439,14563323664579,0), (554211720,1845959294558,1), (555572639,4483576987579,1), (558512939,27665607859579,1), (560894339,30807729717454,0), 
  (562716839,13909942561204,0), (563227139,17585861182579,1), (563688720,36291448497683,0), (564902100,26682297971708,0), (564996060,33907733989508,1), (566433000,6701314574333,0), 
  (569520720,12218600948933,1), (570371339,27012226756204,0), (570881639,30688145377579,0), (572556600,10850371236083,0), (572650560,18075807253883,1), (572922839,3355324737454,1), 
  (573651839,38632705000579,0), (574087500,32905882964333,1), (576203339,14975802981829,1), (578025839,40114510951204,1), (580211100,37054939626083,0), (580868820,3560001499433,1), 
  (581087520,24726429657308,1), (581306339,9698494069954,0), (583857839,28078087176829,1), (585680339,11180300020579,1), (586190639,14856218641954,1), (587865600,21223012890458,0), 
  (587959560,28448448908258,0), (588231839,29559893127454,1), (588742020,8894502921683,1), (588960839,22800778264954,1), (589130939,38038249513954,0), (589396500,1242029493083,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 17202234557566, [
  (3454920,54436072687516,0), (4751039,23852593122233,1), (5103000,36953648018191,0), (5480039,37042865794733,0), (9854039,6242899193483,0), (15864239,40473394328858,0), 
  (25454520,30866581444141,0), (27839160,9173191183291,1), (28224720,43159371646141,0), (30557520,50617994904766,0), (30995039,3965197469108,0), (35455439,25220221432358,0), 
  (35660520,15398607047266,0), (36502920,22672898889391,1), (36741600,38476648574191,1), (38430720,27691397249266,1), (38933039,31543141564733,1), (44278920,47534976418141,1), 
  (46708920,7204924492516,1), (46947600,23008674177316,1), (50111039,32234384376608,1), (50678039,30277751717858,1), (51407039,43468024390358,0), (51811920,26956337953141,0), 
  (56688239,9537445535108,1), (60970439,47113354424858,0), (70523039,16766409979733,0), (71090039,14809777320983,0), (71819039,28000049993483,0), (73766160,22023508374541,0), 
  (76279439,49255073956733,0), (78869160,41774921835166,1), (79254720,20790300979891,1), (79757039,607192770983,0), (81382439,31645380027983,0), (81587520,28248924238516,0), 
  (86690520,48000337699141,0), (87771600,16107577907941,0), (90935039,1298435582858,1), (97512239,33572298059483,0), (97977600,639603511066,0), (100169039,40110019692233,1), 
  (100411920,44917319212516,1), (102615239,15962604130733,0), (102841920,4587267286891,0), (105514920,9697931355016,0), (107163000,47186308003816,1), (110617920,29449344815641,1), 
  (111914039,38844629845358,0), (112266000,11966920146316,0), (116450039,23191568575358,0), (117103439,18319125162983,1), (117369000,31718333606941,0), (122206439,709431234233,0), 
  (124796160,54625239026416,0), (132617520,5879853572266,0), (135002160,39157264629541,0), (135387720,18172643774266,1), (136862039,7723594178483,0), (137429039,5766961519733,1), 
  (138158039,18957234192233,0), (140490720,37924057234891,1), (142618439,40212258155483,1), (149007600,33241334162941,1), (151441920,22548248546266,1), (156544920,42299662006891,1), 
  (157274039,47226421099733,1), (157841039,45269788440983,1), (163851239,24529482258233,1), (168399000,9349262940691,0), (175826160,32256168360166,0), (177686039,31758446702858,1), 
  (178253039,29801814044108,0), (182789039,14148752774108,0), (184263239,9061507861358,0), (186032160,16788193963291,1), (186417720,50774374426141,0), (186920039,15599229494108,1), 
  (188750520,3262196366641,1), (196623720,35306400029266,1), (198665039,14333839647233,1), (199394039,27524112319733,1), (199798920,50039315130016,0), (201726720,87012171766,1), 
  (203201039,53651579695358,1), (205140600,30623676957316,1), (207574920,19930591340641,1), (209778239,30954640853858,0), (210004920,34571340733141,1), (212435039,37492362486608,0), 
  (212677920,39682004801266,1), (217780920,4462616943766,1), (219429000,41950993592566,0), (229369439,15701467957358,1), (239489039,38368692171608,0), (240218039,51558964844108,1), 
  (244025039,22715630901608,1), (244678439,17843187489233,1), (244883520,644539161016,0), (245321039,33949270915358,0), (249781439,233493560483,0), (249986520,20395952621641,1), 
  (253259039,6556413692858,0), (254884439,37594600949858,0), (256170600,8254606291066,0), (258604920,52532321992516,1), (261034920,12202270066891,1), (266137920,31953683527516,1), 
  (268810920,37064347595641,0), (270193439,39736320481733,0), (271014239,39521518981358,1), (275562000,39333336386941,1), (280665000,4113948529441,1), (285416039,44793850767233,0), 
  (286145039,3013322121608,0), (288092160,27020853948916,0), (289952039,29140789497233,0), (293195160,46772267409541,1), (296529239,6443850655733,0), (298683720,45539060014891,0), 
  (306557039,42516149042858,1), (306961920,25052587258141,0), (310364039,13672815100358,1), (314737920,49914664786891,1), (319598039,52484399209733,0), (324943920,34446690390016,0), 
  (326240039,13857901973483,1), (326592000,16964265720691,1), (336532439,30693504680483,1), (346652039,53360728894733,0), (351755039,35751034965983,1), (351841439,32835224212358,1), 
  (352484039,48941307638483,1), (354816720,42921402809266,0), (356944439,15225530283608,1), (357149520,50380026067891,0), (360422039,21548450415983,0), (362047439,52586637672983,1), 
  (363094920,22434930052516,1), (363333600,38238679737316,0), (368197920,42186343513141,1), (373300920,6966955655641,0), (378177239,54513555704483,0), (380834039,6080476019108,1), 
  (382459439,37118663276108,0), (382725000,14346608515066,0), (387828000,34098021975691,1), (390152160,37253513934541,1), (393308039,18005358844733,0), (395255160,2034126077041,0), 
  (397115039,44132826220358,0), (397768439,39260382807983,0), (397973520,43478929798516,1), (398589239,39045581307608,1), (400743720,800918682391,0), (401246039,45583302940358,0), 
  (402871439,21650688879233,0), (403692239,21435887378858,0), (405846720,20552332143016,0), (414363600,15869609071066,0), (416052720,5084357746141,0), (417527039,28664851823483,1), 
  (418180439,23792408411108,1), (419227920,19817272846891,1), (419466600,35621022531691,0), (421900920,24927936915016,0), (427003920,44679350375641,1), (432106920,9459962518141,0), 
  (434132039,42040211369108,1), (437939039,13196877426608,0), (438592439,8324434014233,0), (443695439,45685541403608,0), (443961000,31480364770066,0), (444516239,45470739903233,1), 
  (446285160,34635856728916,1), (454106520,40861272592891,1), (456491160,19167882332041,1), (464312520,25393298196016,0), (464928239,30002765506358,1), (465393600,48471339722941,0), 
  (470257920,52419003498766,1), (472930920,2558866248766,0), (475360920,17199615641266,1), (478033920,22310279709391,1), (478763039,37231729950983,1), (480463920,36951029101891,0), 
  (484785000,24579268500691,1), (485340239,14534791109483,1), (489622439,52110699999233,1), (489888000,44330681961316,1), (494991000,9111294103816,1), (499175039,21763755554108,0), 
  (504931439,54252419531108,0), (505136520,18492201926641,0), (508409039,5604538345358,1), (510239520,38243615387266,1), (512624160,16550225126416,1), (515342520,3024227529766,1), 
  (516423600,26102269056691,0), (521287920,30049932832516,0), (523215720,35068431192391,0), (524690039,43656888546608,1), (525343439,38784445134233,0), (526164239,38569643633858,0), 
  (526390920,49801346293141,0), (526629600,10634294659816,0), (529063920,54912010361266,0), (530446439,21174751205483,1), (534166920,19692622503766,0), (540566039,43841975419733,1), 
  (545102039,28188914149733,1), (550858439,5706776808608,0), (551679239,5491975308233,0), (553448160,9649128857041,0), (558551160,29400542317666,0), (561707039,41564273695358,1), 
  (564039720,28167334923016,1), (566372520,35625958181641,0), (566810039,23954579766608,0), (569142720,47918748383641,0), (571270439,45209603729858,1), (572091239,44994802229483,1), 
  (572556600,23484611851066,1), (574748039,51532523862233,0), (577420920,27432275626891,1), (582523920,47183689087516,1), (585926039,52223766674108,1), (587222039,8486605369733,1), 
  (590299920,17074965298141,0), (591948000,54563341946941,0), (592503239,29526827832608,0), (596785439,12131935404233,1), (606338039,36755792277233,1), (607634039,47989432290983,1), 
  (609581160,7031471651416,1), (612094439,14273654936108,1), (615572039,20596575068483,0), (617197439,51634762325483,1), (618018239,51419960825108,1), (619787160,46534298572666,1), 
  (625275720,45301091178016,1), (626750039,21287817880358,1), (627317039,19331185221608,1), (628450920,5063204960641,0), (632506439,53776481857358,0), (633327239,53561680356983,0), 
  (633553920,24814618421266,0), (633792600,40618368106066,0), (635984039,5128600671608,0), (636226920,29925282489391,0), (638430239,35951986428233,1), (638656920,44566031881891,0), 
  (641087039,42489708060983,0), (641329920,49676695950016,0), (646432920,14457308092516,1), (648458039,17053483497233,1), (652265039,43180950872858,1), (652832039,41224318214108,1), 
  (652918439,38308507460483,1), (658287000,36477710344441,0), (658842239,20484012031358,0), (661499039,27021733664108,1), (668141039,43366037745983,1), (668870039,1585509100358,0), 
  (671202720,3180607051141,1), (673244039,25756343817233,1), (673535520,10639230309766,1), (678433439,5230839134858,0), (678638520,30390643770391,0), (679254239,5016037634483,1), 
  (679480920,37664935612516,1), (679719600,53468685297316,0), (681408720,42683433972391,0), (684583920,2445547755016,0), (689925600,38000710900441,1), (693089039,12245002079108,0), 
  (693656039,10288369420358,1), (694385039,23478642092858,1), (699111000,29576614075066,1), (703948439,27123972127358,0), (704214000,49328027535691,0), (709317000,14108639678191,0), 
  (711641160,17264131637041,0), (714797039,8010667695983,0), (716744160,37015545097666,0), (720078239,29050890158858,1), (722232720,35782337703016,0), (722735039,35588611791608,0), 
  (724565520,43240960961641,0), (730749600,31099614631066,1), (732438720,20314363306141,0), (733913039,36279854603483,0), (735209039,47513494617233,0), (735852600,50851028091691,1), 
  (737541720,40065776766766,1), (739016039,18670160674733,1), (740716920,54798691867516,0), (743147039,20120637394733,0), (743389920,4938554617516,0), (744772439,51158824651733,0), 
  (745593239,50944023151358,1), (748250039,2510943465983,0), (748492920,24689968078141,0), (753595920,44441381538766,0), (754892039,18855247547858,0), (755621039,32045520220358,0), 
  (759428039,3202186277858,1), (759995039,1245553619108,0), (760081439,53300544183608,1), (765184439,35690850254858,1), (772877160,34397887892041,1), (779840039,42705013199108,1), 
  (780407039,40748380540358,0), (780493439,37832569786733,1), (780698520,40623303756016,0), (781136039,53938653212858,0), (785801520,5403915898516,0), (796849920,52181034661891,1), 
  (800819039,25280406143483,1), (809486039,11077821593483,1), (811111439,42116008850483,1), (811377000,24341299663816,0), (816480000,44092713124441,0), (818804160,47248205083291,1), 
  (820664039,11769064405358,0), (823907160,12028817225791,1), (825767039,49130171794733,0), (826420439,44257728382358,1), (826625520,53473620947266,1), (829898039,50580648514733,0), 
  (834498720,30547023291766,1), (839601720,50298436752391,0), (841076039,51271891326608,0), (842372039,7534730022233,1), (842776920,10060550535016,1), (843015600,25864300219816,1), 
  (846179039,33662197397858,0), (847653239,28574952485108,0), (850552920,34922628063766,0), (852982920,49563377456266,0), (855413039,17502980189108,0), (862055039,33847284270983,0), 
  (866591039,18194223000983,0), (867158039,16237590342233,1), (872613000,41475055918816,1), (874937160,44630547877666,0), (880040160,9411160020166,1), (883196039,31569582546608,1), 
  (885528720,8177952625516,1), (887003039,2726248604108,0), (887656439,52824606509858,1), (888299039,13959888617858,1), (892759439,35214912581108,0), (892964520,35387989344766,0), 
  (893806920,42662281186891,1), (894045600,3495229553566,1), (896237039,41537832713483,1), (898909920,7442893329391,1), (899148600,23246643014191,1), (904251600,42998056474816,1), 
  (908711039,53462715539108,1), (913992239,19532136683858,0), (923643000,19105985252566,0), (927827039,26761101128483,0), (931070160,42012890672041,1), (933583439,4278963787358,0), 
  (934404239,4064162286983,1), (936173160,6793502814541,0), (937061039,10601883919733,1), (938686439,41640071176733,0), (938891520,48238306536016,1), (939507239,41425269676358,1), 
  (941276160,26544916275166,1), (943994520,13018918678516,1), (945075600,36096960205441,1), (946764720,25311708880516,0), (948806039,9336494072858,0), (949535039,22526766745358,1), 
  (954816239,43566989208233,1), (955281600,20628985808566,1), (957715920,9935900191891,1), (962576039,32495016912233,0), (964467000,12204888983191,1), (973754039,33186259724108,1), 
  (974673000,51707715904441,1), (980331239,10489320882608,1), (982100160,19643820005791,1), (987203160,39395233466416,1), (989630039,33371346597233,0), (989921520,25869235869766,0), 
  (992306160,4175845608916,1), (992691720,38162026071766,0), (995462039,28951925340983,0), (1000127520,10401261472891,0), (1000969920,17675553315016,0), (1002897720,22694051674891,1), 
  (1003400039,1559068118483,0), (1005025439,32597255375483,0), (1006072920,37426966775641,0), (1006311600,53230716460441,0), (1011175920,2207578918141,0), (1011414600,18011328602941,0), 
  (1013848920,7318242986266,1), (1014578039,2250310930358,1), (1015145039,293678271608,1), (1020334439,34738974907358,0), (1020600000,9587231777566,1), (1021155239,34524173406983,0), 
  (1025437439,17129280978608,1), (1025703000,29338645238191,0), (1030806000,49090058698816,1), (1033130160,52245550657666,0), (1034990039,41753137851608,0), (1038233160,17026162800166,0), 
  (1040951520,3500165203516,1), (1043336160,36777576260791,0), (1043721720,15792955405516,0), (1044224039,25593920642858,1), (1045849439,1661306581733,0), (1046054520,23251578664141,1), 
  (1048439160,1558188403291,1), (1051157520,43002992124766,1), (1052238600,11110232333566,0), (1056698039,37518803468483,0), (1057102920,15057896109391,1), (1061158439,3803026113608,1), 
  (1061979239,3588224613233,1), (1064636039,10125946245983,0), (1064878920,39919973638141,0), (1067082239,40949332002608,1), (1067308920,54560723030641,0), (1071630000,42188962429441,1), 
  (1076733000,6969574571941,0), (1080917039,48178296447233,1), (1081484039,46221663788483,1), (1081570439,43305853034858,0), (1086673439,25696159106108,0), (1086939000,46472401493191,0), 
  (1087494239,25481357605733,0), (1090151039,32019079238483,1), (1096793039,48363383320358,0), (1097522039,6582854674733,0), (1099469160,34159919055166,1), (1102625039,43943962064108,1), 
  (1107290520,40385334919141,1), (1107906239,10013383208858,1), (1108132920,47659626761266,0), (1110060720,52678125121141,1), (1110563039,16551104841608,1), (1112188439,47589292098608,0), 
  (1113474600,28243988588566,0), (1115908920,17550902971891,1), (1118338920,32191652364391,0), (1122308039,15285714994733,1), (1123037039,28475987667233,1), (1127763000,39571305223816,1), 
  (1130975039,1083130444733,1), (1140293160,27258822785791,1), (1147909439,34263037233608,1), (1148114520,33484238649766,1), (1148730239,34048235733233,0), (1150499160,11790848388916,1), 
  (1151387039,40585957365983,1), (1153012439,16653343304858,0), (1153217520,53235652110391,0), (1153833239,16438541804483,0), (1155602160,31542261849541,0), (1155987720,10557640994266,0), 
  (1158320520,18016264252891,1), (1161090720,30309054454891,1), (1162565039,41277200177858,1), (1163132039,39320567519108,0), (1163861039,52510840191608,0), (1164265920,45041969555641,1), 
  (1166193720,50060467915516,1), (1168321439,18795062836733,0), (1169607600,25626331382941,1), (1171799039,25117982969108,0), (1173424439,1185368907983,1), (1174471920,29573995158766,1), 
  (1176902039,7508289040358,1), (1177144920,34684659226891,0), (1178793000,17202234557566,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 14237551631929, [
  (1020600,15887468900929,0), (1192320,34062093293854,1), (1192439,5540061291077,1), (1260360,71226479778079,0), (1435439,77576627767952,1), (1678320,4599284918854,1), 
  (1701000,69922259460679,1), (2893439,33382415205452,0), (3136439,26016713111702,0), (3402000,46204698718804,0), (4422600,47854615987804,1), (4594439,61224769119827,1), 
  (4662360,23791358294329,0), (4837439,53859067026077,1), (5955120,15294284358979,1), (6123600,24137055245929,1), (6295320,42311679638854,0), (6295439,9664854463577,1), 
  (6363360,73797552454,1), (6538439,2299152369827,1), (6781320,12848871263854,0), (6804000,78171845805679,0), (7801920,14498788532854,1), (7996439,37507208377952,0), 
  (8239439,30141506284202,0), (9502920,70183496361604,0), (9697320,74278826725729,1), (11203920,46465935619729,0), (11226600,32386641590929,0), (11398320,50561265983854,0), 
  (11398439,13789647636077,0), (11641439,6423945542327,0), (11907000,7019163580054,1), (12759120,79228578532729,0), (13099439,41632001550452,0), (13342439,34266299456702,1), 
  (13585320,76783165437604,0), (14460120,55511017790854,0), (14800320,3126144500104,1), (14800439,69474355464827,1), (15043439,62108653371077,0), (15309000,38986310666929,1), 
  (16306920,54715521964729,1), (16501439,17914440808577,1), (16569360,16572970242454,1), (16744439,10548738714827,0), (17862120,8075896307104,1), (18202439,45756794722952,0), 
  (18688320,5630483211979,1), (18711000,70953457753804,1), (19731600,72603375022804,0), (19903320,11375730845104,0), (19903439,73599148637327,1), (20146439,66233446543577,1), 
  (20389320,61315191040729,1), (21604439,22039233981077,0), (21847439,14673531887327,0), (22113000,23518336270054,0), (23133600,25168253539054,1), (23305320,43342877931979,0), 
  (23305439,49881587895452,1), (23373360,1104995845579,1), (23548439,42515885801702,1), (23814000,79203044098804,0), (24811920,15529986825979,1), (24834600,1450692797179,0), 
  (25006320,19625317190104,0), (25006439,77723941809827,0), (25249439,70358239716077,0), (25492320,69564777385729,0), (25515000,55485483356929,0), (26512920,71214694654729,1), 
  (26707320,75310025018854,0), (26707439,26164027153577,1), (26950439,18798325059827,1), (27193320,45847216643854,1), (27216000,31767922615054,0), (28476360,9354582190579,1), 
  (28651439,46640678974202,1), (28917000,8050361873179,0), (29769120,857508255229,1), (30109320,27874903535104,0), (30109439,2446466411702,0), (30177360,65039290019329,1), 
  (30352439,74483032888577,0), (30595320,77814363730729,0), (31615920,62012429104,1), (31638600,65384986970929,1), (31810320,4157342793229,1), (31878360,41321729277454,0), 
  (32053439,22923118232327,1), (32319000,40017508960054,1), (33171120,32824655342104,0), (33511439,58131174240452,0), (33579360,17604168535579,0), (33754439,50765472146702,0), 
  (33997320,30379242246979,1), (34020000,16299948218179,0), (35212320,36124489880104,1), (35212439,6571259584202,1), (35280360,73288876364329,0), (35455439,78607826061077,0), 
  (35698320,6661681505104,0), (36718920,8311598774104,0), (36913439,34413613498577,0), (36981360,49571315622454,0), (37156439,27047911404827,0), (37399320,62346389333854,1), 
  (38274120,41074241687104,1), (38614320,68091636966979,0), (38614439,62255967412952,0), (38857439,54890265319202,1), (40315320,44374076225104,1), (40315439,10696052756702,1), 
  (40558439,3330350662952,0), (41844600,2481891090304,1), (42016439,38538406671077,0), (42084360,57820901967454,0), (42259439,31172704577327,1), (42502320,70595975678854,0), 
  (43522920,72245892947854,1), (43545600,58166598919054,1), (43717320,76341223311979,0), (43717439,66380760585452,1), (43960439,59015058491702,1), (44226000,32799120908179,1), 
  (45418439,14820845929202,1), (45661439,7455143835452,0), (45904320,23160854195104,1), (45927000,9081560166304,0), (46779120,1888706548354,1), (47119320,28906101828229,0), 
  (47119439,42663199843577,1), (47187360,66070488312454,1), (47362439,35297497749827,1), (48480120,57573414377104,1), (48625920,1093210722229,0), (48648600,66416185264054,0), 
  (48820320,5188541086354,1), (48820439,70505553757952,0), (48888360,42352927570579,0), (49063439,63139851664202,1), (50521320,60873248915104,1), (50521439,18945639101702,1), 
  (50589360,18635366828704,0), (50764439,11579937007952,1), (51007320,31410440540104,1), (51030000,17331146511304,0), (52027920,33060357809104,1), (52222320,37155688173229,0), 
  (52222439,46787993016077,0), (52290360,74320074657454,0), (52465439,39422290922327,0), (53751600,74665771609054,1), (53923320,13438127431354,1), (53923439,74630346930452,0), 
  (53991360,50602513915579,0), (54409320,63377587626979,0), (54432000,49298293598179,0), (55429920,65027504895979,0), (55624439,23070432274202,0), (55867439,15704730180452,1), 
  (56110320,39660026885104,0), (56133000,25580732856304,1), (57130920,41309944154104,0), (57325439,50912786188577,0), (57393360,3167392431829,0), (57568439,43547084094827,0), 
  (57811320,15942466143229,0), (58686120,74072587067104,1), (58831920,17592383412229,0), (59026439,78755140102952,1), (59269439,71389438009202,0), (60532920,73277091240979,1), 
  (60727320,77372421605104,0), (60795360,35134539518704,0), (60970439,19829523352952,1), (61213320,47909613230104,0), (62233920,49559530499104,0), (62428439,55037579361077,1), 
  (62496360,11416978776829,1), (62671439,47671877267327,0), (62914320,24192052488229,1), (62937000,10112758459429,1), (63789120,2919904841479,0), (63934920,25841969757229,1), 
  (64129320,29937300121354,0), (64129439,3477664704827,1), (64372439,75514231181702,1), (65658600,67447383557179,0), (65830439,31320018619202,0), (65898360,43384125863704,1), 
  (66073439,23954316525452,1), (67191120,34887051928354,1), (67531320,61904447208229,1), (67531439,59162372533577,1), (67599360,19666565121829,1), (67774439,51796670439827,1), 
  (68040000,18362344804429,1), (68892120,11169491186479,1), (69232439,7602457877327,1), (69475439,236755783577,0), (69718320,8724078091354,1), (70738920,10373995360354,0), 
  (70761600,75696969902179,0), (70933439,35444811791702,0), (71176439,28079109697952,0), (72294120,43136638273354,1), (72439920,66058703189104,0), (72702360,27916151466829,1), 
  (72877439,55921463612327,0), (73120320,40691225178229,1), (74140920,42341142447229,0), (74335320,46436472811354,0), (74335439,11727251049827,1), (74403360,4198590724954,0), 
  (74578439,4361548956077,1), (74821320,16973664436354,1), (74844000,2894370407554,1), (75696120,75103785360229,1), (75864600,4544287676554,0), (76036439,39569604964202,1), 
  (76279439,32203902870452,1), (77397120,51386224618354,0), (77737439,67411958878577,1), (77805360,36165737811829,1), (78246000,34861517494429,1), (79243920,50590728792229,0), 
  (79438439,15852044222327,0), (79506360,12448177069954,1), (79947000,11143956752554,1), (80967600,12793874021554,1), (81139439,43694398136702,0), (81207360,68132884898704,0), 
  (81382439,36328696042952,0), (82500120,59635810963354,1), (82645920,3155607308479,1), (82840439,71536752051077,1), (82908360,44415324156829,0), (83083439,64171049957327,1), 
  (84201120,35918250221479,0), (84541320,62935645501354,0), (84541439,19976837394827,0), (85027320,33472837126354,1), (85050000,19393543097554,1), (85902120,12200689479604,0), 
  (86310360,76382471243704,0), (86485439,40453489215452,1), (86728320,9755276384479,1), (87603120,67885397308354,1), (87943320,15500524017604,0), (87943439,75661545223577,0), 
  (88186439,68295843129827,0), (89472600,53010607453429,0), (89644439,24101630567327,0), (89887439,16735928473577,1), (90153000,27643129442554,0), (91005120,20450275824604,1), 
  (91150920,43372340740354,1), (91345320,47467671104479,1), (91345439,51943984481702,1), (92874600,5575485969679,0), (93046439,384069825452,1), (93114360,60914496846829,1), 
  (93289439,72420636302327,1), (93532320,73689570558229,0), (94407120,52417422911479,1), (94747439,28226423739827,1), (94815360,37196936104954,0), (94990439,20860721646077,1), 
  (95233320,49972009816354,0), (96253920,51621927085354,0), (96276600,37542633056554,1), (96448320,55717257449479,1), (96448439,56068777654202,0), (96691439,48703075560452,0), 
  (96934320,26254449074479,0), (97954920,27904366343479,0), (98149439,4508862997952,0), (98217360,69164083191829,0), (98392439,76545429474827,1), (99678600,69509780143429,1), 
  (99850439,32351216912327,1), (100093439,24985514818577,1), (101211120,36949448514604,0), (101379600,45792219401554,0), (101551320,63966843794479,1), (101551439,60193570826702,1), 
  (101619360,21728961708079,1), (102037320,34504035419479,0), (103057920,36153952688479,1), (103080600,22074658659679,0), (103252320,40249283052604,0), (103252439,8633656170452,0), 
  (104758920,12436391946604,0), (104953320,16531722310729,1), (104953439,36476010084827,0), (105196439,29110307991077,0), (105439320,66471182506354,0), (105462000,52391888477554,0), 
  (106482600,54041805746554,1), (106654320,72216430139479,0), (106654439,64318363999202,0), (106897439,56952661905452,1), (108015120,21481474117729,0), (108355439,12758449342952,0), 
  (108598439,5392747249202,1), (108841320,19036061022604,0), (108864000,4956766993804,0), (109716120,77166181946479,0), (110056439,40600803257327,0), (110124360,61945695139954,0), 
  (110299439,33235101163577,1), (111562920,76370686120354,0), (111585600,62291392091554,0), (111757439,68443157171702,0), (112000439,61077455077952,1), (113286600,38573831349679,1), 
  (113458320,56748455742604,1), (113458439,16883242515452,0), (113526360,14510573656204,1), (113701439,9517540421702,0), (113944320,27285647367604,1), (113967000,13206353338804,1), 
  (114819120,6013499720854,1), (114964920,28935564636604,1), (114987600,14856270607804,1), (115159320,33030895000729,0), (115159439,44725596429827,1), (115227360,70195281484954,0), 
  (115402439,37359894336077,1), (116520120,61698207549604,1), (116665920,5218003894729,1), (116860320,9313334258854,0), (116928360,46477720743079,1), (117103439,65202248250452,1), 
  (117346320,59252794454479,1), (117369000,45173500425679,1), (118221120,37980646807729,1), (118366920,60902711723479,0), (118561320,64998042087604,0), (118561439,21008035687952,0), 
  (118804439,13642333594202,1), (119070000,21455939683804,0), (120067920,37185150981604,1), (120090600,23105856952804,0), (120262320,41280481345729,0), (120262439,48850389602327,1), 
  (120505439,41484687508577,1), (120748320,11817672970729,0), (121623120,69947793894604,0), (121963439,76692743516702,0), (122206439,69327041422952,1), (122472000,53423086770679,0), 
  (123324120,46230233152729,0), (123469920,69152298068479,1), (123664439,25132828860452,0), (123907439,17767126766702,1), (124173000,29705526028804,1), (125025120,22512672410854,0), 
  (125365320,49530067690729,1), (125608439,45609480681077,0), (125874000,5987965286929,0), (126871920,21717176584729,1), (126894600,7637882555929,0), (127066320,25812506948854,0), 
  (127066439,1415268118577,0), (127134360,62976893433079,1), (127309439,73451834595452,0), (128427120,54479819497729,1), (128572920,77401884413479,0), (128595600,63322590384679,1), 
  (128767320,2094946206979,0), (128767439,29257622032952,0), (128835360,39259332691204,1), (129010439,21891919939202,0), (130128120,30762258755854,1), (130296600,39605029642804,1), 
  (130711439,49734273853577,1), (130954320,28316845660729,1), (130977000,14237551631929,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 4120047765952, [
  (4592700,98456493969952,0), (15043439,34139984821001,0), (21827999,97547068035476,0), (22804740,27577180389877,0), (25793759,100643782506326,1), (33666959,73409748929576,0), 
  (34857540,14254791685252,1), (41831640,22055503479127,1), (43362659,18853293350951,1), (44791499,81169212791726,1), (45428040,25199358443377,0), (45927000,64718112167827,1), 
  (51785039,33157313506376,0), (54214920,51285728978602,1), (60970439,1384274333501,1), (61077240,15020824703002,0), (64795140,115409278368502,0), (68391540,118553133332752,0), 
  (71720759,67888072018826,1), (73130040,1698435998377,1), (80104140,9499147792252,0), (83700540,12643002756502,0), (83933939,111115904466626,1), (84040740,108374599592377,0), 
  (89289659,112207068240326,1), (92487420,38729373291727,1), (96093540,95052210887752,0), (99349740,2464469016127,0), (103067640,102852922681627,1), (106664040,105996777645877,1), 
  (112253159,95829212996576,1), (120675539,110133233152001,1), (124281659,117276404387201,1), (130759920,26173017604852,0), (135216659,79451357752826,0), (141340140,90296566994752,1), 
  (142373700,28031716421827,0), (144936540,93440421959002,1), (145435500,6849690306577,1), (147245159,100898549143451,1), (163574759,2376651043826,1), (164303640,57540856507252,0), 
  (170208659,84520693899701,0), (171447959,101252102843951,1), (172638540,69939499514002,0), (181143659,46695647265326,0), (183708000,120402819996577,0), (186538259,112108281176951,0), 
  (191995920,106970436807352,0), (194411459,84874247600201,1), (198751439,29226628247876,0), (204107159,30317792021576,1), (205535999,92633711462351,0), (206172540,48128355784627,0), 
  (216135659,51764983412201,0), (221714939,12848773004126,1), (221821740,37949822044252,0), (221980500,107846464309702,1), (225539640,12228790332877,0), (228499499,76255856218601,1), 
  (232465259,79352570689451,0), (235493039,28243956933251,1), (240848640,32428145133502,1), (244445040,35572000097752,0), (244678439,122580403137251,0), (244785240,5194111556752,0), 
  (250034159,123671566910951,0), (251462999,59878000974851,0), (253231920,61658370632977,0), (256838040,117981208229002,0), (264845700,63517069449952,0), (267408540,2816289610252,0), 
  (283057740,118747241246752,0), (283216500,62534398135327,0), (285026159,2631417680951,0), (290605439,89824692649751,0), (291504420,49102014946102,1), (295110540,105424852542127,1), 
  (301355759,30219004958201,0), (302084640,113225564336002,1), (303118200,50960713763077,0), (304383539,105219876578876,1), (305681040,116369419300252,1), (309228959,2984971381451,0), 
  (324319259,13841149714451,1), (326081700,18205003275577,0), (332192459,112716601514576,0), (333383040,92868496855252,1), (336532439,57068982162251,1), (343316999,120476065376726,1), 
  (344452500,17222331960952,0), (347282759,123572779847576,0), (352740420,3789948771727,1), (353916659,79607337326576,0), (355155959,96338746270826,0), (356346540,60112786367752,0), 
  (359495939,40691126918501,1), (364354200,5648647588702,1), (367416000,110576106850327,0), (370246259,107194924603826,1), (371655540,80312141168377,0), (375703920,97143723661102,0), 
  (378119459,79960891027076,0), (389880540,38301642638377,1), (391012920,117343078461727,1), (393209759,90817069360076,1), (401082959,63583035783326,0), (424556640,22601431987252,1), 
  (425590200,86446066791202,0), (435170999,54964644401726,0), (442164539,6952745116376,0), (443961000,85463395476577,1), (445770659,14095916351576,0), (447009959,30827325295826,0), 
  (455855040,2244364506502,1), (458134499,38586789157976,0), (465128039,116684375249501,0), (466425540,13188931264627,1), (466924500,52707684989077,1), (468734159,123827546484701,1), 
  (475212420,39275301799852,1), (481097999,22208933914226,1), (482074740,3010397524252,1), (486826200,41134000616827,0), (491697659,107449691240951,0), (492936959,124181100185201,0), 
  (494127540,115797494196502,1), (505038240,96364172413627,0), (505197000,40151329302202,1), (508027259,8927793141326,1), (514661159,91071835997201,1), (520240439,52155625589126,1), 
  (532400040,103241138509627,1), (538863959,91425389697701,1), (543469500,27594973615327,1), (547028640,58086785015377,1), (548559659,36868934119076,1), (550625040,61230639979627,1), 
  (551757420,14162590426102,0), (553954259,102281568030701,1), (555363540,70485428022127,1), (556982039,51172954274501,1), (561827459,75047534453951,0), (566274240,51052106239252,1), 
  (571523159,20491078875326,1), (572951999,82806998316101,1), (584790959,58669679210201,0), (588897540,48674284292752,0), (589130939,3022059857876,0), (595915499,66429143072351,1), 
  (602909039,18417243787001,1), (604546740,38495750552377,1), (606515159,25560415022201,0), (607754459,42291823966451,0), (612993420,94960009628602,1), (618878999,50051287828601,1), 
  (625872539,2039388543251,1), (627170040,36117928605877,1), (627669000,75636682330327,0), (629478659,9182559778451,1), (640413659,97466998520951,0), (642978000,95836037130952,0), 
  (645808259,36770147055701,0), (651265920,82403653941727,0), (652442159,118914189911576,0), (653681459,9536113478951,0), (663377159,81089143277201,0), (664805999,17295577341101,1), 
  (665941500,63080326643452,0), (668771759,20392291811951,1), (671799539,95393163432626,1), (675405659,102536334667826,1), (677835540,105970781050252,0), (686340659,64711288033451,0), 
  (697192920,16892232966727,0), (703948439,47242269016001,1), (704055240,106736814068002,0), (707773140,81015782356627,0), (710732999,110649352230476,0), (711369540,84159637320877,0), 
  (717726539,62637452945126,1), (721332659,69780624180326,0), (722571959,86512033124576,0), (724115700,38950286584327,1), (727018740,73981103580502,1), (727177500,17768260469077,1), 
  (732267659,31955577545951,0), (733696499,94271496986726,0), (735465420,4335877279852,1), (737662259,97368211457576,1), (739071540,60658714875877,0), (745535459,70134177880826,1), 
  (746045640,68459426669752,1), (749875439,14486558528501,0), (754380540,80858069676502,1), (756659999,77893641742976,0), (763653539,29881742457626,0), (765291240,61424747893627,0), 
  (767259659,37024913692826,0), (777344040,48102359189002,1), (779623499,61515786499226,1), (786617039,13503887213876,0), (787914540,59046925947127,0), (788413500,98565679671577,1), 
  (796701420,85133296482352,1), (801158159,108931497191576,1), (802586999,45137931255476,1), (806552759,48234645726326,0), (807281640,23147360495377,0), (809580539,123235517347001,0), 
  (810878040,26291215459627,0), (812010420,105332651282977,0), (813186659,4269203205326,1), (815616540,35546003502127,0), (818765939,91462478174126,0), (822590640,43346715296002,1), 
  (824121659,92553641947826,0), (826527240,16112681719252,0), (826686000,86009323984702,1), (829516259,31856790482576,1), (832544039,106857662103251,1), (834973920,72576940795477,0), 
  (838580040,2790293014627,0), (845554140,10591004808502,0), (849649500,53253613497202,0), (852479759,15478935238826,0), (853889040,22989647815252,0), (855507539,90479806859501,0), 
  (859113659,97622978094701,1), (860352959,114354387038951,0), (864958500,73452968297827,0), (869551200,41679929124952,0), (871477499,122113850901101,0), (878471039,74101951615751,1), 
  (887423040,1178504085877,0), (887763240,96910100921752,0), (887922000,40697257810327,0), (893012159,43420076216576,0), (894440999,105735995657351,0), (896209920,27264874621102,0), 
  (898406759,108832710128201,1), (903072240,117109455722377,0), (907823700,29123573438077,1), (910386540,94532278975252,1), (910619939,25951057199126,1), (915125040,103787067017752,1), 
  (915975659,27042220972826,0), (917404499,89358140413601,0), (926194500,28140902123452,0), (928004159,48489412363451,1), (933583439,9573201955376,0), (938088540,71031356530252,1), 
  (938939159,10664365729076,0), (944333759,76076999640701,1), (946096200,16567217751202,0), (948659040,81975923288377,1), (950967659,32111557119701,0), (952206959,48842966063951,1), 
  (956546939,119304832088501,1), (957445920,108062293823602,1), (963331499,56602429926101,0), (968026140,46076357836627,1), (969059700,109920992640577,1), (970325039,8590530640751,1), 
  (971622540,49220212800877,0), (973931159,15733701875951,1), (975170459,32465110820201,0), (976361040,58475000843377,1), (979510439,102926976844751,0), (983335140,66275712637252,1), 
  (984866159,104018140618451,1), (987430500,108938321325952,1), (990260759,43321289153201,0), (1002473939,86549121601001,0), (1007332200,97364636953702,1), (1007829659,87640285374701,0), 
  (1009258499,23846719438601,1), (1014633540,45918645156502,0), (1025437439,70171266357251,1), (1025544240,26485323373627,0), (1025703000,96381965639077,1), (1030295700,64608926466202,0), 
  (1039215539,85566450286376,0), (1044571140,20963646462877,1), (1045604700,84808281266827,1), (1048400939,53793411113501,1), (1048507740,119839098263002,1), (1063816740,13928967686752,1), 
  (1068568200,52052570779327,0), (1075869540,606578982127,1), (1076720159,38506719643451,1), (1078148999,100822639084226,0), (1086780240,107282742576127,1), (1088748659,59953911034076,1), 
  (1089987959,76685319978326,0), (1095226920,37637516275477,0), (1098833040,93960353871502,0), (1099683659,22128864399701,0), (1105078259,87541498311326,0), (1105807140,101761065665377,1), 
  (1109902500,18314188977202,1), (1111712159,43576055790326,1), (1117291439,4659845382251,1), (1118190420,4881805787977,1), (1125211500,38513543777827,0), (1128041759,71163643067576,1), 
  (1129804200,6740504604952,0), (1133499420,25081160588602,0), (1135914959,43929609490826,1), (1144079640,89204709978502,1), (1147039499,51689073352976,0), (1148016240,61970676401752,0), 
  (1154033039,3677174067626,0), (1157639159,10820345302826,0), (1160069040,48648287697127,1), (1163218439,98013620271626,0), (1168076700,120293634294952,1), (1168574159,99104784045326,0), 
  (1173968759,38407932580076,1), (1181841959,11173899003326,0), (1186181939,81635765027876,0), (1186288740,49414320714877,1), (1191537659,82726928801576,1), (1193603040,26837143967752,1), 
  (1194735420,105878579791102,0), (1196932259,22030077336326,0), (1198341540,36091932010252,0), (1199960039,97030948957001,0), (1205315640,43892643804127,1), (1206349200,107737278608077,1), 
  (1209145439,65257909784126,1), (1214501159,66349073557826,0), (1215929999,2555507621726,1), (1219895759,5652222092576,0), (1221305040,3336221522752,1), (1224561240,36857965028002,0), 
  (1227768959,104527673892701,1), (1228279140,11136933316627,0), (1231875540,14280788280877,0), (1236614040,23535576323377,1), (1238893499,112287137754851,0), (1249493159,71418409704701,0), 
  (1255971420,60566513616727,0), (1259577540,116889351212752,1), (1261856999,95909282511101,0), (1268850539,47897383225751,1), (1270148040,1724432594002,0), (1272456659,55040554460951,0), 
  (1273695959,71771963405201,1), (1278035939,16124344052876,1), (1283391659,17215507826576,0), (1285956000,61442541119077,1), (1289515140,91934352519127,0), (1290548700,29669501946202,1), 
  (1294243920,48010157929852,0), (1300999439,125855974186001,0), (1304824140,112133707319752,1), (1311749759,66250286494451,1), (1314777539,15141672738251,1), (1317207420,15254447442352,1), 
  (1318383659,22284843973451,0), (1319622959,39016252917701,1), (1320813540,71577285038377,0), (1327787640,79377996832252,1), (1329318659,110569282715951,0), (1331883000,122040605520952,1), 
  (1340170920,108608222331727,1), (1347033240,72343318056127,1), (1351784700,110466921148702,0), (1352282159,94191427472201,0), (1355479920,2698091755477,0), (1357676759,33494576006951,1), 
  (1364310659,115638618862826,0), (1366060140,66821641145377,0), (1369656540,69965496109627,0), (1369996740,39587607568627,0), (1375245659,77813572228451,1), (1376674499,14020006292351,1), 
  (1378443420,96051866644852,1), (1389023640,34065930657877,0), (1390057200,97910565461827,0), (1392620040,37209785622127,1), (1397358540,46464573664627,0), (1406631539,75739737140126,1), 
  (1408428000,96927894147202,1), (1416715920,83495510957977,1), (1420322040,13708863177127,0), (1421172659,45057861740951,1), (1422601499,107373781181726,0), (1426567259,110470495652576,1), 
  (1428329700,85354209774952,1), (1430892540,24653429935252,0), (1431391500,64172183659702,0), (1433201159,66505053131576,1), (1438780439,27588842723501,0), (1444136159,28680006497201,1), 
  (1445564999,90995925937976,0), (1446541740,14474896194877,0), (1451293200,52598499287452,0), (1452558539,42984026652626,0), (1454988420,70939155271102,1), (1456164659,50127197887826,1), 
  (1465568640,8953219284127,0), (1467099659,12302151253451,0), (1468528499,74618070694226,1), (1475522039,26606171408876,1), (1480367459,50480751588326,0), (1484707439,120942617612876,0), 
  (1490063159,122033781386576,1), (1495457759,61336929921326,1), (1496867040,114705637180252,0), (1498485539,10228316165126,0), (1500915420,5427734296102,0), (1502091659,17371487400326,0), 
  (1503330959,34102896344576,1), (1507670939,104564762369126,0), (1507777740,95272315397377,0), (1511495640,69551283686002,1), (1512529200,7286433113077,1), (1513026659,105655926142826,0), 
  (1514455499,41862360206726,1), (1515092040,72695138650252,0), (1516224420,25627089096727,0), (1527838200,27485787913702,1), (1530401040,92894493450877,0), (1530741240,62516604909877,1), 
  (1539187920,118980863986102,0), (1541384759,28581219433826,1), (1546050240,82715959710502,1), (1549257959,1347185857076,1), (1553597939,71809051881626,0), (1558103040,69393571005877,0), 
  (1560382499,9106649719226,0), (1569172500,119856891488452,1), (1570982159,94347407045951,1), (1572221459,111078815990201,1), (1577460420,106424508299227,0), (1581917159,56522360411576,0), 
  (1583345999,118838279852351,0), (1590339539,70826380567001,0), (1591637040,47582427276502,1), (1595184959,94700960746451,1), (1600423920,73668797811727,1), (1604880659,40144505167826,1), 
  (1607286240,37403893536127,0), (1613303039,54448525323251,0), (1615732920,93868152612352,1), (1616909159,61591696558451,0), (1619339040,24081504831502,1), (1627844159,23766649924076,1), 
  (1630249740,4648183048627,0), (1630408500,74544825314077,0), (1633238759,89179283835701,1), (1645451939,6297630906626,0), (1650807659,7388794680326,1), (1652236499,69704714121101,0), 
  (1652873040,2270361102127,1), (1656202259,72801428591951,1), (1664075459,45567395015201,1), (1668415439,116029261039751,1), (1668681000,61988469627202,0), (1675199999,53326858877351,1), 
  (1675836540,95624135991502,1), (1679165759,56423573348201,0), (1680575040,104878924034002,1), (1682193539,5314959592001,1), (1687549140,112679635827877,0), (1688582700,50414785254952,1), 
  (1691485740,85445602251127,1), (1702129259,40045718104451,1), (1710512640,79923925340377,1), (1711546200,17659074767452,1), (1714109040,83067780304627,0), (1714342439,83273550552251,1), 
  (1718847540,92322568347127,0), (1719698159,84364714325951,1), (1721126999,20571148389851,1), (1729758240,72889246564252,1), (1731726659,105811905716576,1), (1732965959,122543314660826,1), 
  (1738204920,3244020263602,1), (1741811040,59566857859627,0), (1742661659,67986859082201,1), (1748785140,67367569653502,1), (1749818700,5102719080577,0), (1752381540,70511424617752,1), 
  (1752880500,110030178342202,0), (1767053999,113924923279226,0), (1768030740,60332890877377,1), (1768189500,4120047765952,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 120378758936914, [
  (1010999,76451300143457,1), (4685040,24175410545764,0), (9175680,15688042006114,1), (10536599,113307540314207,0), (21836099,117778954761707,1), (25845599,1392196148582,1), 
  (25879619,4226171692982,0), (29490599,124876025367332,0), (32139180,58270465639864,1), (34253399,17194660075832,1), (37145099,5863610596082,1), (41188619,18420312904232,1), 
  (45927000,79434120827539,1), (50612040,109340257813264,1), (55612980,59762670228739,0), (57799980,81833779914364,0), (68890500,122016544461289,1), (73575540,25813196070139,1), 
  (76279439,71106515623382,0), (77555999,21312520822832,0), (78576480,102345093862489,1), (80763480,124416203548114,0), (87081599,58168760993582,0), (92500380,62107563154114,0), 
  (94736099,65265831599207,1), (101039400,55522452171664,1), (101539980,18818032119364,0), (102390599,72362902204832,1), (110079119,82293948354857,1), (115463880,104689986787864,1), 
  (117613739,109430696893757,1), (117733619,89391018960482,1), (119502540,110978043337639,0), (121344599,83931387257957,1), (124002900,98104875805414,0), (124503480,61400455753114,1), 
  (125268239,116527767499382,0), (126107399,102359507343332,0), (133761899,109456577948957,1), (137781000,123654329985664,1), (146956680,18963613054864,1), (149653980,126053989072489,0), 
  (154100999,92283226879082,1), (161390880,63745348678489,0), (165429540,70033405228264,0), (170430480,20455817643739,0), (171281099,10127052278582,0), (172617480,42526927329364,1), 
  (178935599,17224122884207,1), (186624119,27155169034232,1), (190235099,21695537331707,1), (194278619,34252239639857,0), (194997899,40123657417082,1), (197889599,28792607937332,1), 
  (201933119,41349310245482,1), (207317880,22800710569114,1), (210306899,54317798628332,0), (211356540,29088767118889,1), (218544480,1582289219989,1), (221714939,79841371753382,1), 
  (222991499,30047376952832,0), (238810680,63183822212989,1), (239320980,22093603168114,0), (244678439,101132583570257,1), (252598500,84347477400664,1), (253244880,107965557836614,0), 
  (262284480,64676026801864,1), (263135099,95291899546082,1), (264471480,86747136487489,1), (270703739,125262623629382,0), (276208380,24438496093489,1), (278478119,112320016301732,1), 
  (284737680,22239184103614,0), (284747400,17853385111039,0), (285247980,107258450435614,0), (305914439,31799663038382,0), (307190999,108115153614707,0), (313568939,38896733644007,1), 
  (314845499,115212224220332,0), (321223439,45993804249632,1), (322499999,122309294825957,1), (330664680,107404031371114,1), (332025599,33056049619832,0), (345098880,26076281617864,1), 
  (349137540,32364338167639,0), (350979599,44624534672957,1), (354138480,108896235959989,0), (354903239,77220914914382,0), (358634099,51721605278582,1), (362677619,64278307586732,0), 
  (363396899,70149725363957,0), (367416000,45040624815664,0), (370212239,91415056125632,1), (372101040,74946761801389,0), (376591680,66459393261739,0), (379288980,47440283902489,1), 
  (382459439,102770369094632,1), (390379500,87623048449414,1), (395064540,117529185435139,0), (399564900,104656017902914,1), (402252480,90022707536239,0), (416225099,111123826281707,0), 
  (418028040,34002123692014,1), (422518680,25514755152364,1), (423028980,110534021484364,1), (423879599,118220896887332,1), (423913619,121054872431732,0), (425215980,6495645793114,1), 
  (436306500,46678410340039,0), (436952880,70296490775989,1), (439102739,29179206199382,0), (439222619,9139528266107,1), (439941899,15010946043332,1), (445482180,68097178786114,0), 
  (445491900,63711379793539,0), (445992480,27006959741239,1), (446757239,36276276805007,1), (447596399,22108016648957,0), (460280999,123947080350332,1), (463955040,119166970959514,0), 
  (466658939,54728660379632,1), (467935499,4934665579082,1), (468455400,106293803427289,1), (468955980,69589383374989,1), (471142980,91660493060614,0), (474313439,61825730985257,0), 
  (475589999,12031736184707,1), (482233500,5733772230664,1), (482879880,29351852666614,1), (485115599,48887976355457,0), (491418900,22766741684164,1), (500424599,63082117566707,1), 
  (500458619,65916093111107,1), (504069599,60456461408582,1), (508079099,70179188172332,0), (508113119,73013163716732,0), (514372680,69734964310489,0), (514882980,28644745265614,0), 
  (515647739,100149912255632,0), (515767619,80110234322357,1), (519378599,74650602619832,0), (524141399,93078722705207,1), (528806880,114516699934114,1), (530956739,114344053466882,0), 
  (532845540,120804756483889,1), (537336180,112317387944239,0), (537846480,71227168899364,0), (544480499,75905371635332,0), (551124000,7371557755039,0), (551770380,30989638190989,0), 
  (552134999,83002442240957,1), (558512939,13784022270257,0), (560299680,28790326201114,0), (560309400,24404527208539,1), (562996980,9771216841864,0), (569315099,846267640457,1), 
  (574733880,73572061824739,1), (578772540,79860118374514,1), (583263180,71372749834864,1), (584624099,15040408851707,0), (584658119,17874384396107,1), (585960480,52353640475614,1), 
  (592192739,45011132935007,1), (597697380,116154485458489,0), (599847239,52108203540632,1), (599967119,32068525607357,1), (600686399,37939943384582,0), (603578099,26608893904832,1), 
  (608340899,45037013990207,0), (621025499,20766592314707,0), (624699540,38915480265139,0), (628679999,27863662920332,0), (629700480,115447378057489,1), (635057939,84754728326507,0), 
  (642978000,51591766913164,0), (643988999,42057804131582,1), (652163400,68624736366664,1), (661203119,88845090452357,1), (664814099,83385458749832,0), (666587880,117792270982864,0), 
  (672468599,90482529355457,1), (676512119,103039231663607,0), (677231399,108910649440832,0), (677814480,96573849633739,1), (680123099,97579599961082,0), (688905000,10647128803789,0), 
  (691701239,11163565431257,1), (693590040,40553265789514,1), (698080680,32065897249864,1), (698590980,117085163581864,1), (700777980,13046787890614,1), (705224999,98834368976582,1), 
  (711868500,53229552437539,0), (712879499,105931439582207,1), (716553540,83135689423264,1), (720533999,113028510187832,0), (721044180,74648320883614,0), (723741480,55629211524364,0), 
  (726911939,43810090217132,1), (730059599,23775264981707,0), (734832000,95811976071289,1), (735478380,119430056507239,1), (744007680,117230744517364,1), (744517980,76140525472489,0), 
  (749013599,35343750034832,0), (760711619,54997522948607,1), (761430899,60868940725832,0), (776739899,75063081937082,1), (780759000,54867337961914,1), (781769999,43695589655957,1), 
  (788147939,100586655062132,1), (792631980,57266997048739,0), (803456939,114780796273382,1), (808407540,1246413204514,1), (813408480,77778310996864,0), (814259099,101843041643582,1), 
  (815595480,99849420682489,1), (829568099,116037182854832,0), (831371040,43828836838264,1), (833213099,113411526696707,1), (835871400,30955669306039,0), (837136739,19898421561257,1), 
  (837256619,125968229004857,1), (837975899,5730161405207,1), (838558980,16322358939364,0), (844791239,26995492166882,0), (854334540,86411260472014,0), (858825180,77923891932364,1), 
  (861522480,58904782573114,0), (880001939,59642016952757,0), (881798400,116120516573539,1), (882298980,79416096521239,1), (890804099,46704262322957,1), (895576500,15560485376914,1), 
  (896222880,39178565812864,0), (898458599,53801332928582,1), (904761900,32593454830414,0), (905262480,121998520154989,0), (906113099,60898403534207,0), (906147119,63732379078607,0), 
  (913801619,70829449684232,1), (917412599,65369817981707,0), (918540000,58142909010664,0), (919186380,81760989446614,1), (923225040,88049045996389,1), (925067099,72466888587332,0), 
  (927725400,75175878464164,0), (928990739,105063268828757,0), (941503500,100725332644414,1), (948892439,123515652403382,0), (950679180,122144101090489,1), (951189480,81053882045614,1), 
  (953376480,103124991731239,0), (956546939,4503237632132,1), (964201439,11600308237757,0), (965477999,87915798814082,0), (967349099,117674968379207,1), (969152040,47104407887014,1), 
  (973652400,34231240354789,1), (974152980,123636305679364,1), (975003599,124772038984832,0), (976339980,19597929988114,1), (982658099,5759624213582,0), (982692119,8593599757982,1), 
  (986303099,3133968055457,1), (988076880,83398774970989,0), (990312599,12856694819207,0), (990346619,15690670363607,0), (992115540,89686831520764,1), (996606180,81199462981114,0), 
  (996615900,76813663988539,1), (997881239,42827418902507,0), (998001119,22787740969232,0), (998720399,28659158746457,0), (1001612099,17328109266707,0), (1005655619,29884811574857,0), 
  (1011040380,125981198604739,0), (1019569680,123781886614864,0), (1022266980,104762777255614,1), (1033357500,18836056425664,0), (1034003880,42454136861614,1), (1038042540,48742193411389,1), 
  (1040746439,82571014294007,1), (1042022999,32777019493457,1), (1042533180,40254824871739,1), (1045230480,21235715512489,1), (1048400939,89668084899632,1), (1056967380,85036560495364,1), 
  (1065496680,82837248505489,1), (1065506400,78451449512914,0), (1070502599,81201744717332,1), (1074426239,113798124958757,1), (1083969540,7797555302014,0), (1088460180,125419672139239,1), 
  (1088469900,121033873146664,1), (1090574399,113824006013957,0), (1102248000,20473841950039,1), (1106933040,50379978935764,0), (1110913499,96650654944082,1), (1111423680,41892610396114,1), 
  (1111433400,37506811403539,0), (1111933980,802391351239,0), (1114120980,22873501036864,1), (1117291439,27432234973382,0), (1125211500,63056265583789,1), (1125857880,86674346019739,0), 
  (1134387180,84475034029864,1), (1134396900,80089235037289,0), (1135748099,21591550949207,1), (1143402599,28688621554832,1), (1143436619,31522597099232,0), (1147047599,26062965396707,0), 
  (1148821380,3147284276614,1), (1152860040,9435340826389,1), (1154702099,33160036002332,1), (1157860980,85967238618739,1), (1158625739,65756416243757,1), (1159464899,51588156087707,0), 
  (1162356599,40257106607957,1), (1166280239,72853486849382,0), (1167119399,58685226693332,0), (1171784880,45729707910364,1), (1173934739,79950557455007,1), (1174773899,65782297298957,0), 
  (1180824480,2440176875614,0), (1183011480,24511286561239,1), (1186181939,91305870424007,1), (1187458499,41511875623457,0), (1193836439,98402941029632,1), (1194102000,64694051108164,1), 
  (1194748380,88312131544114,0), (1198787040,94600188093889,0), (1202767499,55706016834707,0), (1203277680,86112819554239,1), (1203287400,81727020561664,0), (1221750540,11073126350764,1), 
  (1226241180,2585757811114,1), (1226751480,87605024143114,0), (1227602099,106756398216707,1), (1227636119,109590373761107,0), (1238901599,111227812664207,0), (1242825239,17714707528757,1), 
  (1243664399,3546447372707,0), (1244714040,53655549984514,0), (1249714980,4077962399989,0), (1251318899,10643517978332,0), (1258973399,17740588583957,1), (1262992500,66331836632539,0), 
  (1264003499,112482581679707,1), (1267677540,96237973618264,1), (1271657999,119579652285332,1), (1272168180,87750605078614,0), (1272177900,83364806086039,0), (1285690439,57458302920257,1), 
  (1286966999,7664308119707,1), (1288838099,37423477684832,0), (1295131680,4223543335489,1), (1295641980,89242809667489,0), (1297828980,111313919353114,1), (1307792099,48991962737957,0), 
  (1309565880,49005278959114,0), (1311835619,61548665046107,1), (1315446599,56089033343582,0), (1319370239,88685413585007,0), (1319490119,68645735651732,0), (1320209399,74517153428957,1), 
  (1323101099,63186103949207,0), (1327024739,95782484190632,1), (1327144619,75742806257357,0), (1331883000,67969622156914,1), (1335518399,88711294640207,1), (1336568040,97875759142639,1), 
  (1343755980,70369281243739,0), (1346926439,114234867765257,1), (1355492880,8060640849739,1), (1362235439,2319523599632,0), (1363511999,78635014175957,1), (1364532480,90880595191864,1), 
  (1373037599,115491254346707,0), (1377810000,27024984047539,0), (1378456380,50643064483489,1), (1380692099,122588324952332,0), (1386985680,48443752493614,0), (1386995400,44057953501039,1), 
  (1395915239,33546634264382,0), (1396035119,13506956331107,1), (1400773500,69607407681289,1), (1401419880,93225488117239,1), (1403569739,40643704870007,0), (1405458540,99513544667014,0), 
  (1407300599,15144395234207,1), (1409958900,86640377134789,0), (1410459480,49935957082489,0), (1412063399,33572515319582,1), (1419717899,40669585925207,1), (1423737000,112189831315039,0), 
  (1431125939,66193159050257,0), (1432922400,3113315391664,0), (1433422980,92518380716239,1), (1435609980,114589490401864,1), (1438780439,73290229655882,1), (1446434939,80387300261507,0), 
  (1447346880,52280850007864,0), (1449582599,60352475026082,1), (1456386480,8991318973114,1), (1457237099,67449545631707,0), (1458573480,31062428658739,0), (1464891599,74546616237332,0), 
  (1468536599,71920960079207,1), (1469664000,71245193205664,0), (1472546099,81643686842957,0), (1472580119,84477662387357,0), (1474349040,101151330191389,1), (1480114739,111614410926257,0), 
  (1480234619,91574732992982,1), (1480953899,97446150770207,1), (1483845599,86115101290457,1), (1488608399,104543221375832,0), (1492627500,113827616839414,0), (1495423739,125808552137507,1), 
  (1504500480,116227275926239,1), (1515325439,18151450335257,1), (1515591000,30300555096289,1), (1516601999,94466940911582,0), (1524256499,101564011517207,1), (1524776400,47333524549789,1), 
  (1525276980,10629104497489,0), (1527463980,32700214183114,1), (1530634439,32345591546507,1), (1538554500,72882978730039,0), (1539200880,96501059165989,0), (1547739900,89915948183539,1), 
  (1548240480,53211528131239,0), (1549091099,26504907522332,0), (1560390599,30976321969832,0), (1562164380,12973997422864,0), (1568045099,38073392575457,1), (1571203980,95793951764989,0), 
  (1571968739,70669772816882,0), (1572807899,56501512660832,0), (1580462399,63598583266457,1), (1584481500,31938340620664,1), (1585492499,32231090985332,0), (1589166540,61844477606389,1), 
  (1591870439,89122156391507,1), (1593146999,39328161590957,0), (1596354480,34337999707489,1), (1600801499,46425232196582,1), (1608091380,98138844690364,0), (1612130040,104426901240139,1), 
  (1616620680,95939532700489,0), (1617130980,54849313655614,0), (1617981599,90378542972957,0), (1625636099,97475613578582,1), (1625670119,100309589122982,0), (1630408500,117103187888164,1), 
  (1639593900,8026671964789,1), (1640094480,97431737289364,0), (1640979119,114503730334232,1), (1641698399,120375148111457,1), (1644590099,109044098631707,0), (1648633619,121600800939857,0), 
  (1649352899,1362733340207,0), (1654018380,57194206580989,1), (1657007399,8459803945832,1), (1658057040,63482263130764,1), (1665244980,35975785231864,0), (1685511180,97577318224864,1), 
  (1685520900,93191519232289,1), (1688208480,78558208865614,1), (1694526599,35239763652332,1), (1699945380,16249568471614,0), (1703984040,22537625021389,0), (1708984980,99069522813739,1), 
  (1709869619,52267880407982,1), (1717524119,59364951013607,0), (1722262500,35213911669414,1), (1725058739,86501699552507,1), (1725897899,72333439396457,1), (1726947540,65120048655139,1), 
  (1731438180,56632680115489,0), (1731447900,52246881122914,0), (1731948480,15542461070614,0), (1732713239,93598770158132,1), (1749911040,107702472288889,1), (1752614939,112051153732757,0), 
  (1754411400,94829304756664,1), (1754911980,58124884704364,1), (1760269439,119148224338382,0), (1768189500,120378758936914,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 30221162111942, [
  (1265339,39049878963496,0), (2422019,8686548516046,1), (2956500,5821912862567,0), (9760500,17043776640692,0), (15043439,115043127294496,1), (15309000,86997726956942,1), 
  (18994500,77312550831317,1), (24228839,81632302597246,1), (25069500,73820341485692,1), (30955079,107476731482521,0), (33574500,119375042552567,0), (34303500,7979630299442,0), 
  (42079619,30580881351421,0), (45927000,74441371270067,1), (56878319,116873980869046,0), (60970439,74098489185121,0), (70996500,118040550643817,1), (76882079,66532093373146,1), 
  (79501500,37485766333817,0), (86305500,48707630111942,0), (88006500,83040467400692,0), (94276019,52906757674171,0), (94810500,94262331178817,1), (99845579,109114517006896,1), 
  (102805319,75929342759671,0), (103315500,13707546868817,0), (106596000,79920875925692,1), (106897439,33153851075746,0), (110970119,32218666875796,0), (113157119,54289776561421,1), 
  (116082839,125852511755371,0), (117239519,95489181307921,1), (118503000,68031766193192,0), (118624500,70484111713817,0), (121905000,10587955393817,1), (133812000,124808331038192,1), 
  (133933619,74801090509546,1), (136120619,96872200195171,0), (137214000,67364520238817,1), (145772579,68169878897521,0), (148732319,34984704650296,1), (149242500,57927756026942,1), 
  (152523000,124141085083817,1), (155196000,51983201160692,1), (159084119,13345138452046,1), (160744500,121937151476942,1), (162009839,84907873645996,0), (163166519,54544543198546,1), 
  (163701000,97537902227567,0), (164430000,112251975351317,0), (179010000,28204981695692,0), (179860500,45371400340067,1), (179860619,33856452400171,0), (185814000,39426845473817,1), 
  (191699579,27225240788146,1), (194319000,84981546540692,0), (194659319,120149551917796,0), (198751439,77374060233871,1), (202824119,76438876033921,1), (205011119,98509985719546,1), 
  (207936839,43963235536621,0), (209093519,13599905089171,0), (214663079,69807664421896,1), (224937000,72425190853817,0), (230900339,86545659170371,0), (231741000,83647054631942,0), 
  (237289500,27491519571317,1), (237626579,112390088055646,0), (240586319,79204913808421,1), (244678439,36429422124496,0), (252031500,114860300445692,1), (252598500,84268084416317,1), 
  (255020519,98764752356671,0), (255555000,59868835166942,1), (260590079,28863026312521,1), (263549819,121787337442171,1), (267340500,45527379913817,0), (279247500,33638270181317,0), 
  (283216500,71711728729442,0), (290605439,121594269391996,0), (294556500,90414835026317,0), (296865119,16620709500796,0), (309987000,23534260015067,0), (313267500,89747589071942,1), 
  (313568939,38067207648871,1), (315940500,17589705148817,1), (319828619,59203133134546,0), (324445500,63144406215692,1), (325174500,77858479339442,1), (325296000,80310824860067,0), 
  (329480579,30500811836896,0), (331249500,74366269993817,0), (332440319,123425122966546,1), (339754500,119920971060692,0), (340605000,10977904328192,0), (340605119,79714447082671,0), 
  (345717839,47238806585371,1), (346558500,5033349461942,0), (355063500,50588050528817,0), (355403819,39898061223421,1), (355792500,65302123652567,1), (367416000,5654379246317,1), 
  (368681339,89821230219121,1), (378367319,82480484857171,1), (382459439,39704993173246,1), (385681500,38031694841942,0), (386532119,38769808973296,1), (397467000,23690239588817,1), 
  (398034000,119207508936317,1), (398371079,32138597361271,1), (401330819,125062908490921,0), (409495619,81352232607046,1), (411682619,103423342292671,1), (412776000,80466804433817,1), 
  (415765019,18513261662296,0), (416299500,25475339155067,1), (428652000,106651153249442,1), (434646119,19896280549546,1), (438728519,61095685296046,1), (439992000,125354259546317,0), 
  (443394000,67910448746942,1), (443961000,37318232717567,0), (455301000,56021339014442,1), (455422619,40407594497671,0), (457609619,62478704183296,0), (458703000,124687013591942,0), 
  (459270000,94094797562567,0), (467261579,33776382885646,1), (470610000,112797903859442,1), (478386119,82990018131421,1), (484655519,20151047186671,1), (486040500,45917328848192,1), 
  (497276939,398140588246,1), (497542500,109926724298192,0), (507303000,96749338826942,1), (512851500,40593803766317,0), (516148319,85756055905921,1), (516537000,30908627640692,0), 
  (522612000,27416418295067,1), (524313119,42045380022046,0), (526500119,64116489707671,0), (528160500,97370368611317,0), (529425839,9569739524746,1), (530582519,105315894454171,1), 
  (531117000,72971119361942,1), (537921000,84192983140067,0), (539111819,2228994162796,0), (543469500,28037448079442,0), (546426000,3638198830067,0), (549463619,106698913341421,1), 
  (562075319,44811417796546,1), (568539000,71636627453192,0), (570240000,105969464741942,1), (572427119,23171851598296,0), (574087500,15481092392567,1), (576509519,64371256344796,1), 
  (582079079,120579015677521,0), (585549000,36636544210067,1), (588829500,102849873266942,1), (593203619,43683165546421,0), (595390619,65754275232046,1), (599473019,106953679978546,1), 
  (604138500,33516952735067,0), (604705500,2924736705692,0), (605042579,37051953934396,0), (612094439,87200773380121,1), (616045500,21627843002567,1), (619447500,90293517580067,1), 
  (620014500,59701301550692,1), (634756500,20960597048192,1), (635057939,3673711636996,1), (635323500,116477866395692,0), (637429500,74912198501942,1), (639130619,2738527437046,0), 
  (644243339,96372372316621,0), (646663500,9071487315692,0), (650969579,122216801201896,0), (652738500,5579277970067,1), (661972500,65848052160692,1), (662094119,45320951070796,1), 
  (668363519,108591465502921,1), (673596000,6200307754442,1), (676892819,5504565211546,1), (680984939,88838558904496,0), (685057619,87903374704546,1), (687244619,109974484390171,0), 
  (690170339,55427734207246,1), (691861500,38577623350067,0), (696896579,81272163092521,0), (698665500,49799487128192,0), (707170500,95354188195067,1), (710208119,26447422647046,1), 
  (713133839,98010157840996,1), (713974500,106576051973192,1), (719523000,50420516912567,0), (719860079,123854586726271,1), (726911939,47893920795121,0), (729283500,37243131441317,1), 
  (734832000,107197081757567,0), (736097339,14483096097871,1), (742823579,40327524983146,1), (746293500,2243048198192,1), (749574000,68456377255067,1), (750141000,37864161225692,1), 
  (753948119,89541160228921,0), (756135119,111612269914546,0), (760217519,26702189284171,0), (761602500,59019613043192,1), (765450000,94640726070692,0), (765787079,82909948616896,0), 
  (768746819,49724774369671,1), (776790000,113343832367567,0), (776911619,6014098485796,1), (779098619,28085208171421,0), (780759000,25307805538817,1), (795802439,49531706319496,1), 
  (796068000,82084370383817,0), (798174000,40518702490067,1), (799875119,48596522119546,1), (803722500,110472652806317,0), (804987839,16120881622246,1), (806144519,111867036551671,1), 
  (806679000,86073403556942,1), (811714079,41965310507521,0), (814673819,8780136260296,0), (819031500,41139732274442,0), (821988000,16740483025067,0), (834340500,97916297119442,0), 
  (834677579,84547734141271,1), (837297000,73517047870067,0), (837637319,51362559894046,0), (845802119,7651884010171,0), (847989119,29722993695796,1), (849649500,28583376587567,1), 
  (852071519,70922398442296,1), (859410000,15405991116317,1), (860600819,93944983527796,1), (867915000,60960692183192,0), (868765619,50234307643921,1), (875035019,113504822076046,1), 
  (879700500,46619236930067,1), (880604579,43603096031896,0), (883224000,117737257028192,0), (883564319,10417921784671,0), (887656439,93751915477621,1), (895576500,72803585745692,1), 
  (896841839,60341090780371,0), (897998519,29977760332921,1), (906527819,53000345418421,1), (916879619,31360779220171,0), (920962019,72560183966671,1), (926531579,2658457922521,1), 
  (929491319,95582769052171,0), (933583439,52807277368246,1), (937534500,78950336355692,1), (937656000,81402681876317,1), (937656119,51872093168296,1), (941503500,117023794903817,0), 
  (952454819,12055707309046,0), (956245500,78283090401317,0), (956546939,95389701001996,0), (958918500,6125206478192,0), (960619619,94454516802046,0), (964467000,76079156794442,0), 
  (967423500,51679907545067,1), (972458579,87823305190021,1), (974227500,62901771323192,0), (979510439,11862639258871,0), (982732500,108456472390067,0), (983583119,10927455058921,0), 
  (989536500,119678336168192,1), (989852519,74197969491046,0), (998770500,53837624981942,1), (1010394000,120299365952567,1), (1021345319,13693492833421,0), (1025437439,97027486526371,1), 
  (1028659500,26567196171317,0), (1031697119,118163412012046,1), (1035463500,37789059949442,1), (1040445000,12225740918192,1), (1043968500,83343761016317,1), (1044308819,56275916467171,1), 
  (1050772500,94565624794442,0), (1052473500,2788976706317,0), (1052473619,12565240583296,1), (1055754000,69002305763192,0), (1056321000,38410089733817,1), (1058743019,75835755015421,1), 
  (1059277500,14010840484442,1), (1067782500,59565541551317,0), (1075437119,55147664217046,1), (1077624119,77218773902671,1), (1080549839,22672023719746,1), (1090235819,15331278357796,0), 
  (1098279000,44556840343817,1), (1098400500,47009185864442,1), (1098400619,97730087850796,1), (1102248000,82630298891942,1), (1110239579,91098876238771,1), (1113199319,57913701991546,0), 
  (1113588000,101333405188817,0), (1113709500,103785750709442,1), (1116990000,43889594389442,1), (1121364119,14203026107671,0), (1126476839,107836870987246,1), (1128897000,32000484656942,0), 
  (1133203079,7571814495646,0), (1140254939,57720633941371,1), (1149440339,24309809244121,1), (1150281000,85284840156317,1), (1156166579,50154238129396,1), (1158786000,4730055846317,1), 
  (1159515000,19444128970067,0), (1163218439,100303057575121,0), (1167291119,99367873375171,1), (1169478119,121438983060796,0), (1172403839,66892232877871,1), (1179130079,92736661763146,0), 
  (1186181939,16775995831996,1), (1189404000,118283185536317,1), (1192441619,37911921317671,1), (1196208000,3395563937567,0), (1201756500,73349514253817,0), (1204713000,48950265004442,1), 
  (1205053319,102133911149671,0), (1213218000,94504966071317,1), (1217065500,4016593721942,0), (1218330839,25947594768496,0), (1219487519,121693749697921,0), (1225057079,51792023653771,1), 
  (1236181619,101005658899546,1), (1238368619,123076768585171,0), (1241294339,68530018402246,1), (1242451019,38166687954796,1), (1243714500,79496264863817,0), (1243836000,81948610384442,0), 
  (1247683500,117569723411942,1), (1259023500,10163344331942,0), (1259145000,12615689852567,1), (1259145119,17478597156421,1), (1261332119,39549706842046,1), (1274454000,69392254697567,1), 
  (1277734500,9496098377567,0), (1278035939,60996204990121,0), (1278301500,105013367725067,0), (1280407500,63447699831317,1), (1282108619,60061020790171,0), (1289641500,123716474021942,1), 
  (1289763000,59334165692,0), (1293947579,53429809178146,0), (1301265000,64068729615692,1), (1304221500,39669480366317,1), (1305072000,56835899010692,1), (1310184839,70167803926621,1), 
  (1311341519,39804473479171,0), (1319530500,96446045211317,1), (1320259500,111160118335067,0), (1326334500,107667908989442,0), (1330222619,41187492366421,1), (1333148339,112750227560371,1), 
  (1334305019,82386897112921,1), (1339874579,12485171068771,0), (1341643500,38334988457567,1), (1346926439,62633990514496,0), (1350999119,61698806314546,1), (1356111839,29223165817246,0), 
  (1357268519,124969320746671,1), (1361934000,69548234271317,1), (1362501000,38956018241942,1), (1365457500,14556768992567,1), (1369889939,105216414148246,1), (1379075339,71805589450996,0), 
  (1380232019,41442259003546,0), (1385801579,97650018336271,1), (1389271500,116888034904442,0), (1392552000,56991878584442,0), (1393119000,26399662555067,0), (1399113119,42825277890796,1), 
  (1404459000,45102768851942,0), (1407861000,113768443429442,1), (1419768000,101879333696942,1), (1419889619,63336591838921,0), (1422076619,85407701524546,1), (1423170000,44435522897567,1), 
  (1423737000,13843306868192,0), (1434688319,23520205979671,1), (1438479000,101212087742567,1), (1438780439,106854199672621,1), (1439046000,70619871713192,0), (1442853119,105919015472671,1), 
  (1447965839,73443374975371,0), (1449122519,43080044527921,1), (1450386000,89322978010067,1), (1454692079,99287803860646,0), (1456461000,85830768664442,0), (1464966000,5275984354442,1), 
  (1465816500,22442402998817,0), (1465816619,22391953729546,1), (1471770000,16497848132567,1), (1472086019,85662468161671,1), (1477318500,86451798448817,1), (1477655579,15760742117521,0), 
  (1481004000,76766622323192,1), (1487079000,73274412977567,0), (1492627500,17118877916942,0), (1495049519,2135406418546,1), (1495584000,118829114044442,0), (1502388000,3941492445692,1), 
  (1503578819,25157991504046,1), (1507670939,108491985196996,1), (1510893000,49496193512567,1), (1511743619,107556800997046,0), (1516856339,75081160499746,1), (1518013019,44717830052296,1), 
  (1523245500,4562522230067,0), (1533006000,117494622135692,1), (1534707119,24029739253921,0), (1538554500,61339087075067,0), (1549505819,110322838771546,1), (1553296500,22598382572567,0), 
  (1559857619,88683272573296,1), (1565325000,13161618360692,0), (1569172500,48782731388192,1), (1569509579,59980951275646,0), (1576561439,110129770721371,1), (1580512500,67485837685067,0), 
  (1582821119,5156210830171,1), (1583914500,10042026885692,1), (1592473079,102563374909396,1), (1595432819,69378200662171,1), (1595943000,605262673817,1), (1599223500,66818591730692,0), 
  (1611130500,54929481998192,0), (1611252000,57381827518817,0), (1615436579,19036313166271,0), (1618396319,111960624295921,1), (1622488439,69185132611996,1), (1622754000,121391222968817,1), 
  (1625710500,96991973719442,0), (1626561000,114158392363817,0), (1626561119,68249948412046,0), (1631673839,35774307914746,0), (1632514500,108213837497567,0), (1632830519,5410977467296,1), 
  (1638063000,52058302436942,0), (1645451939,111767556245746,0), (1647823500,38880916965692,1), (1651711619,6793996354546,1), (1653372000,108834867281942,1), (1654637339,78356731548496,0), 
  (1656328500,84435618032567,1), (1663132500,95657481810692,0), (1668415439,28240494502621,0), (1668681000,39501946750067,0), (1674675119,49376419988296,0), (1677600839,120939155182246,0), 
  (1678757519,90575824734796,1), (1683423000,761242247567,1), (1683990000,96278511595067,1), (1684327079,20674098690646,0), (1686946500,71879262345692,0), (1695451500,117433963412567,0), 
  (1695451619,69887733936421,1), (1698732000,57537807092567,1), (1701721019,7048762991671,1), (1710760500,48101042880692,1), (1714041000,114314371937567,0), (1714342439,113405341770121,1), 
  (1720602119,8431781878921,1), (1724684519,49631186625421,0), (1729350000,44981451405692,1), (1730254079,105838945958146,1), (1733213819,72653771710921,0), (1737305939,29878280026996,1), 
  (1741378619,28943095827046,1), (1745226000,71165800221317,1), (1753217579,22311884215021,0), (1756566000,89868906518192,1), (1756687500,92321252038817,1), (1759968000,32425095718817,1), 
  (1760269439,72460703660746,1), (1766529119,93596629146421,0), (1768189500,30221162111942,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 169991548502483, [
  (282240,36927248458808,0), (340200,75533784852233,1), (644159,237554749282204,0), (1435439,99471950878654,1), (2345159,1410340156579,0), (3247920,43060095704333,1), 
  (3641040,87419954722808,1), (3742200,83783371197233,1), (4157039,198054507701404,1), (5190959,78969546381079,0), (5342159,84446355093454,0), (5990040,172518366245933,1), 
  (7043040,95669541067808,0), (8252640,103896211895183,0), (8350920,55434475221833,0), (8845200,96157750714733,1), (10850159,11722323087829,1), (11641439,111846330396154,1), 
  (13695959,89281529312329,0), (14327759,137688923472454,1), (14495040,193142332108433,0), (16028759,139751320058704,0), (16757640,124520177757683,0), (16855920,76058441084333,1), 
  (18488999,868879211554,0), (18993240,82299973356308,1), (19355159,22034306019079,0), (20146439,122158313327404,1), (20651040,128667886447808,1), (21167039,218678473563904,0), 
  (22395240,90549559701308,0), (23000040,213766297970933,1), (24533759,150063302989954,0), (25754040,141042265965308,1), (25754159,109195114128454,0), (26993999,11180862142804,1), 
  (29672039,228990456495154,0), (30352439,134532692844904,1), (30365640,157518523137683,1), (30463920,109056786464333,1), (31373039,231052853081404,0), (32319000,10155813068108,1), 
  (33797999,19430448487804,0), (35498999,21492845074054,0), (36365159,42658271881579,1), (37156439,142782279189904,0), (39878039,3158030300779,0), (41106240,135922284598808,0), 
  (41711040,20932217156558,0), (42612959,124342271278579,1), (43244759,172749665438704,1), (43973640,190516868517683,1), (45113040,29181803501558,0), (45927000,43154158448108,1), 
  (47362439,155156658707404,1), (48383039,13470013232029,0), (50048759,180999251783704,1), (51117959,134654254209829,0), (52508999,42116810936554,1), (52576920,162679097706833,0), 
  (52970040,207038956725308,1), (54714240,168920629978808,0), (55076159,65344634330329,0), (56372040,215288543070308,0), (56888039,23781996163279,0), (57679920,175053477224333,0), 
  (58116240,177170216323808,0), (58174200,215776752717233,1), (58589039,25844392749529,0), (58721040,62180148881558,1), (59774159,150443045853454,1), (60254759,193373631301204,0), 
  (61013999,52428793867804,1), (61475040,227662922587808,0), (61475159,152505442439704,1), (62684640,235889593415183,1), (62714999,54491190454054,1), (62937000,84402090173108,0), 
  (65282159,77719013847829,1), (66086640,5932374048308,1), (66679200,236400718579733,0), (68040000,96776469690608,1), (68279159,160755028784704,0), (68759759,203685614232454,0), 
  (69828959,157340616658579,1), (69980159,162817425370954,0), (71189640,18306753565808,0), (71219999,64803173385304,1), (71287920,208051822604333,0), (71442000,105026056035608,0), 
  (71724240,210168561703808,0), (71782200,10568292385358,0), (73787159,88030996779079,0), (74578439,188155004087404,0), (74689920,216301408949333,0), (75083040,22454462255933,0), 
  (76545000,117400435553108,0), (77264759,213997597163704,1), (77432040,107552873779058,1), (78333959,167652599589829,1), (78485040,30704048600933,0), (78485159,173129408302204,0), 
  (78965759,216059993749954,1), (79792920,228675788466833,1), (83588040,43078428118433,0), (84104039,56780341543279,0), (85332240,4960101371933,0), (86838959,177964582521079,0), 
  (86990159,183441391233454,1), (88229999,85427139247804,1), (89930999,87489535834054,1), (90435240,17334480889433,1), (91588439,208778969949904,1), (92093040,63702393980933,0), 
  (92609039,67092324474529,1), (93302640,71929064808308,1), (93837240,25584067234433,1), (94442040,148800805504058,1), (95495159,193753374164704,0), (95975759,236683959612454,0), 
  (96734999,95739122179054,1), (96802920,31716914479958,1), (97196040,76076773498433,1), (98405640,84303444325808,1), (98435999,97801518765304,0), (98940240,37958446751933,0), 
  (100093439,219090952881154,1), (101114039,77404307405779,0), (101905920,44091293997458,0), (103848959,198588548383579,0), (104000159,204065357095954,0), (104480759,8789136831829,1), 
  (105701159,206127753682204,1), (106910640,104927410188308,1), (106940999,108113501696554,0), (107807159,129278928504079,0), (108050040,181799150884058,1), (108598439,229402935812404,1), 
  (109508159,131341325090329,0), (110804040,109075118878433,1), (110905200,105438535352858,0), (112266000,204021092175608,1), (112353959,208900531314829,1), (112505159,214377340027204,0), 
  (113153040,194173530401558,1), (114054959,210962927901079,0), (114206159,216439736613454,0), (114686759,21163516349329,1), (115415640,125551376050808,1), (117103439,1508113031779,1), 
  (118804439,3570509618029,1), (120518640,137925755568308,1), (122559959,221274910832329,0), (124018920,97713605239958,1), (124412040,142073464258433,1), (124513200,138436880732858,1), 
  (125651999,130799864145304,1), (125874000,237019437555608,0), (126156240,103955137511933,1), (126518159,151965290952829,0), (127309439,13882492549279,0), (131216159,237063702475954,0), 
  (131696759,41787482211829,0), (132523920,118337571102458,0), (134379000,19436597706233,1), (134661240,124579103374433,0), (135266040,9589035932183,1), (137515439,26256872066779,0), 
  (138536039,122777032303279,0), (139569959,3692070982954,1), (140960999,149361433421554,0), (141270959,5754467569204,0), (141422040,183321395983433,1), (141422159,11231276281579,0), 
  (142631640,191548066810808,0), (142729920,143086330137458,1), (143528159,172589256815329,0), (144319439,34506458411779,0), (145229159,174651653401579,0), (146626200,192059191975358,1), 
  (147987000,52434943086233,1), (148874040,42587381312183,1), (149775959,16066450500454,1), (149927040,203945361845933,1), (151166999,161735812939054,1), (151234920,163710295999958,1), 
  (151729200,204433571492858,0), (152824439,44818441343029,1), (155030040,216319741363433,0), (156492000,73058908948733,0), (156579959,24316036845454,0), (156774240,178201414616933,1), 
  (157211759,72723431005579,1), (157379040,63211347174683,1), (158432159,31855242144079,1), (159641640,232795998535808,0), (159671999,172047795870304,0), (159739920,184334261862458,0), 
  (161372999,174110192456554,1), (161877240,190575794134433,1), (162239159,195275619264079,0), (163030439,57192820860529,1), (165337200,237431916872858,1), (165884040,83835313037183,1), 
  (166785959,36690416362954,0), (168176999,182359778801554,1), (168638159,44229621661579,1), (170382240,211199759996933,0), (171535439,67504803791779,0), (172445159,207649998781579,1), 
  (173249640,27587538203933,0), (175290959,47002399294204,1), (177143040,31735246894058,0), (177143159,54541604592829,0), (178382999,194734158319054,1), (178450920,229706986759958,0), 
  (179249159,215899585126579,1), (180950159,217961981712829,0), (181741439,79879183309279,0), (181852920,237956573104958,0), (183708000,139055599708733,0), (183947159,62791190937829,1), 
  (184427759,105721776385579,0), (185648159,64853587524079,1), (186128759,107784172971829,1), (187997040,137457624279683,0), (188811000,151429979226233,1), (191960640,72960263101433,1), 
  (192213000,159679565571233,1), (192300959,67626365156704,1), (192495240,26615265527558,1), (192932759,116033759316829,1), (195362640,81209849446433,0), (195392999,215358124181554,0), 
  (195460920,32748112773083,0), (197093999,217420520767804,1), (197598240,38989645045058,1), (199256040,85357558136558,1), (200465640,93584228963933,1), (201058200,85845767783483,1), 
  (201473039,199085705994529,1), (201605040,170455969659683,1), (202658159,85477553386579,0), (203138759,128408138834329,0), (203965920,53372078635583,1), (204359040,97731937654058,1), 
  (205568640,105958608481433,1), (205821000,192677910951233,0), (208277039,207335292339529,0), (209068920,65746458153083,1), (210924000,205052290468733,1), (211163159,95789536317829,0), 
  (212712959,92375124191704,1), (212864040,118355903516558,0), (214073640,126582574343933,0), (214171920,78120837670583,0), (214666200,118844113163483,0), (214970159,21003107725954,0), 
  (215761439,121127115034279,1), (216671159,23065504312204,1), (217462439,123189511620529,0), (219668159,106101519249079,0), (219711240,92611956287558,0), (220316040,215828694557183,0), 
  (221217959,102687107122954,1), (221369040,138979869379058,1), (221369159,108163915835329,1), (222578640,147206540206433,1), (222676920,98744803533083,1), (223171200,139468079025983,1), 
  (223718040,224078280902183,1), (225967439,133501494551779,1), (226472040,151354248896558,0), (226988039,230021654788279,1), (227934000,8093416481858,1), (228021959,110936693467954,1), 
  (228216240,113235922150058,1), (228653759,159344087628079,1), (228821040,236452660419683,1), (230354759,161406484214329,1), (231083640,167830506068933,1), (231181920,119368769395583,1), 
  (231575040,163728628414058,0), (231676200,160092044888483,1), (234472439,143813477483029,0), (234977040,171978214759058,1), (235493039,2126832007654,1), (236284920,131743148913083,1), 
  (237194039,4189228593904,1), (237326040,18869820570308,0), (238379159,128787881697829,1), (239618999,30773629712179,1), (240080040,184352594276558,1), (240080159,130850278284079,1), 
  (241289640,192579265103933,1), (241824240,146234267530058,1), (242186159,54001453105954,1), (243887159,56063849692204,0), (244678439,156187857000529,1), (244691640,200828851448933,1), 
  (246884159,139099864629079,0), (247364759,182030450076829,0), (248585040,204976560139058,1), (248585159,141162261215329,0), (249824999,43148009229679,1), (249892920,164741494293083,0), 
  (250047000,61715727724358,1), (250329240,166858233392558,0), (250387200,205464769785983,1), (251482439,164437443345529,0), (252392159,66375832623454,1), (253688040,217350939656558,1), 
  (255150000,74090107241858,0), (257090040,225600526001558,0), (258329999,53459992160929,1), (258892200,226088735648483,0), (260897159,76687815554704,1), (262709039,35125177387654,0), 
  (263402640,7994770634558,1), (263655000,94714073104358,0), (264374759,202654415939329,0), (264542040,84866511330308,1), (265595159,161786227077829,1), (266075759,204716812525579,1), 
  (266834999,63771975092179,1), (266902920,205989426018083,1), (269040240,212230958290058,0), (269402159,86999798485954,0), (270193439,187123805794279,0), (270698040,20392065669683,0), 
  (271214039,45437160318904,1), (272005920,218363805535583,1), (272442240,220480544635058,1), (272500200,20880275316608,1), (272915039,47499556905154,0), (273047040,105490477192808,1), 
  (274100159,172098210009079,1), (274580759,215028795456829,0), (277263000,127712418484358,0), (277545240,232854924152558,1), (279719039,55749143250154,0), (281005200,41504241179108,1), 
  (281420039,57811539836404,1), (282366000,140086798001858,1), (282453959,176933384227954,0), (282605159,182410192940329,1), (283844999,84395940954679,1), (284154959,178995780814204,0), 
  (285545999,86458337540929,1), (286050240,15272084303183,1), (286412159,107623764348454,0), (286655040,138488822572808,0), (288113159,109686160934704,1), (288904439,209810168243029,1), 
  (289015920,21404931548708,0), (289510200,62128207041608,0), (290871000,160710763864358,1), (290958959,187245367159204,0), (291153240,27646463820683,0), (291590759,235652761319329,1), 
  (291758040,150863202090308,1), (292811159,194784572457829,1), (294118920,33779311066208,0), (294613200,74502586559108,0), (295160040,159112788435308,1), (295708439,218059754588029,1), 
  (295974000,173085143381858,0), (297914040,86388756429683,0), (299123640,94615427257058,1), (299658240,48270429683183,1), (300095759,7757938538704,1), (300263040,171487167952808,0), 
  (303118200,95126552421608,1), (304761240,60644809200683,0), (305123159,130310126797204,0), (307726920,66777656446208,0), (308221200,107500931939108,1), (308768040,192111133815308,0), 
  (309821159,215408538320329,0), (310301759,20132318056204,0), (311128920,75027242791208,1), (311522040,119387101809683,0), (313628159,140622109728454,0), (313871040,204485513332808,1), 
  (317141039,101121868147654,0), (318087000,226707454624358,0), (318174959,220243712539204,0), (318806759,30444300987454,1), (319565999,127706269265929,0), (320027040,140011067672183,0), 
  (320027159,227782917837829,0), (321266999,129768665852179,1), (321489000,234957040969358,1), (322376040,225109479195308,1), (323834159,152996489245954,1), (324625439,14913690842404,1), 
  (325130040,152385447189683,1), (325646039,111433851078904,0), (326592000,9124614774983,1), (326874240,114267120443183,0), (327311759,40756283918704,1), (329012759,42818680504954,0), 
  (329771999,140080648783429,1), (329839920,120399967688708,1), (330334200,161123243181608,1), (331429439,23163277187404,1), (331695000,21498994292483,1), (332339159,163308472177204,0), 
  (333130439,25225673773654,0), (334151039,121745834010154,1), (335097000,29748580637483,0), (335184959,2660872689829,1), (335379240,134891086305683,1), (335816759,51068266849954,1), 
  (335984040,19901018863433,1), (337517759,53130663436204,0), (338839200,181747209044108,0), (339977999,152455028300929,0), (340200000,42122960154983,1), (340844159,173620455108454,0), 
  (341635439,35537656704904,0), (342656039,132057816941404,1), (343349640,201860049742058,1), (343942200,194121588561608,0), (344489040,40524984725933,1), (345390959,15035252207329,1), 
  (345542159,20512060919704,0), (346781999,160704614645929,0), (346849920,161647899413708,1), (347243040,206007758432183,1), (347243159,22574457505954,1), (348482999,162767011232179,1), 
  (348705000,62746926017483,1), (351050159,185994834625954,1), (351841439,47912036222404,1), (351854640,222484015604558,0), (351952920,174022278931208,1), (352447200,214745554424108,0), 
  (352862039,144432196458904,0), (353808000,75121305534983,0), (354527759,73754629298704,1), (356957640,234858395122058,0), (356987999,173078994163429,0), (358645439,56161622567404,0), 
  (359555159,196306817557204,0), (360457920,194646244793708,0), (360851040,799298100308,1), (360952200,235369520286608,0), (362400959,35659218069829,0), (362595240,200887777065683,0), 
  (363032759,84066612229954,0), (364101959,37721614656079,1), (364253159,43198423368454,0), (365492999,183390977094679,0), (366602040,94147295968433,1), (369872039,165056162321404,1), 
  (371100240,221511742928183,0), (371537759,94378595161204,0), (371705040,106521675485933,0), (372606959,48033597587329,1), (372758159,53510406299704,0), (373967640,37899521135183,0), 
  (373997999,193702960025929,0), (374065920,227644590173708,0), (374459040,33797643480308,0), (374560200,30161059954733,0), (376203240,233886122445683,1), (377861040,42047229825308,0), 
  (378377039,175368145252654,1), (379168920,1812163979333,0), (379605240,3928903078808,1), (379663200,42535439472233,0), (380078039,177430541838904,0), (380210040,127145641348433,1), 
  (381111959,58345580518579,0), (382570920,10061750324333,1), (382964040,54421609342808,0), (384173640,62648280170183,1), (384203999,206077339543429,0), (386771159,229305162937204,1), 
  (387575640,70897866515183,0), (389529000,161741962157483,1), (389616959,68657563449829,0), (389768159,74134372162204,1), (391007999,214326925888429,0), (391317959,70719960036079,0), 
  (391469040,75045575205308,0), (391469159,76196768748454,0), (392678640,83272246032683,0), (392931000,169991548502483,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 348066388128806, [
  (18370800,2007470681425556,0), (19997280,27919583951606,1), (28638360,2126531854256156,0), (30618000,255258541747556,0), (33537359,1530541090483078,0), (45661439,266231093307853,1), 
  (48988800,1914662835044306,1), (50615280,2078972988977231,1), (51772079,464323303323553,1), (59256360,2033724007874906,1), (67761479,273345379436803,1), (91854000,69642848985056,1), 
  (101295479,732965190086803,0), (106897439,173423246926603,1), (113008079,371515456942303,1), (121950360,210270797546156,0), (128317079,1420244121050428,0), (128997479,180537533055553,0), 
  (132253679,1138638598602178,1), (147562679,43506011303428,0), (156009359,1344925397720578,1), (171318359,249792810421828,1), (188396280,1661337680261606,0), (189553079,1327436274669178,0), 
  (198155160,503337352452281,0), (208798679,2094559416329053,1), (213026760,519512434250156,1), (217387800,1404219679947431,1), (223767479,547349497324303,1), (226307639,206834071623853,0), 
  (232554359,156984964040578,1), (239076479,1596078161432428,0), (244678439,1036536218272228,1), (248005800,1311411833566181,1), (249632280,1475721987499106,1), (266778479,1043650504401178,0), 
  (290605439,2038860959189728,1), (293790359,64177117659328,0), (300312479,1503270315051178,1), (305914439,943728371890978,1), (309241800,1125796140803681,1), (320967360,1750881047474906,0), 
  (321489000,1517445252532556,0), (331270679,1908943723566553,1), (341486280,1197298448355356,1), (350127360,1152049467253031,0), (351245160,39298120546031,1), (351585360,1658073201093656,1), 
  (355026359,2115230522684953,1), (361548479,1410462468669928,1), (380745360,1059241620871781,1), (382203360,1565265354712406,1), (388570079,2097741399633553,1), (389250479,858034811638678,1), 
  (392506679,1816135877185303,0), (410015639,2072271783886978,1), (428386439,758112679128478,0), (431571359,927290089004953,0), (442661760,1967314837797656,1), (443439360,1379649661949906,0), 
  (449806079,2004933553252303,1), (469051679,628195443505303,1), (473279760,1874506991416406,1), (474579000,1053406020626306,0), (477498359,1929614829922453,0), (486560639,884331350206978,1), 
  (492807359,834482242623703,0), (509885280,686855293258481,1), (511722479,672419118876178,0), (519644160,1672716216856031,0), (527031479,1721147782984303,1), (534515760,1688891298653906,0), 
  (538876800,429737292944306,1), (540503280,594047446877231,0), (545256479,1132038929526178,0), (547796639,791523503825728,1), (550262160,1579908370474781,0), (560565479,36906342227428,0), 
  (565133760,1596083452272656,1), (566167439,1621225650474103,0), (571121280,501239600495981,0), (579762360,455990619393656,1), (588267479,1628339936603053,1), (591523679,442579750742803,0), 
  (610380360,363182773012406,1), (611838360,869206506853031,1), (621801479,2087959747253053,1), (633514079,1726510014108553,0), (640998360,270374926631156,0), (642456360,776398660471781,0), 
  (649503479,1535532090221803,1), (652759679,349771904361553,1), (661348800,58505907419306,1), (670268639,605907811063228,0), (672734160,1208676984949781,0), (676515359,556058703479953,0), 
  (702234360,84759233868656,1), (703692360,590782967709281,1), (713995679,256964057980303,1), (732852360,2135812638894281,1), (734832000,264539326385681,1), (737751359,463250857098703,1), 
  (744273479,1902344054490553,1), (749875439,1342802111330353,0), (764150760,992832450794531,0), (764928360,405167274946781,0), (771975479,1349916397459303,0), (775231679,164156211599053,0), 
  (796068000,78923633623181,0), (798987359,370443010717453,0), (825386760,807216758032031,1), (833211479,1257108551078053,1), (848520479,161975963779303,0), (856004760,714408911650781,1), 
  (866745479,1716728361728053,1), (869285639,1376212936027603,1), (875532359,1326363828444328,0), (886622760,621601065269531,1), (887656439,62053831269103,0), (892610280,1670618464899731,0), 
  (893767079,260146041284803,0), (901251360,1625369483797406,0), (913012679,1027269182944678,0), (917240760,528793218888281,1), (923228280,1577810618518481,0), (931869360,1532561637416156,1), 
  (933327360,2038585371256781,0), (933583439,1064378572186603,0), (936768359,1233555982063078,0), (943290479,528787928048053,1), (947858760,435985372507031,0), (953846280,1485002772137231,1), 
  (963945360,1945777524875531,1), (970992479,2120221522423678,0), (974248679,934461336563428,0), (991757639,1190597243265103,0), (994223160,234194597946656,1), (995085000,1619533883551931,0), 
  (998004359,1140748135681828,1), (1015082280,1299387079374731,1), (1023723360,1254138098272406,0), (1025181360,1760161832113031,0), (1025703000,1526726037170681,1), (1031548079,1123259012630428,1), 
  (1035484679,841653490182178,1), (1054341360,1161330251891156,1), (1056321000,1433918190789431,0), (1065762479,343172235285553,1), (1074549359,2096668953408703,0), (1084959360,1068522405509906,1), 
  (1086417360,1574546139350531,1), (1086939000,1341110344408181,0), (1092784079,1030451166249178,0), (1096720679,748845643800928,1), (1114229639,1004981550502603,1), (1116257760,2069403468817031,1), 
  (1126998479,250364388904303,1), (1129538639,2053710214610728,0), (1148175000,1155494651645681,0), (1152863280,881751770659106,1), (1154020079,937643319867928,0), (1154700479,1841797983279928,0), 
  (1162622160,1867612694256656,0), (1170009479,746665395981178,1), (1181854800,624633770344931,0), (1183481280,788943924277856,0), (1193836439,1741875850769728,0), (1212472800,531825923963681,1), 
  (1215936479,1748990136898678,1), (1223858160,1681997001494156,0), (1231245479,653857549599928,1), (1234501679,1611958615146553,1), (1252010639,1868094521848228,0), (1254476160,1589189155112906,0), 
  (1264779479,1113477360249928,1), (1269347760,1605364236910781,1), (1273708800,346210231201181,1), (1275335280,510520385134106,1), (1276492079,752027627105428,0), (1283976360,465271404031781,0), 
  (1285094160,1496381308731656,0), (1285434360,971295137872406,0), (1305953280,417712538752856,1), (1313246639,1775286675466978,0), (1315712160,1403573462350406,1), (1319493359,1725437567883703,0), 
  (1336571280,324904692371606,1), (1345212360,279655711269281,0), (1346670360,785679445109906,1), (1347192000,552243650167556,1), (1353037079,1707948444832303,0), (1356973679,1426342922384053,0), 
  (1374482639,1682478829085728,1), (1375830360,186847864888031,0), (1387251479,927861667487428,1), (1398964079,566411934342928,0), (1414273079,1615140598451053,0), (1414953479,375434010456178,1), 
  (1418209679,1333535076002803,0), (1439046000,273820111023806,1), (1451027639,494538395405728,0), (1457274359,444689287822453,0), (1468364760,1002113235432656,1), (1469664000,181012264642556,1), 
  (1474352280,2051130635062856,0), (1476189479,282626164074928,0), (1491498479,1331354828183053,0), (1503343800,1794012634748681,1), (1515325439,182704031564728,1), (1518510359,351881441441203,0), 
  (1529600760,816497542670156,1), (1536745079,1429524905688553,1), (1537425479,189818317693678,0), (1545347160,707514614491031,0), (1552734479,1238546981801803,0), (1555990679,52786795941553,1), 
  (1560218760,723689696288906,0), (1564579800,1608396941986181,1), (1573499639,308922702643228,1), (1574847360,1727458114816781,0), (1586268479,1698166792451803,0), (1590836760,630881849907656,0), 
  (1595197800,1515589095604931,0), (1596824280,1679899249537856,0), (1597981079,1336717059307303,0), (1605465360,1634650268435531,1), (1606583160,521898921728531,0), (1607445000,1907238207333806,1), 
  (1613970479,1145739135420553,1), (1625815800,1422781249223681,0), (1637201160,429091075347281,0), (1637541360,2047866155894906,1), (1638063000,1814430360952556,0), (1668681000,1721622514571306,0), 
  (1695971639,123307009880728,1), (1697319360,1356226729291781,0), (1698777360,1862250463132406,0), (1699299000,1628814668190056,1), (1702218359,73457902297453,0), (1714342439,953009156529103,0), 
  (1717527359,1122186566405578,1), (1728617760,213246541192031,0), (1729395360,1769442616751156,0), (1736442479,960123442658053,1), (1755007679,823091920905928,1), (1757207639,30499163499478,0), 
  (1759235760,120438694810781,0), (1763454359,2124511307323078,1), (1778763359,1029378720024328,0), (1791153000,1350391129046306,0), (1795841280,1076648248059731,1), (1805600160,2062509171657281,0), 
  (1816243679,730284074524678,1), (1826459280,983840401678481,1), (1836218160,1969701325276031,0), (1836814439,767393463766603,1), (1839999359,936570873643078,1), (1851089760,1985876407073906,0), 
  (1857077280,891032555297231,0), (1858914479,774507749895553,0), (1866836160,1876893478894781,1), (1877479679,637476228143428,0), (1896336360,752975727813656,1), (1897454160,1784085632513531,1), 
  (1897794360,1258999461654281,0), (1913359439,1723314281493478,1), (1916686800,541106708601806,0), (1919470079,1921406491509178,0), (1928412360,1166191615273031,0), (1928934000,932755820330681,0), 
  (1935459479,1730428567622428,1), (1938715679,544668381762178,0), (1947304800,448298862220556,0), (1948931280,612609016153481,0), (1956224639,800804288463853,0), (1957572360,567360035051156,0), 
  (1958690160,1598469939751031,1), (1968993479,46187126865553,1), (1977922800,355491015839306,0), (1979549280,519801169772231,1), (1980706079,1828598645127928,0), (1988190360,474552188669906,1), 
  (1989648360,980575922510531,0), (1996015079,733466057829178,1), (2017460639,707996442082603,1), (2020788000,654332281186931,1), (2023707359,658147334499328,1), (2039016359,1706875998607453,0), 
  (2041942079,1735790798746678,0), (2050106760,1382625405595781,1), (2057931479,1544812874859928,0), (2061187679,359052688999678,0), (2076496679,1407781353107803,0), (2078696639,615188595701353,0), 
  (2080724760,1289817559214531,1), (2084943359,565339488118078,0), (2091465479,2004432685509928,0), (2094005639,1663917259809478,1), (2111342760,1197009712833281,1), (2112642000,375908742043181,1), 
  (2118487079,547850365066678,0), (2119167479,1452005028478678,1), (2134476479,356872441179928,1), (2152701479,1911624839128678,1), (2155241639,1571109413428228,0), (2158303439,1352082895968478,0), 
  (2161488359,1521260305844953,0), (2172578760,1011394020070781,0), (2178566280,2060411419700981,1), (2179723079,455042518685428,0), (2188325160,902411091891656,1), (2195712479,264064594798678,1), 
  (2207557800,1803293419386806,0), (2217825360,1922354592217406,1), (2218943160,809603245510406,0), (2219283360,284517074651156,1), (2229246479,723684405448678,1), (2233814760,825778327308281,0), 
  (2234848439,164142462288478,1), (2238175800,1710485573005556,1), (2240959079,362234672304178,0), (2249561160,716795399129156,0), (2249901360,191709228269906,0), (2256948479,171256748417428,1), 
  (2268793800,1617677726624306,0), (2270420280,1781987880557231,0), (2277713639,1385493720665728,0), (2279061360,1736738899454906,0), (2280179160,623987552747906,1), (2296084439,71334615907228,0), 
  (2299411800,1524869880243056,1), (2302195079,269426825922928,0), (2311137360,6093535507406,0), (2340297360,1551123206692406,0), (2345196359,1242836766701203,1), (2357320439,2122388020932853,1), 
  (2363431079,176618979541678,1), (2372373360,1964339094151781,1), (2379420479,2129502307061803,0), (2382676679,943742121201553,0), (2403513000,1638095452828181,1), (2418556439,2029580174551603,0), 
  (2438819280,1271544725460356,1), (2474190479,352453019923678,0), (2479196160,20736551269781,1), (2482977359,2105949738046828,0), (2489499479,1401181684031803,0), (2494067760,36911633067656,1), 
  (2498428800,921618878764931,0), (2501892479,1943886614299303,0), (2508696360,1040680051595531,1), (2509814160,2071789956295406,0), (2517201479,848754027000553,0), (2520457679,1806855092547178,1), 
  (2524685760,2087965038093281,0), (2530673280,993121186316606,1), (2537966639,2062990999248853,0), (2540772360,1453895939054906,0), (2541028439,1843964481789103,0), (2550735479,1308373837650553,1), 
  (2555303760,1995157191712031,0), (2561291280,900313339935356,1), (2569932360,855064358833031,1), (2571390360,1361088092673656,1), (2578437479,755946180619303,0), (2581693679,1714047246165928,1), 
  (2590282800,643195339621181,1), (2599202639,1970183152867603,0), (2601668160,1793366417151656,0), (2602008360,1268280246292406,1), (2602530000,1034844451350056,1), (2617573439,656024048109103,0), 
  (2623684079,854116258124803,0), (2642929679,1621239399784678,1), (2660438639,1877375306486353,1), (2661786360,576640819689281,1), (2666685359,1827526198903078,1), (2673207479,1122758144888053,0), 
  (2678809439,563216201727853,1), (2681994359,732393611604328,1), (2692404360,483832973308031,1), (2693862360,989856707148656,1), (2700229079,1810037075851678,1), (2704165679,1528431553403428,0), 
  (2719474679,433298966104678,1), (2721674639,1784567460105103,0), (2725002000,663613065825056,1), (2736983639,689434872806353,0), (2743230359,639585765223078,1), (2762145479,477522641475553,1), 
  (2770067160,1282923262054781,1), (2780710679,340491119723428,0), (2790926280,204254492075981,0), (2800685160,1190115415673531,0), (2801281439,377600508965353,0), (2804466359,546777918841828,0), 
  (2819917800,2090997743168681,1), (2821544280,111446645694731,1), (2830185360,66197664592406,1), (2846174760,1113482651090156,0), (2852162280,18638799313481,0), (2860803360,2117251069618031,1), 
  (2861921160,1004499722911031,1), (2872224479,1893063269852428,0), (2882780280,2069692204339106,1), (2891421360,2024443223236781,1), (2892539160,911691876529781,1), (2892879360,386605705670531,0), 
  (2911771800,1812574204024931,1), (2933460479,1800255423471178,0), (2939062439,1240713480310978,1), (2944016280,1884076511576606,0), (2952657360,1838827530474281,1), (2954115360,200990012908031,1), 
  (2954637000,2111415469372556,1), (2960482079,343673103027928,0), (2961162479,1247827766439928,1), (2981927639,318203487281353,1), (2984733360,108182166526781,0), (2985255000,2018607622991306,1), 
  (2994696479,1707447577089928,1), (3003483359,1317083043806203,0), (3006409079,1345997843945428,1), (3013893360,1653211837711781,0), (3014573760,603039495993281,0), (3021718079,250865256646678,1), 
  (3022398479,1155019920058678,0), (3025654679,2113120985605303,1), (3045191760,510231649612031,0), (3046491000,1832991930228806,0), (3102199679,925180551925303,0), (3117168479,1521831884327428,1), 
  (3119708639,1181316458626978,0), (3122770439,962289941167228,1), (3132477479,426699297028678,1), (3141406800,1116515356165556,0), (3143033280,1280825510098481,1), (3151674360,1235576528996156,0), 
  (3152792160,122825182289156,1), (3160179479,2018132891404303,0), (3163435679,832372705544053,0), (3173651280,1188017663717231,0), (3182292360,1142768682614906,1), (3183410160,30017335907906,1), 
  (3184006439,869482094785978,1), (3187191359,1038659504662453,1), (3193713479,333891450647428,0), (3199315439,1918210758894103,0), (3202642800,930899663403056,0), (3204269280,1095209817335981,1), 
  (3212910360,1049960836233656,1), (3214028160,2081070740933531,1), (3214368360,1555984570074281,0), (3244646160,1988262894552281,1), (3245508000,1229740928750681,0), (3248427359,945851658281203,1), 
  (3260551439,1825402912512853,1), (3263878800,745283970640556,1), (3274146360,864345143471156,0), (3276126000,1136933082369431,1), (3282651479,1832517198641803,1), (3303416639,902892919483228,0), 
  (3306744000,1044125235988181,1), (3316185479,148275757884928,0), (3321787439,1732595066131603,1), (3335382360,678729450708656,1), (3337362000,951317389606931,0), (3343887479,1739709352260553,1), 
  (3347143679,553949166400303,1), (3366680760,1679610514015781,1), (3367980000,858509543225681,0), (3383023439,1639787219750353,1), (3397298760,1586802667634531,0), (3404443079,742746842467303,0), 
  (3432277800,234840815543681,0), (3433904280,399150969476606,1), (3438657479,2106521316529303,1), (3444259439,1546979373369103,0), (3447444359,1716156783245578,1), (3453966479,1011388729230553,0), 
  (3459568439,451846786070353,1), (3464522280,306343123095356,1), (3474281160,1292204046692906,1), (3493513800,49225122781181,1), (3508680359,1623348936864328,1), (3515202479,918580882849303,0), 
  (3520804439,359038939689103,1), (3526915079,557131149704803,0), (3535857360,581502183071156,1), (3536379000,348066388128806,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 1, [
  (8505119,228621363382913,0), (10643519,242557271744288,0), (15043439,381672796142138,1), (39537839,736198769318513,1), (40581119,437659988803538,1), (41261519,149749425363038,0), 
  (45661439,288864949760888,0), (69741119,43005670620413,0), (70155839,643390922937263,1), (74776079,1771417753693088,0), (76279439,196057103379638,0), (100359119,2094059075646038,1), 
  (100773839,550583076556013,0), (102497519,2107994984007413,0), (105394079,1678609907311838,1), (244678439,1829475199689638,0), (268758119,1583615920549163,0), (275296439,1736667353308388,1), 
  (298015319,2066629201048913,1), (299376119,1490808074167913,1), (304411079,1075358905833713,1), (328633319,1973821354667663,0), (330408839,1998385480103513,1), (331452119,1699846699588538,0), 
  (332132519,1411936136148038,0), (336532439,1551051660545888,0), (361026839,1905577633722263,1), (362750519,1319128289766788,0), (391230119,1212384535024163,1), (391644839,1812769787341013,0), 
  (392688119,1514231006826038,1), (393368519,1226320443385538,1), (396265079,796935366689963,0), (421848119,1119576688642913,1), (422262839,1719961940959763,0), (423306119,1421423160444788,0), 
  (423986519,1133512597004288,0), (452466119,1026768842261663,1), (564664079,286492211593088,1), (566167439,854992812686513,0), (591705119,910980005347913,0), (621279839,1116710939481638,0), 
  (622323119,818172158966663,1), (623003519,530261595526163,1), (651483119,423517840783538,1), (653621519,437453749144913,0), (656518079,8068672449338,1), (680740319,906531121283288,0), 
  (683559119,632556466204163,1), (687136079,2059122077474963,1), (712719119,237902148021038,0), (713133839,838287400337888,0), (719257439,390953580780263,0), (743337119,145094301639788,0), 
  (745475519,159030210001163,1), (910375319,210472273423913,0), (913194119,2080358869751663,0), (913874519,1792448306311163,1), (916771079,1363063229615588,1), (940993319,117664427042663,1), 
  (942354119,1685704551568538,0), (942768839,142228552478513,1), (943812119,1987551023370413,0), (944492519,1699640459929913,1), (947389079,1270255383234338,1), (972972119,1592896705187288,1), 
  (978007079,1177447536853088,0), (979510439,1745948137946513,1), (1002229319,2075909985687038,1), (1005048119,1801935330607913,1), (1005728519,1514024767167413,0), (1008625079,1084639690471838,1), 
  (1032847319,1983102139305788,0), (1034622839,2007666264741638,1), (1036346519,1421216920786163,0), (1040746439,1560332445184013,0), (1064826119,1314473166043538,0), (1066284119,1616319637845413,1), 
  (1069861079,899023997709338,1), (1231864319,1379851137827663,1), (1234683119,1105876482748538,0), (1239763439,957081443705888,1), (1263843119,711222164565413,0), (1264257839,1311607416882263,1), 
  (1265301119,1013068636367288,0), (1268878079,295772996231213,1), (1270381439,864273597324638,0), (1293100319,1194235445065163,0), (1295919119,920260789986038,1), (1296599519,632350226545538,1), 
  (1299496079,202965149849963,1), (1300999439,771465750943388,1), (1323718319,1101427598683913,1), (1325079119,525606471802913,0), (1325493839,1125991724119763,0), (1327217519,539542380164288,0), 
  (1330114079,110157303468713,0), (1331617439,678657904562138,1), (1354336319,1008619752302663,1), (1355697119,432798625421663,0), (1357835519,446734533783038,1), (1384954319,915811905921413,1), 
  (1386729839,940376031357263,1), (1387773119,641837250842288,1), (1388453519,353926687401788,1), (1392853439,493042211799638,0), (1415572319,823004059540163,0), (1555128839,429932876260388,0), 
  (1559749079,1557959707016213,1), (1583971319,312560904443288,1), (1585332119,1880601028969163,0), (1586790119,38586249364163,0), (1590367079,1465151860634963,0), (1591870439,2033652461728388,0), 
  (1616364839,244317183497888,0), (1618088519,1801729090949288,1), (1646568119,1694985336206663,0), (1648026119,1996831808008538,0), (1677600839,58701490735388,0), (1678644119,1904023961627288,0), 
  (1682221079,1186728321491213,0), (1683724439,1755228922584638,1), (1707804119,1509369643444163,0), (1708218839,2109754895761013,1), (1712839079,1093920475109963,1), (1714342439,1662421076203388,1), 
  (1737061319,1992382923943913,1), (1850620079,676285166394338,1), (1852123439,1244785767487763,0), (1876203119,998926488347288,0), (1876617839,1599311740664138,0), (1878341519,1012862396708663,1), 
  (1882741439,1151977921106513,1), (1907235839,1506503894282888,0), (1908279119,1207965113767913,0), (1911856079,490669473631838,1), (1913359439,1059170074725263,0), (1936078319,1389131922465788,0), 
  (1937439119,813310795584788,0), (1943977439,966362228344013,1), (1968471839,1320888201520388,1), (1997314319,1203516229703288,1), (2003710079,212245934488088,1), (2027932319,1110708383322038,1), 
  (2029293119,534887256441038,0), (2031431519,548823164802413,1), (2035831439,687938689200263,0), (2058550319,1017900536940788,0), (2059911119,442079410059788,0), (2172109079,1845664030798088,0), 
  (2173612439,270303380484638,1), (2196331319,600265228225163,1), (2197692119,24444101344163,0), (2198106839,624829353661013,1), (2199830519,38380009705538,1), (2202727079,1752856184416838,1), 
  (2226949319,507457381843913,0), (2228310119,2075497506369788,1), (2229768119,233482726764788,1), (2230448519,2089433414731163,1), (2233345079,1660048338035588,1), (2258928119,1982689659988538,0), 
  (2265466439,2135741092747763,1), (2318803319,229033842700163,0), (2320164119,1797073967226038,1), (2320578839,253597968136013,0), (2352240119,2006112592646663,1), (2352920519,1718202029206163,0), 
  (2357320439,1857317553604013,0), (2381400119,1611458274463538,0), (2517820319,1769644092628913,1), (2519181119,1193822965747913,0), (2548438319,1676836246247663,0), (2549799119,1101015119366663,1), 
  (2551257119,1402861591168538,0), (2554834079,685565951032463,1), (2579056319,1584028399866413,1), (2580417119,1008207272985413,1), (2581875119,1310053744787288,1), (2585452079,592758104651213,0), 
  (2612493119,1217245898406038,1), (2616070079,499950258269963,1), (2640292319,1398412707103913,0), (2641653119,822591580222913,0), (2648191439,975643012982138,1), (2673729119,1031630205643538,1), 
  (2674409519,743719642203038,1), (2677306079,314334565507463,0), (2701528319,1212797014341413,1), (2702889119,636975887460413,0), (2815087079,2040560508198713,0), (2841084839,819725831061638,1), 
  (2842128119,521187050546663,1), (2842808519,233276487106163,1), (2845705079,1947752661817463,1), (2847208439,372392011504013,0), (2871702839,726917984680388,1), (2872746119,428379204165413,0), 
  (2904044519,47660794343663,0), (2932524119,2084778291007913,0), (2932938839,541302291917888,0), (2933982119,242763511402913,1), (2934662519,2098714199369288,0), (2937559079,1669329122673713,0), 
  (2961781319,423930320100788,1), (2963142119,1991970444626663,0), (2965280519,2005906352988038,0), (2968177079,1576521276292463,1), (2969680439,1160625979013,1), (2992399319,331122473719538,1), 
  (2995218119,57147818640413,0), (2995898519,1913098506606788,1), (2998795079,1483713429911213,0), (3023017319,238314627338288,1), (3136576079,1066078121195588,0), (3162573839,1989104695465388,1), 
  (3163617119,1690565914950413,0), (3194235119,1597758068569163,1), (3199315439,1448963029526513,1), (3223809839,1803489002702888,0), (3225533519,1217039658747413,0), (3229933439,1356155183145263,1), 
  (3254013119,1110295904004788,1), (3254427839,1710681156321638,0), (3255471119,1412142375806663,1), (3259048079,694846735670588,0), (3284631119,1017488057623538,1), (3285045839,1617873309940388,0), 
  (3286769519,1031423965984913,1), (3291169439,1170539490382763,1), (3313888319,1500501338123288,0), (3316707119,1226526683044163,0), (3317387519,938616119603663,0), (3458065079,91595734192463,0), 
  (3482287319,990058183026413,0), (3483648119,414237056145413,0), (3485786519,428172964506788,1), (3488683079,2142649139218088,1), (3490186439,567288488904638,1), (3512905319,897250336645163,0), 
  (3514266119,321429209764163,0), (3515724119,623275681566038,1), (3516404519,335365118125538,0), (3519301079,2049841292836838,1), (3520804439,474480642523388,1), (3536379000,1,1)
])

private def orbList_0 : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11]
private lemma orbList_0_ok : ∀ o ∈ orbList_0, OrbitValid o :=
  checkOrbitsW_sound (by decide +kernel)

private def orbList_1 : List Orbit := [orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19, orb20, orb21, orb22, orb23]
private lemma orbList_1_ok : ∀ o ∈ orbList_1, OrbitValid o :=
  checkOrbitsW_sound (by decide +kernel)

private def orbList_2 : List Orbit := [orb24]
private lemma orbList_2_ok : ∀ o ∈ orbList_2, OrbitValid o :=
  checkOrbitsW_sound (by decide +kernel)

private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2))

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok (forall_append orbList_1_ok (orbList_2_ok))

private def list22_0 : List ℕ := [75518, 82950, 84968, 91980, 92400, 93954, 101430, 101978, 102300, 102510, 103868, 111428, 111960, 120750, 120878, 121200, 121410, 122304, 130200, 130328, 130650, 130860, 139650, 280980, 281850, 282060, 282954, 290430, 290850, 290978, 291300, 291510, 292404, 300300, 301854, 302318, 309330, 310200, 310410, 311304]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,0,19),(18,0,322),(8,0,122),(16,0,193),(19,0,65),(13,0,91),(3,0,92),(4,0,95),(9,0,174),(10,0,167),(20,0,64),(21,0,70),(11,0,136),(12,0,116),(17,0,98),(22,0,299),(23,0,33),(24,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,4,32),(7,142,125),(18,110,127),(8,76,246),(16,274,27),(19,101,161),(14,0,216),(5,0,41),(6,0,34),(9,355,125),(10,337,104),(20,63,135),(21,265,331),(11,206,369),(12,377,79),(17,395,39),(22,101,431),(23,122,164),(24,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,129,75),(18,130,173),(8,39,217),(16,458,208),(19,135,215),(13,58,29),(3,74,103),(4,98,1),(9,356,129),(10,188,388),(20,13,80),(21,6,80),(11,55,264),(12,461,171),(17,187,309),(22,229,94),(23,4,40),(24,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,16,5),(7,122,71),(18,236,342),(8,14,257),(16,285,65),(19,329,415),(14,255,213),(5,212,51),(6,147,348),(9,211,5),(10,52,267),(20,337,425),(21,202,282),(11,85,324),(12,96,339),(17,392,49),(22,300,183),(23,470,17),(24,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,25,26),(7,113,26),(18,242,352),(8,115,358),(16,260,46),(19,246,332),(14,127,80),(5,225,71),(6,297,136),(9,290,86),(10,109,327),(20,75,160),(21,269,347),(11,263,19),(12,356,133),(17,122,233),(22,330,214),(23,126,171),(24,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,22,8),(7,148,41),(18,192,306),(8,319,117),(16,277,63),(19,343,433),(15,0,67),(5,38,278),(6,309,181),(9,384,180),(10,102,323),(20,188,273),(21,310,394),(11,312,101),(12,145,410),(17,285,408),(22,60,443),(23,309,346),(24,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,4,32),(7,94,125),(18,370,188),(8,50,364),(16,271,79),(19,484,84),(14,100,76),(5,72,84),(6,64,78),(9,145,382),(10,250,63),(20,352,448),(21,208,294),(11,141,443),(12,75,399),(17,120,243),(22,52,460),(23,473,24),(24,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,6,11),(7,112,146),(18,372,193),(8,380,232),(16,64,318),(19,317,412),(13,112,104),(3,84,90),(4,3,9),(9,74,309),(10,122,357),(20,221,320),(21,204,293),(11,346,203),(12,420,266),(17,160,300),(22,81,9),(23,313,357),(24,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,3,26),(7,35,4),(18,271,96),(8,348,197),(16,171,432),(19,457,55),(14,137,117),(5,142,166),(6,357,13),(9,344,161),(10,91,332),(20,162,242),(21,478,87),(11,349,213),(12,385,230),(17,184,320),(22,394,317),(23,232,278),(24,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,30,62),(18,272,102),(8,159,16),(16,157,422),(19,417,19),(14,219,204),(5,150,175),(6,261,284),(9,175,411),(10,334,143),(20,30,118),(21,27,119),(11,429,300),(12,277,131),(17,289,424),(22,413,338),(23,311,354),(24,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,77,32),(18,22,235),(8,118,453),(16,434,233),(19,452,51),(13,47,34),(3,102,120),(4,46,68),(9,226,50),(10,154,399),(20,40,126),(21,14,105),(11,180,27),(12,415,281),(17,112,236),(22,221,161),(23,12,57),(24,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,27,5),(7,86,47),(18,122,32),(8,426,344),(16,53,330),(19,472,82),(13,36,42),(3,34,101),(4,107,40),(9,10,265),(10,318,151),(20,231,342),(21,209,305),(11,388,321),(12,403,321),(17,359,35),(22,316,274),(23,320,368),(24,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,5,116),(18,28,317),(8,194,129),(16,146,435),(19,73,163),(14,57,64),(5,359,199),(6,182,7),(9,110,372),(10,103,366),(20,44,142),(21,35,131),(11,4,412),(12,256,180),(17,10,149),(22,166,132),(23,315,366),(24,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,22,8),(7,36,41),(18,260,255),(8,210,207),(16,236,84),(19,200,318),(14,230,258),(5,153,146),(6,74,62),(9,98,378),(10,276,130),(20,105,216),(21,277,382),(11,400,395),(12,297,291),(17,226,384),(22,74,71),(23,141,198),(24,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,63,102),(18,254,253),(8,467,464),(16,37,349),(19,124,234),(13,100,114),(3,114,112),(4,85,79),(9,365,221),(10,88,368),(20,247,364),(21,215,317),(11,445,441),(12,375,371),(17,86,232),(22,68,65),(23,325,375),(24,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,138,116),(18,163,162),(8,427,425),(16,144,457),(19,265,373),(14,109,142),(5,213,211),(6,223,220),(9,219,81),(10,62,347),(20,184,291),(21,7,113),(11,457,455),(12,340,337),(17,109,262),(22,384,383),(23,237,297),(24,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,134,19),(18,165,168),(8,231,233),(16,137,444),(19,218,334),(14,190,224),(5,219,224),(6,96,101),(9,51,328),(10,304,155),(20,56,167),(21,39,144),(11,69,70),(12,235,236),(17,198,361),(22,400,401),(23,322,374),(24,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,19,23),(7,70,55),(18,210,222),(8,437,446),(16,243,100),(19,304,421),(15,24,39),(5,329,348),(6,83,97),(9,196,56),(10,269,126),(20,219,340),(21,322,429),(11,475,1),(12,84,89),(17,391,88),(22,288,292),(23,326,377),(24,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,10,2),(7,10,95),(18,17,100),(8,256,323),(16,222,95),(19,363,483),(14,65,123),(5,5,172),(6,1,163),(9,37,337),(10,46,351),(20,124,233),(21,281,398),(11,465,52),(12,278,346),(17,431,123),(22,312,346),(23,146,206),(24,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,3,26),(7,35,4),(18,11,96),(8,29,100),(16,23,363),(19,282,400),(13,25,50),(3,60,119),(4,51,110),(9,300,185),(10,286,161),(20,259,385),(21,217,328),(11,30,108),(12,352,430),(17,275,450),(22,309,341),(23,331,386),(24,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,110,19),(18,290,5),(8,468,63),(16,134,472),(19,422,43),(14,241,7),(5,75,241),(6,141,315),(9,154,34),(10,258,133),(20,198,312),(21,12,125),(11,38,114),(12,322,398),(17,304,481),(22,145,177),(23,243,304),(24,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,105,75),(18,291,9),(8,273,345),(16,127,459),(19,376,5),(14,31,87),(5,82,249),(6,23,209),(9,403,283),(10,72,377),(20,66,183),(21,43,156),(11,135,207),(12,214,289),(17,394,100),(22,159,193),(23,329,384),(24,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,31,29),(7,139,155),(18,150,316),(8,294,444),(16,209,107),(19,27,137),(14,201,273),(5,229,194),(6,298,268),(9,392,295),(10,241,141),(20,138,257),(21,289,412),(11,41,192),(12,257,405),(17,142,327),(22,61,144),(23,150,213),(24,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,7,17),(7,66,109),(18,241,225),(8,276,110),(16,56,301),(19,403,154),(14,256,132),(5,228,190),(6,155,113),(9,201,7),(10,160,394),(20,95,355),(21,284,57),(11,208,20),(12,160,468),(17,33,389),(22,196,348),(23,59,191),(24,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,6,11),(7,2,146),(18,147,135),(8,114,410),(16,411,192),(19,375,131),(14,11,181),(5,297,280),(6,66,51),(9,396,210),(10,11,239),(20,407,168),(21,78,321),(11,411,260),(12,473,302),(17,106,478),(22,53,210),(23,316,435),(24,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,27,5),(7,156,47),(18,149,142),(8,383,215),(16,401,185),(19,336,100),(14,89,259),(5,299,288),(6,333,323),(9,223,40),(10,249,57),(20,266,39),(21,108,355),(11,22,339),(12,362,190),(17,194,96),(22,67,225),(23,391,20),(24,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,13,20),(7,87,82),(18,197,196),(8,120,433),(16,49,297),(19,423,168),(15,1,45),(5,56,55),(6,320,318),(9,370,184),(10,210,27),(20,450,206),(21,395,165),(11,427,280),(12,202,46),(17,387,286),(22,446,125),(23,393,22),(24,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,28,11),(7,38,13),(18,377,61),(8,311,205),(16,40,311),(19,63,320),(14,102,1),(5,88,214),(6,75,222),(9,132,385),(10,362,187),(20,104,377),(21,290,69),(11,265,161),(12,141,35),(17,217,127),(22,436,146),(23,63,197),(24,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,4,32),(7,29,125),(18,2,74),(8,408,312),(16,15,289),(19,475,238),(14,257,163),(5,100,236),(6,232,3),(9,215,48),(10,416,247),(20,345,106),(21,352,130),(11,420,328),(12,407,306),(17,425,325),(22,468,174),(23,220,353),(24,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,56,32),(18,378,69),(8,178,86),(16,276,104),(19,391,151),(13,113,72),(3,89,12),(4,4,57),(9,61,312),(10,228,64),(20,487,248),(21,287,65),(11,468,366),(12,5,391),(17,272,172),(22,466,169),(23,397,30),(24,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,27,5),(7,132,47),(18,277,358),(8,141,49),(16,399,207),(19,38,294),(14,140,43),(5,155,300),(6,358,154),(9,334,167),(10,201,36),(20,421,185),(21,81,332),(11,474,376),(12,450,349),(17,299,195),(22,290,5),(23,323,447),(24,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,127,102),(18,278,362),(8,430,330),(16,387,195),(19,489,254),(14,222,124),(5,160,312),(6,265,41),(9,164,413),(10,21,278),(20,281,57),(21,114,367),(11,90,466),(12,336,245),(17,390,306),(22,308,22),(23,394,26),(24,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,1,14),(7,64,140),(18,321,35),(8,151,71),(16,30,308),(19,77,341),(15,35,10),(5,274,86),(6,243,37),(9,306,139),(10,408,245),(20,466,223),(21,399,177),(11,2,389),(12,185,104),(17,116,25),(22,198,392),(23,398,31),(24,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,25,26),(7,3,26),(18,132,294),(8,452,429),(16,1,303),(19,127,404),(14,103,28),(5,307,257),(6,159,92),(9,151,6),(10,185,43),(20,358,132),(21,356,140),(11,479,447),(12,382,357),(17,139,67),(22,213,453),(23,226,365),(24,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,22,8),(7,36,41),(18,78,255),(8,183,176),(16,18,322),(19,222,10),(15,71,55),(5,131,108),(6,165,144),(9,243,96),(10,179,42),(20,473,241),(21,404,189),(11,59,46),(12,167,157),(17,311,222),(22,437,185),(23,401,38),(24,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,149,131),(18,159,336),(8,411,400),(16,178,21),(19,169,454),(13,106,76),(3,53,48),(4,23,20),(9,152,11),(10,44,328),(20,297,78),(21,102,364),(11,343,335),(12,463,457),(17,410,328),(22,357,113),(23,101,240),(24,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,4,32),(7,142,125),(18,258,127),(8,381,439),(16,11,335),(19,364,143),(14,66,24),(5,157,266),(6,300,35),(9,8,299),(10,331,199),(20,137,424),(21,296,93),(11,353,396),(12,99,147),(17,134,73),(22,423,205),(23,72,212),(24,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,3,26),(7,79,4),(18,169,41),(8,206,269),(16,372,232),(19,339,120),(14,110,62),(5,231,350),(6,229,349),(9,209,84),(10,170,47),(20,447,220),(21,89,359),(11,107,169),(12,409,466),(17,209,137),(22,279,63),(23,333,464),(24,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,76,62),(18,171,46),(8,30,87),(16,362,221),(19,293,85),(14,192,148),(5,235,356),(6,108,248),(9,33,333),(10,410,291),(20,306,91),(21,121,392),(11,194,253),(12,301,351),(17,315,234),(22,296,84),(23,403,44),(24,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,10,2),(7,10,95),(18,216,100),(8,216,288),(16,2,333),(19,379,156),(15,25,16),(5,342,133),(6,85,245),(9,179,57),(10,380,259),(20,485,268),(21,408,201),(11,126,186),(12,149,206),(17,32,439),(22,186,463),(23,405,49),(24,0,72),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [318780, 319328, 319860, 321218, 328650, 329100, 330204, 479978, 481404, 488880, 489300, 489750, 490854, 491318, 498878, 499410, 508200, 508650, 517778, 518100, 519204, 519668, 527100, 527228, 528654, 529118, 536130, 670404, 670868, 677880, 678300, 678428, 678960, 679854, 687330, 687750, 688200, 688410, 689304, 697200]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,5,6),(2,25,26),(7,113,26),(18,15,352),(8,428,77),(16,471,354),(19,29,309),(14,202,177),(5,8,293),(6,230,143),(9,363,255),(10,101,3),(20,153,446),(21,302,104),(11,402,53),(12,77,192),(17,332,277),(22,175,483),(23,79,225),(24,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,27,5),(7,132,47),(18,16,358),(8,290,414),(16,242,138),(19,354,142),(13,27,20),(3,65,38),(4,60,29),(9,285,189),(10,396,297),(20,35,317),(21,298,103),(11,159,286),(12,423,71),(17,380,321),(22,203,30),(23,409,56),(24,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,50,116),(18,295,265),(8,66,188),(16,346,235),(19,451,241),(14,33,13),(5,95,22),(6,30,341),(9,390,289),(10,180,82),(20,322,113),(21,126,406),(11,248,370),(12,283,413),(17,37,455),(22,48,360),(23,407,55),(24,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,18,17),(7,93,88),(18,42,25),(8,12,152),(16,155,51),(19,487,279),(13,93,86),(3,80,66),(4,103,90),(9,24,346),(10,16,339),(20,330,121),(21,109,388),(11,437,122),(12,416,83),(17,323,268),(22,344,178),(23,109,256),(24,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,22,8),(7,80,41),(18,155,206),(8,89,285),(16,436,340),(19,96,388),(14,203,206),(5,242,328),(6,303,22),(9,379,296),(10,353,274),(20,399,200),(21,370,180),(11,173,355),(12,320,40),(17,252,202),(22,447,301),(23,236,390),(24,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,27,116),(18,49,107),(8,291,21),(16,342,252),(19,138,448),(14,81,84),(5,298,36),(6,68,178),(9,82,415),(10,137,61),(20,470,265),(21,101,383),(11,221,403),(12,368,90),(17,126,90),(22,264,136),(23,338,477),(24,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,19,23),(7,111,55),(18,101,166),(8,298,38),(16,449,366),(19,175,488),(15,18,21),(5,61,181),(6,325,65),(9,55,391),(10,350,272),(20,18,311),(21,416,229),(11,231,430),(12,108,317),(17,421,372),(22,176,43),(23,412,65),(24,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,153,75),(18,1,331),(8,447,397),(16,48,338),(19,468,406),(13,115,32),(3,94,61),(4,7,104),(9,49,317),(10,348,189),(20,237,187),(21,369,309),(11,115,71),(12,70,25),(17,375,63),(22,356,335),(23,475,201),(24,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,25,26),(7,3,26),(18,330,294),(8,415,379),(16,251,96),(19,139,90),(15,36,68),(5,286,217),(6,255,183),(9,291,141),(10,97,372),(20,214,166),(21,4,424),(11,140,104),(12,248,219),(17,214,367),(22,95,77),(23,476,202),(24,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,7,17),(7,106,109),(18,131,172),(8,142,168),(16,245,110),(19,284,230),(14,233,78),(5,313,14),(6,8,80),(9,59,348),(10,246,115),(20,383,333),(21,375,325),(11,421,448),(12,179,210),(17,58,210),(22,80,100),(23,156,383),(24,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,16,5),(7,99,71),(18,139,180),(8,234,272),(16,229,91),(19,195,145),(14,104,240),(5,322,29),(6,160,241),(9,136,9),(10,305,166),(20,116,68),(21,439,390),(11,132,163),(12,448,1),(17,244,413),(22,114,133),(23,314,36),(24,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,6,11),(7,48,146),(18,37,79),(8,448,9),(16,141,464),(19,256,199),(14,266,121),(5,19,110),(6,301,14),(9,254,124),(10,87,382),(20,191,141),(21,167,118),(11,181,216),(12,10,47),(17,124,288),(22,425,445),(23,408,130),(24,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,13,20),(7,133,82),(18,84,140),(8,456,27),(16,238,108),(19,296,248),(15,72,31),(5,141,246),(6,173,283),(9,227,100),(10,300,165),(20,227,182),(21,9,435),(11,188,236),(12,227,275),(17,414,111),(22,326,349),(23,482,210),(24,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,89,19),(18,164,223),(8,198,251),(16,409,254),(19,249,194),(13,107,37),(3,57,98),(4,25,70),(9,137,17),(10,152,29),(20,65,19),(21,182,133),(11,459,31),(12,41,94),(17,50,203),(22,248,272),(23,190,411),(24,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,98,32),(18,262,20),(8,42,150),(16,17,369),(19,275,228),(13,102,44),(3,123,79),(4,87,41),(9,339,230),(10,315,200),(20,271,226),(21,377,333),(11,226,325),(12,23,138),(17,294,479),(22,342,398),(23,484,219),(24,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,18,102),(18,174,304),(8,292,398),(16,122,465),(19,368,326),(14,194,67),(5,247,140),(6,118,9),(9,22,336),(10,100,415),(20,71,38),(21,203,162),(11,311,414),(12,365,482),(17,420,121),(22,192,244),(23,483,216),(24,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,25,26),(7,49,26),(18,27,243),(8,309,23),(16,200,115),(19,20,476),(14,70,260),(5,27,91),(6,15,63),(9,14,345),(10,270,178),(20,147,102),(21,451,417),(11,234,398),(12,408,109),(17,164,350),(22,105,195),(23,328,54),(24,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,151,102),(18,299,146),(8,43,219),(16,120,20),(19,72,40),(14,244,145),(5,103,156),(6,158,224),(9,128,45),(10,59,393),(20,212,181),(21,176,141),(11,282,460),(12,453,159),(17,46,224),(22,415,27),(23,414,148),(24,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,6,11),(7,48,146),(18,154,79),(8,123,366),(16,461,397),(19,86,62),(13,88,53),(3,19,96),(4,33,113),(9,212,147),(10,283,212),(20,295,272),(21,385,360),(11,322,111),(12,470,241),(17,206,409),(22,334,469),(23,1,235),(24,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,3,26),(7,123,4),(18,55,369),(8,82,334),(16,109,34),(19,211,182),(14,83,12),(5,316,182),(6,81,317),(9,69,3),(10,255,186),(20,225,205),(21,179,154),(11,332,121),(12,431,208),(17,229,440),(22,167,297),(23,419,157),(24,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,10,2),(7,54,95),(18,106,44),(8,94,353),(16,204,140),(19,260,233),(15,19,2),(5,74,321),(6,331,208),(9,41,397),(10,40,398),(20,269,240),(21,17,477),(11,345,144),(12,168,440),(17,57,251),(22,66,206),(23,2,239),(24,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,11,32),(18,184,125),(8,310,116),(16,370,294),(19,204,176),(13,21,121),(3,32,127),(4,83,39),(9,369,308),(10,322,262),(20,98,76),(21,195,171),(11,153,408),(12,465,254),(17,147,353),(22,482,138),(23,200,434),(24,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,1,14),(7,152,140),(18,287,303),(8,378,239),(16,179,132),(19,315,298),(14,40,278),(5,112,138),(6,239,271),(9,302,257),(10,236,193),(20,173,156),(21,461,441),(11,337,195),(12,366,216),(17,89,296),(22,96,252),(23,334,69),(24,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,27,5),(7,22,47),(18,282,298),(8,154,10),(16,448,408),(19,232,210),(13,13,124),(3,95,110),(4,8,18),(9,148,105),(10,53,14),(20,308,292),(21,389,372),(11,377,241),(12,445,298),(17,402,138),(22,92,249),(23,7,246),(24,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,31,29),(7,28,155),(18,239,263),(8,130,471),(16,190,151),(19,413,397),(15,58,42),(5,291,340),(6,257,305),(9,395,354),(10,230,192),(20,282,264),(21,20,10),(11,387,272),(12,153,11),(17,240,466),(22,306,485),(23,8,248),(24,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,18,17),(7,141,88),(18,309,349),(8,347,212),(16,357,306),(19,366,350),(13,82,59),(3,113,5),(4,48,76),(9,303,262),(10,94,55),(20,109,97),(21,199,184),(11,209,67),(12,442,308),(17,345,94),(22,227,406),(23,204,445),(24,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,13,20),(7,133,82),(18,38,140),(8,322,250),(16,186,166),(19,59,50),(14,14,269),(5,317,147),(6,10,204),(9,160,135),(10,379,355),(20,451,443),(21,397,386),(11,225,149),(12,80,2),(17,84,308),(22,295,19),(23,176,423),(24,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,16,5),(7,99,71),(18,335,180),(8,201,228),(16,8,327),(19,212,333),(15,38,46),(5,296,354),(6,262,322),(9,278,146),(10,207,76),(20,480,90),(21,86,196),(11,261,284),(12,313,341),(17,324,246),(22,476,236),(23,68,380),(24,0,150),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,3,26),(7,58,4),(18,33,256),(8,434,466),(16,173,26),(19,162,286),(13,48,68),(3,118,11),(4,55,86),(9,194,60),(10,71,364),(20,305,429),(21,264,371),(11,43,88),(12,132,161),(17,432,351),(22,393,168),(23,270,80),(24,0,151),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,31,29),(7,51,155),(18,136,48),(8,403,18),(16,4,345),(19,357,480),(14,236,3),(5,324,159),(6,16,225),(9,47,351),(10,356,240),(20,146,256),(21,462,100),(11,68,164),(12,243,326),(17,155,95),(22,462,253),(23,242,53),(24,0,152),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,7,17),(7,43,109),(18,143,56),(8,32,124),(16,451,321),(19,278,396),(14,106,164),(5,331,177),(6,166,6),(9,123,16),(10,411,303),(20,378,6),(21,49,160),(11,245,331),(12,28,123),(17,355,292),(22,13,294),(23,399,207),(24,0,153),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,69,19),(18,138,54),(8,270,360),(16,250,130),(19,184,313),(13,40,75),(3,47,122),(4,111,59),(9,389,273),(10,223,117),(20,26,144),(21,459,97),(11,291,371),(12,111,196),(17,199,135),(22,8,289),(23,73,388),(24,0,154),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,18,17),(7,141,88),(18,43,349),(8,45,138),(16,355,228),(19,288,410),(14,60,128),(5,34,254),(6,194,46),(9,75,383),(10,19,330),(20,313,441),(21,280,400),(11,373,469),(12,452,65),(17,329,264),(22,333,148),(23,70,385),(24,0,155),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,4,32),(7,74,125),(18,90,24),(8,241,342),(16,469,341),(19,371,3),(15,73,11),(5,154,17),(6,184,40),(9,217,104),(10,405,302),(20,2,112),(21,92,210),(11,310,393),(12,292,400),(17,55,461),(22,220,36),(23,74,389),(24,0,156),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,19,23),(7,25,55),(18,267,268),(8,449,131),(16,463,361),(19,21,134),(14,71,161),(5,183,185),(6,316,319),(9,401,310),(10,127,37),(20,159,284),(21,466,111),(11,134,288),(12,224,387),(17,349,305),(22,211,50),(23,247,61),(24,0,157),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,28,11),(7,17,13),(18,274,279),(8,69,221),(16,441,332),(19,432,67),(14,237,30),(5,189,202),(6,86,95),(9,65,388),(10,182,92),(20,393,28),(21,51,174),(11,304,452),(12,9,174),(17,83,27),(22,238,86),(23,402,215),(24,0,158),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,18,17),(7,117,88),(18,178,189),(8,271,442),(16,353,246),(19,486,113),(14,112,205),(5,253,271),(6,235,258),(9,182,92),(10,395,308),(20,467,89),(21,255,378),(11,344,28),(12,51,222),(17,429,369),(22,70,395),(23,489,317),(24,0,159),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,6,11),(7,112,146),(18,179,193),(8,85,248),(16,336,237),(19,445,79),(14,197,279),(5,256,281),(6,122,150),(9,13,338),(10,208,123),(20,331,465),(21,286,414),(11,424,127),(12,428,118),(17,56,4),(22,91,416),(23,77,392),(24,0,160),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,25,26),(7,49,26),(18,226,243),(8,280,460),(16,455,359),(19,34,150),(15,26,56),(5,6,46),(6,99,148),(9,153,68),(10,176,90),(20,14,140),(21,98,224),(11,350,48),(12,272,454),(17,235,188),(22,464,305),(23,81,396),(24,0,161),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,16,5),(7,145,71),(18,30,124),(8,109,336),(16,427,352),(19,88,217),(14,72,185),(5,45,227),(6,19,202),(9,417,350),(10,381,313),(20,405,49),(21,56,185),(11,347,113),(12,474,225),(17,274,227),(22,487,362),(23,406,229),(24,0,162),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [699218, 715680, 716100, 716228, 726000, 726210, 727568, 735000, 868854, 876878, 877200, 877410, 878304, 878768, 886328, 886650, 896310, 905100, 905228, 905550, 905760, 906654, 914130, 914550, 915210, 916104, 916568, 923580, 924450, 924660, 925554, 933030, 1067304, 1074780, 1075200, 1075860, 1076754, 1077218, 1084230, 1084650]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,134,19),(18,50,168),(8,72,317),(16,139,69),(19,129,274),(13,94,14),(3,88,37),(4,108,53),(9,0,352),(10,234,167),(20,348,489),(21,274,410),(11,222,463),(12,67,323),(17,70,31),(22,142,28),(23,286,104),(24,0,163),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,16,5),(7,99,71),(18,285,180),(8,83,465),(16,425,400),(19,471,126),(14,172,44),(5,116,258),(6,84,247),(9,211,186),(10,299,267),(20,197,351),(21,479,147),(11,289,196),(12,164,68),(17,470,454),(22,442,387),(23,258,88),(24,0,164),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,25,26),(7,91,26),(18,293,191),(8,173,92),(16,410,377),(19,387,52),(14,42,210),(5,123,277),(6,249,24),(9,290,261),(10,352,327),(20,433,83),(21,64,213),(11,446,357),(12,429,330),(17,183,170),(22,477,427),(23,413,244),(24,0,165),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,18,17),(7,117,88),(18,286,189),(8,419,324),(16,203,177),(19,307,466),(13,15,90),(3,100,28),(4,13,65),(9,133,108),(10,164,134),(20,74,222),(21,476,143),(11,15,397),(12,27,418),(17,41,26),(22,472,422),(23,93,418),(24,0,166),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,3,26),(7,14,4),(18,323,307),(8,420,402),(16,298,293),(19,104,266),(14,52,245),(5,32,4),(6,310,281),(9,344,341),(10,336,332),(20,22,179),(21,273,427),(11,87,63),(12,456,441),(17,255,253),(22,49,45),(23,16,344),(24,0,167),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,9,62),(18,326,313),(8,222,208),(16,284,280),(19,66,220),(14,133,36),(5,40,12),(6,197,171),(9,175,172),(10,147,143),(20,381,53),(21,303,465),(11,177,165),(12,343,328),(17,354,352),(22,62,57),(23,95,428),(24,0,168),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,56,32),(18,71,69),(8,178,175),(16,105,104),(19,99,259),(13,6,97),(3,64,63),(4,27,26),(9,226,225),(10,400,399),(20,387,60),(21,287,446),(11,367,366),(12,5,4),(17,173,172),(22,367,366),(23,300,128),(24,0,169),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,1,14),(7,40,140),(18,187,252),(8,249,307),(16,384,404),(19,191,370),(14,16,228),(5,193,325),(6,87,233),(9,165,183),(10,321,338),(20,458,130),(21,74,239),(11,92,151),(12,389,446),(17,108,117),(22,465,11),(23,424,260),(24,0,170),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,28,11),(7,17,13),(18,95,279),(8,35,185),(16,225,126),(19,447,239),(15,74,69),(5,168,163),(6,189,186),(9,207,107),(10,95,5),(20,245,55),(21,173,460),(11,419,109),(12,355,36),(17,148,338),(22,122,199),(23,160,58),(24,0,191),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,138,116),(18,273,162),(8,105,314),(16,468,389),(19,424,221),(13,103,108),(3,1,49),(4,89,12),(9,316,237),(10,114,39),(20,290,93),(21,67,354),(11,451,210),(12,158,373),(17,38,221),(22,141,241),(23,165,66),(24,0,192),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,60,131),(18,183,63),(8,64,283),(16,116,25),(19,64,361),(14,114,125),(5,265,47),(6,240,17),(9,169,93),(10,83,13),(20,217,34),(21,335,150),(11,461,218),(12,121,342),(17,65,249),(22,455,79),(23,86,480),(24,0,193),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,56,32),(18,186,69),(8,343,101),(16,103,14),(19,28,319),(14,198,211),(5,270,59),(6,127,289),(9,414,343),(10,329,251),(20,84,395),(21,368,181),(11,73,305),(12,13,237),(17,153,348),(22,471,103),(23,163,62),(24,0,194),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,16,5),(7,145,71),(18,230,124),(8,75,300),(16,212,133),(19,105,405),(15,27,32),(5,18,187),(6,110,287),(9,138,70),(10,295,214),(20,258,72),(21,178,472),(11,478,239),(12,332,91),(17,346,75),(22,355,479),(23,166,67),(24,0,195),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,3,26),(7,100,4),(18,300,207),(8,295,54),(16,375,287),(19,58,356),(13,33,39),(3,17,76),(4,5,71),(9,53,399),(10,150,79),(20,92,402),(21,351,166),(11,283,36),(12,154,392),(17,456,171),(22,275,396),(23,371,266),(24,0,196),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,110,19),(18,29,5),(8,137,431),(16,454,402),(19,81,384),(13,28,46),(3,78,58),(4,62,43),(9,249,199),(10,310,256),(20,301,117),(21,72,366),(11,34,329),(12,136,435),(17,223,437),(22,373,41),(23,168,76),(24,0,197),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,33,32),(18,308,284),(8,106,388),(16,101,41),(19,203,33),(14,246,276),(5,124,77),(6,162,115),(9,103,54),(10,282,222),(20,229,54),(21,338,161),(11,40,336),(12,102,402),(17,250,463),(22,204,353),(23,90,486),(24,0,198),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,6,11),(7,2,146),(18,65,135),(8,422,315),(16,80,44),(19,322,140),(14,166,229),(5,339,111),(6,353,106),(9,287,256),(10,298,264),(20,110,440),(21,376,207),(11,185,76),(12,455,344),(17,79,293),(22,457,163),(23,170,84),(24,0,199),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,16,5),(7,34,71),(18,296,68),(8,445,404),(16,161,150),(19,465,291),(14,45,130),(5,136,53),(6,259,167),(9,276,268),(10,41,28),(20,190,25),(21,145,463),(11,100,57),(12,14,462),(17,297,59),(22,368,109),(23,3,417),(24,0,200),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,60,131),(18,292,63),(8,202,171),(16,429,421),(19,381,202),(13,16,54),(3,107,75),(4,14,114),(9,121,114),(10,280,268),(20,335,165),(21,79,391),(11,147,112),(12,95,61),(17,140,370),(22,364,106),(23,177,94),(24,0,201),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,6,11),(7,136,146),(18,203,353),(8,169,140),(16,78,68),(19,30,348),(14,217,15),(5,196,125),(6,18,321),(9,396,386),(10,253,239),(20,253,86),(21,348,186),(11,155,123),(12,56,22),(17,167,397),(22,194,420),(23,98,13),(24,0,202),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,27,5),(7,132,47),(18,204,358),(8,463,432),(16,66,58),(19,478,306),(14,6,94),(5,201,135),(6,285,215),(9,223,218),(10,68,57),(20,129,463),(21,380,222),(11,238,212),(12,433,404),(17,267,29),(22,208,441),(23,174,92),(24,0,203),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,13,20),(7,68,82),(18,247,31),(8,179,156),(16,176,170),(19,69,389),(15,59,3),(5,315,262),(6,267,213),(9,370,361),(10,33,27),(20,298,136),(21,190,24),(11,172,145),(12,276,250),(17,462,213),(22,104,325),(23,178,96),(24,0,204),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,28,11),(7,17,13),(18,47,279),(8,376,417),(16,172,183),(19,193,44),(14,17,122),(5,335,63),(6,20,102),(9,132,142),(10,175,187),(20,468,299),(21,83,409),(11,449,5),(12,200,239),(17,291,68),(22,87,345),(23,348,268),(24,0,205),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,4,32),(7,8,125),(18,52,288),(8,7,44),(16,149,162),(19,115,455),(14,175,282),(5,344,85),(6,179,272),(9,215,224),(10,232,247),(20,204,47),(21,149,475),(11,160,198),(12,476,29),(17,19,257),(22,123,379),(23,10,427),(24,0,206),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,104,102),(18,333,202),(8,24,67),(16,55,71),(19,128,470),(14,134,247),(5,58,158),(6,207,313),(9,164,176),(10,263,278),(20,143,479),(21,384,235),(11,297,333),(12,412,459),(17,469,228),(22,450,223),(23,181,99),(24,0,207),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,1,14),(7,40,140),(18,4,252),(8,209,268),(16,165,181),(19,205,60),(15,13,43),(5,173,287),(6,190,308),(9,306,322),(10,227,245),(20,314,161),(21,194,40),(11,224,273),(12,255,307),(17,177,430),(22,332,121),(23,183,102),(24,0,208),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,153,75),(18,77,331),(8,447,26),(16,319,338),(19,159,15),(13,7,60),(3,68,116),(4,32,78),(9,216,229),(10,89,105),(20,149,486),(21,369,216),(11,3,71),(12,70,127),(17,282,63),(22,251,46),(23,387,306),(24,0,209),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,16,5),(7,145,71),(18,185,124),(8,421,53),(16,158,191),(19,353,192),(14,147,270),(5,198,92),(6,329,210),(9,71,101),(10,376,406),(20,481,328),(21,90,419),(11,32,152),(12,183,294),(17,16,266),(22,319,143),(23,355,281),(24,0,210),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,83,102),(18,86,36),(8,245,361),(16,52,93),(19,324,165),(14,188,34),(5,268,176),(6,244,145),(9,267,301),(10,213,254),(20,286,134),(21,357,214),(11,267,363),(12,19,135),(17,92,341),(22,182,3),(23,106,29),(24,0,211),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,3,26),(7,79,4),(18,87,41),(8,59,172),(16,39,83),(19,287,130),(14,262,113),(5,275,184),(6,129,31),(9,97,131),(10,34,70),(20,157,10),(21,387,248),(11,341,453),(12,393,26),(17,178,444),(22,200,20),(23,185,108),(24,0,212),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,22,8),(7,15,41),(18,134,94),(8,255,375),(16,153,189),(19,367,207),(15,47,9),(5,23,311),(6,114,27),(9,243,275),(10,7,42),(20,332,178),(21,198,55),(11,275,386),(12,234,360),(17,373,158),(22,89,389),(23,187,110),(24,0,213),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,4,32),(7,118,125),(18,310,348),(8,461,163),(16,147,205),(19,17,362),(14,268,146),(5,52,117),(6,252,306),(9,8,63),(10,145,199),(20,3,349),(21,95,430),(11,93,277),(12,165,347),(17,201,5),(22,76,412),(23,361,289),(24,0,214),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,7,17),(7,85,109),(18,234,8),(8,331,147),(16,439,378),(19,164,146),(15,29,12),(5,28,326),(6,120,45),(9,126,72),(10,402,349),(20,33,12),(21,262,242),(11,131,394),(12,406,211),(17,458,427),(22,245,157),(23,251,241),(24,0,234),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,22,8),(7,36,41),(18,34,255),(8,65,399),(16,431,393),(19,310,295),(14,207,162),(5,64,127),(6,260,324),(9,313,270),(10,124,85),(20,189,176),(21,153,137),(11,406,292),(12,327,195),(17,287,263),(22,233,172),(23,425,416),(24,0,235),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,31,29),(7,28,155),(18,39,263),(8,155,34),(16,412,371),(19,227,206),(14,75,32),(5,76,144),(6,25,100),(9,392,358),(10,177,141),(20,427,411),(21,223,205),(11,116,456),(12,119,475),(17,14,471),(22,266,207),(23,82,71),(24,0,236),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,126,131),(18,314,177),(8,170,52),(16,305,259),(19,242,226),(14,38,283),(5,139,221),(6,60,151),(9,340,305),(10,206,169),(20,361,347),(21,458,444),(11,251,133),(12,54,414),(17,460,442),(22,117,51),(23,252,245),(24,0,237),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,28,11),(7,61,13),(18,368,229),(8,367,259),(16,424,391),(19,325,311),(15,62,57),(5,252,345),(6,43,149),(9,67,26),(10,172,138),(20,45,32),(21,267,252),(11,183,51),(12,381,263),(17,175,154),(22,6,432),(23,254,249),(24,0,238),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,18,102),(18,58,304),(8,127,11),(16,124,88),(19,281,269),(13,95,79),(3,97,9),(4,109,22),(9,393,360),(10,38,8),(20,370,354),(21,438,425),(11,440,340),(12,191,86),(17,279,259),(22,411,354),(23,455,448),(24,0,239),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,10,2),(7,10,95),(18,170,100),(8,107,41),(16,420,406),(19,467,459),(14,46,27),(5,282,152),(6,180,42),(9,248,231),(10,324,309),(20,203,196),(21,158,151),(11,471,401),(12,311,252),(17,9,2),(22,481,452),(23,429,426),(24,0,240),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,19,23),(7,1,55),(18,175,111),(8,190,143),(16,403,385),(19,383,377),(14,209,187),(5,292,170),(6,332,206),(9,329,315),(10,378,363),(20,438,434),(21,227,219),(11,176,117),(12,100,42),(17,200,192),(22,29,488),(23,85,83),(24,0,241),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [1085100, 1085310, 1086204, 1086668, 1094100, 1094760, 1096118, 1103678, 1104000, 1104210, 1105568, 1113000, 1113128, 1114554, 1115018, 1122450, 1122578, 1123110, 1124004, 1265754, 1266218, 1274100, 1283228, 1283550, 1283760, 1292550, 1293210, 1294104, 1301580, 1302450, 1303554, 1311450, 1311578, 1313468, 1320900, 1321560, 1471680, 1472550, 1474118, 1481550]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,103,131),(18,70,14),(8,396,346),(16,304,286),(19,441,435),(14,86,68),(5,346,239),(6,88,350),(9,25,15),(10,163,149),(20,16,11),(21,426,421),(11,223,171),(12,144,92),(17,87,78),(22,336,311),(23,182,175),(24,0,242),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,98,32),(18,72,20),(8,204,160),(16,291,273),(19,398,390),(14,168,156),(5,351,248),(6,356,253),(9,274,260),(10,404,390),(20,375,371),(21,464,457),(11,308,258),(12,33,472),(17,176,169),(22,350,324),(23,255,253),(24,0,243),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,16,5),(7,34,71),(18,118,68),(8,407,365),(16,415,405),(19,481,477),(15,20,17),(5,113,10),(6,340,250),(9,2,406),(10,370,361),(20,58,52),(21,271,266),(11,232,191),(12,361,319),(17,365,362),(22,235,215),(23,259,257),(24,0,244),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,3,26),(7,147,4),(18,199,153),(8,157,126),(16,113,97),(19,434,431),(13,23,17),(3,45,18),(4,88,56),(9,330,320),(10,229,216),(20,380,376),(21,445,437),(11,21,467),(12,173,139),(17,3,476),(22,165,151),(23,460,457),(24,0,245),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,7,17),(7,130,109),(18,302,329),(8,225,253),(16,390,398),(19,45,46),(14,47,50),(5,148,191),(6,264,304),(9,263,269),(10,148,153),(20,452,454),(21,230,232),(11,227,244),(12,78,101),(17,399,404),(22,254,267),(23,89,91),(24,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,18,17),(7,73,88),(18,209,240),(8,247,274),(16,278,288),(19,57,61),(14,8,19),(5,210,272),(6,291,345),(9,214,220),(10,174,181),(20,388,394),(21,467,470),(11,348,375),(12,16,39),(17,371,378),(22,107,120),(23,261,262),(24,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,119,62),(18,324,376),(8,193,227),(16,98,112),(19,91,97),(13,83,87),(3,125,26),(4,61,92),(9,264,272),(10,10,18),(20,396,401),(21,449,453),(11,89,124),(12,155,188),(17,190,193),(22,399,421),(23,463,465),(24,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,129,75),(18,51,173),(8,39,133),(16,175,208),(19,109,117),(13,77,92),(3,56,8),(4,121,67),(9,49,79),(10,157,189),(20,100,111),(21,164,175),(11,313,399),(12,140,231),(17,451,464),(22,16,56),(23,267,275),(24,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,18,17),(7,52,88),(18,337,75),(8,1,104),(16,275,313),(19,244,257),(14,56,91),(5,68,289),(6,330,185),(9,321,349),(10,132,158),(20,42,51),(21,433,448),(11,315,410),(12,103,193),(17,482,17),(22,322,375),(23,189,195),(24,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,6,11),(7,48,146),(18,340,79),(8,286,377),(16,262,302),(19,198,208),(14,136,171),(5,70,295),(6,221,72),(9,149,181),(10,373,401),(20,403,418),(21,471,2),(11,392,25),(12,479,97),(17,99,115),(22,340,388),(23,264,272),(24,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,92,116),(18,80,217),(8,230,341),(16,89,123),(19,237,251),(13,8,24),(3,72,33),(4,34,126),(9,205,233),(10,197,231),(20,410,422),(21,454,468),(11,142,254),(12,134,242),(17,385,406),(22,158,209),(23,467,472),(24,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,16,5),(7,78,71),(18,195,18),(8,304,3),(16,365,418),(19,344,365),(14,20,74),(5,216,244),(6,105,131),(9,136,192),(10,121,166),(20,474,4),(21,238,257),(11,323,9),(12,34,199),(17,318,343),(22,246,337),(23,97,107),(24,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,103,131),(18,190,14),(8,79,240),(16,164,219),(19,263,283),(13,3,30),(3,7,16),(4,94,101),(9,402,32),(10,359,407),(20,115,139),(21,169,187),(11,360,56),(12,117,288),(17,165,189),(22,240,331),(23,273,285),(24,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,13,20),(7,108,82),(18,141,357),(8,48,218),(16,380,437),(19,443,462),(15,48,64),(5,31,96),(6,121,170),(9,227,279),(10,118,165),(20,85,107),(21,279,299),(11,383,96),(12,300,3),(17,8,44),(22,470,73),(23,274,287),(24,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,69,19),(18,219,54),(8,270,459),(16,76,130),(19,393,416),(13,71,98),(3,23,41),(4,10,28),(9,137,197),(10,397,29),(20,423,445),(21,459,481),(11,193,371),(12,111,299),(17,113,135),(22,386,4),(23,471,478),(24,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,4,32),(7,53,125),(18,319,238),(8,339,119),(16,351,428),(19,7,35),(14,149,234),(5,80,267),(6,26,236),(9,78,144),(10,317,387),(20,488,23),(21,243,270),(11,378,154),(12,17,259),(17,45,85),(22,7,131),(23,100,112),(24,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,77,32),(18,315,235),(8,118,349),(16,152,233),(19,419,446),(13,61,101),(3,83,25),(4,66,6),(9,339,409),(10,129,200),(20,131,163),(21,172,200),(11,416,197),(12,98,338),(17,360,398),(22,2,128),(23,279,294),(24,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,151,102),(18,228,146),(8,359,134),(16,244,325),(19,24,48),(14,108,196),(5,143,341),(6,61,277),(9,22,94),(10,346,415),(20,431,460),(21,480,22),(11,37,293),(12,437,197),(17,13,61),(22,327,458),(23,277,292),(24,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,1,14),(7,84,140),(18,269,201),(8,88,333),(16,367,446),(19,102,122),(15,6,28),(5,255,119),(6,48,275),(9,168,238),(10,312,386),(20,99,133),(21,283,311),(11,432,229),(12,282,52),(17,197,239),(22,216,347),(23,280,296),(24,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,19,23),(7,1,55),(18,375,111),(8,161,112),(16,182,163),(19,401,68),(15,63,33),(5,264,130),(6,53,288),(9,55,31),(10,292,272),(20,293,462),(21,346,18),(11,303,242),(12,447,388),(17,283,40),(22,381,111),(23,343,422),(24,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,6,11),(7,112,146),(18,64,193),(8,380,325),(16,339,318),(19,352,23),(13,96,41),(3,105,55),(4,116,73),(9,380,364),(10,146,131),(20,128,287),(21,46,197),(11,95,39),(12,258,198),(17,383,132),(22,307,38),(23,43,119),(24,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,45,19),(18,76,270),(8,186,192),(16,73,74),(19,22,172),(14,88,281),(5,358,11),(6,94,117),(9,18,19),(10,279,281),(20,262,437),(21,33,192),(11,334,338),(12,201,213),(17,182,428),(22,226,480),(23,265,347),(24,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,96,62),(18,301,211),(8,263,337),(16,414,440),(19,37,197),(13,18,118),(3,117,46),(4,17,82),(9,95,118),(10,75,99),(20,353,37),(21,246,413),(11,379,454),(12,221,303),(17,356,129),(22,156,439),(23,349,433),(24,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,20,75),(18,212,115),(8,220,306),(16,60,87),(19,158,342),(14,220,153),(5,218,35),(6,21,226),(9,373,394),(10,50,73),(20,279,461),(21,36,206),(11,382,464),(12,184,265),(17,381,156),(22,474,260),(23,269,360),(24,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,16,131),(18,213,119),(8,40,125),(16,50,77),(19,123,299),(14,10,235),(5,226,49),(6,295,109),(9,203,222),(10,293,316),(20,150,324),(21,71,240),(11,473,80),(12,81,163),(17,7,256),(22,1,280),(23,345,431),(24,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,19,23),(7,46,55),(18,60,53),(8,62,203),(16,131,180),(19,268,450),(14,179,131),(5,9,352),(6,191,168),(9,193,232),(10,35,78),(20,215,408),(21,312,13),(11,384,62),(12,122,269),(17,225,21),(22,390,224),(23,180,271),(24,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,144,32),(18,345,343),(8,80,223),(16,32,90),(19,280,464),(14,139,98),(5,87,78),(6,228,219),(9,134,187),(10,65,108),(20,164,346),(21,77,251),(11,42,214),(12,59,215),(17,196,473),(22,231,72),(23,352,441),(24,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,16,5),(7,78,71),(18,13,18),(8,275,441),(16,145,197),(19,360,53),(15,14,4),(5,195,204),(6,198,214),(9,278,326),(10,31,76),(20,336,29),(21,358,63),(11,444,146),(12,386,69),(17,388,179),(22,129,454),(23,356,446),(24,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,31,29),(7,28,155),(18,194,263),(8,2,211),(16,143,213),(19,8,183),(14,150,126),(5,223,360),(6,334,103),(9,47,109),(10,171,240),(20,9,194),(21,256,436),(11,278,10),(12,312,55),(17,220,28),(22,116,475),(23,27,121),(24,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,121,32),(18,97,182),(8,301,55),(16,29,111),(19,473,160),(14,191,169),(5,294,97),(6,263,44),(9,245,311),(10,20,84),(20,303,8),(21,50,233),(11,6,252),(12,148,370),(17,303,103),(22,459,328),(23,283,378),(24,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,4,32),(7,53,125),(18,145,238),(8,308,78),(16,136,210),(19,26,201),(15,49,44),(5,50,232),(6,125,312),(9,217,282),(10,219,302),(20,350,50),(21,363,75),(11,29,274),(12,364,124),(17,118,386),(22,363,234),(23,362,456),(24,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,28,11),(7,150,13),(18,328,117),(8,135,435),(16,114,201),(19,78,276),(14,151,160),(5,93,43),(6,36,361),(9,65,150),(10,9,92),(20,238,453),(21,320,37),(11,16,318),(12,82,378),(17,141,434),(22,382,291),(23,188,291),(24,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,20,75),(18,318,115),(8,370,195),(16,379,5),(19,1,181),(13,63,66),(3,87,73),(4,72,50),(9,325,412),(10,243,333),(20,392,88),(21,258,450),(11,60,358),(12,162,467),(17,477,280),(22,377,287),(23,367,462),(24,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,138,116),(18,354,162),(8,105,409),(16,272,389),(19,119,321),(13,125,1),(3,106,104),(4,118,112),(9,66,156),(10,284,375),(20,193,397),(21,67,261),(11,354,210),(12,158,478),(17,411,221),(22,42,444),(23,64,167),(24,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,16,5),(7,122,71),(18,82,342),(8,167,74),(16,99,216),(19,223,438),(14,271,22),(5,302,73),(6,337,89),(9,417,106),(10,196,313),(20,252,471),(21,324,53),(11,79,438),(12,60,439),(17,340,162),(22,140,83),(23,194,302),(24,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,27,5),(7,67,47),(18,364,248),(8,181,93),(16,462,125),(19,236,453),(14,242,267),(5,7,151),(6,359,138),(9,366,58),(10,220,343),(20,202,416),(21,84,288),(11,220,118),(12,481,374),(17,317,133),(22,467,414),(23,369,469),(24,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,13,20),(7,23,82),(18,305,83),(8,187,316),(16,395,430),(19,270,114),(14,180,29),(5,162,101),(6,116,47),(9,160,200),(10,320,355),(20,228,81),(21,326,183),(11,295,404),(12,421,72),(17,417,441),(22,23,85),(23,105,284),(24,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,114,116),(18,218,379),(8,22,153),(16,268,317),(19,235,94),(14,223,73),(5,234,180),(6,28,352),(9,359,398),(10,156,198),(20,48,391),(21,120,455),(11,24,174),(12,247,390),(17,18,42),(22,365,434),(23,358,32),(24,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,6,11),(7,2,146),(18,338,135),(8,252,394),(16,82,129),(19,231,89),(13,84,19),(3,3,126),(4,63,58),(9,240,281),(10,225,275),(20,419,255),(21,134,474),(11,317,470),(12,284,436),(17,407,436),(22,190,261),(23,138,319),(24,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,10,2),(7,143,95),(18,67,311),(8,320,58),(16,358,423),(19,340,187),(14,182,51),(5,24,137),(6,193,307),(9,177,235),(10,144,204),(20,483,339),(21,396,263),(11,35,246),(12,182,396),(17,335,364),(22,286,391),(23,263,440),(24,0,83),(0,0,0)]
] = true := by decide +kernel

private def list22_4 : List ℕ := [1481678, 1482000, 1483104, 1483568, 1490580, 1491450, 1491660, 1492554, 1493018, 1500030, 1500450, 1500578, 1501110, 1502004, 1502468, 1509480, 1509900, 1510560, 1518930, 1519478, 1519800, 1520010, 1521368, 1528380, 1662654, 1663118, 1670550, 1670678, 1671210, 1672568, 1680128, 1680450, 1681554, 1682018, 1689030, 1689450, 1691468, 1699028, 1707930, 1709904]
private lemma col22_ok_4 : checkRows22 orbitTable list22_4 [
  [(0,0,0),(0,0,1),(1,5,6),(2,3,26),(7,14,4),(18,59,307),(8,96,296),(16,156,226),(19,255,111),(13,78,22),(3,67,108),(4,123,31),(9,21,85),(10,385,23),(20,123,484),(21,327,193),(11,83,294),(12,264,480),(17,180,212),(22,284,385),(23,436,116),(24,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,89,19),(18,350,223),(8,57,262),(16,257,329),(19,392,250),(14,58,231),(5,94,205),(6,335,82),(9,294,357),(10,358,2),(20,59,417),(21,123,469),(11,91,301),(12,226,443),(17,207,237),(22,118,218),(23,364,39),(24,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,7,17),(7,21,109),(18,19,275),(8,68,282),(16,374,442),(19,437,292),(15,15,61),(5,206,338),(6,211,344),(9,266,332),(10,136,203),(20,94,459),(21,443,307),(11,99,314),(12,451,187),(17,30,69),(22,24,135),(23,437,117),(24,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,27,5),(7,132,47),(18,92,358),(8,290,37),(16,70,138),(19,385,245),(13,9,89),(3,82,4),(4,35,93),(9,178,244),(10,6,69),(20,430,283),(21,136,5),(11,372,128),(12,260,7),(17,128,163),(22,433,55),(23,143,330),(24,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,22,8),(7,124,41),(18,200,151),(8,264,70),(16,368,456),(19,80,442),(14,152,48),(5,237,145),(6,338,251),(9,30,115),(10,290,367),(20,251,127),(21,336,211),(11,385,199),(12,376,176),(17,331,377),(22,14,153),(23,111,301),(24,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,65,75),(18,103,57),(8,97,369),(16,249,348),(19,54,414),(14,193,97),(5,304,233),(6,266,187),(9,228,314),(10,128,209),(20,69,435),(21,129,482),(11,143,413),(12,205,18),(17,403,457),(22,352,17),(23,370,50),(24,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,60,131),(18,104,63),(8,373,182),(16,240,331),(19,16,372),(14,265,174),(5,309,240),(6,156,77),(9,62,143),(10,369,32),(20,436,296),(21,159,32),(11,228,26),(12,105,394),(17,36,82),(22,370,33),(23,439,123),(24,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,28,11),(7,150,13),(18,152,117),(8,108,387),(16,360,453),(19,93,456),(15,50,22),(5,67,1),(6,130,71),(9,207,286),(10,341,5),(20,103,476),(21,447,318),(11,158,433),(12,427,240),(17,215,270),(22,250,403),(23,442,129),(24,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,104,102),(18,227,202),(8,321,146),(16,57,148),(19,47,408),(13,73,26),(3,30,14),(4,15,127),(9,113,202),(10,195,288),(20,442,304),(21,142,16),(11,423,255),(12,238,62),(17,322,366),(22,181,329),(23,147,336),(24,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,10,2),(7,97,95),(18,325,374),(8,302,174),(16,356,470),(19,224,107),(14,272,208),(5,98,171),(6,269,342),(9,387,73),(10,60,159),(20,270,151),(21,339,225),(11,435,319),(12,354,228),(17,62,114),(22,239,426),(23,114,310),(24,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,19,23),(7,90,55),(18,334,3),(8,392,277),(16,326,445),(19,141,31),(14,155,77),(5,104,186),(6,50,133),(9,52,155),(10,119,215),(20,15,382),(21,407,285),(11,148,11),(12,146,21),(17,247,312),(22,273,461),(23,276,461),(24,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,114,116),(18,327,379),(8,165,46),(16,135,247),(19,71,440),(13,64,31),(3,93,124),(4,74,102),(9,316,1),(10,354,39),(20,154,31),(21,337,221),(11,189,58),(12,223,106),(17,105,157),(22,270,456),(23,449,136),(24,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,33,32),(18,237,284),(8,413,297),(16,231,350),(19,152,41),(14,111,39),(5,169,263),(6,79,177),(9,414,102),(10,139,251),(20,449,321),(21,163,48),(11,279,170),(12,85,444),(17,218,284),(22,126,302),(23,444,135),(24,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,16,5),(7,122,71),(18,280,342),(8,139,33),(16,344,467),(19,240,116),(15,7,65),(5,284,25),(6,57,174),(9,138,247),(10,111,214),(20,120,7),(21,452,330),(11,217,97),(12,411,296),(17,416,6),(22,15,197),(23,450,139),(24,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,3,26),(7,79,4),(18,359,41),(8,362,258),(16,43,159),(19,186,76),(13,126,99),(3,111,24),(4,120,30),(9,53,159),(10,392,79),(20,456,329),(21,148,28),(11,480,374),(12,217,113),(17,53,110),(22,419,127),(23,152,342),(24,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,31,29),(7,72,155),(18,81,215),(8,335,287),(16,337,9),(19,380,267),(14,116,69),(5,306,192),(6,192,70),(9,324,27),(10,257,383),(20,285,172),(21,342,237),(11,18,439),(12,331,286),(17,241,319),(22,489,212),(23,118,321),(24,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,7,17),(7,66,109),(18,89,225),(8,438,382),(16,314,460),(19,297,174),(14,274,238),(5,319,208),(6,343,238),(9,404,112),(10,314,17),(20,27,406),(21,411,297),(11,200,156),(12,125,76),(17,453,51),(22,34,243),(23,282,468),(24,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,18,17),(7,7,88),(18,371,128),(8,455,406),(16,218,364),(19,312,190),(14,243,199),(5,20,290),(6,4,280),(9,353,64),(10,342,45),(20,464,343),(21,168,62),(11,330,298),(12,63,20),(17,422,23),(22,359,98),(23,452,145),(24,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,19,23),(7,46,55),(18,220,53),(8,371,393),(16,324,24),(19,42,430),(14,249,227),(5,167,215),(6,119,172),(9,258,407),(10,30,173),(20,294,192),(21,349,249),(11,82,102),(12,315,334),(17,448,60),(22,228,10),(23,124,332),(24,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,65,75),(18,221,57),(8,237,265),(16,117,264),(19,369,264),(13,49,38),(3,121,13),(4,19,37),(9,190,335),(10,326,48),(20,177,70),(21,345,247),(11,302,316),(12,181,209),(17,20,104),(22,257,37),(23,458,155),(24,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,18,17),(7,141,88),(18,120,349),(8,199,229),(16,217,388),(19,18,402),(14,4,264),(5,238,301),(6,33,104),(9,42,191),(10,301,22),(20,101,5),(21,138,38),(11,307,326),(12,152,175),(17,48,125),(22,99,351),(23,382,75),(24,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,6,11),(7,136,146),(18,121,353),(8,15,47),(16,206,376),(19,469,358),(14,82,59),(5,243,314),(6,302,5),(9,287,20),(10,112,264),(20,472,366),(21,170,73),(11,381,405),(12,38,73),(17,136,219),(22,112,371),(23,454,154),(24,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,27,116),(18,245,107),(8,443,8),(16,13,184),(19,12,395),(13,117,109),(3,6,39),(4,64,99),(9,342,77),(10,365,93),(20,477,374),(21,155,58),(11,120,166),(12,177,220),(17,438,54),(22,407,188),(23,159,359),(24,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,7,17),(7,21,109),(18,351,275),(8,412,36),(16,312,38),(19,178,95),(14,90,92),(5,15,245),(6,39,276),(9,201,367),(10,218,394),(20,307,210),(21,353,259),(11,139,235),(12,293,397),(17,161,258),(22,478,276),(23,131,337),(24,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,10,2),(7,143,95),(18,264,311),(8,293,20),(16,142,202),(19,355,378),(15,60,75),(5,357,102),(6,293,12),(9,319,377),(10,58,120),(20,344,369),(21,44,68),(11,175,356),(12,50,253),(17,412,204),(22,164,25),(23,23,288),(24,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,98,32),(18,344,20),(8,42,243),(16,295,369),(19,305,331),(13,85,116),(3,10,43),(4,69,106),(9,226,284),(10,345,399),(20,175,199),(21,220,245),(11,431,179),(12,345,74),(17,47,314),(22,90,435),(23,228,481),(24,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,1,14),(7,84,140),(18,73,201),(8,121,372),(16,119,196),(19,411,444),(14,184,263),(5,33,276),(6,200,69),(9,165,242),(10,260,338),(20,232,267),(21,3,29),(11,162,407),(12,246,30),(17,447,242),(22,184,75),(23,351,113),(24,0,130),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,27,5),(7,107,47),(18,66,198),(8,355,145),(16,386,473),(19,330,359),(13,81,120),(3,70,27),(4,124,84),(9,10,89),(10,74,151),(20,384,420),(21,415,442),(11,205,458),(12,325,114),(17,290,101),(22,180,69),(23,28,298),(24,0,131),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,27,116),(18,356,107),(8,132,391),(16,10,106),(19,429,458),(14,143,239),(5,109,349),(6,234,112),(9,110,195),(10,289,366),(20,180,208),(21,241,272),(11,299,84),(12,186,460),(17,415,216),(22,31,402),(23,25,293),(24,0,132),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,18,17),(7,73,88),(18,98,240),(8,81,352),(16,279,383),(19,461,2),(13,10,52),(3,85,54),(4,36,11),(9,166,246),(10,116,194),(20,186,213),(21,226,254),(11,7,306),(12,324,129),(17,230,52),(22,320,219),(23,233,487),(24,0,133),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,83,102),(18,205,36),(8,389,254),(16,373,12),(19,485,32),(13,4,55),(3,22,36),(4,97,117),(9,365,46),(10,271,368),(20,398,439),(21,418,456),(11,262,119),(12,309,170),(17,15,310),(22,417,343),(23,34,305),(24,0,134),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,5,116),(18,108,317),(8,356,213),(16,7,128),(19,118,153),(14,195,21),(5,320,2),(6,270,326),(9,219,318),(10,242,347),(20,326,367),(21,212,250),(11,268,125),(12,270,137),(17,43,330),(22,242,179),(23,453,221),(24,0,135),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,19,23),(7,90,55),(18,157,3),(8,363,236),(16,121,230),(19,155,196),(15,51,5),(5,81,149),(6,140,218),(9,196,292),(10,26,126),(20,372,415),(21,54,91),(11,276,150),(12,12,363),(17,326,143),(22,154,88),(23,35,307),(24,0,136),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,6,11),(7,48,146),(18,231,79),(8,123,470),(16,265,397),(19,112,149),(13,74,123),(3,35,62),(4,16,42),(9,99,208),(10,311,413),(20,201,230),(21,228,268),(11,72,418),(12,305,178),(17,433,245),(22,78,18),(23,234,6),(24,0,137),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,1,14),(7,40,140),(18,332,252),(8,98,25),(16,118,239),(19,300,349),(14,275,129),(5,107,305),(6,274,107),(9,376,80),(10,168,296),(20,41,79),(21,422,473),(11,94,12),(12,424,348),(17,159,472),(22,149,108),(23,203,474),(24,0,138),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,10,2),(7,31,95),(18,341,261),(8,184,128),(16,94,223),(19,214,271),(14,157,2),(5,118,323),(6,55,273),(9,37,158),(10,221,351),(20,260,310),(21,11,59),(11,269,201),(12,203,143),(17,358,185),(22,173,147),(23,363,134),(24,0,139),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,27,5),(7,22,47),(18,363,298),(8,154,111),(16,255,408),(19,272,316),(13,127,62),(3,115,71),(4,122,80),(9,38,163),(10,81,205),(20,209,254),(21,234,276),(11,137,77),(12,285,233),(17,146,459),(22,313,285),(23,238,14),(24,0,140),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,30,62),(18,88,102),(8,472,4),(16,343,42),(19,289,346),(13,122,69),(3,44,52),(4,45,52),(9,236,381),(10,238,384),(20,426,478),(21,423,1),(11,351,359),(12,267,279),(17,400,238),(22,405,410),(23,41,327),(24,0,141),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,10,2),(7,143,95),(18,224,311),(8,166,242),(16,92,258),(19,108,166),(14,250,154),(5,178,353),(6,123,314),(9,248,410),(10,135,309),(20,62,122),(21,431,15),(11,204,281),(12,379,464),(17,80,405),(22,134,170),(23,211,488),(24,0,142),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,16,5),(7,12,71),(18,176,283),(8,6,103),(16,85,256),(19,121,179),(15,76,53),(5,361,220),(6,294,137),(9,2,170),(10,190,361),(20,413,475),(21,66,128),(11,426,44),(12,432,43),(17,443,301),(22,376,428),(23,45,335),(24,0,143),(0,0,0)]
] = true := by decide +kernel

private def list22_5 : List ℕ := [1717380, 1717800, 1718460, 1719818, 1726830, 1727250, 1868580, 1869000, 1878030, 1878450, 1878900, 1880004, 1887480, 1887900, 1888350, 1889454, 1897800, 1898904, 1906380, 1906800, 1908818, 1916700, 1916910, 1917804, 1925280, 1925700, 2059554, 2067578, 2067900, 2077350, 2078918, 2086478, 2087010, 2088368, 2095800, 2095928, 2096250, 2097354, 2105250, 2105378]
private lemma col22_ok_5 : checkRows22 orbitTable list22_5 [
  [(0,0,0),(0,0,1),(1,4,6),(2,31,29),(7,115,155),(18,355,161),(8,200,351),(16,81,270),(19,262,337),(14,93,18),(5,26,16),(6,52,32),(9,188,371),(10,340,98),(20,73,148),(21,434,25),(11,259,390),(12,358,31),(17,273,131),(22,369,449),(23,217,9),(24,0,144),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,7,17),(7,106,109),(18,361,172),(8,299,462),(16,59,253),(19,173,253),(14,252,178),(5,37,30),(6,201,196),(9,263,29),(10,391,153),(20,302,379),(21,19,96),(11,417,105),(12,150,304),(17,480,337),(22,397,484),(23,376,162),(24,0,145),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,18,17),(7,52,88),(18,259,75),(8,313,5),(16,419,160),(19,185,273),(14,215,141),(5,114,121),(6,237,242),(9,214,400),(10,1,181),(20,235,318),(21,260,329),(11,86,247),(12,87,244),(17,445,316),(22,237,321),(23,47,340),(24,0,146),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,96,62),(18,7,211),(8,263,440),(16,227,440),(19,225,303),(13,43,11),(3,86,99),(4,38,47),(9,264,36),(10,248,18),(20,243,327),(21,246,314),(11,296,454),(12,221,401),(17,260,129),(22,54,150),(23,250,37),(24,0,147),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,19,23),(7,90,55),(18,109,3),(8,238,469),(16,67,283),(19,418,6),(14,225,170),(5,251,44),(6,347,135),(9,120,327),(10,110,319),(20,82,170),(21,440,41),(11,309,47),(12,333,88),(17,475,344),(22,124,230),(23,222,15),(24,0,148),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,28,11),(7,81,13),(18,113,12),(8,332,99),(16,45,261),(19,335,420),(14,95,41),(5,260,65),(6,126,299),(9,204,408),(10,162,374),(20,316,404),(21,23,107),(11,476,237),(12,128,353),(17,186,74),(22,155,262),(23,381,169),(24,0,149),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,4,32),(7,8,125),(18,208,288),(8,318,226),(16,347,3),(19,216,436),(14,158,186),(5,259,62),(6,351,152),(9,8,119),(10,86,199),(20,278,1),(21,21,231),(11,167,65),(12,24,419),(17,77,130),(22,281,486),(23,290,144),(24,0,171),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,13,20),(7,157,82),(18,214,297),(8,416,328),(16,320,452),(19,133,351),(14,25,54),(5,269,83),(6,132,311),(9,91,206),(10,140,261),(20,21,218),(21,88,291),(11,327,249),(12,290,204),(17,271,333),(22,314,35),(23,438,303),(24,0,172),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,25,26),(7,137,26),(18,339,133),(8,357,340),(16,328,19),(19,374,103),(14,277,49),(5,120,90),(6,282,254),(9,363,83),(10,285,3),(20,289,20),(21,26,244),(11,219,202),(12,8,477),(17,265,342),(22,39,265),(23,295,153),(24,0,173),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,1,14),(7,128,140),(18,347,144),(8,457,450),(16,307,466),(19,290,25),(14,159,214),(5,126,106),(6,58,29),(9,23,162),(10,344,54),(20,36,239),(21,94,304),(11,380,364),(12,268,261),(17,474,72),(22,64,304),(23,443,312),(24,0,174),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,76,62),(18,244,46),(8,180,177),(16,224,382),(19,347,75),(14,35,101),(5,188,174),(6,195,188),(9,140,277),(10,125,265),(20,96,319),(21,295,30),(11,425,415),(12,316,310),(17,339,418),(22,378,139),(23,42,404),(24,0,175),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,31,29),(7,6,155),(18,289,105),(8,189,191),(16,323,16),(19,386,110),(15,8,23),(5,303,308),(6,67,76),(9,116,253),(10,335,51),(20,145,365),(21,135,350),(11,434,436),(12,53,57),(17,150,231),(22,282,44),(23,120,479),(24,0,176),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,13,20),(7,108,82),(18,93,357),(8,390,458),(16,316,31),(19,36,258),(14,120,212),(5,327,115),(6,203,346),(9,297,39),(10,56,211),(20,300,43),(21,34,253),(11,270,320),(12,471,45),(17,468,81),(22,268,58),(23,299,161),(24,0,177),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,22,8),(7,101,41),(18,99,367),(8,17,84),(16,296,6),(19,449,167),(14,280,79),(5,337,128),(6,355,134),(9,379,117),(10,113,274),(20,46,263),(21,99,315),(11,428,17),(12,249,314),(17,181,276),(22,303,102),(23,451,324),(24,0,178),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,50,116),(18,380,265),(8,214,289),(16,211,396),(19,11,229),(14,165,251),(5,39,197),(6,124,290),(9,82,234),(10,325,61),(20,108,341),(21,301,45),(11,482,75),(12,295,367),(17,66,144),(22,137,408),(23,48,410),(24,0,179),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,19,23),(7,135,55),(18,45,320),(8,224,305),(16,310,28),(19,49,277),(15,41,66),(5,164,332),(6,360,176),(9,55,213),(10,107,272),(20,158,386),(21,139,362),(11,14,98),(12,32,110),(17,347,446),(22,40,315),(23,125,485),(24,0,180),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,24,19),(18,129,112),(8,260,395),(16,198,407),(19,148,394),(14,5,115),(5,261,222),(6,54,11),(9,18,198),(10,96,281),(20,125,363),(21,306,60),(11,54,211),(12,274,417),(17,254,357),(22,372,201),(23,52,421),(24,0,181),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,7,17),(7,106,109),(18,181,172),(8,266,418),(16,300,47),(19,189,439),(15,77,30),(5,13,355),(6,296,279),(9,405,171),(10,306,67),(20,171,412),(21,146,374),(11,78,230),(12,15,166),(17,76,174),(22,269,110),(23,132,5),(24,0,182),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,22,8),(7,59,41),(18,360,40),(8,473,196),(16,292,61),(19,338,87),(14,96,232),(5,42,161),(6,56,175),(9,173,375),(10,25,224),(20,334,77),(21,42,275),(11,362,106),(12,426,156),(17,376,22),(22,255,130),(23,308,179),(24,0,183),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,31,29),(7,51,155),(18,366,48),(8,95,303),(16,266,36),(19,252,9),(14,253,105),(5,54,179),(6,217,336),(9,251,35),(10,80,287),(20,67,309),(21,106,340),(11,61,285),(12,207,425),(17,107,211),(22,293,162),(23,459,339),(24,0,184),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,39,102),(18,10,91),(8,56,281),(16,450,215),(19,301,56),(13,45,110),(3,91,21),(4,44,100),(9,252,44),(10,360,142),(20,17,250),(21,323,85),(11,391,168),(12,287,37),(17,363,12),(22,440,310),(23,341,209),(24,0,185),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,126,131),(18,21,177),(8,326,148),(16,174,426),(19,463,213),(14,261,138),(5,330,273),(6,278,216),(9,307,111),(10,66,294),(20,155,409),(21,313,82),(11,178,450),(12,232,44),(17,168,302),(22,361,258),(23,60,432),(24,0,186),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,121,32),(18,23,182),(8,144,436),(16,167,417),(19,426,170),(14,53,221),(5,334,283),(6,164,98),(9,134,362),(10,307,108),(20,24,274),(21,343,115),(11,266,66),(12,130,422),(17,269,393),(22,374,278),(23,137,19),(24,0,187),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,16,5),(7,57,71),(18,62,233),(8,338,164),(16,269,72),(19,14,261),(15,70,37),(5,99,48),(6,153,93),(9,278,90),(10,273,76),(20,195,455),(21,152,402),(11,187,481),(12,458,271),(17,467,119),(22,256,171),(23,140,21),(24,0,188),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,31,29),(7,6,155),(18,246,105),(8,73,424),(16,263,86),(19,136,407),(14,61,248),(5,122,209),(6,286,2),(9,47,288),(10,417,240),(20,357,119),(21,52,300),(11,477,352),(12,383,262),(17,295,435),(22,247,191),(23,318,196),(24,0,189),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,7,17),(7,154,109),(18,251,114),(8,162,51),(16,248,62),(19,70,323),(14,226,118),(5,129,230),(6,59,161),(9,123,374),(10,49,303),(20,87,356),(21,116,365),(11,182,49),(12,169,49),(17,24,151),(22,283,222),(23,466,350),(24,0,190),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,1,14),(7,128,140),(18,167,144),(8,423,401),(16,102,241),(19,308,188),(15,52,40),(5,105,66),(6,157,111),(9,168,298),(10,252,386),(20,390,276),(21,218,110),(11,33,8),(12,142,126),(17,71,379),(22,429,418),(23,205,149),(24,0,215),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,18,17),(7,93,88),(18,346,25),(8,12,60),(16,334,51),(19,285,171),(13,67,57),(3,109,15),(4,77,119),(9,271,12),(10,266,4),(20,432,323),(21,109,8),(11,64,122),(12,416,469),(17,423,268),(22,448,473),(23,208,158),(24,0,216),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,18,102),(18,249,304),(8,454,28),(16,447,154),(19,425,314),(14,37,23),(5,200,310),(6,205,327),(9,128,280),(10,237,393),(20,359,246),(21,379,278),(11,74,130),(12,380,434),(17,452,298),(22,271,298),(23,127,78),(24,0,217),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,3,26),(7,147,4),(18,6,153),(8,13,136),(16,438,168),(19,83,479),(14,167,176),(5,57,333),(6,128,49),(9,69,241),(10,15,186),(20,373,275),(21,381,292),(11,138,256),(12,359,6),(17,166,34),(22,32,93),(23,133,87),(24,0,218),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,33,32),(18,126,284),(8,244,374),(16,234,433),(19,74,474),(13,56,65),(3,69,51),(4,96,81),(9,369,127),(10,77,262),(20,234,152),(21,401,308),(11,409,81),(12,395,48),(17,93,426),(22,339,409),(23,415,372),(24,0,219),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,27,5),(7,44,47),(18,232,85),(8,90,278),(16,309,75),(19,98,13),(13,51,70),(3,2,31),(4,24,54),(9,148,347),(10,233,14),(20,457,368),(21,117,31),(11,184,361),(12,372,93),(17,336,208),(22,438,47),(23,218,173),(24,0,220),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,114,116),(18,137,379),(8,329,61),(16,416,169),(19,177,106),(14,85,119),(5,279,3),(6,328,38),(9,250,28),(10,24,217),(20,244,169),(21,420,334),(11,271,462),(12,229,438),(17,465,334),(22,277,380),(23,214,172),(24,0,221),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,18,17),(7,7,88),(18,257,128),(8,284,19),(16,220,443),(19,219,132),(13,119,2),(3,20,59),(4,75,115),(9,303,88),(10,277,55),(20,249,174),(21,405,319),(11,472,215),(12,369,107),(17,281,152),(22,97,202),(23,420,379),(24,0,222),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,22,8),(7,148,41),(18,373,306),(8,350,149),(16,35,267),(19,327,247),(14,254,26),(5,69,318),(6,227,91),(9,239,43),(10,191,412),(20,325,236),(21,188,112),(11,190,442),(12,273,66),(17,205,97),(22,189,323),(23,46,11),(24,0,223),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,18,102),(18,365,304),(8,127,384),(16,299,88),(19,243,157),(13,111,5),(3,81,40),(4,2,91),(9,87,304),(10,12,226),(20,469,389),(21,122,47),(11,233,13),(12,350,151),(17,64,419),(22,187,318),(23,223,184),(24,0,224),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,92,116),(18,266,217),(8,91,354),(16,413,187),(19,382,302),(14,135,200),(5,132,21),(6,354,256),(9,359,157),(10,403,198),(20,400,315),(21,393,316),(11,240,23),(12,318,112),(17,91,449),(22,21,160),(23,142,103),(24,0,225),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,19,23),(7,25,55),(18,312,268),(8,102,368),(16,54,290),(19,427,345),(15,34,54),(5,250,165),(6,231,142),(9,331,130),(10,183,409),(20,444,362),(21,236,157),(11,257,45),(12,58,335),(17,368,261),(22,404,59),(23,224,186),(24,0,226),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,10,2),(7,120,95),(18,123,156),(8,386,261),(16,22,281),(19,482,409),(14,99,183),(5,285,336),(6,146,199),(9,177,416),(10,389,204),(20,338,261),(21,191,124),(11,243,110),(12,251,120),(17,401,307),(22,430,119),(23,51,18),(24,0,227),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,3,26),(7,147,4),(18,116,153),(8,157,31),(16,282,97),(19,399,328),(13,35,80),(3,29,50),(4,105,125),(9,21,259),(10,202,23),(20,482,414),(21,127,61),(11,287,157),(12,329,194),(17,248,145),(22,424,115),(23,230,193),(24,0,228),(0,0,0)]
] = true := by decide +kernel

private def list22_6 : List ℕ := [2105910, 2107268, 2114280, 2115150, 2115360]
private lemma col22_ok_6 : checkRows22 orbitTable list22_6 [
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,65,75),(18,26,57),(8,405,279),(16,394,188),(19,4,428),(14,55,144),(5,347,60),(6,169,246),(9,122,368),(10,414,235),(20,277,207),(21,428,361),(11,368,250),(12,189,64),(17,374,278),(22,263,451),(23,227,192),(24,0,229),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,27,5),(7,107,47),(18,148,198),(8,355,235),(16,194,473),(19,39,460),(13,105,12),(3,42,77),(4,21,49),(9,178,4),(10,244,69),(20,280,211),(21,415,344),(11,103,458),(12,325,212),(17,191,101),(22,82,259),(23,430,395),(24,0,230),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,22,8),(7,101,41),(18,250,367),(8,327,267),(16,33,315),(19,209,147),(14,63,173),(5,134,343),(6,292,139),(9,30,293),(10,106,367),(20,114,61),(21,132,76),(11,129,50),(12,449,384),(17,396,313),(22,152,358),(23,400,373),(24,0,231),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,42,75),(18,158,276),(8,158,113),(16,392,214),(19,180,125),(14,107,218),(5,203,79),(6,212,73),(9,228,76),(10,371,209),(20,428,360),(21,403,341),(11,342,290),(12,280,218),(17,1,382),(22,12,217),(23,151,115),(24,0,232),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,37,131),(18,160,281),(8,451,385),(16,381,199),(19,144,92),(14,189,9),(5,207,89),(6,90,339),(9,62,323),(10,184,32),(20,288,224),(21,432,373),(11,422,365),(12,172,115),(17,102,11),(22,26,232),(23,231,199),(24,0,233),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3 ++ (list22_4 ++ (list22_5 ++ (list22_6))))))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (forall_append (checkRows22_sound orbitTable_ok col22_ok_3) (forall_append (checkRows22_sound orbitTable_ok col22_ok_4) (forall_append (checkRows22_sound orbitTable_ok col22_ok_5) (checkRows22_sound orbitTable_ok col22_ok_6))))))

set_option maxRecDepth 4096 in
private def list23 : List ℕ := [75054, 82530, 83078, 83400, 93060, 94418, 101850, 103404, 111300, 111750, 129780, 273968, 281400, 281528, 292868, 299880, 309750, 309878, 311768, 328778, 337680, 338100, 479430, 480300, 481868, 489428, 499200, 500768, 507780, 508860, 509754, 510218, 517230, 517650, 518310, 527550, 527760, 536550, 678750, 680318, 697328, 697650, 697860, 698754, 706230, 706650, 706778, 707100, 708668, 716550, 718118, 725550, 876330, 887754, 895778, 896100, 897668, 904680, 914678, 915000, 924000, 1075328, 1084778, 1093680, 1103550, 1113660, 1122900, 1131480, 1131900, 1273650, 1273778, 1275668, 1282680, 1283100, 1285118, 1292130, 1292678, 1293000, 1302128, 1304018, 1311900, 1322454, 1330350, 1464204, 1464668, 1472100, 1472228, 1473654, 1491128, 1500900, 1510350, 1511454, 1511918, 1519350, 1520904, 1528800, 1672104, 1680660, 1689578, 1691004, 1698480, 1698900, 1699350, 1699560, 1700454, 1700918, 1708350, 1709010, 1710368, 1869128, 1871018, 1879110, 1880468, 1888028, 1897350, 1897478, 1907250, 1907460, 1915830, 1918268, 2060018, 2068110, 2077560, 2085930, 2086350, 2087904, 2104830, 2114700, 2114828, 2116718, 2123730, 2124150]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [83610, 84504, 92528, 92850, 110880, 112854, 113318, 120330, 122768, 131754, 132218, 139230, 273504, 283418, 300428, 300750, 300960, 319200, 319650, 320754, 328230, 329310, 330668, 471954, 472418, 479850, 480510, 489960, 498330, 498750, 500304, 508328, 526680, 687878, 689768, 696780, 707310, 708204, 716760, 717654, 725130, 725678, 727104, 734580, 869318, 876750, 885780, 886200, 886860, 888218, 895230, 895650, 897204, 907118, 924128, 926018, 933450, 1067768, 1075650, 1094228, 1094550, 1095654, 1103130, 1105104, 1112580, 1113450, 1122030, 1124468, 1273230, 1274310, 1275204, 1284654, 1294568, 1302000, 1302660, 1311030, 1312110, 1313004, 1320480, 1321028, 1321350, 1322918, 1329930, 1472760, 1481130, 1482210, 1491000, 1510028, 1670130, 1671000, 1679580, 1680000, 1689900, 1690110, 1708478, 1708800, 1717928, 1718250, 1719354, 1861104, 1861568, 1869450, 1869660, 1870554, 1878578, 1888560, 1889918, 1896930, 1898010, 1899368, 1906928, 1908354, 1916250, 1916378, 2067030, 2067450, 2069004, 2069468, 2076480, 2076900, 2077028, 2078454, 2086800, 2095380, 2096460, 2097818, 2105700, 2106804, 2116254]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([75054, 75518, 82530, 82950, 83078, 83400, 83610, 84504, 84968, 91980, 92400, 92528, 92850, 93060, 93954, 94418, 101430, 101850, 101978, 102300, 102510, 103404, 103868, 110880, 111300, 111428, 111750, 111960, 112854, 113318, 120330, 120750, 120878, 121200, 121410, 122304, 122768, 129780, 130200, 130328, 130650, 130860, 131754, 132218, 139230, 139650] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([75054, 75518, 82530, 82950, 83078, 83400, 83610, 84504, 84968, 91980, 92400, 92528, 92850, 93060, 93954, 94418, 101430, 101850, 101978, 102300, 102510, 103404, 103868, 110880, 111300, 111428, 111750, 111960, 112854, 113318, 120330, 120750, 120878, 121200, 121410, 122304, 122768, 129780, 130200, 130328, 130650, 130860, 131754, 132218, 139230, 139650] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([75054, 82530, 83078, 83400, 93060, 94418, 101850, 103404, 111300, 111750, 129780, 273968, 281400, 281528, 292868, 299880, 309750, 309878, 311768, 328778, 337680, 338100, 479430, 480300, 481868, 489428, 499200, 500768, 507780, 508860, 509754, 510218, 517230, 517650, 518310, 527550, 527760, 536550, 678750, 680318, 697328, 697650, 697860, 698754, 706230, 706650, 706778, 707100, 708668, 716550, 718118, 725550, 876330, 887754, 895778, 896100, 897668, 904680, 914678, 915000, 924000, 1075328, 1084778, 1093680, 1103550, 1113660, 1122900, 1131480, 1131900, 1273650, 1273778, 1275668, 1282680, 1283100, 1285118, 1292130, 1292678, 1293000, 1302128, 1304018, 1311900, 1322454, 1330350, 1464204, 1464668, 1472100, 1472228, 1473654, 1491128, 1500900, 1510350, 1511454, 1511918, 1519350, 1520904, 1528800, 1672104, 1680660, 1689578, 1691004, 1698480, 1698900, 1699350, 1699560, 1700454, 1700918, 1708350, 1709010, 1710368, 1869128, 1871018, 1879110, 1880468, 1888028, 1897350, 1897478, 1907250, 1907460, 1915830, 1918268, 2060018, 2068110, 2077560, 2085930, 2086350, 2087904, 2104830, 2114700, 2114828, 2116718, 2123730, 2124150] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([83610, 84504, 92528, 92850, 110880, 112854, 113318, 120330, 122768, 131754, 132218, 139230, 273504, 283418, 300428, 300750, 300960, 319200, 319650, 320754, 328230, 329310, 330668, 471954, 472418, 479850, 480510, 489960, 498330, 498750, 500304, 508328, 526680, 687878, 689768, 696780, 707310, 708204, 716760, 717654, 725130, 725678, 727104, 734580, 869318, 876750, 885780, 886200, 886860, 888218, 895230, 895650, 897204, 907118, 924128, 926018, 933450, 1067768, 1075650, 1094228, 1094550, 1095654, 1103130, 1105104, 1112580, 1113450, 1122030, 1124468, 1273230, 1274310, 1275204, 1284654, 1294568, 1302000, 1302660, 1311030, 1312110, 1313004, 1320480, 1321028, 1321350, 1322918, 1329930, 1472760, 1481130, 1482210, 1491000, 1510028, 1670130, 1671000, 1679580, 1680000, 1689900, 1690110, 1708478, 1708800, 1717928, 1718250, 1719354, 1861104, 1861568, 1869450, 1869660, 1870554, 1878578, 1888560, 1889918, 1896930, 1898010, 1899368, 1906928, 1908354, 1916250, 1916378, 2067030, 2067450, 2069004, 2069468, 2076480, 2076900, 2077028, 2078454, 2086800, 2095380, 2096460, 2097818, 2105700, 2106804, 2116254] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro h23 hrem q hq
  have hq' : q % 198450 ∈ ([75054, 75518, 82530, 82950, 83078, 83400, 83610, 84504, 84968, 91980, 92400, 92528, 92850, 93060, 93954, 94418, 101430, 101850, 101978, 102300, 102510, 103404, 103868, 110880, 111300, 111428, 111750, 111960, 112854, 113318, 120330, 120750, 120878, 121200, 121410, 122304, 122768, 129780, 130200, 130328, 130650, 130860, 131754, 132218, 139230, 139650] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
