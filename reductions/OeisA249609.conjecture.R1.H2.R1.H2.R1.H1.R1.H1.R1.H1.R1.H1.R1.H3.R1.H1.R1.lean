import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and column-23 reduction
   for OeisA249609 progression 3240*q + 209 on 46 classes mod 198450.
   Unconditionally proves 246/506 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (125 finite column-23 checks) and H2 (135 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1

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
private def orb1 : Orbit := (3556553, 3423689, [
  (119,2945577,0), (360,2777043,0), (720,2130397,0), (1080,1483751,0), (1440,837105,1), (1800,190459,0), 
  (2160,3100366,0), (2520,2453720,1), (2880,1807074,0), (3240,1160428,1), (3600,513782,1), (3960,3423689,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 7831592651, [
  (119,1110416248,1), (1080,4034164016,0), (7560,1415247716,1), (7679,2943657658,0), (8640,7700646836,1), (15120,5081730536,1), 
  (15239,4776899068,0), (16200,1284301901,1), (22680,8748213356,1), (22799,6610140478,1), (23760,4950784721,0), (30240,2331868421,0), 
  (30359,8443381888,0), (31320,8617267541,0), (37800,5998351241,0), (37919,193795543,0), (38880,2200922606,1), (45360,9664834061,0), 
  (45479,2027036953,1), (46440,5867405426,1), (52920,3248489126,1), (53039,3860278363,1), (54000,9533888246,1), (60480,6914971946,0), 
  (60599,5693519773,0), (61560,3117543311,0), (68040,498627011,1), (68159,7526761183,1), (69120,6784026131,0), (75600,4165109831,1), 
  (75719,9360002593,1), (76680,367681196,0), (83160,7831592651,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 179748360331, [
  (50400,1954359331,0), (121619,183256891703,1), (225900,204076038706,0), (340319,79803772703,1), (617519,69918647453,0), (900900,235257140581,0), 
  (1076400,78092536831,1), (1189559,186701378903,0), (1400519,23332155578,1), (1539119,18389592953,0), (1540980,204848283256,1), (1643400,233627724331,0), 
  (1757819,274222757078,1), (2318400,264808826206,1), (2493900,107644222456,1), (2607059,21834080153,0), (2835000,238851731581,1), (2956619,212808577328,0), 
  (3369600,252050003206,0), (3458819,148239255203,1), (3808980,108416467006,0), (4235519,52883841203,1), (4519019,91767638078,1), (4586400,168377009956,1), 
  (4592819,303774442703,0), (4870019,293889317453,0), (4876319,342658239578,1), (5103000,142419915331,1), (5226480,137968152631,1), (5442059,51385765778,1), 
  (5653019,247302825578,0), (5791619,242360262953,1), (5953500,16436413456,0), (6003900,197928695581,0), (6076980,11984650756,1), (6204600,311153374456,1), 
  (6293819,177790940828,0), (6520500,171971600956,1), (6577319,216674737703,0), (6854400,71945193706,1), (6859559,245804750153,1), (7055100,185169872581,0), 
  (7354019,121319323703,0), (7371000,45988099081,1), (7492619,116376761078,0), (7494480,41536336381,0), (7938000,201523286581,1), (7988519,3038516828,0), 
  (8472600,214721558206,0), (8488019,276854511203,0), (8560559,119821248278,0), (8771519,315738308078,0), (8911980,71088022006,1), (9406019,197457501203,0), 
  (9689400,131048564956,1), (9762480,304390803256,0), (9864900,333170244331,1), (9890100,244273243831,0), (10189019,150871009328,0), (10327619,145928446703,0), 
  (10546319,42475327703,0), (10740600,118289741956,0), (11056500,338394251581,1), (11107019,71473999328,1), (11606519,345289993703,1), (11907000,212410749706,1), 
  (12028619,19944944828,1), (12132900,236738428081,0), (12247319,275778108953,1), (12474000,8659654081,1), (12530819,314661905828,0), (12807900,267919529956,1), 
  (12983400,110754926206,0), (13008600,21857925706,1), (13096559,23389432028,1), (13162619,175480132328,0), (13307519,219306491828,1), (13324500,241962435331,1), 
  (13446119,214363929203,1), (13658519,62141888078,1), (13891500,38211339706,1), (13942019,101025684953,0), (14225400,297471215581,1), (14441519,15555396203,1), 
  (14514059,217808416403,0), (14742000,271514120956,0), (14863619,49496630453,0), (14865480,267062358256,1), (14967900,295841799331,1), (15276600,284712392581,0), 
  (15359519,295444669328,1), (15642900,327022901206,1), (15643019,334328466203,1), (15715980,141078856381,0), (15843600,80961296956,1), (16426019,287741974328,1), 
  (16694100,314264078206,0), (17010000,175082304706,0), (17133480,170630542006,1), (17349059,247360102028,1), (17843519,122874675578,1), (18086400,73426481206,1), 
  (18111600,343815763831,1), (18427500,204633990331,1), (18761400,104607583081,0), (18936900,306729262456,0), (19116119,273467300453,1), (19401480,74198725756,1), 
  (19503900,102978166831,0), (19618319,208897978328,0), (19845000,234185675956,0), (19895519,199012853078,1), (19901819,247781775203,0), (20354400,336280948081,0), 
  (20379600,247383947581,0), (20395019,113542564328,0), (20467559,315795584528,1), (20695500,108202174081,0), (20817119,147483798578,0), (20921400,132529852456,0), 
  (21313019,34145554328,0), (21319319,82914476453,1), (21596400,163710954331,0), (21596519,73029351203,0), (21797100,276935633206,0), (21885059,150928285778,1), 
  (22113000,137753859706,0), (22234619,341902782953,1), (22453319,238449663953,0), (22730519,228564538703,1), (22736819,277333460828,1), (23014019,267448335578,1), 
  (23086980,7318595131,0), (23189400,36098036206,0), (23513519,181978046828,0), (23814000,245073139081,0), (23864400,67279138081,0), (23935619,215919281078,0), 
  (24065100,180503816956,1), (24720059,180479971403,1), (25003559,219363768278,1), (25231500,274624824706,0), (25353119,51051982328,0), (25354980,270173062006,1), 
  (25457400,298952503081,1), (25798500,70873729081,0), (25855319,345768943328,0), (26307900,172969001206,0), (26333100,84072000706,1), (26348519,211529732453,1), 
  (26421059,54496469528,1), (26632019,250413529328,1), (26874900,328504188706,1), (27183600,317374781956,1), (27272819,180901644578,0), (27622980,173741245756,0), 
  (27725400,202520686831,0), (27838559,248915453903,0), (28066500,333728195956,1), (28333019,124430027453,1), (28406819,336436832078,1), (28601100,346926467581,0), 
  (28684019,326551706828,1), (28917000,207744694081,0), (29040480,203292931381,0), (29142900,232072372456,1), (29605619,275022652328,0), (29750519,318849011828,1), 
  (29817900,263253474331,1), (29889119,313906449203,1), (30107819,210453330203,1), (30334500,237296379706,0), (30391319,249337127078,0), (30673559,278467139528,0), 
  (30869100,250494651331,0), (30957059,317350936403,1), (31023119,110155353578,0), (31410900,135640556206,0), (31518900,11286470581,1), (31519019,356103392453,1), 
  (31525319,45586031453,0), (31808819,84469828328,1), (32085900,166821658081,0), (32261400,9657054331,1), (32286600,280046336956,1), (32725980,136412800756,0), 
  (32828400,165192241831,1), (32936400,40838156206,1), (33220019,230119890578,1), (33503400,196373343706,1), (33503519,269003687453,1), (33792059,346902622028,1), 
  (34003019,183533398703,1), (34353900,70389841831,1), (34643819,114021513953,1), (34870500,44432747206,1), (34921019,104136388703,1), (34993980,39980984506,0), 
  (35209559,182035323278,1), (35420519,18666099953,1), (35721000,277735528456,0), (35771400,99941527456,0), (35946900,302063206831,1), (35972100,213166206331,0), 
  (36338519,298555373078,0), (36797400,176079704956,0), (37121519,251968881203,0), (37138500,307287214081,0), (37261980,302835451381,1), (37472400,207260806831,1), 
  (37472519,94804277453,0), (37478819,143573199578,1), (38039400,3509711206,0), (38255519,48217785578,1), (38539019,87101582453,1), (38677619,82159019828,1), 
  (38889900,236812492456,1), (39173519,328107058703,1), (39179819,17589697703,0), (39529980,206403635131,0), (39657600,146286075706,1), (39956519,281520566828,1), 
  (40095119,276578004203,0), (40240019,320404363703,0), (40307400,266364178081,0), (40313819,173124885203,0), (40591019,163239759953,0), (41049900,264734761831,1), 
  (41724900,295915863706,1), (41797980,109971818881,1), (42014819,47141383328,1), (42575400,169932361831,0), (42580559,115155192653,1), (42750900,12767758081,0), 
  (43075019,349956049328,1), (43215480,139523504506,1), (43317900,168302945581,1), (43715819,280444164578,1), (44281559,348457973903,1), (44492519,185088750578,0), 
  (44509500,173526952831,0), (44632980,169075190131,0), (45483480,43091688256,0), (45611100,342260411956,1), (45699059,183590675153,0), (45910019,20221451828,0), 
  (45927000,203078638456,0), (46048619,15278889203,0), (46193519,59105248703,1), (46777500,77095136581,0), (47116559,18723376403,1), (47327519,214640436203,0), 
  (47611019,253524233078,0), (47628000,310397917831,1), (47751480,305946155131,1), (47853900,334725596206,0), (47879100,245828595706,1), (47968319,145128551453,0), 
  (48195000,106646822206,1), (48245519,135243426203,0), (48528900,6620414956,1), (48534059,213142360778,1), (48704400,208742094331,0), (48883619,44830574828,1), 
  (49045500,339949603456,0), (49379400,239923196206,1), (49385819,339547535828,1), (50162519,244192121828,1), (50446019,283075918703,0), (50586480,5763243256,1), 
  (50688900,34542684331,0), (50796900,269474881831,1), (50997600,23413277581,0), (51080519,164795111828,1), (51086819,213564033953,0), (51364019,203678908703,1), 
  (51539400,267845465581,0), (51652559,281577843278,1), (51863519,118208619953,0), (52002119,113266057328,1), (52147019,157092416828,0), (52214400,299026567456,0), 
  (52415100,52964963206,0), (52781519,38811609953,1), (52854480,268617710131,0), (53070059,116710544528,0), (53564519,351511401203,0), (53581500,147085970956,1), 
  (53703119,346568838578,0), (53704980,142634208256,1), (53807400,171413649331,0), (53832600,82516648831,0), (54148500,302621158456,0), (54205319,281999516453,1), 
  (54482400,202594751206,0), (54771059,350013325778,1), (54982019,186644102453,1), (55120619,181701539828,0), (55339319,78248420828,1), (55622819,117132217703,1), 
  (56538119,16834241078,0), (56539980,201737579506,0), (56642400,230517020581,1), (56951100,219387613831,1), (57034019,262782279953,0), (57040319,311551202078,1), 
  (57317400,261698122456,1), (57317519,301666076828,0), (57390480,75754077631,1), (57492900,104533518706,1), (57606059,20278728278,1), (57817019,216195788078,0), 
  (57834000,235741027831,1), (58174319,107800106453,1), (58368600,248939299456,1), (58684500,109757525956,0), (58735019,136798778078,1), (59023559,214697712653,0), 
  (59658480,338608544506,1), (59760900,8101702456,0), (59875319,341102887703,1), (60102000,139309211581,1), (60152519,331217762453,1), (60158819,20700401453,1), 
  (60435900,39282804331,1), (60724559,88714210778,1), (60790619,240804911078,1), (60952500,13325709706,1), (61074119,279688707953,0), (61178400,37653388081,1), 
  (61519500,168860897206,1), (61570019,166350463703,0), (62028900,270956169331,1), (62054100,182059168831,0), (62703900,302137271206,0), (62987519,1483164953,1), 
  (62993819,50252087078,0), (63446400,300507854956,1), (63787500,72429080956,0), (64127819,205787274578,0), (64411319,244671071453,1), (64688519,234785946203,0), 
  (64863900,330059540581,0), (64977059,312684880778,1), (65326619,144373094828,0), (65488500,179748360331,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 276969085318, [
  (153900,162939573568,0), (437400,198712666693,1), (651420,121240342918,1), (1272600,325772570818,1), (1417500,96548267818,1), (1571400,341805039193,1), 
  (1785420,264332715418,1), (2123219,5121872834,1), (2406719,202651560959,1), (2551500,239640640318,1), (2567999,80290300784,0), (2575919,255528587084,1), 
  (2690219,40894965959,0), (2705400,125611128568,0), (2851499,277819988909,0), (2859419,93771992084,1), (2891819,157408103084,0), (2919420,48138804793,1), 
  (3134999,116063393909,0), (3243719,169915107209,0), (3418499,313593082034,1), (3458819,193181196209,0), (3685500,23446729693,1), (3742319,31424601209,1), 
  (3770100,315847944568,1), (3969000,59219822818,0), (3993419,165318178334,1), (4025819,228954289334,0), (4094219,43931605334,0), (4336920,227004270418,1), 
  (4592819,264727382459,1), (5187600,135427127068,1), (5470920,10810359793,1), (5953500,309631474693,0), (6107400,195601962943,0), (6237000,345404567818,0), 
  (6321600,278519499568,0), (7371000,129210657193,0), (7509719,165323115959,1), (7738920,296995104793,1), (7739100,98098682068,1), (7793219,3566520959,0), 
  (8360100,142241049568,0), (8505000,272303029693,1), (8521499,276264637034,0), (8561819,155852751209,0), (8658900,158273517943,0), (8804999,114508042034,1), 
  (8872920,80801194168,1), (9088499,312037730159,0), (9096419,127989733334,1), (9128819,191625844334,0), (9197219,6603160334,1), (9210600,249560328943,1), 
  (9379919,325519421459,1), (9494100,285333422068,1), (9663419,163762826459,0), (9922500,91882212193,1), (10007100,24997143943,1), (10331219,78149346584,0), 
  (10546319,101415435584,0), (10628100,69139511443,1), (11056500,234974584693,0), (11141100,168089516443,0), (11181719,311452127834,1), (11907000,342293864068,0), 
  (12275100,311181888943,1), (12344400,264037445443,1), (12558420,186565121668,1), (12896100,355324256443,0), (13409100,94987978318,1), (13463219,2011169084,1), 
  (13692420,329657494168,1), (14030219,37784262209,0), (14313600,174903438943,1), (14458500,304965419068,0), (14474999,112952690159,1), (14515319,351827087459,1), 
  (14758499,310482378284,0), (14766419,126434381459,0), (14798819,190070492459,0), (14826420,113463583543,1), (15164219,109330448459,0), (15325499,346255471409,1), 
  (15333419,162207474584,1), (15365819,225843585584,0), (15649319,64086990584,1), (15717719,238350589709,0), (15900419,197980567709,1), (15932819,261616678709,1), 
  (16243920,292329049168,0), (16284719,274123682834,1), (16568219,112367087834,0), (17094600,200751905818,1), (17135219,148140180959,0), (17715600,244894273318,1), 
  (17860500,15669970318,1), (18014400,260926741693,1), (18228600,343844278318,0), (18849600,28700362693,1), (19133219,455817209,1), (19416719,197985505334,1), 
  (19431900,80505924193,0), (19645920,3033600418,0), (19646100,163423460818,0), (19700219,36228910334,0), (20468819,188515140584,0), (20752319,26758545584,0), 
  (20995499,344700119534,0), (21003419,160652122709,0), (21117719,305304784709,0), (21319319,62531638709,0), (21387719,236795237834,0), (21562499,21186929534,0), 
  (21630600,54548829568,1), (21671219,75038642834,1), (21699900,7404386068,1), (21914100,90321922693,0), (22453319,134077824959,0), (22521719,308341424084,1), 
  (22963500,300299363443,0), (23331420,108797527918,0), (23669100,277556662693,1), (23814000,48332359693,1), (24097500,84105452818,1), (24465420,251889900418,1), 
  (24803100,61362752068,1), (25316100,160312757068,1), (25370219,34673558459,0), (25599420,35695989793,0), (25599600,196085850193,1), (26220600,240228217693,0), 
  (26220719,267976339709,0), (26422319,25203193709,1), (26673419,159096770834,0), (26733600,339178222693,1), (26948999,181388172659,1), (26956919,356626458959,0), 
  (26989319,60976286834,0), (27057719,235239885959,1), (27232499,19631577659,0), (27341219,73483290959,1), (27354600,24034307068,1), (27515999,217161265784,0), 
  (27556319,96749379959,1), (27807419,230642957084,0), (27839819,294279068084,0), (27867600,122984312068,0), (27908219,109256384084,1), (28150920,357653827918,0), 
  (28406819,330052161209,1), (28488600,167126679568,1), (28787400,183159147943,0), (28917000,332961752818,0), (29284920,141459917293,1), (29622600,310219052068,0), 
  (30051000,116767842193,0), (30135600,49882773943,0), (30204900,2738330443,1), (30418920,284552289793,0), (31040100,129798234568,1), (31552920,68358379168,1), 
  (31890719,266420987834,1), (32174219,104664392834,1), (32335499,341589415784,1), (32343419,157541418959,0), (32618999,179832820784,1), (32626919,355071107084,0), 
  (32686920,211450751668,1), (32687100,12554328943,1), (32910419,193314512084,1), (32942819,256950623084,1), (33011219,71927939084,0), (33024719,337967174084,1), 
  (33185999,215605913909,1), (33193919,31557917084,0), (33308100,56696696443,1), (33469499,53849318909,1), (33509819,292723716209,1), (33537600,119873608318,1), 
  (33606900,72729164818,0), (33821100,155646701443,1), (33861719,305230720334,1), (34104420,31029934168,0), (34145219,143474125334,1), (34360319,166740214334,0), 
  (34995719,17490623459,1), (35576100,342881441443,0), (35721000,113657138443,1), (36004500,149430231568,1), (36089100,82545163318,0), (36158400,35400719818,0), 
  (36993600,162460623943,1), (36993719,229092542834,1), (37292400,178493092318,1), (37506600,261410628943,1), (37560719,264865635959,0), (38127600,305552996443,0), 
  (38127719,300638729084,1), (38272500,76328693443,0), (38288999,178277468909,1), (38296919,353515755209,1), (38411219,138882134084,1), (38426400,321585464818,1), 
  (38640420,244113141043,0), (38855999,214050562034,0), (38896319,93638676209,0), (39139499,52293967034,0), (39147419,227532253334,0), (39248219,106145680334,1), 
  (39406500,219421065943,0), (39422999,249823655159,0), (39463319,129411769334,0), (39531719,303675368459,0), (39560400,105391554193,0), (39690000,255194159068,1), 
  (39746819,326941457459,1), (39815219,141918773459,0), (40057920,63692323543,0), (40382219,177691866584,1), (40694400,248483926693,0), (40908600,331401463318,1), 
  (40949219,213464959709,1), (41958000,182092620943,1), (42042600,115207552693,1), (42663600,159349920193,1), (42947100,195123013318,0), (42947219,65780595959,0), 
  (43092000,325184993443,1), (43176600,258299925193,0), (43245900,211155481693,1), (43514219,101553689084,1), (44081100,338215385818,1), (44081219,137326782209,0), 
  (44250419,190203808334,0), (44364719,334856470334,0), (44566319,92083324334,0), (44594100,77879107693,0), (44809499,50738615159,0), (44931600,86248382068,0), 
  (45133319,127856417459,1), (45215100,122021475193,1), (45360000,252083455318,0), (45444600,185198387068,1), (45485219,140363421584,0), (45643500,287856548443,0), 
  (45728100,220971480193,1), (46052219,176136514709,0), (46267319,199402603709,1), (46335719,14379919709,0), (46349100,265113847693,0), (46777500,71662637818,0), 
  (46902719,50153012834,0), (47145420,239447085418,1), (47483100,48919937068,0), (47911500,214755010318,0), (48065400,100725498568,0), (48279420,23253174793,1), 
  (48900719,261754932209,1), (49184219,99998337209,1), (49199400,243817871068,0), (49413420,166345547293,0), (50034719,333301118459,0), (50179500,141653472193,0), 
  (50479499,49183263284,1), (50487419,224421549584,0), (50519819,288057660584,0), (50803319,126301065584,1), (50885100,118910771443,1), (51046499,84956356409,0), 
  (51054419,260194642709,1), (51313500,284745844693,1), (51329999,282486044534,0), (51337919,98438047709,0), (51370319,162074158709,1), (51398100,217860776443,0), 
  (51438719,336337757834,1), (51467400,170716332943,0), (51621419,295967735834,1), (51653819,317563709,1), (51722219,174581162834,1), (51964920,129017102293,1), 
  (52005719,12824567834,0), (52289219,210354255959,0), (52302600,297776237068,1), (53098920,272109474793,0), (53436600,81582326443,0), (53735400,97614794818,1), 
  (53949600,180532331443,0), (54232920,55915564168,1), (54854100,260447792068,1), (54999000,31223489068,0), (55083600,323624703943,1), (55137719,295972673459,0), 
  (55367100,111513943,0), (55988219,169989171584,1), (56133000,174315861568,0), (56149499,47627911409,1), (56271719,8232576584,0), (56286900,60286349818,0), 
  (56501100,143203886443,0), (56756819,322275401834,1), (56825219,137252717834,0), (57267000,317408234068,0), (57291419,294412383959,0), (57323819,358048494959,0), 
  (57574919,132655788959,1), (57607319,196291899959,0), (57635100,286296258943,0), (57959219,208798904084,1), (58174319,232064993084,1), (58769100,70102348318,1), 
  (59052420,304771864168,0), (59390100,114244715818,1), (59535000,244306695943,1), (59688900,130277184193,1), (59818500,280079789068,1), (60807719,294417321584,0), 
  (61037100,356287093318,0), (61106400,309142649818,0), (61320600,32773903318,1), (61658219,168433819709,1), (61941600,76916270818,1), (61941719,6677224709,1), 
  (62086500,206978250943,0), (62110919,59554250834,0), (62143319,123190361834,0), (62240400,92948739193,1), (62386499,81845652659,1), (62394419,257083938959,1), 
  (62677919,95327343959,1), (62710319,158963454959,1), (62778719,333227054084,1), (62953499,117618745784,1), (63062219,171470459084,0), (63220500,350070623443,0), 
  (63305100,283185555193,0), (63345719,9713864084,1), (63374400,236041111693,1), (63504000,26557433443,0), (63912719,45486957209,1), (64508400,19847201068,0), 
  (64638000,169649805943,1), (64763219,278789738459,1), (65343600,146907105193,0), (65488500,276969085318,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 39268649806, [
  (188039,128172088853,0), (584939,326323917728,0), (868439,5921431478,1), (1417500,68820335431,0), (1889039,2188586978,1), (2285939,200340415853,0), 
  (2324700,102104865556,0), (2835000,98372021056,0), (3175200,335407646806,1), (3306539,196607571353,0), (3986939,74356913978,0), (4252500,127923706681,1), 
  (4440539,352142758853,1), (4592700,5673049306,1), (5404439,268775898353,0), (5443200,238975830556,0), (5953500,235242986056,1), (6538439,65024802728,1), 
  (7371000,264794671681,1), (7559039,61291958228,1), (7842539,100175755103,0), (8278200,298079201806,1), (9656939,133460285228,0), (11056500,197914541056,1), 
  (12474000,227466226681,0), (12491939,163011970853,1), (12775439,201895767728,0), (13324500,101482724806,0), (14192939,37028468978,1), (14231700,134767254931,1), 
  (14742000,131034410431,1), (15213539,33295624478,1), (15610439,231447453353,1), (15932700,242086534306,1), (17311439,105463951478,0), (18332039,101731106978,0), 
  (18427500,64154279806,0), (19278000,297457061056,0), (19749539,296150091353,0), (20883539,92398995728,0), (21167039,131282792603,1), (21563939,329434621478,0), 
  (21886200,78774587431,0), (22301039,286817980103,1), (22453200,234309774931,1), (22584539,325701776978,1), (23814000,104593428556,1), (24002039,160834478228,0), 
  (24682439,38583820853,1), (25231500,134145114181,1), (25419539,355253462603,0), (25571700,11894456806,1), (26138700,167429644306,0), (26649000,163696799806,0), 
  (27120539,229269960728,0), (27517439,68135506478,1), (27800939,107019303353,0), (27839700,274748923681,0), (28254539,25518865103,0), (28406700,70997828056,1), 
  (29767500,300567764806,1), (29824200,100549513681,0), (30239039,297705443228,1), (30352439,97687192103,1), (30635939,136570988978,1), (30674700,333852294931,1), 
  (31373039,93954347603,1), (31525200,207868793056,0), (31656539,132838144478,0), (32092200,4117697431,0), (32602500,384852931,0), (33754439,205006471478,1), 
  (34360200,266972164306,1), (34870500,263239319806,1), (35171939,40139172728,1), (35210700,140988662431,0), (36192539,36406328228,0), (36305939,195674360228,1), 
  (37138500,166807503556,0), (37326539,191941515728,1), (37610039,230825312603,0), (38045700,200092033681,0), (38556000,196359189181,1), (38744039,27074216978,1), 
  (39027539,65958013853,0), (39424439,264109842728,0), (39746700,307411313056,1), (39973500,225910874806,1), (40313700,103660217431,0), (41731200,133211903056,1), 
  (42241500,129479058556,1), (42259439,293661528353,0), (42542939,332545325228,1), (43092000,3495556681,1), (43432200,240531182431,1), (43563539,328812480728,0), 
  (44509500,33047242306,1), (44697539,125061385103,0), (44981039,163945181978,1), (45927000,62598927931,1), (46267200,299634553681,0), (46398539,358364166353,1), 
  (46777500,295901709181,1), (47078939,236113508978,0), (47628000,169918207306,0), (47816039,193496867603,0), (48195000,325453394806,1), (48496439,71246210228,1), 
  (48535200,203202737431,1), (49045500,199469892931,1), (49517039,67513365728,1), (49913939,265665194603,1), (49952700,232754423056,0), (50934539,261932350103,0), 
  (51331439,100797895853,0), (51614939,139681692728,1), (52068539,58181254478,1), (52220700,136322606806,1), (52352039,97065051353,0), (53071200,10339104931,1), 
  (53581500,6606260431,1), (54148500,162141447931,1), (54166439,130349581478,1), (54488700,39890790556,1), (55470539,165500533853,0), (56416500,65709631681,0), 
  (56756700,302745257431,0), (56888039,633235103,0), (57284939,198785063978,1), (57568439,237668860853,0), (57834000,95261317306,0), (58022039,156168422603,1), 
  (58174200,332296943056,1), (58985939,72801562103,1), (59024700,206313441181,1), (59535000,202580596681,0), (59591700,2562345556,1), (60403439,267220546478,1), 
  (61859700,265416812431,0), (62710200,139433310556,1), (62841539,98620403228,0), (63238439,296772232103,0), (63560700,13449808681,1), (63787500,291235653556,1), 
  (64127700,168984996181,1), (65488500,39268649806,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 193924487143, [
  (17939,120141542984,1), (74639,231504737234,0), (226800,6971191768,1), (510300,42744284893,1), (1417500,13503669643,0), (3685500,299688414643,0), 
  (4837439,244569692984,1), (4894139,355932887234,0), (5120939,82813097984,1), (5177639,194176292234,1), (5329800,291600584893,0), (5744639,229949385359,1), 
  (5971439,316115879234,0), (6237000,262359969643,1), (6463800,75406674268,0), (6595139,103965883484,1), (7371000,46166059018,1), (7597800,218499046768,1), 
  (8731800,2305136143,1), (9639000,332350804018,1), (9865800,145397508643,0), (10149300,181170601768,0), (10790939,81257746109,0), (10847639,192620940359,0), 
  (11131139,30864345359,0), (11283300,324262974268,0), (11357939,117030839234,0), (11641439,314560527359,0), (11698139,66637438484,1), (11907000,259249265893,0), 
  (11924939,152803932359,0), (12133800,72295970518,1), (12265139,102410531609,1), (12417300,108069063643,1), (12491939,188577025484,0), (13324500,78828448393,1), 
  (14685300,34967525518,0), (15819300,178059898018,0), (16517639,191065588484,0), (16801139,29308993484,0), (17084639,226838681609,0), (17236800,356925363643,0), 
  (17368139,65082086609,1), (17935139,100855179734,0), (18218639,298384867859,1), (18445439,25265078609,0), (19278000,111490837768,0), (21546000,38389299643,0), 
  (22697939,113920135484,0), (22754639,225283329734,0), (22963500,217254765268,0), (23038139,63526734734,0), (23264939,149693228609,0), (23814000,324574044643,1), 
  (23831939,185466321734,1), (23888639,296829515984,0), (24040800,137620749268,1), (24097500,1060854643,0), (24324300,173393842393,0), (24398939,221239414859,0), 
  (24455639,332602609109,1), (28009800,279157769893,0), (28424639,223727977859,1), (28651439,309894471734,1), (28860300,27190766143,1), (28917000,249917154643,0), 
  (28934939,148137876734,1), (28991639,259501070984,1), (29143800,62963859268,0), (29767500,357236434018,1), (29785439,22154374859,0), (30125639,331047257234,1), 
  (30277800,206056231768,1), (30352439,57927467984,0), (30409139,169290662234,0), (33453000,103714078393,1), (33963300,311820159268,1), (34604939,146582524859,1), 
  (34661639,257945719109,1), (34813800,59853155518,0), (34870500,282579544018,1), (34888439,344112212984,0), (34945139,96189124109,0), (35171939,182355617984,0), 
  (35228639,293718812234,1), (35721000,30612540268,1), (35738939,218128711109,1), (35795639,329491905359,1), (36231300,238718621143,1), (36305939,253901804234,1), 
  (36362639,5978715359,0), (37365300,22524710518,1), (38272500,352570378393,0), (39406500,136376467768,0), (39633300,308709455518,1), (40615139,94633772234,0), 
  (40841939,180800266109,1), (41125439,19043671109,0), (41182139,130406865359,1), (41408939,216573359234,0), (41958000,99048022768,1), (42184800,271381010518,0), 
  (44452800,198279472393,0), (45360000,169038857143,1), (46285139,93078420359,1), (46568639,290608108484,0), (47004300,160951027393,1), (47078939,215018007359,0), 
  (47628000,95937319018,0), (48138300,304043399893,0), (48269639,38641104734,0), (49045500,274802784643,0), (50179500,58608874018,1), (51313500,201701246518,0), 
  (52731000,21280429018,1), (52805639,324825849734,0), (52957800,193613416768,1), (53032439,51706060484,1), (53599439,87479153609,1), (53808300,300932696143,1), 
  (53865000,164372801518,0), (54166439,123252246734,0), (54999000,307465174018,0), (56133000,91271263393,1), (57267000,234363635893,0), (58475639,323270497859,0), 
  (58627800,190502713018,1), (58759139,161513902859,0), (58911300,226275806143,1), (59535000,161262097768,0), (59552939,283453489859,0), (59761800,333595085518,0), 
  (59818500,197035190893,1), (60045300,10081895518,1), (60119939,319226582984,0), (60952500,340127563393,1), (61179300,153174268018,1), (63447300,80072729893,1), 
  (64638000,86605207768,0), (64655939,246125044859,1), (64712639,357488239109,1), (64864800,258938195518,1), (64939439,84368449859,1), (65222939,281898137984,1), 
  (65279639,33975049109,1), (65488500,193924487143,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 810294490349, [
  (16200,904575477149,1), (22680,95330340449,0), (45360,439063104824,1), (61560,533344091624,1), (68040,782795869199,0), (68159,252562825687,0), 
  (84240,877076855999,0), (90720,67831719299,1), (106920,162112706099,0), (113400,411564483674,0), (136080,755297248049,0), (136199,238813515112,1), 
  (152280,849578234849,0), (158760,40333098149,0), (174960,134614084949,0), (181440,384065862524,0), (197640,478346849324,0), (204120,727798626899,0), 
  (220320,822079613699,0), (226800,12834476999,1), (226919,926279043862,0), (249480,356567241374,1), (265680,450848228174,0), (272160,700300005749,0), 
  (294840,1044032770124,0), (294959,912529733287,1), (311040,79616842649,0), (317520,329068620224,0), (333720,423349607024,0), (340200,672801384599,0), 
  (356400,767082371399,0), (362880,1016534148974,0), (379080,52118221499,1), (385560,301569999074,1), (385679,541298347762,0), (408240,645302763449,1), 
  (424440,739583750249,1), (430920,989035527824,0), (447120,24619600349,0), (453719,527549037187,0), (469800,368352364724,1), (476280,617804142299,0), 
  (492480,712085129099,1), (498960,961536906674,0), (515160,1055817893474,0), (521640,246572756774,0), (537840,340853743574,0), (544320,590305521149,1), 
  (544439,156317651662,1), (560520,684586507949,0), (583200,1028319272324,1), (589680,219074135624,1), (605880,313355122424,0), (612360,562806899999,1), 
  (612479,142568341087,1), (628560,657087886799,0), (635040,906539664374,1), (651240,1000820651174,1), (657720,191575514474,1), (673920,285856501274,1), 
  (696600,629589265649,0), (703080,879041043224,1), (703199,830033869837,0), (719280,973322030024,1), (741960,258357880124,0), (748440,507809657699,1), 
  (771120,851542422074,1), (771239,816284559262,0), (787320,945823408874,1), (793800,136578272174,0), (810000,230859258974,0), (816480,480311036549,0), 
  (832680,574592023349,1), (839160,824043800924,1), (855360,918324787724,0), (861959,445053173737,0), (878040,203360637824,1), (900720,547093402199,0), 
  (907200,796545179774,0), (929880,81581029874,1), (929999,431303863162,0), (946080,175862016674,0), (952560,425313794249,0), (968760,519594781049,0), 
  (975240,769046558624,1), (991440,863327545424,1), (997920,54082408724,0), (1020600,397815173099,1), (1020719,60072477637,0), (1043280,741547937474,0), 
  (1059480,835828924274,0), (1082160,120864774374,0), (1088640,370316551949,1), (1088759,46323167062,0), (1104840,464597538749,1), (1111320,714049316324,0), 
  (1127520,808330303124,1), (1150200,93366153224,0), (1156680,342817930799,0), (1172880,437098917599,1), (1179360,686550695174,1), (1179479,733788695812,1), 
  (1202040,1030283459549,0), (1218240,65867532074,1), (1224720,315319309649,0), (1240920,409600296449,0), (1247400,659052074024,0), (1247519,720039385237,0), 
  (1263600,753333060824,1), (1270080,1002784838399,1), (1286280,38368910924,0), (1292760,287820688499,1), (1308960,382101675299,0), (1315440,631553452874,0), 
  (1331640,725834439674,1), (1338120,975286217249,1), (1338239,348807999712,1), (1354320,10870289774,0), (1360800,260322067349,0), (1377000,354603054149,0), 
  (1383480,604054831724,0), (1406160,947787596099,1), (1406279,335058689137,1), (1422360,1042068582899,1), (1428840,232823446199,1), (1445040,327104432999,0), 
  (1467720,670837197374,0), (1490400,1014569961749,1), (1496880,205324825049,0), (1496999,1022524217887,0), (1513080,299605811849,0), (1535760,643338576224,0), 
  (1542240,892790353799,0), (1564920,177826203899,1), (1565039,1008774907312,0), (1581120,272107190699,0), (1587600,521558968274,0), (1603800,615839955074,1), 
  (1610280,865291732649,1), (1626480,959572719449,1), (1632960,150327582749,1), (1649160,244608569549,1), (1655640,494060347124,1), (1655759,637543521787,1), 
  (1671840,588341333924,1), (1678320,837793111499,1), (1694520,932074098299,1), (1723680,466561725974,1), (1723799,623794211212,1), (1739880,560842712774,0), 
  (1746360,810294490349,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 379832704399, [
  (1030439,778732923812,1), (2041319,770120718287,1), (2051039,801129990812,1), (2143379,556788655112,0), (2187119,157400956787,0), (2316600,70895383399,0), 
  (3581939,834725591312,1), (4252500,566474929399,0), (4592819,826113385787,0), (4602539,857122658312,1), (5103119,837311919287,1), (5832000,943758855649,1), 
  (6804000,678460264399,0), (7154039,913115325812,0), (7290119,269386291787,1), (7419600,294866053399,0), (7654619,893304586787,1), (9015300,775514221399,0), 
  (9355500,790445599399,0), (9705539,969107993312,0), (9971100,406851388399,1), (10084500,52542231274,0), (10935000,89870676274,0), (11236439,1002703593812,0), 
  (11566800,887499556399,0), (12757500,939759379399,0), (13787939,1058696261312,0), (14808539,3234478937,0), (14944619,437364294287,1), (15074100,630822058399,0), 
  (16339439,36830079437,1), (16475519,470959894787,1), (17010000,48542755024,0), (17350319,28217873912,0), (17625600,742807393399,1), (17739000,388498236274,1), 
  (17860500,85871200024,1), (17860619,39416407412,1), (18589500,425826681274,0), (19901819,84210541412,0), (20003879,948737327612,0), (20047619,549349629287,0), 
  (20177100,854792728399,0), (21442439,148815414437,0), (22453319,140203208912,0), (22463039,171212481437,1), (22555379,1004729995112,0), (22599119,605342296787,1), 
  (22842000,612468906274,0), (22963500,309841870024,0), (22963619,151401742412,0), (24130019,638937897287,1), (24324300,369567382024,1), (24664500,384498760024,1), 
  (25004819,196195876412,0), (25014539,227205148937,1), (25150619,661334964287,0), (25280100,904549024,0), (25393500,724454241274,0), (25515000,421827205024,1), 
  (25515119,207394409912,0), (26545439,260800749437,1), (26681519,694930564787,1), (27216000,496484095024,0), (27658379,38856480737,1), (27702119,717327631787,0), 
  (27945000,836439576274,0), (28066500,533812540024,1), (29096939,316793416937,1), (29427300,593538052024,1), (29767500,608469430024,1), (30209879,94849148237,0), 
  (30253619,773320299287,0), (30383100,224875219024,0), (30618000,645797875024,1), (31347000,985753356274,1), (31978800,705523387024,1), (32669039,395183151437,1), 
  (32934600,336860554024,1), (33169619,375372412412,1), (34530300,817508722024,1), (35210819,420166546412,1), (35486100,448845889024,1), (35599500,94536731899,1), 
  (35721000,869768545024,0), (35721119,431365079912,0), (36450000,131865176899,0), (36751439,484771419437,0), (36887519,918901234787,0), (37908119,941298301787,0), 
  (38037600,560831224024,0), (38272500,981753880024,1), (39302939,540764086937,1), (39439019,974893902287,1), (40313819,532151881412,0), (40323539,563161153937,1), 
  (40415879,318819818237,1), (40459619,997290969287,0), (40589100,672816559024,1), (40702500,318507401899,1), (40824000,15880365649,0), (41553000,355835846899,1), 
  (41990519,1030886569787,1), (42184800,75605877649,1), (42865319,588144548912,1), (42875039,619153821437,0), (43011119,1053283636787,1), (43140600,784801894024,1), 
  (43254000,430492736899,1), (43375500,127865700649,0), (45518879,430805153237,1), (45562619,31417454912,1), (45927119,655335749912,1), (46957439,708742089437,0), 
  (48114119,87410122412,1), (48243600,1008772564024,0), (49207500,691791851899,0), (49839300,411561882649,0), (50179500,426493260649,1), (50795100,42899049649,1), 
  (52196519,176998390412,0), (53081039,843124491437,0), (53173379,598783155737,0), (53346600,154884384649,0), (53460000,878434076899,0), (53581500,575807040649,1), 
  (54611939,876720091937,0), (55632539,899117158937,0), (55724879,654775823237,0), (55768619,255388124912,1), (55898100,266869719649,0), (56011500,990419411899,1), 
  (56133000,687792375649,0), (57299519,288983725412,0), (58174319,924100553912,1), (58184039,955109826437,0), (58276379,710768490737,0), (58320119,311380792412,0), 
  (58563000,24545897524,1), (58684500,799777710649,0), (58684619,935299087412,1), (59714939,988705426937,1), (60725819,980093221412,1), (61001100,490840389649,0), 
  (61114500,136531232524,0), (62266439,1044698094437,1), (62596800,971488557649,0), (63379379,822753825737,1), (63552600,602825724649,0), (63787500,1023748380649,0), 
  (65148300,5615043274,0), (65828819,14219707037,0), (65974619,479358794912,0), (66104100,714811059649,0), (66217500,360501902524,1), (66339000,57874866274,1), 
  (67505519,512954395412,1), (68040000,132531756274,0), (68890619,81410908037,0), (69619500,509815682524,1), (69920939,134817247562,1), (70057019,568947062912,1), 
  (70941539,157214314562,1), (71033879,990731828237,0), (71442000,281845536274,1), (72171000,621801017524,1), (72472439,190809915062,1), (73493039,213206982062,1), 
  (73758600,1050767064649,0), (75694500,468487761274,1), (76034819,238190377037,1), (76044539,269199649562,1), (76136879,24858313862,0), (76180619,703329464912,0), 
  (76545119,249388910537,0), (77274000,845771687524,1), (78246000,580473096274,1), (78732119,759322132412,0), (80126939,358787917562,1), (80263019,792917732912,1), 
  (81526500,1032413912524,0), (82678439,414780585062,1), (83008800,789512388274,1), (83791379,192836316362,1), (84078000,66540398149,1), (84199619,417366913037,0), 
  (84928500,103868843149,1), (85366019,904903067912,0), (85560300,901497723274,0), (85900500,916429101274,1), (86516100,532834890274,0), (89067600,644820225274,0), 
  (89181000,290511068149,1), (89302500,1065742881274,0), (89302619,529352248037,0), (90332939,582758587562,1), (90469019,1016888402912,0), (91343819,574146382037,1), 
  (91353539,605155654562,0), (91489619,1039285469912,0), (91619100,756805560274,1), (92884439,638751255062,0), (93895319,630139049537,1), (93905039,661148322062,0), 
  (93997379,416806986362,1), (94041119,17419288037,0), (94170600,868790895274,0), (94284000,514481738149,0), (94405500,211854701899,1), (94405619,641337583037,1), 
  (95435939,694743922562,1), (95766300,271580213899,0), (96106500,286511591899,1), (96456539,717140989562,1), (96592619,73411955537,0), (96722100,980776230274,1), 
  (96835500,626467073149,1), (96957119,697330250537,1), (98123519,107007556037,0), (98998319,742124384537,1), (99008039,773133657062,0), (99144119,129404623037,0), 
  (99508500,435825371899,1), (99508619,753322918037,0), (100237500,775780853149,0), (100538939,806729257562,0), (101695619,185397290537,0), (102060000,547810706899,1), 
  (103761000,622467596899,0), (104376600,238873385899,0), (104611619,865308253037,0), (105340500,999751523149,0), (106652819,910102387037,0), (106754879,696770323862,0), 
  (107041500,1074408413149,0), (107163000,771781376899,0), (108193439,974707260062,0), (108329519,330978226037,0), (109204319,966095054537,1), (109214039,997104327062,0), 
  (109479600,462844055899,1), (109714500,883766711899,0), (110443500,145863343774,1), (110744939,1030699927562,1), (111755819,1022087722037,1), (112031100,574829390899,1), 
  (112266000,995752046899,0), (112266119,1033286255537,1), (113967000,1070408936899,1), (114307319,221540162,1), (114317039,31230812687,0), (114582600,686814725899,0), 
  (114817500,29878532524,0), (115984019,498956228537,0), (116178300,89604044524,0), (116518500,104535422524,1), (116960879,920740993862,1), (117134100,798800060899,0), 
  (117247500,444490903774,1), (117369000,141863867524,1), (118098000,481819348774,0), (118399439,120819080687,0), (118729800,201589379524,0), (119070000,216520757524,1), 
  (119410319,112206875162,0), (119512379,976733661362,1), (119920619,123405408662,0), (120649500,593804683774,0), (120950939,176811748187,0), (121087019,610941563537,0), 
  (121281300,313574714524,0), (121621500,328506092524,0), (122107619,633338630537,1), (122237100,1022770730899,1), (123502439,232804415687,1), (124173000,440491427524,0), 
  (124513319,224192210162,1), (124523039,255201482687,0), (124788600,56897216524,1), (124902000,780446908774,1), (125023500,477819872524,0), (126053939,288797083187,1), 
  (127064819,280184877662,0), (127074539,311194150187,0), (127166879,66852814487,1), (127210619,745323965537,0), (127340100,168882551524,0), (127453500,892432243774,0), 
  (128304000,929760688774,1), (129276000,664462097524,1), (129616319,336177545162,1), (130126500,701790542524,1), (131156939,400782418187,0), (131487300,761516054524,0), 
  (131827500,776447432524,1), (132167819,392170212662,0), (132177539,423179485187,1), (132313619,857309300537,0), (134729039,479172152687,0), (134821379,234830816987,1), 
  (134994600,504838556524,1), (135108000,150529399399,1), (135229500,925761212524,0), (135229619,459361413662,1), (135958500,187857844399,0), (136590300,985486724524,1), 
  (136930500,1000418102524,0), (137270819,504155547662,0), (137372879,290823484487,0), (137546100,616823891524,0), (137659500,262514734399,0), (137781000,1037746547524,1), 
  (138510000,299843179399,0), (139141800,19613210149,1), (139482000,34544588149,0), (139832039,591157487687,0), (139968119,1025287303037,0), (140097600,728809226524,0), 
  (141061500,411828514399,0), (141499019,1058882903537,1), (141693300,131598545149,1), (142033500,146529923149,0), (142373819,616140882662,1), (142649100,840794561524,0), 
  (142762500,486485404399,1), (142884000,183858368149,1), (142884119,627339416162,1), (143613000,523813849399,1), (143914439,680745755687,0), (144050519,37016721662,0), 
  (144925319,672133550162,1), (144935039,703142822687,0), (145200600,952779896524,1), (145314000,598470739399,0), (145435500,295843703149,1), (146602019,93009389162,1), 
  (147136500,370500593149,0), (147476819,728126217662,0), (147486539,759135490187,1), (147622619,115406456162,0), (147865500,710456074399,0), (147987119,739324751162,1), 
  (148716000,747784519399,0), (149017439,792731090687,0), (149153519,149002056662,0), (149347800,467554550149,1), (150028319,784118885162,1), (150038039,815128157687,0), 
  (150174119,171399123662,1), (150417000,822441409399,0), (151705019,204994724162,0), (151899300,579539885149,1), (152239500,594471263149,0), (152579819,840111552662,1), 
  (152589539,871120825187,1), (152681879,626779489487,1), (152968500,934426744399,1), (153090119,851310086162,0), (155131319,896104220162,1), (155233379,682772156987,0), 
  (155277119,283384458662,1), (155406600,322862387149,1), (155520000,1046412079399,0), (156671939,960709093187,0), (157002300,803510555149,1), (157342500,818441933149,1), 
  (157828619,339377126162,1), (157958100,434847722149,0), (158193119,963295421162,0), (158922000,117867010024,1), (159359519,372972726662,0), (159553800,915495890149,0), 
  (160336379,794757491987,0), (160509600,546833057149,0), (160744500,967755713149,0), (160744619,1019288088662,0), (161473500,229852345024,0), (161911019,428965394162,0), 
  (162785819,1064082222662,1), (162887879,850750159487,1), (163061100,658818392149,0), (163296000,1882198774,1), (164462519,484958061662,0), (164997000,76539088774,0), 
  (165347039,73225313312,0), (165439379,906742826987,1), (165726000,416494570024,1), (165847500,113867533774,1), (165847619,53414574287,0), (166576500,453823015024,1), 
  (167014019,540950729162,1), (167208300,173593045774,1), (168034619,563347796162,1), (168164100,882789062149,1), (168399119,109407241787,0), (169759800,285578380774,0), 
  (170440319,154201375787,0), (170586119,619340463662,0), (170715600,994774397149,1), (170829000,640465240024,0), (170950500,337838203774,1), (170950619,165399909287,0), 
  (171980939,218806248812,1), (172651500,412495093774,0), (173380500,752450575024,1), (173502000,449823538774,0), (173502119,221392576787,1), (175203000,524480428774,1), 
  (175818600,140886217774,1), (176782500,901764355024,1), (177414300,621534385774,0), (177754500,636465763774,0), (178094819,322179378287,1), (178104539,353188650812,0), 
  (178370100,252871552774,1), (178605119,333377911787,0), (179635439,386784251312,1), (180748379,164839982612,0), (180792119,843311133662,1), (180921600,364856887774,1), 
  (181035000,10547730649,0), (181885500,47876175649,0), (182186939,442776918812,0), (182323019,876906734162,1), (182857500,860436433774,0), (183197819,434164713287,0), 
  (184874519,932899401662,0), (186024600,588827557774,0), (186259500,1009750213774,1), (187426019,988892069162,0), (187620300,1069475725774,0), (188300819,546150048287,0), 
  (188310539,577159320812,0), (188402879,332817985112,0), (188446619,1011289136162,1), (188576100,700812892774,1), (188811000,43876699399,0), (188811119,557348581787,0), 
  (189540000,383832180649,0), (189841439,610754921312,1), (190852319,602142715787,1), (190954379,388810652612,1), (191127600,812798227774,0), (191362619,613341249287,1), 
  (192091500,495817515649,0), (192723300,215587546399,1), (195274800,327572881399,0), (195955319,714128050787,0), (195965039,745137323312,0), (196057379,500795987612,0), 
  (196344000,682459740649,1), (196465500,379832704399,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 510689610901, [
  (1904159,598631736938,1), (2478719,959203777613,0), (3190320,2264670289351,1), (6496859,1757679954188,0), (6747300,1760570377651,1), (6762420,834057634726,1), 
  (7007159,1886463089438,1), (7144319,2136649585613,0), (8493660,3073162932001,0), (10149300,244102299526,0), (12247319,190904389988,1), (15252419,949293964238,0), 
  (17213159,1228549246313,1), (17860500,3058355982151,1), (20112419,2175800014238,0), (21050820,1578760112476,0), (21805859,2387597463563,1), (22453319,2766567094988,1), 
  (24585239,2657879105963,1), (25215419,230054818613,1), (26354160,2387252755126,1), (26908859,441852267938,0), (27419159,570635403188,0), (28009800,2791768670776,0), 
  (35721000,2372445805276,0), (38911320,892849935601,0), (40313819,806823732488,1), (42468300,388750023901,1), (42483420,2695813829101,1), (45870300,2105858493901,1), 
  (50382659,3132299941313,0), (50519819,148909889363,0), (50957219,259295433863,1), (53281919,845974161113,1), (53524919,907299463613,0), (53581500,1686535628401,0), 
  (55485659,1186554745688,0), (55622819,1436741241863,0), (56771820,206939758726,1), (58174200,771055514776,0), (58627919,2195130816113,0), (60343920,2009903652226,0), 
  (60588659,2474386098188,1), (60725819,2724572594363,1), (62075160,1015432401376,0), (63730800,1419948317026,0), (63730919,249385620488,0), (65691659,528640902563,1), 
  (70284359,1687689119813,1), (70794659,1816472255063,1), (73936919,2825048325488,1), (74632320,2754606129976,0), (75387359,2975520472313,0), (76034819,120913555613,1), 
  (78166739,12225566588,0), (78189300,2250506218276,1), (78204420,1323993475351,0), (79935660,329522224501,0), (80490359,1029775276688,0), (81000659,1158558411938,0), 
  (81591300,734038140151,1), (83269739,1300056919088,1), (84126719,2163046128863,1), (88372739,2587888271588,0), (89002919,160063984238,0), (89229719,217300933238,1), 
  (89302500,314715274651,1), (92492820,2068695953101,0), (93895200,2632811709151,0), (94332719,1505132285738,0), (96049800,1564596041401,1), (96064920,638083298476,1), 
  (97796160,2877188595751,1), (99435719,2792963638238,0), (99451800,48127963276,1), (103964159,486646401938,0), (104538719,847218442613,1), (106863419,1433897169863,0), 
  (107163000,2862381645901,1), (110353320,1382785776226,0), (113910300,878685864526,1), (113925420,3185749669726,1), (115656660,2191278418876,1), (117069419,775983326738,1), 
  (117312300,2595794334526,0), (118762859,987780776063,0), (122172419,2063814679238,0), (122415419,2125139981738,1), (123865859,2275612128563,1), (125023500,2176471469026,0), 
  (127275419,118069483613,1), (127518419,179394786113,0), (129616319,708836564363,1), (131785920,2499839492851,0), (132378419,1405900836113,1), (133517160,1505368242001,1), 
  (134582159,1746481420688,1), (137708219,2750969137613,1), (141954239,3175811280338,1), (142811219,805223941988,0), (144277859,959784442313,1), (146074320,10965422476,0), 
  (147057239,1230066084713,0), (149631300,2740442058901,0), (149646420,1813929315976,0), (152160239,2517897437213,1), (152442659,3020314606313,1), (152579819,36924554363,1), 
  (153017219,147310098863,1), (153033300,1223973980776,0), (155584919,795314128613,1), (157545659,1074569410688,0), (157682819,1324755906863,0), (160444919,2021820178613,1), 
  (160744500,804651115276,1), (162648659,2362400763188,1), (163223219,2722972803863,0), (163934820,2558631793726,0), (165337200,3122747549776,0), (165790919,137400285488,0), 
  (167491800,2054531882026,1), (167506920,1128019139101,0), (169238160,133547888251,1), (170650919,1363906335488,0), (170893800,538063803901,0), (172344359,1575703784813,0), 
  (175996919,2713062990488,1), (177447359,2863535137313,0), (178605000,118740938401,0), (181795320,1872721616851,0), (183060659,1046573076938,1), (183197819,1296759573113,1), 
  (185367420,442108962226,0), (185959919,1993823844863,0), (187098660,2681214259501,0), (187653359,2205621294188,0), (188754300,3085730175151,1), (195535739,530157740963,1), 
  (196392719,1393146950738,0), (196465500,2666407309651,0), (197859359,1547707451063,0), (199655820,1186811439976,1), (200638739,1817989093463,0), (201058200,1750927196026,0), 
  (201058319,2570592758738,1), (201495719,2680978303238,1), (203227920,2989775333476,0), (204959160,1995304082626,0), (205741739,3105820445963,1), (206598719,735233107613,1), 
  (206614800,2399819998276,1), (209166419,1383237137363,1), (211264319,1912678915613,1), (211701719,2023064460113,1), (214269419,2671068489863,0), (214326000,1980497132776,0), 
  (216230159,2950323771938,1), (216367319,3200510268113,1), (216804719,77319264488,1), (217516320,500901263101,1), (218918700,1065017019151,0), (219129419,663997991738,1), 
  (219372419,725323294238,0), (221073300,3230377899526,0), (221088420,2303865156601,0), (224232419,1951829344238,1), (224475300,1713909821401,0), (224475419,2013154646738,0), 
  (226436159,2292409928813,0), (226573319,2542596424988,0), (229578419,67409451113,1), (231028859,217881597938,1), (232186500,1294586955901,0), (234438419,1293915501113,1), 
  (236779200,379106842276,0), (238933800,2544467722651,1), (238948920,1617954979726,1), (240680160,623483728876,0), (241234859,2793544302938,0), (242335800,1027999644526,1), 
  (244014239,3063825945338,1), (244887419,697326960488,1), (249117239,1118080749713,0), (251440859,2135630459813,1), (253237320,2362657457476,1), (254220239,2405912102213,0), 
  (254639700,2926773213526,0), (255077219,35324763863,0), (256794300,1858557545776,1), (256809420,932044802851,1), (260196300,342089467651,0), (262747919,1971160146113,1), 
  (264708659,2250415428188,0), (267907500,3156343150276,1), (269948819,554856728738,0), (271097820,1676747280601,1), (272500200,2240863036651,0), (272710919,1251921000488,1), 
  (274404359,1463718449813,0), (274654800,1172647368901,0), (274669920,246134625976,1), (275051819,1842688081238,1), (277813919,2539752352988,0), (278056800,2889755838901,1), 
  (280154819,3130519433738,1), (283159919,655332459863,0), (285768000,2470432973401,1), (288958320,990837103726,1), (290223659,2222419094438,0), (290360700,1554952859776,0), 
  (290360819,2472605590613,1), (292492739,2363917601588,0), (292530420,2793800997226,1), (294261660,1799329746376,1), (294816359,147890763563,0), (295326659,276673898813,0), 
  (295917300,2203845662026,1), (303328919,2511756019238,1), (303555719,2568992968238,0), (305022359,2723553468563,0), (306818820,304926926851,0), (308221200,869042682901,1), 
  (308221319,512862228113,0), (310375800,3034403563276,1), (310390920,2107890820351,1), (312122160,1113419569501,0), (312904739,1048089915338,1), (313324319,1800693580613,1), 
  (313761719,1911079125113,1), (316329419,2559083154863,1), (318290159,2838338436938,1), (321189419,552012656738,1), (321489000,1098612619651,1), (323393159,892593241313,0), 
  (323530319,1142779737488,1), (324679320,2852593298101,1), (326081700,183132506026,1), (326292419,1839844009238,1), (328236300,2348493386401,0), (328251420,1421980643476,1), 
  (328633319,2430611089988,0), (329982660,427509392626,1), (331395419,3127675361738,0), (333088859,105896262938,0), (333736319,484865894363,1), (336498419,1181930166113,0), 
  (343942200,2730798877276,0), (343942319,3060528599363,0), (346096800,1662583209526,0), (346111920,736070466601,1), (346704419,524016322988,1), (347843160,2975175763876,0), 
  (348397859,735813772313,0), (349498800,146115131401,0), (351177239,1006095414713,0), (352034219,1869084624488,0), (352050419,1873172977988,0), (356280239,2293926767213,1), 
  (356910419,3099679027988,1), (357210000,2960368814026,1), (358603859,77899929188,0), (360400320,1480772944351,1), (361383239,348181571588,1), (361802700,2044888700401,1), 
  (361802819,1100785236863,0), (363972420,50160289726,1), (365703660,2289265587001,0), (366768659,2138430093188,0), (366905819,2388616589363,1), (367343219,2499002133863,0), 
  (367359300,2693781502651,1), (371871659,192684897563,1), (375013919,1201260967988,0), (375070500,2274458637151,1), (376974659,1480516250063,0), (378260820,794862767476,0), 
  (379663200,1358978523526,0), (381567359,2639564467313,0), (381817800,290762855776,1), (381832920,2597826660976,0), (382214819,3018534098738,0), (383564160,1603355410126,0), 
  (385219800,2007871325776,1), (386670359,693819271688,1), (387180659,822602406938,0), (390079919,1769853174863,1), (390322919,1831178477363,0), (391773359,1981650624188,0), 
  (392283659,2110433759438,1), (395182919,3057684527363,0), (395425919,3119009829863,1), (396121320,108952590601,0), (396876359,35905428563,1), (397523700,673068346651,0), 
  (397523819,414875059988,0), (399678300,2838429227026,1), (399693420,1911916484101,1), (401424660,917445233251,0), (401979359,1323736781063,1), (404758739,1594018423463,1), 
  (410718719,511262437613,0), (410791500,902638283401,0), (412185359,665822937938,0), (415384200,3220734717901,0), (417538800,2152519050151,0), (420487319,2976539598113,0), 
  (420940800,636050972026,0), (425590319,1030794402488,0), (428595419,1789183976738,0), (428652000,216728106526,1), (430556159,2068439258813,0), (431842320,1970708784976,0), 
  (433244700,2534824541026,0), (433698419,3077015329238,0), (435148859,3227487476063,0), (435399300,1466608873276,1), (435414420,540096130351,0), (438801300,3183717343276,1), 
  (438801419,1131270133613,1), (443661419,2357776183613,1), (443904419,2419101486113,0), (445354859,2569573632938,1), (448764419,412030987988,1), (449702820,1284798608101,0), 
  (450968159,752611572563,1), (451105200,1848914364151,0), (453237239,894110079713,1), (453259800,780698696401,0), (455006160,2093291250751,1), (455560859,1911659789813,1), 
  (456661800,2497807166401,1), (458340239,2181941432213,1), (464073419,1041948497363,1), (464373000,2078484300901,1), (467563320,598888431226,1), (468546239,1524027589088,1), 
  (468965700,1163004187276,1), (469403219,2387016798863,1), (471135420,2401852324726,1), (473649239,2811858941588,1), (473931659,80699562563,1), (474522300,1811896989526,0), 
  (477073919,1089275632988,1), (479171819,1618717411238,1), (481933919,2315781682988,1), (482176919,2377106985488,0), (484137659,2656362267563,1), (484712219,3016934308238,0), 
  (487036919,370036487363,0), (488980800,2642454890776,0), (488995920,1715942147851,1), (489240659,710617071938,0), (489377819,960803568113,1), (492139919,1657867839863,0), 
  (492382800,1125986812651,0), (494480819,2248634920613,0), (498936359,3157496641688,0), (499446659,52703228813,0), (500094000,706663947151,0), (502345919,999953996738,1), 
  (502588919,1061279299238,1), (504686700,3024760381651,0), (506818739,1482033088463,0), (508587660,35560720126,1), (510243300,440076635776,0), (512778719,399277102613,0), 
  (512794919,403365456113,0), (517654919,1629871506113,0), (517881719,1687108455113,1), (517954500,20753770276,1), (521144820,1774734448726,1), (522127739,2111950597838,1), 
  (522547200,2338850204776,0), (522547319,2864554263113,0), (522984719,2974939807613,0), (524716920,344121794101,0), (526448160,2583227091376,0), (527650319,918809067488,1), 
  (532616159,1956453923813,1), (532753319,2206640419988,0), (535515419,2903704691738,1), (535815000,2568420141526,0), (537719159,10708728188,1), (538293719,371280768863,0), 
  (539005320,1088824271851,1), (540407700,1652940027901,0), (542311859,1169756945438,0), (542562300,584724360151,0), (542577420,2891788165351,1), (542959319,1548726576863,0), 
  (544308660,1897316914501,1), (545964300,2301832830151,0), (545964419,2307116151113,1), (547414859,2457588297938,1), (548062319,2836557929363,0), (550824419,300045652988,1), 
  (551067419,361370955488,0), (553675500,1882509964651,1), (555927419,1587877005488,1), (556865820,402914094976,0), (558268200,967029851026,1), (560400239,2069956097213,1), 
  (560422800,3132390731401,1), (561030419,2875708357988,1), (563234159,3216288942563,0), (563824800,1615922653276,1), (565503239,124210901588,1), (566360219,987200111363,0), 
  (570606239,1412042254088,1), (571236419,2217794514863,0), (571536000,1196599787776,0), (572929859,2429591964188,0), (574726320,2950580466226,0), (575709239,2699873606588,0), 
  (578298420,1519967811601,1), (580029660,525496560751,0), (580812239,754128410963,0), (581685300,930012476401,1), (586197659,2544376932563,1), (586334819,2794563428738,1), 
  (589339919,319376454863,0), (589396500,510689610901,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 1230409012849, [
  (1077300,3228102961099,1), (2790720,708133703524,1), (3628919,2898242148887,0), (4592819,1636229637512,0), (5586959,1120827502187,1), (6873120,1811189253274,1), 
  (9673139,957287437037,1), (11526300,1816954424224,0), (11976120,1573220416399,1), (12133919,1083146510762,1), (12731159,1277606971187,0), (12996720,232196029774,1), 
  (20412000,278533665349,0), (21489419,56614273262,0), (21732300,1341016750474,1), (22453319,2028178310012,1), (23447459,1512776174687,0), (24040800,540454921099,0), 
  (26751060,2332655779624,1), (26835300,1103047913599,0), (27533639,1349236109537,1), (29994419,1475095183262,0), (30591659,1669555643687,1), (30618000,3036172539724,0), 
  (31854060,2094686942749,1), (31938300,865079076724,1), (33752700,996039704599,1), (34190219,3209623594262,0), (35721000,2798203702849,1), (35960220,778124537899,0), 
  (36957060,1856718105874,0), (38855700,758070867724,1), (40313819,2420126982512,0), (41307959,1904724847187,0), (43958700,520102030849,0), (45394139,1741184782037,1), 
  (46166220,302186864149,1), (49555800,2584187284849,0), (52050719,367995718637,1), (54658800,2346218447974,1), (56372220,3059825738524,0), (58174319,2812075655012,0), 
  (59168459,2296673519687,1), (59761800,2108249611099,0), (60454620,929304740149,0), (63254639,2133133454537,1), (63787500,3106163374099,0), (66312659,2453452988687,0), 
  (68890500,2868194537224,0), (69911219,759944391137,0), (70210800,697101074224,1), (72025200,828061702099,0), (75070919,1232460290762,1), (76034819,3204024327512,1), 
  (77028959,2688622192187,0), (79096500,2392256863474,0), (80416800,221163400474,1), (84173159,2845401661187,1), (84199500,2154288026599,0), (85519800,3216771111724,1), 
  (87334200,114155191474,0), (89541720,3129816572899,0), (92437200,3109762902724,1), (92931300,2178240445474,1), (92931419,1624408963262,0), (93624120,999295574524,0), 
  (93895319,362396451887,1), (98727120,761326737649,1), (98975639,2917030799537,0), (100744560,498895918999,1), (101436419,3042889873262,1), (105632219,1543841736137,1), 
  (108240300,1464333934849,1), (108933120,285389063899,1), (110791919,2016357635762,1), (111755819,754345124387,0), (112749959,238942989062,0), (113343300,1226365097974,1), 
  (114036120,47420227024,1), (116836139,75402923912,0), (117369000,2224278860974,1), (118689300,53185397974,1), (119139120,3043027938274,0), (119894159,395722458062,0), 
  (122472000,1986310024099,1), (123492719,1935790408637,0), (124242120,2805059101399,0), (125606700,3179753737099,0), (127575000,1748341187224,0), (128652419,2408306308262,0), 
  (129616319,1146293796887,1), (130610459,630891661562,1), (130709700,2941784900224,0), (131203800,2010262442974,1), (133914060,568886753374,0), (137157419,593210670137,1), 
  (137754659,787671130562,1), (137781000,1272403513474,1), (139101300,2334886598599,0), (142102620,355379898274,0), (142884000,1034434676599,1), (144120060,92949079624,0), 
  (146512919,2800254980762,0), (147476819,1538242469387,1), (148470959,1022840334062,0), (151615800,1058387095474,1), (152557139,859300268912,1), (155017919,985159342637,0), 
  (159213719,2719687753637,1), (160744500,1818332021599,0), (161821800,582449421724,1), (163535220,1296056712274,0), (164373419,3192203653262,1), (166331459,1414789006562,0), 
  (167167800,2642846269849,0), (170417639,1251248941412,0), (172720620,2161143425149,0), (173475659,1571568475562,1), (177074219,3111636426137,1), (177823620,1923174588274,0), 
  (181156500,866456674099,0), (182233919,350575777637,1), (182476800,1928939759224,0), (183197819,2322139814387,0), (184191959,1806737679062,1), (187495560,2920578788374,1), 
  (187579800,1690970922349,0), (188278139,1643197613912,1), (190738919,1769056687637,0), (191336159,1963517148062,1), (191362500,390519000349,0), (192598560,2682609951499,0), 
  (194497200,1583962713349,1), (194934719,270008550512,1), (194991300,652440256099,1), (196704720,1366047546649,0), (200094300,414471419224,0), (200094419,742524450137,0), 
  (200787120,2469103096399,1), (201058319,2714088486887,1), (202052459,2198686351562,1), (202804560,2206672277749,0), (206138639,2035146286412,1), (206910720,890109872899,0), 
  (208599419,2161005360137,1), (210300300,3172110293599,0), (210993120,1993165422649,1), (212013720,652141036024,0), (212795219,661957223012,1), (214326000,936447508474,0), 
  (217116720,414172199149,1), (217954919,1134473122637,0), (219912959,2590635024062,1), (220506300,2696172619849,0), (220749300,1760961756724,0), (221199120,1517227748899,1), 
  (223999139,2427094958912,0), (225852300,1522992919849,1), (226302120,1279258912024,1), (226459919,2552954032637,0), (227057159,2747414493062,1), (227322720,3171811073524,1), 
  (230655719,1053905895512,1), (230955300,1285024082974,1), (232769700,1415984710849,0), (235815419,1526421795137,1), (236058300,1047055246099,1), (236779319,264409283762,1), 
  (237773459,2982583696562,0), (237872700,1178015873974,0), (239841000,2980179872224,0), (241859639,2819043631412,0), (242975700,940047037099,1), (244320419,2944902705137,0), 
  (244917659,3139363165562,0), (246180060,1800725438374,1), (250047000,2504242198474,0), (253181700,464109363349,1), (254639819,656357956262,1), (256386060,1324787764624,0), 
  (259720139,3210992303912,1), (261489060,1086818927749,1), (262180919,103274829512,1), (262778159,297735289937,0), (263881800,2290225780474,1), (264124800,1355014917349,0), 
  (265595220,3003833071024,0), (266376719,1837803240512,1), (268984800,2052256943599,0), (269677620,873312072649,1), (270698220,2765864234149,1), (271536419,2310319140137,1), 
  (273494459,532904493437,0), (274330800,879077243599,1), (275801220,2527895397274,1), (278113500,2812201869724,1), (279433800,641108406724,0), (279883620,397374398899,0), 
  (280041419,495223502012,1), (280638659,689683962437,0), (283216500,2574233032849,0), (284237219,2229751913012,1), (286351200,534100197724,0), (289396919,2702267812637,1), 
  (289639800,165170732974,1), (290360819,1440255301262,1), (291354959,924853165937,1), (293422500,2098295359099,0), (296557200,58162523974,0), (298499159,1081632634937,0), 
  (302097719,2621700585512,1), (302154300,2122247777974,1), (302847120,943302907024,0), (304864560,680872088374,0), (306763200,2815801398349,0), (307257300,1884278941099,0), 
  (307257419,3094216485137,1), (308221319,1832203973762,1), (309215459,1316801838437,0), (313301639,1153261773287,0), (314073720,2359917394774,0), (315762419,1279120847012,0), 
  (316359659,1473581307437,1), (317463300,1408341267349,1), (317706300,473130404224,1), (318156120,229396396399,0), (321489000,2406255030349,0), (326081819,2224152646262,1), 
  (327075959,1708750510937,1), (327669300,932403593599,0), (327912300,3230769278599,0), (328362120,2987035270774,0), (329382720,1646010884149,0), (331695000,1930317356599,1), 
  (333015300,2992800441724,0), (333465120,2749066433899,0), (333622919,1671069519512,1), (334220159,1865529979937,0), (334485720,1408042047274,0), (336798000,1692348519724,1), 
  (337818719,172021382387,1), (341901000,1454379682849,1), (342978419,644537282012,1), (343221300,2516862767974,1), (343942319,2616101318762,0), (344936459,2100699183437,0), 
  (349022639,1937159118287,1), (351483419,2063018192012,1), (352080659,2257478652437,1), (352107000,978442009099,1), (355679219,563970054887,0), (355735800,1240363264849,0), 
  (356428620,61418393899,0), (357449220,1953970555399,1), (358446060,3032564123374,0), (360838800,1002394427974,1), (360838919,1036485954512,1), (362796959,2492647855937,0), 
  (363549060,2794595286499,1), (365447700,1695948048349,1), (365941800,764425591099,1), (366634620,2819057268274,0), (366883139,2329107790787,1), (367655220,1478032881649,0), 
  (368652060,2556626449624,1), (369343919,2454966864512,1), (369941159,2649427324937,0), (371287800,2824822439224,1), (375070500,1524370517224,0), (376840620,2343119594524,1), 
  (377861220,1002095207899,0), (378699419,1428434627012,0), (379663319,166422115637,1), (380657459,2884596528437,0), (381943620,2105150757649,1), (382964220,764126371024,0), 
  (384743639,2721056463287,0), (386596800,2110915928599,1), (387046620,1867181920774,1), (387801659,3041375997437,1), (388067220,526157534149,1), (390379500,810464006599,1), 
  (396559919,1820383299512,1), (397523819,558370788137,0), (398517959,42968652812,0), (398617200,1765938882724,1), (399111300,834416425474,1), (400585500,334526332849,1), 
  (401821560,2626617283999,0), (403720200,1527970045849,1), (406924560,2388648447124,0), (407008800,1159040581099,0), (408823200,1290001208974,1), (409260719,1739816072387,0), 
  (412027560,2150679610249,0), (414420300,120509914849,1), (414420419,2212331972012,0), (415384319,950319460637,0), (416378459,434917325312,1), (419523300,3116117626099,0), 
  (420216120,1937172755149,1), (421236720,596148368524,1), (422233560,1674741936499,1), (422925419,397236333887,0), (423522659,591696794312,1), (424869300,1942937926099,1), 
  (425319120,1699203918274,1), (426339720,358179531649,1), (431442720,120210694774,1), (432280919,2604280644512,1), (433244819,1342268133137,1), (435075300,1467000252349,1), 
  (435525120,1223266244524,0), (436545720,3115818406024,0), (438325139,663325932662,1), (440785919,789185006387,1), (441383159,983645466812,0), (444981719,2523713417387,1), 
  (445281300,991062578599,1), (450384300,753093741724,1), (451105319,1734216805637,0), (452099459,1218814670312,0), (454167000,2686218367849,0), (455487300,515124904849,1), 
  (456185639,1055274605162,0), (457301700,646085532724,0), (458646419,1181133678887,0), (459243659,1375594139312,1), (460506060,1506763933999,1), (462842219,2915662089887,1), 
  (463591620,1531225915774,1), (464373000,2210280694099,0), (464612220,190201529149,1), (465609060,1268795097124,1), (468001800,2472201949849,1), (468001919,154601441387,1), 
  (468694620,1293257078899,0), (470712060,1030826260249,0), (472610700,3165755570224,0), (473104800,2234233112974,0), (474046139,1447223277662,0), (474818220,2947840403524,1), 
  (475815060,792857423374,0), (476506919,1573082351387,0), (477104159,1767542811812,0), (482233500,2994178039099,1), (485862419,546550113887,1), (487820459,2002712015312,1), 
  (488413800,1520326602349,0), (489106620,341381731399,0), (490127220,2233933892899,0), (492439500,2518240365349,0), (494367419,1965031023887,0), (494964659,2159491484312,0), 
  (495230220,1995965056024,0), (497542500,2280271528474,1), (498862800,109178065474,1), (499312620,3099020605774,0), (500677200,240138693349,0), (503722919,938498786387,0), 
  (505680959,2394660687812,1), (507748500,1804333854724,1), (508984560,862848257749,1), (512825159,2551440156812,0), (514087560,624879420874,1), (514171800,2628848102974,1), 
  (516423719,857931559262,0), (517954500,1328396180974,1), (518193720,2541893564149,0), (521089200,2521839893974,1), (521583300,1590317436724,1), (521583419,1330447458887,1), 
  (523541459,2786609360312,0), (524293560,148941747124,1), (526192200,2283871057099,0), (527627639,2623069295162,1), (528399720,2065955890399,1), (529396560,3144549458374,0), 
  (530088419,2748928368887,1), (530685659,2943388829312,0), (532032300,179168899849,1), (534284219,1249880231762,0), (535815000,2112293525974,0), (536892300,876410926099,1), 
  (539443919,1722396131387,1), (540407819,460383620012,1), (541401959,3178558032812,0), (542688120,2693073766399,1), (546021000,1636355852224,1), (547341300,2698838937349,1), 
  (547791120,2455104929524,1), (548546159,101760953687,1), (551124000,1398387015349,0), (552144719,1641828904262,1), (552444300,2460870100474,0), (557304419,2114344803887,1), 
  (558268319,852332292512,0), (561330000,922449341599,1), (563348639,173390092037,1), (564464700,2115893054599,1), (566406659,493709626187,0), (567669060,2976571455874,1), 
  (567753300,1746963589849,1), (569567700,1877924217724,0), (570005219,2033777576762,1), (570061800,946401760474,1), (570754620,3001033437649,0), (571775220,1660009051024,1), 
  (574670700,1639955380849,0), (575164800,708432923599,1), (575164919,2506293476387,0), (576128819,1244280965012,1), (577875060,2500633782124,0), (579773700,1401986543974,1), 
  (580960620,2525095763899,1), (581209139,565338764537,0), (581981220,1184071377274,0), (583669919,691197838262,0), (584267159,885658298687,1), (585613800,2530860934849,1), 
  (587865719,2425726249262,1), (589396500,1230409012849,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 9153175633999, [
  (61380,2086158376699,0), (245819,8575051498712,1), (1096319,992711108087,0), (1190819,3264043296212,0), (1298700,10062286211374,1), (1496819,610143923087,1), 
  (2041319,9693867947462,1), (2770740,9135112814224,0), (2782980,12410273052574,1), (2891819,2111527556837,0), (3607319,9300067665587,0), (4398300,1191284947249,0), 
  (4457819,1717727274962,0), (4835819,10803056027462,1), (4898819,12317277486212,1), (5308319,8147551926212,0), (5348819,5117504280587,0), (5686319,3220715636837,0), 
  (5749319,4734937095587,1), (6536819,9650540288087,1), (7009319,6995036186837,1), (7035480,6647694355699,1), (7049700,4270822408249,0), (7900200,3118306668874,0), 
  (8505000,11640183282124,0), (8650800,9440871292249,1), (8710319,5842520447462,1), (9151319,2429905616837,1), (9416880,3420650285449,1), (9501300,8288355552874,1), 
  (9803700,12549293859499,0), (11275740,11622120462349,1), (11302200,12520408753249,1), (11907000,7030120324624,0), (12757500,5877604585249,0), (13669380,11670236630449,1), 
  (14056200,6786715162624,1), (14519880,10517720891074,0), (15460319,9943242698087,0), (15528240,5859541765474,0), (16499819,6903566683712,0), (17161319,8790726958712,1), 
  (17241480,6829670525074,1), (17350319,13333391334962,1), (18106319,3479718756212,0), (18308700,1024136465749,0), (18506819,3097151571212,1), (19051319,12180875595587,0), 
  (19159200,13883785768249,0), (19357319,9526976222462,1), (20207819,1944635831837,1), (20631240,12956612371099,1), (20643480,2219607567574,1), (20657819,8757027668087,1), 
  (21262500,8364612233374,0), (21845819,13290063675587,0), (21908819,792120092462,1), (22258800,5012784504124,1), (22318319,10634559574337,0), (22453319,9875844116837,1), 
  (23024880,13004728539199,0), (23546819,12137547936212,0), (23609819,13651769394962,0), (24019319,9482043834962,0), (24869819,1899703444337,0), (24895980,10469193912574,1), 
  (24910200,8092321965124,1), (25247819,10985032196837,1), (25310819,12499253655587,1), (26570819,747187704962,0), (27011819,11346737916212,1), (27664200,2358628374499,1), 
  (29136240,1431454977349,1), (29162700,2329743268249,1), (30763800,7499792152249,1), (31066200,11760730458874,1), (32380380,327055406074,1), (33320819,4847909955587,0), 
  (33388740,9681041322349,1), (34171319,11277734606837,1), (34265700,9426813873874,1), (34360319,1808233941212,1), (34870500,3936525445249,0), (35021819,3695394216212,1), 
  (35721000,2784009705874,0), (36061319,655718201837,1), (36367319,12013983870587,0), (37667819,11244035316212,1), (37762319,13515367504337,1), (38068319,10861468131212,0), 
  (38503980,6041107124449,0), (38518319,3661694925587,1), (38612819,5933027113712,1), (39769319,9708952391837,1), (40178819,5539226831837,1), (40313819,4780511374337,0), 
  (40421700,13095222367624,1), (40556819,612390542462,1), (40619819,2126612001212,1), (40885380,2814063054199,0), (41029319,11969051483087,1), (41069819,8939003837462,0), 
  (41879819,4386711092462,0), (42730319,10816535743712,0), (42744240,11015533231099,1), (42756480,278528427574,1), (42770700,11913821521999,1), (43171319,7403920913087,0), 
  (43606980,13138177730074,0), (43621200,10761305782624,0), (44226000,5271017353999,1), (44872319,6251405173712,1), (45222300,1919189624749,0), (46996740,5252954534224,1), 
  (47023200,6151242825124,0), (47873700,4998727085749,0), (48478500,13520603698999,1), (48624300,11321291709124,1), (48926700,1570064973874,1), (49390380,5301070702324,1), 
  (49480319,905092952462,0), (49777200,417549234499,0), (50240880,4148554962949,0), (50330819,7334917603712,0), (52031819,6182401864337,0), (52882319,12612226515587,1), 
  (52976819,871393661837,1), (53377319,488826476837,0), (53581500,6605509262749,1), (53727300,4406197272874,1), (53921819,9572550501212,0), (54227819,6918651128087,1), 
  (54677819,13731042964337,0), (55622819,8420034761837,0), (56338319,1596409828712,0), (56352240,6587446442974,0), (56364480,9862606681324,0), (56378819,12578527224962,1), 
  (56983500,1995446305249,1), (57229319,4996186834337,0), (57566819,3099398190587,0), (57629819,4613619649337,0), (57895380,7788078350449,0), (57979800,12655783617874,1), 
  (58174319,13697343673712,0), (58282200,2904556882624,0), (58417319,9529222841837,1), (58480319,11043444300587,1), (58745880,6635562611074,0), (59330819,3461103909962,1), 
  (59740319,13303543391837,0), (60604740,824867746099,1), (60631200,1723156036999,0), (60968819,794366711837,0), (61031819,2308588170587,0), (61236000,10245032650249,0), 
  (61481700,570640297624,1), (62086500,9092516910874,1), (62232300,6893204920999,1), (62534700,11154143227624,1), (62732819,1156072431212,1), (64857240,9074454091099,0), 
  (65734200,8820226642624,1), (66787200,5391564530749,0), (67250880,9122570259199,0), (67340819,9821925251837,0), (68101380,7970054519824,1), (69041819,8669409512462,1), 
  (69892319,1087069121837,0), (69960240,2159359654849,0), (69972480,5434519893199,0), (70742819,7516893773087,1), (70822980,4282004153824,1), (70837319,9788225961212,1), 
  (71503380,3359991562324,0), (71782319,4477217758712,1), (71890200,12488635136374,1), (72538319,8635710221837,1), (72740700,11336119396999,0), (72938819,8253143036837,0), 
  (73483319,3324702019337,0), (74198819,10513242128087,1), (74224980,13684106238199,0), (74239200,11307234290749,1), (74239319,7483194482462,1), (74333819,9754526670587,0), 
  (74576819,5586405838712,0), (74844000,5816945862124,0), (75049319,2930901737462,1), (75075480,12531590498824,0), (75089819,13913019133712,1), (75427319,12016230489962,0), 
  (75755880,11609577907324,1), (75899819,9360726388712,1), (76277819,4433890099337,1), (76340819,5948111558087,0), (76606380,10457062167949,0), (77128319,10863714750587,0), 
  (77191319,12377936209337,1), (77600819,8208210649337,1), (78041819,4795595818712,0), (78477480,7921527541324,0), (79096500,54367165249,0), (80092800,10714704477874,0), 
  (80152319,13485519561212,0), (80943300,9562188738499,0), (82729980,2158948844449,0), (83580480,1006433105074,0), (83594700,12641726199499,0), (84199500,7151437770874,1), 
  (84647700,9213064087624,0), (85111380,12944069816074,1), (86902319,3574076769962,1), (86970240,7133374951099,0), (87832980,9256019450074,0), (87847200,6879147502624,1), 
  (88697819,4692893218712,0), (88792319,6964225406837,1), (89302500,236343334624,1), (89363880,7181491119199,0), (89448300,12049196386624,1), (89548319,11122717869962,0), 
  (89948819,10740150684962,0), (90493319,5811709667462,0), (90601200,1145453911999,1), (90799319,3157810294337,0), (92059319,5417909385587,0), (92073240,218280514849,1), 
  (92085480,3493440753199,1), (92099700,1116568805749,1), (92099819,2387861739962,0), (92437319,491073096212,1), (92704500,9638445418999,1), (93616380,1418912422324,0), 
  (93700800,6286617689749,1), (93895319,3506678188712,1), (94466880,266396682949,1), (94610819,10695218297462,0), (94988819,5768382008087,1), (95051819,7282603466837,0), 
  (96325740,8467866859849,0), (96337980,11743027098199,0), (97807500,2723350982749,1), (98255700,4784977299499,0), (98719380,8515983027949,1), (98803800,13383688295374,1), 
  (100578240,2705288162974,1), (100604700,3603576453874,0), (101440980,4827932661949,0), (101455200,2451060714499,0), (102205800,8773625337874,1), (102971880,2753404331074,0), 
  (103056300,7621109598499,1), (103358700,11882047905124,1), (103912319,6061084418087,1), (104830740,10954874507974,1), (105613319,4908568678712,0), (105681240,9802358768599,1), 
  (106312500,5210358630874,1), (106463819,11338393329962,1), (106652819,1868892664337,1), (107308800,1858530901624,0), (107408819,6027385127462,0), (107503319,8298717315587,1), 
  (107611200,6119469208249,0), (108659819,12074642593712,0), (109204319,7146201576212,0), (109919819,322576643087,1), (109933740,4039780071724,0), (109945980,7314940310074,0), 
  (109960319,11304694039337,0), (110054819,13576026227462,0), (110297819,9407905395587,0), (110360819,10922126854337,0), (110796480,6162424570699,0), (110810819,3722353648712,0), 
  (111211319,3339786463712,0), (111863700,356890511374,0), (112912319,2187270724337,0), (113321819,12029710206212,1), (114186240,12289366416724,0), (114198480,1552361613199,1), 
  (114212700,13187654707624,0), (114613319,1034754984962,0), (114817500,7697366278999,0), (115813800,4345538549749,1), (115873319,3294854076212,0), (116116200,8606476856374,1), 
  (116314319,13894404287462,1), (116966700,7453961116999,0), (119070000,1934787582124,1), (119301480,8649432218824,0), (119315700,6272560271374,0), (119920500,782271842749,0), 
  (120066300,12595124894749,0), (120922319,8548092066212,1), (121219200,1691382420124,0), (121682880,5422388148574,0), (122691240,764209022974,1), (123541740,13623858325474,0), 
  (123568200,509981574499,1), (124173000,9031858187749,1), (124418700,13369630876999,1), (124418819,8514392775587,1), (125023500,7879342448374,0), (125363819,3203384573087,0), 
  (125471700,9940968765124,0), (125669819,549485199962,1), (126322200,8788453025749,0), (126520319,6979309851212,0), (126970319,13791701687462,1), (127064819,2050868833712,1), 
  (127820819,6209361296837,1), (127915319,8480693484962,0), (128221319,5826794111837,0), (128425500,3269279490874,1), (128656980,9983924127574,0), (129008819,10742397304337,1), 
  (129337380,9061911536074,0), (129481319,8086893203087,0), (129616319,7328177745587,0), (130709819,9589881564962,1), (130772819,11104103023712,0), (131182319,6934377463712,1), 
  (131560319,2007541174337,1), (132032819,13364202114962,1), (132058980,5373861170074,0), (132073200,2996989222624,0), (132410819,8437365825587,1), (132473819,9951587284337,1), 
  (132909480,4221345430699,0), (133528500,10366350096499,1), (133733819,12211686375587,0), (134174819,8799071544962,1), (134440380,2146817099824,0), (134827200,11275460673874,0), 
  (136311480,13623447515074,0), (136930500,5756287138999,1), (137176200,10094059828249,1), (137781000,4603771399624,0), (137926800,2404459409749,0), (138692880,10396403444824,1), 
  (139543380,9243887705449,1), (139633319,9882583974962,1), (141334319,8730068235587,0), (141402240,3433192840474,1), (141414480,6708353078824,1), (141428700,4331481131374,1), 
  (141523319,13272732611837,0), (142264980,5555837339449,1), (143224319,12120216872462,0), (143332200,13762468321999,1), (143530319,9466317499337,1), (144380819,1883977108712,0), 
  (144830819,8696368944962,1), (145654740,11682779185474,1), (145681200,12581067476374,0), (145681319,1114028554337,0), (146081819,731461369337,0), (146286000,7090779047749,0), 
  (146491319,10573900851212,1), (146531819,7543853205587,0), (147197880,12883411092949,1), (147341819,2991560460587,0), (147584700,7999889625124,1), (147782819,13591110671837,1), 
  (148048380,11730895353574,0), (148633319,6008770281212,1), (149420819,10924373473712,0), (149483819,12438594932462,1), (149893319,8268869372462,0), (149907240,5920200488599,0), 
  (150271319,3342033083087,0), (150334319,4856254541837,0), (151534800,11988537663499,1), (152687700,1084795188874,1), (154159740,157621791724,1), (154791000,9577786695874,1), 
  (155036700,13915559385124,1), (156089700,10486897273249,0), (156637800,5073443227249,0), (156643319,12369591623087,0), (156940200,9334381533874,0), (157493819,4787251232462,0), 
  (158344319,11217075883712,0), (158412240,8407208136724,0), (159194819,3634735493087,0), (159262740,7254692397349,1), (159894000,2662692259624,0), (160139700,7000464948874,1), 
  (160234319,595059478712,0), (160540319,11953325147462,1), (160744500,1510176520249,0), (160805880,8455324304824,0), (160890300,13323029572249,0), (160990319,4753551941837,1), 
  (161390819,4370984756837,1), (161840819,11183376593087,0), (161935319,13454708781212,1), (162241319,10800809408087,1), (162785819,5872368390587,0), (163091819,3218469017462,1), 
  (163501319,13060908499337,0), (163527480,4767273938824,1), (163636319,12302193041837,1), (163879319,8134072209962,1), (164146500,10912278604624,1), (164351819,5478568108712,1), 
  (164729819,551731819337,0), (164792819,2065953278087,1), (165337319,11149677302462,0), (165445200,11821389181999,0), (165580319,6981556470587,1), (165643319,8495777929337,0), 
  (165908880,1540229868574,1), (166052819,4326052369337,0), (167767740,9741700045474,1), (167779980,13016860283824,0), (168194819,13773086841212,1), (168399000,5149699907749,1), 
  (168630480,11864344544449,0), (168644700,9487472596999,0), (169249500,3997184168374,0), (169395300,1797872178499,0), (170245800,645356439124,1), (172032480,7254281586949,0), 
  (172046700,4877409639499,1), (172651500,13399286252749,1), (172897200,3724893900124,1), (173502000,12246770513374,1), (173950200,296231788249,1), (174413880,4027237516699,1), 
  (174498300,8894942784124,1), (174503819,7274258880587,0), (174800700,13155881090749,1), (175354319,13704083531837,1), (176204819,6121743141212,1), (177244319,3082067126837,0), 
  (177985980,13198836453199,1), (178000200,10821964505749,1), (178605000,5331676077124,1), (178666380,12276823861699,1), (178750800,3132364087249,1), (178850819,13670384241212,1), 
  (178945319,1929551387462,1), (179251319,13287817056212,1), (179903700,6240786654499,0), (180101819,5705476665587,0), (180551819,12517868501837,0), (181361819,7965575756837,0), 
  (181375740,5313613257349,0), (181387980,8588773495699,1), (181402200,6211901548249,0), (181739819,3038739467462,1), (182590319,9468564118712,1), (182653319,10982785577462,1), 
  (183003300,11381950432249,1), (183197819,6054344559962,0), (183305700,1630723696999,1), (183769380,5361729425449,1), (183913319,13242884668712,0), (183953819,10212837023087,1), 
  (184354319,9830269838087,0), (184763819,5660544278087,1), (185204819,2247929447462,1), (185992319,7163532639962,0), (186055319,8677754098712,0), (186259500,8971199464624,0), 
  (186490980,1673679059449,0), (187315319,10937853189962,1), (187558200,9880310041999,1), (187756319,7525238359337,1), (191362500,2056105028374,1), (192364319,2178926138087,0), 
  (192661200,2965215605749,1), (193124880,6696221334199,1), (193214819,8608750789337,1), (194915819,7456235049962,1), (195104819,11998899426212,0), (195846480,3008170968199,1), 
  (195860819,2145226847462,1), (195955319,4416559035587,1), (196261319,1762659662462,0), (196465500,9153175633999,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 11013700615403, [
  (108119,4723136113939,0), (299639,4152225198364,0), (469739,3921722050489,0), (735300,4350163360028,1), (1701000,6403637657903,0), (2052000,5452354825403,0), 
  (2457119,1539997405189,1), (3042900,2766810213653,0), (3753000,842291867903,1), (3893400,461778734903,0), (4131000,13829998474778,0), (4592819,7987345687564,1), 
  (4981500,11524966996028,1), (5419019,6867758969314,1), (6709619,9789583750189,0), (8077979,7001169646714,0), (8389800,11629210135028,1), (8613119,7210143762064,1), 
  (8974739,6408729698614,0), (9240300,9324178656278,0), (9655139,5486717107114,1), (9825239,5256213959239,1), (10090800,7019147177528,0), (10206000,11377652954153,0), 
  (10962119,4027005053314,1), (11056500,9072621475403,0), (11812500,7023704605403,0), (12247319,11626869075064,0), (12258000,5816307164153,1), (12330479,1238590949839,1), 
  (12865619,1447565065189,0), (13057139,876654149614,1), (13108500,3511275685403,0), (13248900,3130762552403,1), (13907639,13736303452114,1), (13924019,9354766617439,0), 
  (13959000,1206244206653,1), (16044300,4896091868153,1), (16582979,9488177294839,1), (16894800,2591060389403,1), (17309639,9126240494614,1), (17350319,4711774638814,1), 
  (17479739,8895737346739,1), (17745300,286028910653,0), (17968619,8544635670814,0), (18330239,7743221607364,1), (19446300,9688130995028,0), (19561500,34471729778,0), 
  (20317619,5361496962064,0), (21168000,9692688422903,1), (21370619,3934572713314,0), (21685979,2573082858589,1), (22018500,7387656944153,0), (22221119,2782056973939,1), 
  (22412639,2211146058364,1), (22453319,11808845244439,0), (23263139,1058630318989,1), (25420619,12458567567689,0), (26250300,5260044206903,0), (26835239,10230229255489,0), 
  (27685739,9077713516114,0), (27951300,649981249403,1), (28066500,5008487026028,1), (28382519,3774164089939,1), (29673000,654538677278,0), (29767500,398424068528,1), 
  (30258900,13078793144903,1), (30726119,5269064622064,1), (30958319,283687850689,1), (30969000,11154274799153,0), (31087739,4467650558614,1), (31109400,10773761666153,1), 
  (31784519,13176266174314,0), (32197500,7824784885403,1), (33904800,12539090981903,1), (33925619,933410173939,0), (34360319,9685789935064,1), (34755300,10234059503153,1), 
  (35210819,8533274195689,1), (35340239,12717236903614,1), (35605800,7929028024403,1), (36190739,11564721164239,0), (36456300,5623996545653,0), (36571500,9982502322278,0), 
  (36887519,6261171738064,1), (37306800,3318965066903,1), (37327500,7933585452278,1), (37327619,10335512258314,0), (37773000,6726188011028,0), (38178119,9182996518939,1), 
  (38695979,7547098154839,0), (39231119,7756072270189,0), (39879000,1018491016028,0), (40081619,6603556530814,1), (40464900,13442745483653,1), (41140019,498593041189,0), 
  (43281119,2267902082689,0), (43715819,11020281843814,0), (43798979,632003718589,1), (44525639,270066918364,1), (44695739,39563770489,1), (45184619,13700627136439,0), 
  (45392519,8748179386189,0), (45811800,8292980363153,0), (46683119,11670004167064,1), (46777500,10346454661028,0), (48051479,8881590063589,0), (48119400,6709627216778,1), 
  (48357000,6065681914778,1), (48586619,9090564178939,0), (48778139,8519653263364,1), (48829500,4785108871028,0), (48948239,8289150115489,1), (48969900,4404595738028,1), 
  (49234500,3687474833528,1), (49628639,7367137523989,0), (49680000,2480077392278,1), (50914800,8474956532528,0), (51765300,6169925053778,0), (52303979,3119011366714,1), 
  (52615800,3864893575028,1), (52839119,3327985482064,0), (53030639,2757074566489,0), (53200739,2526571418614,0), (53466300,1559862096278,0), (54051239,1374055679239,0), 
  (54432000,3613336394153,1), (55167300,10961964180653,1), (55633500,357022082903,1), (56038500,13271553087278,1), (56133000,13015438478528,0), (56484000,12064155646028,1), 
  (56556479,11368597711714,1), (56624400,11683642513028,0), (56889000,10966521608528,1), (57323819,6592195055689,1), (57406979,10216081972339,0), (57739500,8661490129778,0), 
  (57942119,10425056087689,0), (58174319,5439679316314,0), (58303739,9623642024239,1), (58984139,8701629432739,0), (59413500,4124602774778,0), (61659479,4453503275464,0), 
  (61971300,6533877392528,1), (62386139,4091566475239,1), (62556239,3861063327364,0), (63045119,3509961651439,0), (63253019,12569678943064,0), (63672300,1923814435028,1), 
  (64103519,11417163203689,1), (64522800,13630947998153,0), (64638000,3977288732903,0), (65394000,1928371862903,0), (65839500,720974421653,0), (65911979,12703089620464,0), 
  (65979900,340461288653,0), (66217500,13708681028528,1), (66244500,13635505426028,1), (66679319,7926686964439,1), (67068000,11403649549778,0), (67095000,11330473947278,0), 
  (67489139,11188637080864,0), (67540500,10123076506028,0), (67918500,9098618071028,0), (68775300,2105790604403,0), (68796119,9728925027064,0), (69625800,13812924167528,1), 
  (69646619,8576409287689,1), (70476300,11507892688778,0), (70931819,2164108267564,0), (71326800,9202861210028,1), (71442000,13561366986653,1), (71550119,5996969299564,1), 
  (72292500,11256335507903,0), (72608519,13904170851814,1), (73048500,9207418637903,1), (73048619,3966346330189,1), (73143000,8951304029153,0), (73494000,8000021196653,0), 
  (73899000,6902387159153,0), (74416979,1177932226714,1), (75195000,3389958239153,1), (75267479,25416487339,1), (75335400,3009445106153,1), (75802619,234390602689,0), 
  (76034819,9261178873189,0), (76423500,60468325403,1), (76844639,12523128989614,1), (76861019,8141592154939,1), (77274000,11767601888528,1), (78981300,2469742943153,0), 
  (79436819,4651115915689,0), (80055119,8483976947689,1), (80246639,7913066032114,0), (80905619,7331461208314,0), (81267239,6530047144864,0), (81964019,1226497718689,0), 
  (82498500,11620287846653,0), (83254500,9571370976653,1), (83349000,9315256367903,1), (83689319,12900702260689,1), (84078000,7339515100403,0), (84499139,2150487335239,0), 
  (84539819,11748186521314,1), (84690900,5678428923653,1), (84928500,5034483621653,0), (84955500,4961308019153,0), (85366019,10628599803064,1), (85779000,2729452142903,1), 
  (86216519,9476084063689,1), (86635800,9748789718153,0), (86656619,13550424583939,0), (88336800,5138726760653,0), (88921739,10169570532364,0), (89187300,2833695281903,1), 
  (89302500,7192201058528,0), (89410619,9818468856439,0), (90469019,3713505366814,0), (90888300,12235797366278,1), (90909119,7787845887064,1), (91854000,277106622278,0), 
  (92345400,12957475698653,0), (92610000,12240354794153,0), (92812619,5208405898939,1), (93127979,3846916044214,0), (93906000,8727925874153,1), (94024739,3254476096114,0), 
  (94284000,7703467439153,0), (94705139,2332463504614,0), (96012119,872751450814,1), (96841800,10112742056903,0), (97297319,8472615472564,0), (97380479,12096502389214,0), 
  (98107139,11734565588989,1), (98277239,11504062441114,0), (98542800,5502679099403,0), (98974019,6200513014939,1), (99127739,10351546701739,0), (99393300,3197647620653,1), 
  (99508500,7556153397278,1), (100359000,5251121918528,1), (101209500,2946090439778,0), (101549819,2710036775689,0), (101560500,1994807607278,0), (101632979,6333923692339,0), 
  (101700900,1614294474278,1), (102168119,6542897807689,0), (102359639,5971986892114,0), (102816000,12604307132903,1), (103226519,437934318064,0), (103639500,10372451256653,0), 
  (104496300,3379623790028,1), (104517119,3359759098939,0), (105346800,1074592311278,1), (105367619,2207243359564,1), (105885479,571344995464,1), (106197300,12781725874403,0), 
  (106652819,9807107381314,0), (106782239,13991070089239,0), (107163000,823035130403,1), (107632739,12838554349864,0), (108748800,5866631438153,0), (108769619,11609345443939,1), 
  (109215000,9273854382278,1), (109620119,10456829704564,1), (109714500,7920105736028,0), (110065500,6968822903528,0), (110137979,8820931340464,0), (110673119,9029905455814,0), 
  (110988479,7668415601089,0), (111056400,4283278291778,1), (111321000,3566157387278,0), (111523619,7877389716439,1), (111755819,2892012945064,1), (111906900,1978246813028,1), 
  (112995000,13041435074153,1), (115157819,12294115029439,1), (115552800,1438544650028,0), (115967639,1543900103989,1), (117253800,10840646734403,0), (117369000,1186987469153,1), 
  (118219500,12894121032278,1), (118975500,10845204162278,0), (119493479,10155423249214,1), (120028619,10364397364564,0), (120220139,9793486448989,0), (120260819,5379020593189,0), 
  (120271500,7332775242278,1), (120390239,9562983301114,0), (120649500,6308316807278,0), (121070639,8640970709614,1), (121087019,4259433874939,1), (121122000,5027743763528,0), 
  (122356800,11022622903778,0), (122377619,7181258655814,1), (123207300,8717591425028,0), (123228119,6028742916439,1), (124057800,6412559946278,0), (124281119,4601818667689,0), 
  (124908300,4107528467528,0), (125493239,2647888864864,1), (126609300,13509630551903,0), (127075500,2904688454153,1), (127480500,1807054416653,1), (127480619,266164219564,0), 
  (127575000,1550939807903,0), (127926000,599656975403,1), (128533619,12851405012689,0), (128765819,7866028241314,0), (128776500,12306790538528,1), (128916900,11926277405528,0), 
  (129767400,9621245926778,0), (130005000,8977300624778,0), (130855500,6672269146028,0), (133101479,5727336461089,0), (133413300,9081543763778,0), (133636619,5936310576439,1), 
  (133828139,5365399660864,0), (133998239,5134896512989,0), (134487119,4783794837064,0), (134695019,13843512128689,0), (135229500,8829986582903,1), (135985619,2753171867689,1), 
  (136836000,4476038234153,0), (136930500,4219923625403,0), (137270819,10353035889439,1), (137281500,3268640792903,1), (137421900,2888127659903,0), (137686500,2171006755403,1), 
  (138250739,13384482857989,1), (138272400,583096181153,0), (138510000,13951315921028,1), (139798019,6928417692439,1), (140217300,4653456975653,1), (141523319,4590457192564,0), 
  (141918300,43394018153,1), (142373819,3437941453189,0), (142884000,2096868316028,1), (143353739,6469388421739,0), (143734500,13804001879153,0), (144050519,1165838995564,0), 
  (144469800,7140464623778,1), (145341119,4087663776439,1), (145926900,7862142956153,0), (146394119,2660739527689,0), (146626319,11687527798189,1), (146777400,5557111477403,0), 
  (147015000,4913166175403,1), (147436139,937312872739,0), (147476819,10535012058814,1), (147487500,3632593131653,0), (147627900,3252079998653,1), (148286639,13796962175239,1), 
  (149593619,12337250121439,1), (150878819,5924949101314,0), (150961979,9548836017964,1), (151688639,9186899217739,1), (152124300,407346356903,0), (152347619,8605294393939,0), 
  (152539139,8034383478364,0), (152555519,3652846643689,1), (152709239,7803880330489,1), (152974800,12114479920028,1), (153090000,2460820654778,0), (153406019,2500330904314,1), 
  (153825300,9809448441278,1), (153846119,6574671424564,0), (155142000,10911639906653,1), (155282400,10531126773653,1), (155547000,9814005869153,0), (155941139,3424320520864,1), 
  (155981819,13022019706939,0), (156111239,3193817372989,0), (156370500,7582149992903,0), (157221000,5277118514153,1), (157658519,10749917249314,1), (159383819,8411956749439,1), 
  (159466979,12035843666089,0), (160002119,12244817781439,1), (160193639,11673906865864,0), (160234319,7259441010064,0), (160744500,9739867429778,1), (161044139,10521391126489,1), 
  (161595000,7434835951028,0), (161911019,4987338552439,0), (162330300,771298695653,0), (162351119,9061679072689,0), (163201500,3080887602278,1), (163201619,7909163333314,0), 
  (163647000,1873490161028,0), (163719479,6273264969214,1), (164052000,775856123528,0), (164497500,13580623724153,1), (164637900,13200110591153,1), (164902500,12482989686653,0), 
  (165105119,5329723345189,1), (165296639,4758812429614,0), (165348000,11275592245403,1), (165466739,4528309281739,0), (165488400,10895079112403,1), (166163519,13236924897439,0), 
  (168283800,12660408428153,1), (168739319,9746448658189,1), (168822479,13370335574839,0), (169357619,13579309690189,1), (169549139,13008398774614,0), (169719239,12777895626739,1), 
  (170569739,11625379887364,0), (170835300,5745313991903,1), (172557000,5749871419778,0), (173002500,4542473978528,1), (173142900,4161960845528,0), (173380500,3518015543528,1), 
  (173610119,7816730993314,1), (173801639,7245820077739,0), (173853000,2237442499778,1), (173993400,1856929366778,1), (174703500,13944576062903,1), (175959119,4633592284564,0), 
  (176788800,3622258682528,0), (177244319,12233456306314,0), (177327479,1845178181089,1), (177862619,2054152296439,0), (178605000,3370701501653,1), (178713119,901636557064,0), 
  (178904639,330725641489,1), (179074739,100222493614,1), (179340300,10719329288153,1), (179455500,1065670022903,1), (180211500,13028918194778,1), (180306000,12772803586028,0), 
  (181062119,11730662890189,0), (181156500,10467772107278,1), (181507500,9516489274778,0), (181579979,10094764526089,1), (181647900,9135976141778,0), (182347319,5318361870064,0), 
  (182358000,7211457796028,0), (182736000,6186999361028,0), (182763000,6113823758528,0), (182965619,9151222902064,1), (183197819,4165846130689,1), (183208500,4906426317278,0), 
  (183348900,4525913184278,0), (183586500,3881967882278,0), (184024019,3046259412439,0), (184437000,1576936403528,0), (185314619,5968084193314,1), (186165119,4815568453939,1), 
  (186599819,13567948215064,0), (186994800,3986211021278,0), (187218119,3388644205189,1), (187409639,2817733289614,0), (188068619,2236128465814,0), (188260139,1665217550239,0), 
  (188276519,11295845757439,1), (188430239,1434714402364,0), (188695800,13388313105653,0), (188811000,3734653840403,1), (189127019,10143330018064,1), (189546300,11083281626903,1), 
  (189661500,1429622361653,1), (190417500,13392870533528,0), (190512000,13136755924778,0), (190852319,7805369518189,1), (190863000,12185473092278,1), (190935479,11429256434839,0), 
  (191241000,11161014657278,1), (191268000,11087839054778,0), (191662139,11067319634614,1), (191702819,6652853778814,0), (191713500,9880441613528,1), (192118500,8782807576028,0), 
  (192564000,7575410134778,1), (192942000,6550951699778,0), (193798800,13570289275028,1), (193819619,8455091841439,0), (194649300,11265257796278,1), (195104819,2042790821314,1), 
  (195187979,5666677737964,0), (195499800,8960226317528,0), (195955319,890275081939,0), (196465500,11013700615403,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 4673337924487, [
  (432659,15007771944281,0), (1020719,24555108342881,1), (2507879,20767924292231,0), (4082519,15274323704756,1), (5569679,11487139654106,1), (8840340,21301453728787,0), 
  (10206119,21934651503881,1), (11766060,24863333950687,0), (11902140,2739884452537,1), (13296960,15582549312562,1), (14356559,8233059124406,0), (14827860,6301764674437,1), 
  (16358760,22242877111687,1), (16494840,119427613537,0), (17418359,24174171561656,0), (17889660,12962092473562,1), (22453319,10033410026756,0), (24222240,1315271012287,0), 
  (25471379,14216782194731,1), (26457959,24397742284031,0), (26603759,21553714722656,0), (27284040,7975598811412,0), (29519759,15116957645906,1), (30345840,14635926610537,1), 
  (32148900,11552037126862,0), (32581559,5836173007781,0), (38705159,12496500806906,0), (39293219,22043837205506,1), (42520140,18899368293037,1), (43914960,6520136077687,1), 
  (44051040,9618583654912,1), (44828759,19156828606031,1), (45416819,3482267929256,0), (46505459,24283357263281,0), (46976760,13180463876812,0), (48478619,19423380366506,1), 
  (49567259,15002572625156,0), (51705540,13658454615037,1), (52629059,5721787987031,0), (53581500,7730537569987,0), (54602219,861811090256,1), (55545059,24506927985656,1), 
  (56371140,8193970214662,1), (56643300,14390865369112,0), (58174200,5110080730987,0), (60682079,20986295695481,1), (61236000,11770408530112,0), (62494740,21514625812912,1), 
  (65318519,6211910469881,1), (66805679,2424726419231,1), (67792259,12605686508531,0), (69468959,17732215165781,0), (71442119,12872238269006,1), (72929279,9085054218356,1), 
  (75592559,24392542964906,1), (76063860,13398835280062,0), (76977659,9985229669531,0), (77565719,19532566068131,1), (77730840,7216498219162,1), (79261740,23157610656412,1), 
  (80627519,10251781430006,0), (81716159,5830973688656,1), (84777959,21772086125906,0), (85730400,14609236772362,1), (86751119,16912109229131,0), (87261300,5328452134237,0), 
  (90050940,5791884778912,0), (90323100,11988779933362,1), (91854000,2707995295237,1), (92830979,11814696758981,0), (93384900,18649107732487,0), (93817559,21995656848281,0), 
  (94643640,3171427939912,0), (96174540,19112540377162,1), (96446700,87538456237,0), (97467419,22262208608756,1), (98954579,18475024558106,1), (99941159,3434087572031,1), 
  (102016379,9194239919981,1), (103002959,19375200009281,1), (103591019,3700639332506,1), (104679659,24501728666531,1), (105078179,25135352357231,1), (105287040,16715654260537,1), 
  (106681860,4336422045187,0), (106817940,7434869622412,1), (107741459,15220944028406,0), (108212760,20277534482437,1), (108348840,23375982059662,0), (109126559,813630733031,1), 
  (109743660,10996749844312,0), (111410640,4814412783412,0), (114336360,8376293005312,1), (116003340,2193955944412,1), (119410200,12207151336612,0), (120668940,21951368619412,1), 
  (120941100,2926366698487,1), (122199840,12670583981287,1), (125966459,12824057911781,1), (128041679,18584210259731,1), (128323440,769342504162,1), (131385240,7429670303287,1), 
  (132090059,19484385710906,0), (133766759,24610914368156,0), (135151859,10203601072781,0), (135739919,19750937471381,0), (139890359,6049345091906,1), (141275459,16863928871906,0), 
  (141863519,1189368195131,1), (143559540,11693111985787,1), (144954360,24535776845812,1), (145090440,2412327347662,0), (146013959,12709672891031,1), (149075759,3428888252906,1), 
  (150028200,3144738101737,0), (151048919,23790808431506,0), (151559100,19085850538987,1), (153090000,9805065900862,1), (154348740,19549283183662,1), (156151800,16465393699987,0), 
  (157682700,7184609061862,1), (158115359,3652458975281,0), (158941440,16928826344662,0), (161177159,19593571412531,0), (164238959,10312786774406,0), (164827019,19860123173006,0), 
  (166314179,16072939122356,0), (167300759,1032002136281,0), (168977459,6158530793531,0), (169375979,6792154484231,1), (169584840,5251155589912,0), (170950619,1298553896756,1), 
  (170979660,18093820449937,1), (172510560,8813035811812,1), (172646640,11911483389037,0), (174012419,17239666334006,1), (174177540,2630698750912,0), (175101059,12818858592656,1), 
  (175572360,15473363610937,1), (175708440,18571811188162,0), (177074219,7958881695881,1), (177239340,9291026550037,0), (178634160,22133691410062,0), (182177100,10023437304112,0), 
  (183197819,14619209495006,0), (185238900,16683765103237,1), (186769800,7402980465112,0), (187202459,3761644676906,1), (187348259,917617115531,0), (188300700,23344092902362,0), 
  (189277679,9521797024856,0), (190264259,19702757114156,0), (191090340,23807525547037,1), (192339479,241012386731,1), (192621240,14526740908912,1), (192893400,20723636063362,1), 
  (198064559,6267716495156,1), (199449659,17082300275156,1), (200037719,1407739598381,1), (201126359,22208828932406,0), (201524879,22842452623106,1), (203264640,2849070154162,1), 
  (204795540,18790182591412,1), (206161319,8068067397506,1), (206190360,6410950376062,0), (207857340,228613315162,0), (209223119,24009179834756,0), (210311759,19588372093406,1), 
  (215856900,7621351868362,1), (216289559,3870830378531,0), (217115640,17365569151162,0), (217387800,23562464305612,0), (218364779,9630982726481,1), (218646540,8084784513037,1), 
  (220177440,24025896950287,0), (221426579,350198088356,1), (221708340,14745112312162,0), (223239240,5464327674037,0), (224488379,16291310525606,1), (225042300,2380438190362,1), 
  (226063019,10797709938131,0), (227831940,2843870835037,0), (228536759,17191485976781,1), (230213459,22318014634031,1), (232186619,17458037737256,0), (233275259,13037229995906,0), 
  (233882640,19008553994662,0), (235277460,6629321779312,1), (235413540,9727769356537,1), (236337059,3756445357781,1), (236944440,446984718412,1), (238475340,16388097155662,1), 
  (239870160,4008864940312,0), (241537140,23048424954787,0), (244598940,4486855678537,1), (247495619,21497908697381,1), (248438459,19921128517406,0), (249264540,24244268353537,0), 
  (250513679,459383789981,1), (251067600,21160378869862,0), (251500259,10640343879281,0), (251646059,7796316317906,1), (252598500,11879594231737,1), (253575479,16400496227231,0), 
  (254129400,2598809593612,1), (256637279,7119711589106,1), (257191200,9259137392737,0), (257623859,17300671678406,1), (259699079,23060824026356,1), (259980840,9722570037412,1), 
  (261273719,17567223438881,1), (265424159,3865631059406,0), (267397319,24227551238006,0), (270488160,20168348780812,0), (270624240,23266796358037,1), (272155140,13986011719912,1), 
  (274609559,1245174220406,0), (275080860,17547891941812,1), (276747840,11365554880912,0), (277671359,17186286657656,0), (278623800,5437637835862,0), (279644519,12326309760881,1), 
  (280154700,21378750273112,1), (280587359,10749529580906,1), (282662579,16509681928856,1), (282944340,21842182917787,0), (283649159,1468744942781,0), (284475240,12561398279662,0), 
  (284747400,18758293434112,1), (285724379,7228897290731,0), (286006140,3280613641537,0), (286710959,17409857380031,1), (287537040,19221726078787,0), (289340100,16137836595112,0), 
  (290360819,17676409140506,1), (292834559,24070185179156,0), (293422619,8395624502381,1), (297573059,19915929198281,1), (297971579,20549552888981,1), (298180440,7544055324037,1), 
  (299546219,15055952301506,1), (299575260,20386720184062,1), (302019959,21449728340156,1), (302608019,5775167663381,0), (302773140,4923598485037,1), (304304040,20864710922287,1), 
  (305669819,21716280100631,0), (305834940,11583926284162,0), (306758459,17295472359281,1), (307229760,24426591144187,0), (308896740,18244254083287,1), (312736259,1577930644406,1), 
  (313834500,18976664837362,0), (314811479,7338082992356,0), (316896300,415095561112,0), (318155040,10159312843912,0), (318427200,16356207998362,0), (319685940,878528205787,1), 
  (321921659,24179370880781,1), (323996879,4717626153356,1), (324983459,14898586242656,1), (325571519,24445922641256,0), (326660159,20025114899906,1), (328633319,15165138003131,0), 
  (330329340,14422754526412,0), (331724160,2043522311062,0), (333255060,17984634748312,1), (334168859,12278129403656,0), (334756919,21825465802256,1), (334785960,8703850110187,1), 
  (335845559,17404658060906,1), (336316860,24644962547437,1), (337818719,12544681164131,1), (337847760,15364177909312,1), (338907359,8123873422781,0), (341045640,25122953285662,0), 
  (344885159,17628228783281,0), (345983400,633466964362,0), (347242140,10377684247162,0), (348773040,1096899609037,1), (349045200,7293794763487,0), (350303940,17038012046287,0), 
  (350576100,23234907200737,1), (353083979,4826811854981,0), (353365740,23698339845412,0), (353637900,4673337924487,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 1325484785857, [
  (10410120,23970599302882,0), (11675459,12617494739966,1), (11941020,14689814664757,1), (11981639,19255985398766,1), (15043439,9975200760641,0), (19595520,18729685624882,1), 
  (22391759,17967594119591,0), (24228839,7354743921641,0), (25453559,8686809481466,0), (26025300,20105425465357,0), (28515359,24627921918716,1), (29087100,1543856189107,1), 
  (30352439,14015071720766,1), (31577159,15347137280591,1), (32148900,8204183988232,1), (37700759,22007465079716,0), (40762559,12726680441591,0), (42559020,5627401429882,1), 
  (44089920,21568513867132,1), (45620820,12287729229007,0), (47151720,3006944590882,1), (47192339,803601824141,0), (48682620,18948057028132,0), (50254139,16744714261391,1), 
  (51744420,386487751882,1), (53315939,7463929623266,0), (56377739,23405042060516,0), (56643300,11043012230482,0), (60664259,15456322982216,1), (61236000,8422555391482,1), 
  (64297800,15082883190607,0), (73177020,21786885270382,1), (74707920,12506100632257,0), (76238820,3225315994132,1), (76279439,912787525766,1), (79341239,16853899963016,0), 
  (82362420,16545971592382,0), (82403039,7573115324891,0), (87261300,1980598995607,1), (88526639,14233443124016,0), (89751359,15565508683841,1), (90323100,8640926794732,0), 
  (92813159,6284724045716,0), (93384900,15301254593857,0), (94650239,20893770923141,0), (101998559,3664267206716,0), (106856820,19384799834632,0), (108122159,10324595005841,0), 
  (108428339,16963085664641,1), (111490139,7682301026516,0), (114511320,23424670794757,1), (116042220,14143886156632,0), (119410200,8859298197982,0), (120675539,5061844187516,0), 
  (120941100,24800410635232,0), (121900259,6393909747341,0), (124962059,22335022184591,0), (128595600,3618384519982,0), (137474820,10322386599757,0), (139005720,1041601961632,1), 
  (140536620,16982714398882,0), (143598420,23643042198007,0), (143639039,23732599165391,1), (145129320,14362257559882,1), (146700839,14451814527266,0), (149762639,5171029889141,1), 
  (150987359,6503095448966,1), (154620900,22398325199482,0), (156151800,13117540561357,1), (157110959,13163423248091,0), (157682700,3836755923232,1), (169358159,1262181770966,0), 
  (169623720,17201085802132,1), (172419959,17203294208216,1), (172685520,23861413601257,0), (172726139,23841784867016,1), (174216420,14580628963132,1), (177278220,21240956762257,0), 
  (178849739,5280215590766,0), (181911539,21221328028016,0), (184973339,11940543389891,0), (185238900,13335911964607,1), (186769800,4055127326482,0), (189259859,3991824311591,1), 
  (189831600,10715455125607,0), (191096939,18600871189016,0), (192893400,17375782924732,0), (195383459,10652152110716,1), (198445259,1371367472591,0), (203303520,14799000366382,1), 
  (204834420,5518215728257,1), (206365320,21459328165507,0), (209427120,2897758889257,0), (210998639,21330513729641,0), (212488920,9558086688382,1), (215856900,4273498729732,0), 
  (218346959,4101010013216,1), (221408759,20042122450466,1), (221980500,17594154327982,0), (224470559,10761337812341,0), (225042300,24254482127107,1), (230594159,17421665611466,0), 
  (235452420,21677699568757,0), (236717759,24081993410591,0), (244637820,16436785890757,1), (248005800,11152197932107,1), (249536700,1871413293982,0), (250495859,20151308152091,0), 
  (251067600,17812525731232,0), (252598500,8531741093107,1), (253557659,10870523513966,1), (254129400,24472853530357,0), (255394739,257673316016,0), (257191200,5911284254107,1), 
  (259681259,17530851313091,0), (268866659,14910394474091,0), (269132220,19275614133007,0), (272194020,714044856757,1), (275296439,2987315856641,1), (281420039,9647643655766,1), 
  (282644759,10979709215591,0), (283216500,24691224933607,0), (287543639,16307971454891,1), (288768359,17640037014716,0), (299750220,10213200898132,0), (301281120,932416260007,0), 
  (301321739,12377286196391,1), (307445339,19037613995516,1), (312303600,24909596336857,0), (313568939,476044719266,0), (314793659,1808110279091,0), (316896300,22289139497857,0), 
  (317855459,17749222716341,1), (318427200,13008354859732,0), (319692539,7136372518391,1), (323979059,24409550515466,1), (330102659,5847981239216,0), (333430020,7811115462382,1), 
  (339553620,21131771060632,1), (343880759,1917295980716,1), (345717839,16526342858141,0), (345983400,22507510901107,0), (346942559,17858408417966,1), (347514300,13226726262982,0), 
  (351841439,23186670657266,0), (353637900,1325484785857,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 23349430869997, [
  (19663679,23343389689736,0), (25787279,4781820413486,0), (27556200,7626689835997,0), (29087100,23567802273247,0), (30618000,14287017635122,0), (45688979,7511462954111,0), 
  (59705100,14505389038372,1), (61236000,5224604400247,0), (62766900,21165716837497,0), (83961479,5000191816736,0), (87023279,20941304253986,1), (90085079,11660519615861,1), 
  (90323100,5442975803497,1), (91854000,21384088240747,1), (94915800,2822518964497,0), (96446700,18763631401747,0), (113048579,5109377518361,0), (119172179,11769705317486,0), 
  (122472000,12321675005872,1), (124002900,3040890367747,1), (125533800,18982002804997,1), (127064700,9701218166872,0), (128595600,420433528747,1), (142135679,5218563219986,1), 
  (145197479,21159675657236,0), (151321079,2598106380986,1), (154382879,18539218818236,0), (154620900,19200374208247,0), (156151800,9919589570122,0), (157682700,638804931997,0), 
  (174284579,21268861358861,0), (177346379,11988076720736,1), (180408179,2707292082611,1), (183469979,18648404519861,0), (189831600,7517504134372,0), (191362500,23458616571622,1), 
  (192893400,14177831933497,1), (206433479,12097262422361,1), (212557079,18757590221486,1), (215618879,9476805583361,0), (218680679,196020945236,1), (218918700,7735875537622,0), 
  (225042300,21056531135872,1), (238582379,2925663485861,1), (241644179,18866775923111,0), (244705979,9585991284986,0), (252598500,5333790101872,1), (276854879,414392348486,0), 
  (283216500,21493273942372,0), (287809200,18872817103372,0), (302880179,9804362688236,1), (305941979,523578050111,1), (312065579,7183905849236,0), (315365400,3150076069372,1), 
  (338090879,16573876188986,0), (344214479,23234203988111,1), (347276279,13953419349986,0), (350576100,16689103070872,1), (352107000,7408318432747,1), (353637900,23349430869997,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 14899716511058, [
  (218819,4785137496829,0), (654480,7247243082458,1), (2770319,23164730603704,0), (3742200,12764529457058,1), (6778080,11396299744208,1), (7654500,41104284901058,1), 
  (8043419,33124892940829,0), (12757619,23045146263829,0), (14798819,37748820749329,1), (15527819,30989705886829,0), (15697919,4190682010204,1), (18079319,7332803868079,1), 
  (22087080,21768941398583,1), (22453319,8814609818704,0), (22963500,9440431429808,1), (23182319,2055494956204,1), (26705700,7305244375808,1), (28066619,7213219528204,0), 
  (28528200,15546165188933,0), (30618000,35644999819808,0), (31006919,30395250400204,0), (31272480,27992526391208,1), (33388319,33537372258079,1), (34360200,33509812765808,1), 
  (35210819,16639585101829,1), (36182700,41750733578933,0), (37490040,39367019070758,1), (38491319,28260063346204,1), (38661419,1461039469579,0), (41042819,4603161327454,0), 
  (42865319,29741869296829,0), (43375619,33417787918204,1), (43837200,25918806843308,0), (45050580,16309656317333,1), (45416819,6084967278079,0), (46145819,41362347541204,0), 
  (46581480,38365168045583,1), (51030119,4483576987579,1), (53071319,19187251473079,0), (53362800,9019286580683,0), (53581500,30185714738558,1), (53800319,12428136610579,1), 
  (53970419,27665607859579,1), (54235980,22533241309958,0), (57323700,28050527684558,0), (58684619,17585861182579,1), (60725819,32289535668079,0), (61236000,14353788002933,1), 
  (61624919,40767892054579,0), (61890480,6701314574333,0), (64006319,1873518786829,1), (71660819,14975802981829,1), (72632700,38423169338933,0), (73483319,40114510951204,1), 
  (74455200,4627595026433,1), (75668580,37054939626083,0), (76034819,16457608932454,0), (77199480,17073956228708,1), (80287200,22591242603308,0), (81137819,11180300020579,1), 
  (83980800,29764569889433,0), (84199500,8894502921683,1), (84418319,22800778264954,1), (87941700,6759315867683,0), (88792319,24282584215579,0), (91071540,12616522172633,0), 
  (92072819,35903062459954,1), (92242919,9104038583329,0), (94624319,12246160441204,1), (95596200,32963884257683,0), (96446819,37384868410579,0), (96957119,41060787031954,1), 
  (97418700,41204805070808,1), (98632080,31595654544833,1), (99727319,6968851529329,0), (100162980,11614671147458,0), (104101319,8450657479954,1), (107163000,3435217840433,1), 
  (107381819,20071135724329,0), (112266119,25228860296329,0), (113941080,41968296199208,1), (115206419,6374396042704,0), (119920619,38331144491329,0), (120382200,35745519989558,0), 
  (121595580,26136369463583,0), (121689540,33361805481383,1), (121961819,10998323851204,1), (122690819,4239208988704,1), (122860919,19476680237704,0), (128036700,19913593253933,0), 
  (129250080,10304442727958,1), (129344040,17529878745758,1), (129616319,24100608046204,1), (130126500,40012427884808,0), (130345319,17341493183704,1), (130780980,32359954456208,0), 
  (132896819,35721086290579,1), (133868700,37877240830808,0), (134719319,18823299134329,1), (137270819,37202892241204,0), (137562300,3014072991308,1), (137781000,24180501149183,1), 
  (137999819,30443777378704,0), (138169919,3644753502079,1), (140551319,6786875359954,1), (141523200,22045314095183,0), (144559080,20677084382333,0), (145216800,29218641381308,0), 
  (145824419,16747037697079,1), (150538619,6667291020079,0), (152579819,21370965505579,0), (153090000,34553142803558,0), (153308819,14611850643079,0), (157682819,16093656593704,1), 
  (158654700,40658876562683,1), (159962040,38275162054508,0), (160234319,34473249700579,1), (160744500,18721216067933,1), (161133419,915110961454,0), (161398980,11068742639333,1), 
  (163514819,4057232819329,0), (167522580,15217799301083,1), (167616540,22443235318883,0), (167888819,5539038769954,0), (168180300,23759356300058,0), (168399000,2889289332308,1), 
  (168787919,14017395156454,1), (169053480,37273311029333,0), (171169319,17159517014329,0), (173502119,3937648479454,1), (175271040,6611308583258,1), (175834800,7927429564433,0), 
  (176272319,11882208102454,0), (176442419,27119679351454,1), (179795700,26958670668308,1), (180646319,13364014053079,0), (181618200,35199591481433,0), (183197819,31743607159954,0), 
  (183708000,13261930986683,1), (191751419,11287752615829,1), (192016980,31814025948083,0), (196927200,3535738010183,1), (198234540,1152023502008,0), (199405919,24390036810829,0), 
  (199671480,15982099212458,0), (202759200,21499385587058,0), (203609819,10634371512454,1), (204120119,14310290133829,1), (204581700,29740306400183,0), (205795080,20131155874208,0), 
  (206671500,7802645905433,1), (206890319,22254849756829,1), (207060419,37492321005829,1), (207325980,150172476833,0), (212236200,13908379664558,1), (213449580,4299229138583,0), 
  (214107300,12840786137558,1), (214544819,35357133951829,0), (214714919,8558110075204,1), (219429119,40514858523829,0), (221104080,30503797528583,1), (221198040,37729233546383,0), 
  (221980500,18175287559808,0), (222369419,21660394270204,1), (224750819,24802516128079,0), (227083619,11580647593204,1), (227545200,24281021318933,0), (229635000,2343360824183,1), 
  (230023919,34762678465204,0), (233377200,208173770183,0), (235199700,8449094583308,0), (236413080,40876439182958,1), (236779319,39386606273704,1), (237070800,7381501056308,0), 
  (237508319,32627491411204,0), (237678419,5828467534579,0), (237943980,20895455785583,1), (241031700,26412742160183,1), (242854200,34653662973308,1), (244433819,10452395343079,1), 
  (244725300,33586069446308,1), (245332919,18930751729579,0), (245598480,5063529049958,0), (248686200,10580815424558,1), (249536819,5175086431204,0), (250508700,18821736237683,1), 
  (251816040,16438021729508,0), (252987419,32033035924579,1), (255368819,35175157782454,1), (257191319,18277370626204,0), (257701619,21953289247579,1), (259742819,36656963733079,0), 
  (260471819,29897848870579,1), (260641919,3098824993954,1), (263995200,20953457078933,0), (265356119,35055573442579,1), (267125040,26810663383883,1), (267688800,28126784365058,0), 
  (267907500,7256717397308,0), (268561980,41640739094333,0), (272500319,2445443890579,1), (274685580,3753300630458,0), (274779540,10978736648258,1), (275051819,20825036997454,1), 
  (275343300,12294857629433,1), (275562000,33461285787308,0), (276216480,25808812358708,0), (280665119,19223646706954,1), (281126700,39567019546433,0), (282340080,29957869020458,1), 
  (282434040,37183305038258,1), (282706319,33927321192454,1), (283216500,17629359051683,1), (283605419,369182453329,0), (286958700,15494171997683,1), (288781200,23735092810808,1), 
  (289994580,14125942284833,0), (290360819,4993110261829,0), (290652300,22667499283808,1), (290871000,1797432316058,0), (291089819,40270490524954,0), (291259919,13471466648329,1), 
  (291525480,36181454013083,1), (295463819,41752296475579,1), (295974119,3391719971329,0), (296435700,7903166075183,1), (297649080,40330510674833,1), (298525500,28002000706058,1), 
  (298744319,11336279594329,1), (299179980,20349527277458,1), (302267700,25866813652058,1), (305397540,31724019957008,1), (305961300,33040140938183,1), (306398819,24438563789329,0), 
  (306568919,39676035038329,0), (309922200,10034886916433,1), (310772819,25920369739954,1), (311744700,18275807729558,0), (313324319,2263467721204,0), (314223419,10741824107704,1), 
  (318427319,39022653934954,0), (318937619,662077430704,1), (319399200,2443880993933,0), (320706540,60166485758,1), (320978819,15365751916204,0), (321270300,1376287466933,0), 
  (321489000,22542715624808,1), (321877919,23844108302704,1), (322143480,14890242196208,1), (324259319,26986230160579,0), (326081819,10088443004329,0), (326592119,13764361625704,1), 
  (328267080,19039298857958,0), (328633319,28468036111204,1), (329143500,6710788889183,0), (334246619,26866645820704,0), (334708200,12816522648308,1), (335921580,3207372122333,1), 
  (336015540,10432808140133,0), (336287819,41570320306204,0), (336798000,32915357279183,1), (337186919,8012181567079,0), (339568319,11154303424954,1), (342362700,39021091038308,1), 
  (343576080,29411940512333,1), (343670040,36637376530133,0), (343942319,12636109375579,0), (344233800,37953497511308,0), (347222819,24256587619954,1), (349555619,11034719085079,0), 
  (350017200,23189164302683,0), (352107000,1251503807933,0), (352495919,34216749957079,1), (354877319,37358871814954,1), (355849200,41152811879558,0), (356699819,20461084658704,1), 
  (358885080,39784582166708,1), (359980319,32081562903079,1), (360150419,5282539026454,0), (360415980,19803598769333,1), (362531819,8424660884329,0), (366539580,23952655431083,0), 
  (367416000,11624145462308,1), (367634819,3147351972454,1), (367804919,18384823221454,0), (374288040,15346164713258,0), (375070500,37828713852308,0), (375289319,16249636167454,1), 
  (375459419,31487107416454,0), (375724980,30176240423708,1), (377840819,34629229274329,1), (378812700,35693526798308,0), (379663319,17731442118079,0), (380173619,21407360739454,0), 
  (381942540,41550733103258,0), (382214819,36111035224954,1), (382506300,830358958808,0), (383113919,2552896485829,0), (383379480,14344313688083,1), (385495319,5695018343704,1), 
  (389503080,18493370349833,1), (389869319,7176824294329,1), (390598319,417709431829,1), (397157580,2661443614208,1), (397251540,9886879632008,0), (397815300,11203000613183,1), 
  (398688480,24716955342458,1), (400804319,31899586733704,1), (401776200,30234241717058,0), (403137119,18677718198829,0), (403598700,38475162530183,1), (405178319,33381392684329,0), 
  (405469800,37407569003183,1), (405907319,26622277821829,1), (406342980,8885028606833,0), (408458819,2965375803079,1), (412466580,13034085268583,1), (413124300,21575642267558,1), 
  (413731919,12925538140204,1), (417935819,41206367967454,0), (418907700,6811309058933,0), (420121080,39238653658583,1), (421651980,19257670261208,0), (424739700,24774956635808,0), 
  (425590319,12272157036829,1), (426100619,15948075658204,0), (426562200,33015877448933,1), (427775580,23406726922958,1), (427869540,30632162940758,0), (428141819,30651750143704,0), 
  (428652000,11078216954183,1), (429040919,39130106530204,1), (433755119,29050359853204,0), (435430080,7574800187333,0), (436695419,10195895599579,1), (441409619,116148922579,1), 
  (443450819,14819823408079,1), (443961000,21450858608558,0), (444179819,8060708545579,0), (444349919,23298179794579,0), (446731319,26440301652454,0), (449525700,27556592367683,0), 
  (450739080,17947441841708,1), (450833040,25172877859508,1), (451105319,27922107603079,0), (451396800,26488998840683,1), (451615500,5618931872933,1), (455357700,3483744818933,0), 
  (457180200,11724665632058,0), (458393580,2115515106083,1), (458759819,41024391798079,0), (459270000,31823500262933,1), (459658919,7466253058954,0), (463012200,29688313208933,1), 
  (463862819,35747082886204,0), (467143319,5331066004954,1), (467313419,20568537253954,1), (467578980,8339100098708,1), (470666700,13856386473308,1), (471517319,6812871955579,1), 
  (472027619,10488790576954,0), (474068819,25192465062454,0), (474579000,159646791683,0), (474797819,18433350199954,0), (475233480,34543668488708,0), (478321200,40060954863308,0), 
  (479171819,19915156150579,0), (479682119,23591074771954,1), (480143700,6265380550808,1), (481451040,3881666042633,1), (481723319,38294749257454,0), (482233500,26364215181683,1), 
  (482622419,4736610518329,1), (482887980,18711741753083,0), (485003819,7878732376204,0), (485975700,24229028127683,1), (486826319,33017440345579,0), (489011580,22860798414833,0), 
  (489105540,30086234432633,0), (489669300,31402355413808,0), (489888000,10532288446058,0), (490276919,17838894713329,1), (492658319,20981016571204,0), (497323800,15570428678183,1), 
  (497761319,15703707659329,1), (497931419,30941178908329,1), (500312819,34083300766204,0), (502135319,17185513609954,0), (504320580,33233440069208,1), (504414540,40458876087008,1), 
  (504686819,35565106716829,0), (505415819,28805991854329,0), (505585919,2006967977704,1), (505851480,13252456671833,1), (510300119,33963716426329,1), (511975080,17401513333583,1), 
  (512632800,25943070332558,0), (513505980,39457025061833,1), (515621819,18251374030579,1), (516593700,2937816310808,1), (518416200,11178737123933,0), (520287300,10111143596933,1), 
  (520724819,12974065118704,1), (520894919,28211536367704,0), (524248200,29142384700808,0), (525098819,14455871069329,0), (527284080,27774154987958,0), (527650319,32835464176204,1), 
  (528549419,41313820562704,1), (532753319,27558155264329,1), (533725200,21551378778308,1), (535596300,20483785251308,1), (535815000,41650213409183,1), (536203919,12379609632079,1), 
  (536469480,33997739980583,0), (542687040,3335737534508,0), (543250800,4651858515683,1), (544123980,18165813244958,1), (549034200,31924020432683,0), (550341540,29540305924508,0), 
  (550613819,30105821635579,0), (550905300,30856426905683,0), (551124000,9986359937933,0), (551512919,38584178022079,0), (553894319,41726299879954,0), (555716819,24828512723704,1), 
  (556688700,16092093697058,0), (557996040,13708379188883,0), (558268319,1171610704954,1), (558559800,15024500170058,1), (558778500,36190928327933,0), (559432980,28538454899333,0), 
  (563371319,37930796918704,1), (563881619,41606715540079,0), (564343200,260166961433,0), (566433000,20359001592308,1), (567087480,12706528163708,0), (571025819,8996585988079,1), 
  (573305040,24081020843258,1), (573868800,25397141824433,1), (574306319,20617064232454,1), (574476419,35854535481454,0), (576857819,38996657339329,1), (577829700,2391887802683,1), 
  (581231819,40478463289954,0), (581960819,33719348427454,0), (582130919,6920324550829,1), (585484200,28596456192683,0), (588520080,27228226479833,0), (588614040,34453662497633,0), 
  (588886319,11544252359329,0), (589396500,14899716511058,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 26739521901766, [
  (2332800,34198145160391,0), (5103000,46490935362391,0), (6577319,49368140631608,0), (7144319,47411507972858,1), (7230719,44495697219233,1), (7873319,5630979327233,0), 
  (15811319,33208923422858,1), (17436719,9276309361733,1), (18484200,45755876066266,1), (22453319,49553227504733,0), (23587200,10536488208766,0), (23825880,26340237893566,0), 
  (26989319,33900166234733,0), (28285319,45133806248483,0), (31363200,35398565737516,1), (32745719,11418028893608,1), (36223319,17740949025983,0), (36466200,179177880016,0), 
  (37848719,48779136282983,1), (47401319,18432191837858,0), (48697319,29665831851608,0), (52504319,822497909108,0), (55747440,45106485551416,0), (56635319,2272974629108,1), 
  (58465800,31580487954766,1), (59081519,33096360385733,1), (61738319,39634082018483,0), (68671800,16112513557891,0), (71442000,28405303759891,1), (72916319,40325324830358,0), 
  (74855880,3971167227316,0), (77290200,48248882928766,0), (79493519,17628385988858,0), (82393200,13029495071266,1), (84041280,50517871720066,0), (88225319,42467044362233,0), 
  (89521319,53700684375983,1), (93895319,22900717774733,0), (94247280,35049897323191,0), (94624319,36090990447233,1), (99084719,2375213092358,1), (106777440,22737414885166,0), 
  (107163000,1752794029891,0), (111880440,42488828345791,1), (113740319,9389376036608,0), (114307319,7432743377858,1), (114393719,4516932624233,0), (119496719,41878040013608,1), 
  (119701800,48714244209766,0), (124599719,24268346084858,0), (125647200,20769148194391,1), (129616319,9574462909733,1), (130988880,1353510021691,1), (133423200,45631225723141,0), 
  (134152319,48892202957858,0), (134719319,46935570299108,1), (135448319,5155041653483,1), (139908719,26410065616733,0), (140729519,26195264116358,0), (143386319,32732985749108,0), 
  (143629200,30163251326266,0), (145277280,12680826656941,0), (154564319,33424228560983,1), (155131319,31467595902233,1), (160320719,10942091219858,0), (162910440,20119757679541,0), 
  (165423719,48303198609233,1), (166244519,48088397108858,1), (168399000,18886550284891,0), (170731800,26345173543516,1), (171574200,33619465385641,0), (173502000,38637963745516,0), 
  (175543319,15999621505358,1), (175834800,46096587004141,0), (176272319,29189894177858,1), (179350200,3510741596266,1), (180079319,346560235358,1), (180732719,50444918141108,0), 
  (181780200,18151490988766,1), (182018880,33955240673566,1), (189556200,43013568517516,1), (194659200,7794180660016,1), (195388319,2488279767233,1), (196307280,45282557308816,1), 
  (204622319,41299863876608,0), (207068519,17152448315108,0), (214326000,31736867476141,0), (216658800,39195490734766,0), (219429000,51488280936766,1), (221761800,3976102877266,1), 
  (222842880,27054144404191,0), (227480519,1684473918233,0), (229635000,36020306539891,0), (231762719,39260382807983,0), (233048880,11586170007316,1), (238151880,31337583467941,1), 
  (240586200,20644497851266,0), (241315319,8913438362858,0), (242611319,20147078376608,0), (243016200,35285247243766,0), (247071719,41402102339858,1), (247892519,41187300839483,1), 
  (250549319,47725022472233,0), (252174719,23792408411108,1), (257543280,7445512245691,0), (263023319,4679103979733,1), (270961319,32257048075358,0), (273407519,8109632513858,1), 
  (275176440,14884443268291,0), (276064319,14647354146608,1), (280665000,13651235873641,0), (286513200,33494815042516,0), (288943200,48135564435016,0), (289181880,8968512801691,0), 
  (292998719,47827260935483,1), (294046200,12916176577516,0), (301822200,37778254106266,0), (303470280,20295829436941,0), (303847319,28713956504108,1), (308573280,40047242897566,1), 
  (311785319,1321099281608,1), (313410719,32359286538608,1), (316888319,38682206670983,1), (318513719,14749592609858,1), (321103440,27734760459541,1), (328633319,37416816824108,0), 
  (328719719,34501006070483,1), (328924800,33960176323516,1), (329362319,50607089496608,1), (331695000,46252966525516,1), (333822719,16891312141733,1), (334027800,53711589784141,1), 
  (336798000,11033578668016,1), (337300319,23214232274108,1), (338925719,54252419531108,0), (340211880,41570243453566,0), (345314880,6350855596066,0), (347749200,50628571297516,0), 
  (348478319,23905475085983,0), (349045319,21948842427233,1), (350179200,10298519371891,0), (352852200,15409183440016,1), (359337719,38784445134233,0), (364706280,37429585691941,1), 
  (369457319,6480868030358,1), (370186319,19671140702858,0), (382339440,44868516714541,0), (382725000,23883895859266,0), (383227319,29639390869733,1), (385057800,31342519117891,1), 
  (387828000,43635309319891,1), (394405319,30330633681608,1), (395058719,25458190269233,1), (396344880,38952586247941,1), (400161719,7848496340483,1), (400982519,7633694840108,1), 
  (401209200,42900250023766,0), (401447880,3733198390441,0), (403882200,48010914091891,0), (405530280,30528489422566,1), (410633280,50279902883191,0), (411010319,43705993227233,0), 
  (414817319,14862659284733,0), (416113319,26096299298483,0), (421394519,47136521761358,0), (428266440,2748032587666,0), (428652000,36734213050516,0), (433369440,22499446048291,1), 
  (433755000,1514825193016,0), (435229319,54365486205983,1), (436525319,10628324901608,0), (440985719,31883348864858,0), (441190800,28724861912266,1), (442271880,51802903439191,1), 
  (446088719,14273654936108,1), (454912200,25641843425641,1), (457342200,40282592818141,0), (460015200,45393256886266,0), (461397719,16415374467983,0), (464875319,22738294600358,0), 
  (465118200,10173869028766,0), (466500719,53776481857358,0), (487733519,38093705960108,0), (493301880,29433832772941,0), (497323800,26107204706641,1), (502221719,40450226992358,0), 
  (503269200,53132910009391,0), (512693280,5541761550691,1), (516148200,42775599680641,0), (517444319,45507757277858,0), (518173319,3727228632233,1), (522899280,45044588471941,0), 
  (526111319,31305172727858,1), (527736719,7372558666733,0), (528002280,9825200614441,1), (528557519,7157757166358,0), (531214319,13695478799108,0), (542959319,12430088952233,1), 
  (543045719,9514278198608,1), (544331880,7064762106691,1), (546021000,51250312099891,0), (548148719,46875385587983,1), (548969519,46660584087608,1), (553251719,29265691659233,1), 
  (554299200,30763839343141,1), (558268319,14571808484108,1), (559402200,50515252803766,1), (559640880,11348201170441,0), (563371319,51932915873483,0), (564100319,10152387227858,0), 
  (567178200,20406529014391,1), (569381519,31192609690733,1), (572038319,37730331323483,1), (572281200,40157942475016,1), (573663719,13797717262358,1), (584512319,49655214149108,0), 
  (586459440,10363035367666,1), (588319319,20811880206608,0), (591562440,30114448828291,0), (592450319,22262356926608,1), (597051000,28881241433641,1), (597553319,4652662997858,1), 
  (599383800,36339864692266,0), (600464880,4447104901066,1), (602154000,48632654894266,1), (604195319,20996967079733,1), (604486800,1120476834766,1), (605329200,8394768676891,1), 
  (605567880,24198518361691,0), (608002200,13505432745016,1), (613105200,33256846205641,0), (615308519,37617768286358,0), (615773880,8730543964816,1), (617965319,44155489919108,1), 
  (624607319,5528992682858,1), (625336319,18719265355358,0), (629143319,44846732730983,0), (629710319,42890100072233,1), (630439319,1109571426608,1), (635165280,39809274060691,0), 
  (642592440,7745378162041,0), (642978000,41731558624891,0), (645310800,49190181883516,1), (647695440,27496791622666,0), (648081000,6512170767391,1), (650208719,24506314921733,0), 
  (650413800,13970794026016,1), (650851319,40612398347858,1), (651494880,37048835552941,0), (653184000,26263584228016,0), (655311719,6896620992983,0), (655516800,33722207486641,0), 
  (656132519,6681819492608,1), (658287000,46014997688641,0), (661462200,5777111471266,1), (666803880,41332274616691,0), (669238200,30639189000016,0), (669967319,13910783937233,0), 
  (670534319,11954151278483,1), (671668200,45279938392516,1), (675723719,46399447914233,0), (676544519,46184646413858,1), (679201319,52722368046608,0), (680826719,28789753985483,1), 
  (681092280,52659591251941,1), (693622440,40347108813916,0), (698725440,5127720956416,0), (699613319,37254393649733,0), (701238719,13321779588608,0), (702059519,13106978088233,0), 
  (703828440,24879134417041,1), (704214000,3894513561766,1), (706546800,11353136820391,0), (711358319,35989003802858,0), (712087319,49179276475358,0), (712492200,38378842123141,0), 
  (712730880,54182591807941,1), (714420000,43397340483016,1), (715165200,43489506191266,1), (715894319,20335942532858,1), (716547719,15463499120483,1), (717833880,18963203950441,1), 
  (720268200,8270118333766,0), (722471519,52609805009483,1), (722698200,22910867726266,0), (725371200,28021531794391,0), (731770319,20521029405983,1), (732122280,30290520585691,1), 
  (736306319,4867968135983,1), (736873319,2911335477233,1), (737225280,50041934046316,0), (740437319,6318444855983,1), (742062719,37356632112983,0), (745540319,43679552245358,0), 
  (752473800,24203454011641,0), (754858440,2510063750791,0), (756718319,44370795057233,1), (757371719,39498351644858,1), (757576800,43954867472266,0), (758014319,633633752858,1), 
  (758657880,12062107681066,1), (763295519,21673856215733,0), (763760880,31813521141691,1), (765952319,28211577848483,0), (768625200,35761184917516,0), (772594319,44555881930358,1), 
  (773728200,541797060016,0), (773966880,16345546744816,1), (776401200,5652461128141,1), (777130319,28902820660358,0), (777697319,26946188001608,0), (781504200,25403874588766,0), 
  (782886719,6420683319233,1), (783707519,6205881818858,0), (793358280,47424276840691,0), (797542319,13434846263483,1), (800785440,15360380942041,0), (802645319,50795953652858,1), 
  (808606800,21585796806016,1), (811377000,33878587008016,0), (811879319,34636736444108,1), (813709800,41337210266641,0), (814790880,9444450475441,0), (818521319,50981040525983,0), 
  (819893880,29195863936066,0), (822328200,18502778319391,1), (823057319,35327979255983,1), (823710719,30455535843608,1), (824758200,33143527711891,0), (824996880,48947277396691,0), 
  (829634519,12631040414483,0), (829861200,52894941172516,0), (832291319,19168762047233,0), (834182280,40523180571316,0), (838366319,37469698787858,1), (838933319,35513066129108,0), 
  (839285280,5303792713816,1), (844036319,17903372200358,1), (844388280,25055206174441,0), (849491280,44806619635066,1), (850046519,52133867335733,1), (852703319,3700787650358,0), 
  (856918440,12742723736416,0), (857304000,46728904199266,1), (862021440,32494137197041,0), (862407000,11509516341766,0), (864448319,2435397803483,0), (865177319,15625670475983,0), 
  (869842800,38719553061016,1), (870458519,36665892938858,0), (870923880,6826793269816,1), (872613000,51012343263016,1), (873115319,43203614571608,1), (874740719,19271000510483,1), 
  (875788200,10774457045641,0), (879757319,4577117335358,0), (884293319,43894857383483,0), (884860319,41938224724733,0), (890049719,21412720042358,1), (895152719,3803026113608,1), 
  (900521280,22437548968816,1), (907948440,45344454388291,1), (913051440,10125066530791,0), (913939319,12267665777858,1), (915564719,43305853034858,0), (915769800,51569870252266,1), 
  (918154440,29876479991416,1), (919042319,49628773167233,1), (923643000,28643272596766,0), (925684319,11002275930983,0), (926818200,43376187697516,0), (928746000,48394686057391,1), 
  (930873719,45447572566733,0), (932159880,23960549524816,0), (935976719,27837878637983,1), (937024200,27908213300641,0), (937262880,43711962985441,1), (941345280,15536452699441,0), 
  (944800200,52770290829391,1), (946096319,50505102852233,0), (946448280,35287866160066,0), (951551280,68478302566,0), (951928319,46085681595983,1), (956654280,19819891763191,1), 
  (957209519,12155102740733,1), (959866319,18692824373483,1), (964081440,42726797182666,0), (964467000,21742176327391,0), (966799800,29200799586016,1), (969184440,7507409325166,0), 
  (969570000,41493589788016,1), (971697719,14511623772983,1), (971902800,48952213046641,0), (972983880,17059453255441,1), (976800719,51872731162358,1), (977005800,13732825189141,0), 
  (977621519,51657929661983,0), (979776000,26025615391141,1), (980278319,3224849976608,0), (982951200,40758530491891,0), (986920319,19569154058483,1), (988292880,21342892319191,1), 
  (991456319,3916092788483,0), (992023319,1959460129733,0), (997212719,36404756765483,1), (1000690319,42727676897858,1), (1000933200,50152633623766,1), (1002315719,18795062836733,0), 
  (1007684280,52421622415066,0), (1012435319,41462287050983,1), (1013164319,54652559723483,1), (1016971319,25809225780983,0), (1017624719,20936782368608,0), (1020214440,40109139977041,0), 
  (1023548519,3112286939483,1), (1025317440,4889752119541,0), (1025703000,38875932582391,1), (1028878200,53608847683141,1), (1030806000,3656544724891,0), (1032847319,25994312654108,0), 
  (1035909000,23407958185516,0), (1037383319,10341251384108,0), (1038036719,5468807971733,1), (1039322880,53944622971066,1), (1041757200,43251537354391,0), (1044187200,2921485428766,1), 
  (1046617319,49152835493483,1), (1048508280,45520526145691,0), (1053259319,10526338257233,1), (1053611280,10301138288191,0), (1057795319,49844078305358,1), (1058714280,30052551748816,1), 
  (1061926319,51294555025358,0), (1063551719,27361940964233,1), (1063817280,49803965209441,1), (1068654719,9752247035483,1), (1071244440,17740069310791,1), (1081836000,36258275376766,1), 
  (1084784519,11679165066983,1), (1085249880,11824138844191,0), (1089066719,49255073956733,1), (1090114200,15771802620016,1), (1090352880,31575552304816,1), (1094083319,34561190781608,0), 
  (1095217200,35523216080641,1), (1097890200,40633880148766,0), (1099915319,30141769525358,0), (1100320200,303828223141,1), (1102993200,5414492291266,1), (1104375719,51396793488608,0), 
  (1108096200,25165905751891,1), (1109478719,33787099559858,1), (1109744280,7683481082566,1), (1119031319,3440155114733,1), (1119598319,1483522455983,0), (1122274440,50341799962666,0), 
  (1124134319,40801262504108,1), (1124787719,35928819091733,0), (1132480440,34873825565791,1), (1132866000,13889204710516,0), (1136041200,28622119811266,1), (1137969000,33640618171141,1), 
  (1140010319,40986349377233,1), (1140301800,41099241429766,1), (1140739319,54176622049733,0), (1141144200,48373533271891,0), (1143072000,53392031631766,0), (1143817200,53484197340016,0), 
  (1145199719,20460844694858,0), (1146485880,28957895099191,1), (1148920200,18264809482516,1), (1151123519,2636349265733,1), (1153780319,9174070898483,1), (1154023200,38016222943141,1), 
  (1155671280,20533798273816,0), (1160774280,40285211734441,1), (1165525319,7908681051608,1), (1166254319,21098953724108,1), (1169089319,11315790430358,0), (1170714719,42353977687358,0), 
  (1171535519,42139176186983,1), (1174192319,48676897819733,0), (1175817719,24744283758608,1), (1178793000,26739521901766,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 26637465583354, [
  (145800,49559530499104,1), (340319,55037579361077,0), (583319,47671877267327,1), (848880,10112758459429,0), (1701000,2919904841479,1), (1869480,11762675728429,1), 
  (2041319,3477664704827,0), (2109240,67101686605579,1), (2284319,75514231181702,0), (2549880,65797466288179,0), (3402000,58604612670229,0), (3547800,2124409015354,1), 
  (3570480,67447383557179,1), (3742319,31320018619202,1), (3985319,23954316525452,0), (4228200,56159199575104,0), (5686319,51796670439827,0), (5929200,32441638833229,0), 
  (7144200,38186886466354,0), (7144319,7602457877327,0), (7387319,236755783577,1), (8845200,14469325724479,1), (8845319,35444811791702,1), (9088319,28079109697952,1), 
  (9331200,64408785920104,1), (9353880,50329491891304,0), (10546319,63287165706077,1), (10614240,27916151466829,0), (10789319,55921463612327,1), (11054880,26611931149429,0), 
  (12052800,42341142447229,1), (12075480,28261848418429,1), (12247319,11727251049827,0), (12315240,4198590724954,1), (12490319,4361548956077,0), (12755880,2894370407554,0), 
  (13776480,4544287676554,1), (13948319,39569604964202,0), (14016240,59883298553704,1), (14191319,32203902870452,0), (14434200,72658372265104,1), (15477480,60228995505304,1), 
  (15649200,78403619898229,1), (15649319,67411958878577,0), (15892319,60046256784827,1), (17010000,27668663876479,0), (17155800,50590728792229,1), (17350319,15852044222327,1), 
  (17593319,8486342128577,0), (18711000,3951103134604,1), (19051319,43694398136702,1), (19294319,36328696042952,1), (20412000,59635810963354,0), (20752200,7250937672604,1), 
  (20752319,71536752051077,0), (21260880,43111103839429,0), (22281480,44761021108429,1), (22453200,62935645501354,1), (22453319,19976837394827,1), (22961880,19393543097554,0), 
  (23814000,12200689479604,1), (24222240,76382471243704,1), (24397319,40453489215452,0), (24662880,75078250926304,1), (25683480,76728168195304,0), (25855200,15500524017604,1), 
  (25855319,75661545223577,1), (25923240,52664910501829,1), (26098319,68295843129827,1), (26341200,65439984213229,1), (26363880,51360690184429,0), (27384480,53010607453429,1), 
  (27556200,71185231846354,0), (27556319,24101630567327,1), (27624240,28947349759954,0), (27799319,16735928473577,0), (28042200,41722423471354,1), (28064880,27643129442554,1), 
  (29085480,29293046711554,1), (29257200,47467671104479,0), (29257319,51943984481702,0), (29500319,44578282387952,0), (29743200,18004862729479,1), (29765880,3925568700679,0), 
  (30763800,19654779998479,1), (30958200,23750110362604,1), (31201319,72420636302327,0), (32487480,61260193798429,0), (32659200,32549620729,1), (32727240,37196936104954,1), 
  (33145200,49972009816354,1), (33167880,35892715787554,1), (34360319,56068777654202,1), (34603319,48703075560452,1), (35721000,4982301427729,0), (35889480,13825072314679,0), 
  (36061319,4508862997952,1), (36304319,76545429474827,0), (37422000,60667009256479,0), (37762200,8282135965729,1), (37762319,32351216912327,0), (38005319,24985514818577,0), 
  (38248200,58221596161354,1), (38270880,44142302132554,0), (39123000,36949448514604,1), (39268800,59871513430354,0), (39291480,45792219401554,1), (39463200,63966843794479,0), 
  (39463319,60193570826702,0), (39706319,52827868732952,1), (39949200,34504035419479,1), (40969800,36153952688479,0), (41164200,40249283052604,1), (41164319,8633656170452,1), 
  (41407319,1267954076702,1), (41650200,10786474677604,1), (41672880,76109449219429,1), (42525000,68916595601479,1), (42670800,12436391946604,1), (42865200,16531722310729,0), 
  (42865319,36476010084827,1), (43108319,29110307991077,1), (43351200,66471182506354,1), (44226000,45199034859604,1), (44371800,68121099775354,1), (44566319,64318363999202,1), 
  (44634240,29978548053079,0), (45074880,28674327735679,0), (46072800,44403539033479,0), (46095480,30324245004679,1), (46267200,48498869397604,0), (46267319,12758449342952,1), 
  (46335240,6260987311204,0), (46510319,5392747249202,0), (46753200,19036061022604,1), (47628000,77166181946479,1), (48211319,33235101163577,0), (49329000,53448621204604,1), 
  (49497480,62291392091554,1), (49669200,1063747913854,1), (49669319,68443157171702,1), (49737240,38228134398079,1), (49912319,61077455077952,0), (50155200,51003208109479,1), 
  (50177880,36923914080679,0), (51175800,52653125378479,1), (51370200,56748455742604,0), (51370319,16883242515452,1), (51438240,14510573656204,0), (51613319,9517540421702,1), 
  (51878880,13206353338804,0), (52876800,28935564636604,0), (53071319,44725596429827,0), (53314319,37359894336077,0), (53557200,3568086625729,0), (53579880,68891061167554,0), 
  (54432000,61698207549604,0), (54577800,5218003894729,0), (55015319,65202248250452,0), (56473319,21008035687952,1), (56541240,22760160001204,1), (56716319,13642333594202,0), 
  (58002480,23105856952804,1), (58174200,41280481345729,1), (58174319,48850389602327,0), (58660200,11817672970729,1), (59535000,69947793894604,1), (59680800,13467590239729,0), 
  (59703480,78790564781554,1), (59875319,76692743516702,1), (60118319,69327041422952,0), (61404480,55073004039679,0), (61576200,73247628432604,0), (61576319,25132828860452,1), 
  (61819319,17767126766702,0), (62084880,29705526028804,0), (62937000,22512672410854,1), (63082800,45434737326604,1), (63277319,52975182774827,1), (63345240,7292185604329,1), 
  (63520319,45609480681077,1), (64638000,78197380239604,0), (64978319,1415268118577,1), (65221319,73451834595452,1), (66922319,21891919939202,1), (68040000,30762258755854,0), 
  (68185800,53684323671604,1), (68380319,57099975947327,1), (68866200,28316845660729,0), (70081319,5540061291077,1), (70324319,77576627767952,1), (70567200,4599284918854,1), 
  (71442000,62729405842729,1), (71610480,71572176729679,0), (71782319,33382415205452,0), (71850240,47508919036204,0), (72025319,26016713111702,0), (72290880,46204698718804,0), 
  (73311480,47854615987804,1), (73483200,66029240380729,1), (73483319,61224769119827,1), (73551240,23791358294329,0), (73726319,53859067026077,1), (74844000,15294284358979,1), 
  (75012480,24137055245929,1), (75184319,9664854463577,1), (75252240,73797552454,1), (75427319,2299152369827,1), (76545000,70978992187729,1), (76690800,14498788532854,1), 
  (76885200,18594118896979,0), (76885319,37507208377952,0), (77128319,30141506284202,0), (77393880,54454285063804,1), (78246000,47261431445854,1), (78391800,70183496361604,0), 
  (78586319,65349562292327,1), (78829319,57983860198577,1), (79072200,44816018350729,1), (80092800,46465935619729,0), (80287200,50561265983854,0), (80287319,13789647636077,0), 
  (80355240,8323383897454,0), (80530319,6423945542327,0), (80773200,21098457608854,0), (80795880,7019163580054,1), (81793800,22748374877854,1), (81988319,41632001550452,0), 
  (82056240,64008091726204,0), (83349000,55511017790854,0), (83494800,78433082706604,0), (83517480,64353788677804,1), (83689319,69474355464827,1), (83757240,40290530984329,0), 
  (83932319,62108653371077,0), (84197880,38986310666929,1), (85218480,40636227935929,1), (85390319,17914440808577,1), (85458240,16572970242454,1), (85633319,10548738714827,0), 
  (85876200,29348043953854,0), (85898880,15268749925054,0), (86751000,8075896307104,1), (86919480,16918667194054,1), (87091200,35093291586979,0), (87091319,45756794722952,0), 
  (87159240,72257678071204,0), (87334319,38391092629202,1), (87577200,5630483211979,1), (88792319,73599148637327,1), (89035319,66233446543577,1), (89278200,61315191040729,1), 
  (89300880,47235897011929,1), (90153000,40043043393979,0), (90321480,48885814280929,0), (90493319,22039233981077,0), (90736319,14673531887327,0), (91854000,16325482652104,0), 
  (92022480,25168253539054,1), (92194200,43342877931979,0), (92194319,49881587895452,1), (92702880,79203044098804,0), (93700800,15529986825979,1), (93895319,77723941809827,0), 
  (93963240,56789703674329,1), (94138319,70358239716077,0), (94403880,55485483356929,0), (95256000,48292629738979,0), (95596319,26164027153577,1), (96957000,24575068997104,0), 
  (97297319,54006381067952,1), (97540319,46640678974202,1), (97783200,22129655901979,0), (98826480,9700279142179,0), (98998200,27874903535104,0), (99241319,74483032888577,0), 
  (99506880,63735069701929,1), (100359000,56542216083979,0), (100699200,4157342793229,1), (100699319,30288820326077,1), (100942319,22923118232327,1), (101185200,54096802988854,0), 
  (101207880,40017508960054,1), (102060000,32824655342104,0), (102205800,55746720257854,1), (102228480,41667426229054,0), (102400200,59842050621979,1), (102400319,58131174240452,0), 
  (102643319,50765472146702,0), (102886200,30379242246979,1), (103761000,9107094600229,0), (104101200,36124489880104,1), (104101319,6571259584202,1), (104587200,6661681505104,0), 
  (105802319,34413613498577,0), (105870240,49571315622454,0), (106045319,27047911404827,0), (106288200,62346389333854,1), (106310880,48267095305054,0), (107163000,41074241687104,1), 
  (107308800,63996306602854,0), (107503319,62255967412952,0), (107571240,25853754880579,1), (107746319,54890265319202,1), (108864000,17356680945229,1), (109032480,26199451832179,0), 
  (109204200,44374076225104,1), (109204319,10696052756702,1), (109272240,2136194138704,1), (109447319,3330350662952,0), (109690200,14911267850104,0), (109712880,831973821304,0), 
  (110565000,73041388773979,1), (110733480,2481891090304,1), (111148319,31172704577327,1), (112411800,72245892947854,1), (112434480,58166598919054,1), (112606319,66380760585452,1), 
  (112849319,59015058491702,1), (113114880,32799120908179,1), (114135480,34449038177179,0), (114307319,14820845929202,1), (114550319,7455143835452,0), (114793200,23160854195104,1), 
  (115813800,24810771464104,1), (115836480,10731477435304,0), (116008200,28906101828229,0), (116008319,42663199843577,1), (116076240,66070488312454,1), (116251319,35297497749827,1), 
  (116494200,78845562023854,1), (117709319,70505553757952,0), (117777240,42352927570579,0), (118195200,55128001281979,0), (118217880,41048707253179,0), (119070000,33855853635229,1), 
  (119238480,42698624522179,1), (119410319,18945639101702,1), (119478240,18635366828704,0), (119653319,11579937007952,1), (121354319,39422290922327,0), (121597200,7692879798229,1), 
  (122472000,65823000722104,1), (122617800,9342797067229,0), (122640480,74665771609054,1), (122812319,74630346930452,0), (123055319,67264644836702,1), (124318800,65027504895979,0), 
  (124341480,50948210867179,1), (124513319,23070432274202,0), (125021880,25580732856304,1), (125874000,18387879238354,0), (126457319,43547084094827,0), (126700200,15942466143229,0), 
  (127575000,74072587067104,1), (127720800,17592383412229,0), (127743480,3513089383429,0), (127915200,21687713776354,0), (127983240,58852100260579,0), (128401200,71627173971979,1), 
  (128423880,57547879943179,0), (129616200,77372421605104,0), (129616319,27195225446702,1), (129859319,19829523352952,1), (130977000,26637465583354,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 84837281913502, [
  (3936600,57603248336752,0), (9185519,23766649924076,0), (12383280,114067507412977,0), (17607899,38070670079501,0), (22453319,61945250258951,1), (22963500,52081571426002,1), 
  (23997060,115926206229952,1), (26559900,55225426390252,0), (31298400,64480214432752,1), (42209100,45046892649877,0), (42367860,114943534915327,0), (44177519,28835986070951,0), 
  (45416819,45567395015201,0), (46960560,83170495742452,0), (54261900,31724503945252,0), (56541359,53326858877351,0), (63534899,5314959592001,0), (65172600,12291182162377,0), 
  (73619280,68755441238602,0), (77225400,125078278834627,1), (83470619,40045718104451,0), (86498399,115046589725126,1), (95683799,83273550552251,0), (103445100,125844311852377,0), 
  (106434119,23667862860701,1), (109461899,98668734481376,1), (110759400,103267135105252,0), (113068019,105811905716576,0), (118647299,66895695308501,1), (125431859,4193293146101,0), 
  (126408600,93088601364877,1), (126567360,36875758253452,0), (132425399,82290879237626,0), (141610799,50517840064751,0), (146469060,25302073881202,0), (149031900,90710779418377,0), 
  (152361119,117021637750076,0), (155388899,65913023993876,0), (160234319,89787604173326,0), (160744500,107766279254752,1), (164839860,24319402566577,1), (171995400,57955068930877,0), 
  (175324619,100643782506326,1), (178352399,49535168750126,1), (183197819,73409748929576,0), (183708000,75010568767252,0), (187537799,17762129577251,1), (187644600,47776535190502,1), 
  (203112360,11763046879702,1), (206161319,57031893685826,0), (210267900,45398713244002,1), (215006400,54653501286502,1), (215857019,2475438107201,0), (217285859,64791357547976,1), 
  (224279399,16779458262626,1), (225576900,65598068044627,0), (227885519,23922629497826,0), (229124819,40654038442076,1), (233464799,111115904466626,1), (238820519,112207068240326,1), 
  (244215119,51510216775076,0), (244944000,29698502592877,0), (245977560,93543137396827,0), (247242899,401603018876,0), (248540400,32842357557127,0), (250849019,7544774254076,0), 
  (252088319,24276183198326,0), (256428299,94738049222876,1), (263212859,32035647060476,1), (267907500,123052277482252,1), (268941060,60787426909327,0), (273812519,117276404387201,1), 
  (279391799,78360193979126,1), (283216500,17142146906002,0), (284747519,79451357752826,0), (286176359,15657791816726,1), (287311860,59804755594702,0), (296776019,100898549143451,1), 
  (298015319,117629958087701,1), (306180000,110495921795377,0), (307213560,48231071222452,0), (309139859,125389421949851,1), (316133399,77377522664501,1), (319739519,84520693899701,0), 
  (320978819,101252102843951,1), (325584360,47248399907827,0), (333872280,33816016718602,0), (336069119,112108281176951,0), (337478400,90138854314627,1), (343942319,84874247600201,1), 
  (348048900,101083421072752,0), (348547860,14492689420327,0), (353638019,30317792021576,1), (355066859,92633711462351,0), (363698100,90904887332377,0), (365666519,51764983412201,0), 
  (368449560,2919005048077,1), (371012400,68327710585252,0), (371245799,12848773004126,1), (376601519,13939936777826,1), (383758560,23118359848702,0), (385023899,28243956933251,1), 
  (386820360,1936333733452,1), (388630019,35387128168451,0), (389869319,52118537112701,0), (398714400,44826788140252,0), (407987399,11866101689501,1), (409284900,55771354898377,0), 
  (411593519,19009272924701,1), (422528519,107293711667201,0), (423957359,43500145731101,1), (427923119,46596860201951,1), (428652000,19871789446627,1), (430950899,121597731822626,0), 
  (432248400,23015644410877,1), (440136299,89824692649751,0), (444994560,103915779051202,0), (445492019,90915856423451,1), (450886619,30219004958201,0), (453914399,105219876578876,1), 
  (466924500,7315433759752,1), (469884359,10744435243601,0), (473850119,13841149714451,1), (475259400,19714076766502,1), (476877899,88842021335126,1), (481723319,112716601514576,0), 
  (482233500,27514788560377,0), (486328860,70177397249077,0), (491419019,58160145935951,1), (493484400,103813063613377,0), (494616780,56745014059852,1), (496813619,123572779847576,0), 
  (504686819,96338746270826,0), (505197000,120868563449752,1), (506230560,58603712876827,1), (509026799,40691126918501,1), (509133600,93634529873002,0), (515811359,104098210132976,0), 
  (517580280,23989303572352,1), (522804899,56086310847626,1), (524601360,57621041562202,1), (526411019,63229482082826,1), (529194060,25848002389327,0), (536495400,100511495969002,1), 
  (538774859,87720354889226,0), (544503060,46047357189952,1), (545768399,39708455603876,0), (547406100,81078174186127,1), (549374519,46851626839076,0), (554953799,7935416431001,1), 
  (555852780,11432947885477,0), (570528360,118219105964077,0), (573577319,47205180539576,0), (577917299,117667046564126,1), (578816280,104786722774852,0), (583273019,118758210337826,0), 
  (590430060,106645421591827,0), (591695399,6952745116376,0), (597731400,55199429794627,1), (600880799,101289191320376,1), (605739060,735291015577,1), (608800860,105662750277202,0), 
  (611631119,41683503628826,0), (617088780,92230367087977,1), (618265019,123827546484701,1), (619504319,14449470052076,1), (620694900,22443719307127,0), (630628859,22208933914226,1), 
  (636003900,42643074107752,1), (637622399,100306520005751,1), (642467819,124181100185201,0), (646914600,23209752324877,0), (647073360,93106394590327,1), (651666060,61333355417452,0), 
  (652163519,69624644606576,1), (658967400,9887363620252,0), (665431319,107803244941451,0), (665941500,17688075414127,0), (666975060,81532710218077,0), (669537900,20831930378377,0), 
  (669771299,52155625589126,1), (669878100,116563527214252,1), (670036860,60350684102827,1), (676555859,115562708803601,1), (678324780,46918300913602,0), (687155519,74693980753451,0), 
  (688905000,111041850303502,0), (689938560,48776999730577,1), (692501400,114185705267752,0), (692734799,35777770345376,0), (697239900,123440493310252,1), (703485119,102281568030701,1), 
  (706512899,51172954274501,1), (708309360,47794328415952,0), (715698299,19399915101626,1), (720203400,90684782822752,1), (729476399,34795099030751,1), (731272860,15038617928452,1), 
  (733082519,41938270265951,0), (739560780,1606234739227,0), (746423100,91450815840502,1), (750141000,65729784129127,0), (751174560,3464933556202,1), (756046019,25560415022201,0), 
  (765450000,85929138929752,0), (768409859,50051287828601,1), (769545360,2482262241577,1), (772375619,53148002299451,1), (777833280,115159364429227,0), (779009519,9182559778451,1), 
  (780248819,25913968722701,1), (781439400,45372716648377,1), (784588799,96375834747251,1), (788413500,53173428442252,1), (792009900,56317283406502,0), (795339119,36770147055701,0), 
  (798366899,111771018676376,1), (812908019,81089143277201,0), (814973400,23561572919002,1), (818302619,20392291811951,1), (821330399,95393163432626,1), (826686000,40617072755377,1), 
  (827719560,104461707559327,0), (835871519,64711288033451,0), (837300359,917722097351,1), (839069280,69847298254852,1), (845931600,33582393979252,1), (846090360,103479036244702,0), 
  (849649500,7861362267877,1), (850683060,71705997071827,0), (853479299,47242269016001,1), (857984400,20260005274627,1), (865992060,91905351872452,0), (868554900,31204572032752,0), 
  (868895100,826683491752,1), (870863519,69780624180326,0), (876442799,30864413772251,1), (877341780,57290942567977,1), (888955560,59149641384952,0), (893827019,53402768936576,0), 
  (895066319,70134177880826,1), (899406299,14486558528501,0), (900305280,24535232080477,1), (910156619,80990356213826,1), (910885500,88658781470377,0), (911919060,26393930897452,1), 
  (914481900,91802636434627,1), (919220400,101057424477127,1), (927725519,125309352435326,1), (929154359,61515786499226,1), (930131100,81624102694252,0), (933120119,64612500970076,1), 
  (938577780,11978876393602,1), (939754019,20647058449076,1), (940993319,37378467393326,1), (945333299,107840333417876,0), (952117859,45137931255476,1), (957492900,88501068790252,0), 
  (963956819,21000612149576,0), (964467000,96301780584127,0), (968403600,69067747007377,0), (968562360,12854903895952,1), (973155060,107191350099952,0), (973652519,92553641947826,0), 
  (979047119,31856790482576,1), (980456400,55745358302752,1), (986920319,4622756905826,1), (987430500,63546070096627,0), (991026900,66689925060877,1), (991525860,106208678785327,1), 
  (996616019,76175786704076,1), (998044859,12382220767976,1), (999813780,92776295596102,0), (1006834860,298548209077,1), (1008644519,97622978094701,1), (1010394000,30790359609127,0), 
  (1011427560,94634994413077,1), (1013990400,33934214573377,1), (1019579519,59797931460326,1), (1021008359,122113850901101,0), (1024974119,125210565371951,1), (1028001899,74101951615751,1), 
  (1029299400,54133569374002,1), (1038086280,80219939909227,0), (1047937619,108832710128201,1), (1048666500,18234003922252,1), (1052262900,21377858886502,0), (1055810819,81598676551451,1), 
  (1060150799,25951057199126,1), (1070901119,92454854884451,1), (1072663560,49322928238702,1), (1075226400,114731633775877,1), (1077535019,48489412363451,1), (1079964900,123986421818377,0), 
  (1086939000,5677648235377,1), (1090875600,104553100035502,1), (1091034360,48340256924077,1), (1101737819,48842966063951,1), (1102928400,91230711330877,1), (1106077799,119304832088501,1), 
  (1109902500,99031423124752,0), (1119855899,8590530640751,1), (1125211500,119230777925377,0), (1133899560,4010862064327,0), (1136462400,69419567601502,0), (1137594780,22351518047977,0), 
  (1141200900,78674355644002,0), (1147664819,16087255576451,0), (1156509900,98873710444627,0), (1158789359,23846719438601,1), (1160558280,115705292937352,1), (1167420600,79440388661752,1), 
  (1167579360,23227545550327,1), (1170628319,125818885709576,1), (1172172060,117563991754327,0), (1174734900,56863211914627,1), (1174968299,70171266357251,1), (1179473400,66117999957127,1), 
  (1180324019,71262430130951,1), (1181752859,7468864194851,0), (1188746399,85566450286376,0), (1190043900,77062566715252,1), (1190384100,46684678174252,1), (1192352519,92709621521576,1), 
  (1197931799,53793411113501,1), (1198830780,103148937250477,1), (1202436900,33362289469627,0), (1203287519,54884574887201,0), (1209411000,41163001263502,0), (1213007400,44306856227752,0), 
  (1213506360,83825609952202,1), (1215316019,76331766277826,0), (1220895299,37415555869751,1), (1221794280,70393226762977,0), (1226251019,38506719643451,1), (1227679859,100822639084226,0), 
  (1233408060,72251925579952,0), (1234673399,52810739798876,1), (1240709400,20805933782752,0), (1247683500,28606645576627,0), (1249214519,22128864399701,0), (1250643359,84444783840476,1), 
  (1251620100,1372611999877,0), (1254609119,87541498311326,0), (1257636899,36432884555126,1), (1260066780,57836871076102,0), (1262482319,60307464734576,0), (1270647000,121960420466002,0), 
  (1271680560,59695569893077,1), (1274243400,125104275430252,1), (1284206519,27198200546576,1), (1285445819,43929609490826,1), (1285956000,16050289889752,0), (1290051360,58712898578452,0), 
  (1295141519,115482639289076,0), (1297206900,92348564942752,1), (1308409319,27551754247076,1), (1312856100,82170031202377,0), (1313014860,25957188090952,0), (1318105019,99104784045326,0), 
  (1326527399,113408804200751,0), (1331372819,11173899003326,0), (1331883000,76648354291627,0), (1335479400,79792209255877,0), (1340217900,89046997298377,0), (1341068519,82726928801576,1), 
  (1348225560,34582858519327,0), (1349490899,97030948957001,0), (1350788400,99991564056502,0), (1351128600,69613675515502,1), (1354336319,120905529136451,0), (1359575280,126077934591727,1), 
  (1363181400,56291286810877,1), (1364032019,66349073557826,0), (1373751900,67235853569002,0), (1374250860,106754607293452,0), (1376060519,87796264948451,1), (1381639799,48880054540376,0), 
  (1388424359,112287137754851,0), (1392390119,115383852225701,1), (1393119000,31336288117252,1), (1404603299,32502199296626,0), (1409959019,33593363070326,0), (1412364600,24301609341127,1), 
  (1412523360,94198251606577,1), (1420811280,80765868417352,0), (1423226819,71771963405201,1), (1431391500,18779932430377,1), (1434351359,79531427267351,1), (1438317119,82628141738201,0), 
  (1444951019,38662699217201,0), (1446700500,38979287231002,0), (1450637100,11745253654252,0), (1450795860,81641895919702,0), (1455886019,837652582826,0), (1457951400,115277562284002,0), 
  (1461280619,66250286494451,1), (1469153819,39016252917701,1), (1469664000,6223576743502,0), (1487271899,124873302871376,1), (1490878019,5906988729701,1), (1492117319,22638397673951,0), 
  (1493661060,37312501059952,1), (1508970060,57511855860577,0), (1510235399,108495447627626,0), (1519420799,76722408454751,0), (1520319780,22897446556102,0), (1523925900,79220284152127,1), 
  (1524776519,77813572228451,1), (1530171119,17116720763201,1), (1531933560,24756145373077,1), (1533198899,92117592383876,0), (1534496400,90164850910252,1), (1536805019,99260763619076,0), 
  (1538044319,115992172563326,1), (1542384299,60344553211001,1), (1543283280,116251221445477,1), (1549168859,123751636425476,0), (1554897060,118109920262452,0), (1559768519,82882908375326,0), 
  (1565347799,43966697967251,0), (1569172500,74464640259127,1), (1572132359,107373781181726,0), (1573109100,47230606682377,1), (1573267860,117127248947827,1), (1581555780,103694865758602,1), 
  (1582732019,66505053131576,1), (1585161900,33908217977752,1), (1588311299,27588842723501,0), (1592136000,41708929771627,1), (1595732400,44852784735877,0), (1602089399,42984026652626,0), 
  (1611381600,34674250995502,0), (1611540360,104570893260952,0), (1616630519,12302151253451,0), (1619828280,91138510071727,1), (1629898319,50480751588326,0), (1634004900,32296429049002,1), 
  (1634345100,1918540508002,1), (1634503860,71815182773452,1), (1638743400,41551217091502,0), (1641022859,58240215450476,0), (1642791780,58382799584227,1), (1649654100,22117895308627,0), 
  (1649812860,92014537574077,1), (1651622519,17371487400326,0), (1652861819,34102896344576,1), (1653372000,122506348974127,0), (1654405560,60241498401202,1), (1657201799,104564762369126,0), 
  (1661706900,8795506604002,1), (1662557519,105655926142826,0), (1663986359,41862360206726,1), (1667952119,44959074677576,0), (1672277400,19740073362127,1), (1672776360,59258827086577,0), 
  (1674586019,993632156576,1), (1675825319,17725041100826,0), (1680165299,88186907125376,1), (1690915619,28581219433826,1), (1691644500,109949993287252,0), (1693943399,103582091054501,1), 
  (1695240900,113093848251502,0), (1695739860,26503116599077,0), (1697549519,110725262289701,0), (1704027780,13070733409852,1), (1708484519,72900215655326,0), (1710890100,102915314511127,0), 
  (1715641560,14929432226827,1), (1726092299,55431196637876,1), (1729917000,97393637600377,0), (1730950560,35128787027452,0), (1731448019,56522360411576,0), (1745906400,56837215319002,0), 
  (1755840359,102460424608601,0), (1756476900,67781782077127,0), (1759806119,105557139079451,0), (1761215400,77036570119627,1), (1762833899,54448525323251,0), (1766440019,61591696558451,0), 
  (1767679319,78323105502701,0), (1768189500,84837281913502,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 118868530041739, [
  (9720,114482731049164,1), (510300,77778310996864,1), (5867759,2865452107757,1), (7144319,79180942684082,0), (13522259,9962522713382,1), (13787820,13922699852539,1), 
  (18472860,43828836838264,0), (22453319,93375083895332,0), (23473800,120360734630614,1), (25660800,16322358939364,1), (35623919,1496182531082,0), (43278419,8593253136707,0), 
  (46437300,36833672887489,0), (47202059,41189633378132,0), (47321939,21149955444857,1), (48624300,58904782573114,1), (59714820,99087547120039,1), (62511059,55383774589382,1), 
  (63350219,41215514433332,0), (64399860,2884198728889,0), (68890500,120506315566114,0), (68900220,116120516573539,0), (70165559,62480845195007,1), (71587800,101487206206864,0), 
  (76034819,16945092757832,0), (82412759,73836158164007,0), (82678320,15560485376914,0), (83689319,24042163363457,1), (87363360,45466622362639,1), (91343819,31139233969082,0), 
  (91854000,36979253822989,1), (100869419,67995474139832,1), (108523919,75092544745457,1), (114817500,79561677456739,1), (114827220,75175878464164,1), (116178419,82189615351082,1), 
  (116212439,85023590895482,1), (117514800,60542568097489,1), (123866939,92120661501107,0), (128605320,100725332644414,0), (131521439,99217732106732,0), (137790720,117758302097914,1), 
  (138291300,81053882045614,0), (139895219,112186220489582,1), (142786919,100855171009832,0), (160234319,95012869419707,1), (160744500,38617039347364,0), (160754220,34231240354789,0), 
  (166612259,25794449449007,1), (167888819,102109940025332,1), (174266759,32891520054632,0), (175543319,109207010630957,1), (179217360,89686831520764,0), (181921259,39988590660257,1), 
  (183197819,116304081236582,1), (185068919,19953765424832,0), (186405300,62180353621864,0), (198142200,125981198604739,1), (200411939,36981882180482,1), (202180860,6159769777639,0), 
  (204022919,31522250477957,0), (206681220,119396087622289,0), (207181800,82691667569989,1), (208032419,41244977241707,0), (208066439,44078952786107,0), (208785719,49950370563332,1), 
  (216440219,57047441168957,0), (230910059,85409842536257,1), (243157259,96765155505257,1), (243422820,61418480059414,1), (244069200,85036560495364,0), (248107860,91324617045139,0), 
  (267032700,1509498752239,1), (275571720,121033873146664,0), (276922919,105118612692332,0), (276956939,107952588236732,0), (278259300,106400562779989,0), (284491559,8979851398757,1), 
  (284611439,115049658842357,1), (289996200,44091922385989,1), (292146059,16076922004382,1), (294034860,50379978935764,1), (298525500,41892610396114,0), (300639719,9005732453957,1), 
  (301222800,22873501036864,0), (312313320,63056265583789,0), (312959700,86674346019739,1), (321489000,84475034029864,0), (321999300,43384814984989,0), (335011259,55820517395882,1), 
  (335276820,105638689217539,0), (336287819,6026522595332,1), (343942319,13123593200957,1), (344452500,947972286739,0), (344962800,85967238618739,0), (345813419,42882762766082,0), 
  (353467919,49979833371707,1), (357112919,47354177213582,1), (358886700,45729707910364,0), (361122419,57076903977332,1), (362925360,52017764460139,1), (364767419,54451247819207,0), 
  (367425720,39144596927914,0), (368691059,87047628060632,1), (369530219,72879367904582,1), (370113300,24511286561239,0), (372421919,61548318424832,1), (381203820,64694051108164,0), 
  (381850200,88312131544114,1), (384000059,101241769271882,0), (385888860,94600188093889,1), (390379500,86112819554239,0), (404167320,107276474741914,1), (408852360,11073126350764,0), 
  (411556259,681738075257,1), (412832819,76997228651582,0), (413343000,2585757811114,0), (427777200,47367493434739,0), (430012919,120950539427957,0), (436306500,45168181444864,0), 
  (436316220,40782382452289,1), (437701439,4772100201107,1), (439003800,26149072085614,1), (445355939,11869170806732,1), (448966919,6409539104207,1), (450740700,89949917068489,0), 
  (452890559,39005919345632,1), (453729719,24837659189582,0), (454779360,96237973618264,0), (459780300,46660386033739,1), (464275919,20603680315457,1), (473057820,108914260266289,0), 
  (482233500,4223543335489,0), (482243220,125947229719789,1), (482743800,89242809667489,1), (496021320,25387198523164,1), (497032319,28955519936582,0), (504686819,36052590542207,0), 
  (505206720,42420167976664,1), (505707300,5715747924364,1), (517857419,70283174554832,1), (525511919,77380245160457,0), (528670800,48298171558114,0), (529435559,109976625401882,1), 
  (529555439,89936947468607,0), (530857800,70369281243739,1), (533166419,84477315766082,0), (537090059,117073696007507,1), (537929219,102905435851457,1), (544744559,124170766613132,0), 
  (546633360,14348697399514,1), (553821300,112951704877489,1), (558268319,85732084781582,0), (565558200,50643064483489,0), (573577319,99926225992832,1), (574597800,7353533448739,1), 
  (576784800,29424643134364,0), (587875320,69607407681289,0), (590757419,17770051392332,0), (598411919,24867121997957,1), (602056919,22241465839832,0), (609711419,29338536445457,1), 
  (610838820,112189831315039,1), (613635059,61934916686882,1), (613754939,41895238753607,0), (614474219,47766656530832,1), (615523860,15986482923889,1), (617365919,36435607051082,0), 
  (622128719,54863727136457,0), (628944059,76129057898132,0), (629783219,61960797742082,1), (633802320,28662769571914,1), (642467819,37690376066582,0), (642978000,50081538017989,0), 
  (643488300,8991318973114,0), (648845759,94581441472757,1), (664154759,108775582684007,0), (665941500,92663961651739,0), (666451800,51573742606864,1), (678601919,93212171896082,0), 
  (680375700,11336211898489,1), (682611419,102934898659832,1), (682645439,105768874204232,1), (684414360,17624268448264,0), (686256419,100309242501707,0), (688914720,4751100916039,1), 
  (690180059,6796137366257,0), (691019219,118737362587082,0), (693910919,107406313107332,1), (698673719,125834433192707,1), (702692820,30300555096289,0), (703339200,53918635532239,0), 
  (707377860,60206692082014,0), (711868500,51719323542364,0), (713143559,28087349183132,1), (725390759,39442662152132,0), (725656320,72882978730039,1), (726302700,96501059165989,1), 
  (726667319,115758152728457,1), (730341360,102789115715764,0), (734321819,122855223334082,1), (734841720,89915948183539,0), (735342300,53211528131239,1), (737529300,75282637816864,1), 
  (757795500,10774685432989,0), (757805220,6388886440414,1), (758305800,95793951764989,1), (759156419,47796119339207,1), (760492800,117865061450614,0), (762801419,45170463181082,0), 
  (766844939,57727165489232,1), (770455919,52267533786707,0), (772229700,55556421056614,1), (774379559,84863914028132,0), (775218719,70695653872082,0), (778110419,59364604392332,1), 
  (780759000,53357109066739,0), (781269300,12266890021864,0), (782034059,91960984633757,0), (782873219,77792724477707,0), (783456300,34337999707489,0), (790527719,84889795083332,1), 
  (801935759,110413368208382,0), (803212319,60619373407832,0), (803722500,95939532700489,1), (803732220,91553733707914,0), (809590259,117510438814007,0), (817244759,124607509419632,0), 
  (817510320,117103187888164,0), (822195360,20899839497014,1), (824899259,5595094648382,0), (826175819,81910585224707,0), (828046919,111669754789832,0), (829383300,119502846974989,1), 
  (845158860,63482263130764,0), (851044439,9685456774232,0), (851763719,15556874551457,1), (854655419,4225825071707,1), (858579059,36822205313132,1), (872613000,97577318224864,0), 
  (875310300,78558208865614,0), (879757319,5480594087207,1), (886135259,62371659493382,1), (887047200,16249568471614,1), (887411819,12577664692832,0), (895066319,19674735298457,0), 
  (895576500,14050256481739,1), (895586220,9664457489164,1), (904591919,56530975469207,0), (909364320,35213911669414,0), (918540000,56632680115489,1), (918549720,52246881122914,1), 
  (923545919,68099460522332,1), (927469559,100695840763757,0), (935124059,107792911369382,0), (935243939,87753233436107,1), (937012860,107702472288889,0), (941503500,99215103749239,0), 
  (942013800,58124884704364,0), (950433059,121987052580632,0), (951272219,107818792424582,0), (955937700,17887353995989,0), (963956819,83548370749082,1), (964467000,15688042006114,0), 
  (964476720,11302243013539,1), (964977300,100707308338114,1), (970334759,14329950778382,1), (977989259,21427021384007,0), (978254820,36851697193789,1), (985643759,28524091989632,1), 
  (986920319,104839582565957,0), (987440220,53884666647289,1), (990127800,39251356280614,0), (996445919,15586337359832,1), (1001864700,103052201263489,1), (1004134439,25517383509857,1), 
  (1010403720,96467090281039,0), (1011788939,32614454115482,0), (1015399919,27154822412957,0), (1019323559,59751202654382,1), (1024181820,122016544461289,0), (1033367220,12940028537914,0), 
  (1040501819,28409591428457,0), (1047145320,38489482718164,0), (1047791700,62107563154114,1), (1048156319,35506662034082,0), (1054534259,92397727440257,0), (1056831300,18818032119364,1), 
  (1059018300,40889141804989,1), (1065336419,79459972810457,0), (1070108820,81071906351914,1), (1079284500,102490674797989,1), (1079294220,98104875805414,1), (1079794800,61400455753114,0), 
  (1080645419,93654114021707,1), (1080679439,96488089566107,0), (1081981800,83471565438739,0), (1091944919,98125528469207,1), (1093718700,21162925044739,0), (1095868559,4612423333757,0), 
  (1096707719,116553648554582,0), (1097757360,27450981594514,1), (1099599419,105222599074832,0), (1102248000,18963613054864,0), (1102257720,14577814062289,0), (1102758300,103982879386864,1), 
  (1107253919,112319669680457,0), (1116035820,40127268242539,0), (1116682200,63745348678489,1), (1123424759,30161877514007,1), (1125721800,20455817643739,1), (1132355819,113574438695957,1), 
  (1140010319,120671509301582,1), (1146388259,51453089330882,1), (1147664819,1659094530332,1), (1148175000,104128460322364,1), (1148685300,63038241277489,1), (1150872300,85109350963114,0), 
  (1160835419,35889678542957,1), (1164844919,45612405306707,1), (1164878939,48446380851107,0), (1168489919,42986749148582,1), (1171148220,16215599586664,1), (1172413559,75583129390007,1), 
  (1172499419,52709475912332,0), (1172533439,55543451456732,1), (1173835800,1582289219989,0), (1185572700,65383134202864,1), (1194111720,58798023220414,0), (1207889820,84347477400664,0), 
  (1208536200,107965557836614,1), (1208900819,58435659375332,0), (1212574860,114253614386389,1), (1215278759,115326724781507,0), (1217065500,105766245846739,0), (1219762800,86747136487489,0), 
  (1226080919,102388970151707,0), (1233735419,109486040757332,1), (1240038720,17853385111039,1), (1240539300,107258450435614,1), (1241389919,116583111362957,0), (1248958559,20444350069382,1), 
  (1256613059,27541420675007,1), (1258501860,73308976277014,1), (1260343919,2042111039207,0), (1262992500,64821607737364,1), (1263002220,60435808744789,1), (1264267559,34638491280632,0), 
  (1267998419,9139181644832,0), (1276780320,85985262925039,1), (1277426700,109603343360989,1), (1284169259,53090874855257,0), (1285445819,3296880054707,0), (1285956000,107404031371114,0), 
  (1285965720,103018232378539,1), (1299478259,67285016066507,0), (1299743820,2458201181914,1), (1300754819,17491021265957,1), (1304428860,32364338167639,1), (1307132759,74382086672132,1), 
  (1308919500,23876969627989,0), (1309429800,108896235959989,1), (1310280419,54347261436707,1), (1317934919,61444332042332,1), (1325589419,68541402647957,1), (1325623439,71375378192357,0), 
  (1327392360,74946761801389,1), (1333158059,98512126731257,1), (1336888919,73012817095457,1), (1341651719,91440937180832,0), (1345670820,87623048449414,0), (1349306219,98538007786457,1), 
  (1350355860,117529185435139,1), (1354846500,109041816895489,1), (1368368759,5049166140257,1), (1368634320,4095986706289,1), (1369645319,81364656716582,1), (1377810000,25514755152364,0), 
  (1377819720,21128956159789,0), (1378320300,110534021484364,0), (1380507300,6495645793114,0), (1386825419,125317967492957,1), (1392244200,70296490775989,0), (1400783220,63711379793539,1), 
  (1403470800,49078069426864,0), (1405779419,10776967169207,1), (1409822939,23333669477357,0), (1415207700,112878914409739,0), (1417477439,30430740082982,0), (1418196719,36302157860207,1), 
  (1423746720,106293803427289,0), (1426434300,91660493060614,1), (1432666559,64664559227507,0), (1433505719,50496299071457,1), (1437524820,5733772230664,0), (1446700500,27152540676739,0), 
  (1446710220,22766741684164,0), (1447210800,112171807008739,0), (1452568259,83116942802132,1), (1460222759,90214013407757,0), (1460488320,48316195864414,0), (1461499319,40420018607207,1), 
  (1465173360,78222332850139,1), (1467877259,97311084013382,1), (1471024919,77276258777957,1), (1472361300,50715854951239,1), (1484098200,114516699934114,0), (1493902559,121441124072507,1), 
  (1493988419,98567470594832,0), (1494741719,107272863916457,1), (1495324800,93298278584989,0), (1502396219,114369934522082,0), (1507061700,30989638190989,1), (1509211559,9525779906882,1), 
  (1510050719,121467005127707,0), (1511100360,37277694740764,0), (1515591000,28790326201114,1), (1516866059,16622850512507,1), (1522735319,97196583452207,1), (1529378820,49953981388789,1), 
  (1534063860,79860118374514,0), (1538044319,111390724663457,1), (1541251800,52353640475614,0), (1552342320,92536405022539,0), (1561527720,109569374476039,0), (1562878919,36331620668582,1), 
  (1562912939,39165596212982,1), (1564215300,94936064109364,0), (1574178419,40803035116082,0), (1575305820,9009343279414,1), (1578102059,73399415357507,1), (1578221939,53359737424232,1), 
  (1584481500,30428111725489,0), (1584991800,115447378057489,0), (1587178800,11409002366239,0), (1589487419,54997176327332,0), (1594250219,73425296412707,0), (1605658259,98948869537757,1), 
  (1607445000,73010535359239,0), (1607454720,68624736366664,0), (1607955300,31920316314364,1), (1613312759,106045940143382,0), (1614589319,56251945342832,1), (1620967259,113143010749007,1), 
  (1625917860,124080327532639,1), (1630418220,111207160000414,0), (1631769419,100205256119207,0), (1639423919,107302326724832,0), (1643068919,104676670566707,1), (1647112439,117233372874857,0), 
  (1653381720,27680098257289,0), (1653882300,117085163581864,0), (1654647059,18260636036882,1), (1654766939,124330443480482,1), (1658377919,118870811777957,0), (1667806200,76847632873489,1), 
  (1676335500,74648320883614,1), (1677610559,39551847853757,1), (1679032800,55629211524364,1), (1691134319,1113166022207,0), (1694808360,125718113057014,0), (1698788819,8210236627832,1), 
  (1699299000,117230744517364,0), (1701996300,98211635158114,0), (1713086820,12284914328164,1), (1722772800,118722949106239,1), (1723623419,59260618009832,1), (1723657439,62094593554232,1), 
  (1724959800,14684573414989,0), (1731311939,69191664159857,0), (1738846559,96328412698757,1), (1739685719,82160152542707,1), (1742577419,70829103062957,0), (1745226000,76286106407989,0), 
  (1746501059,103425483304382,1), (1747340219,89257223148332,0), (1747923300,57266997048739,1), (1750231919,77926173668582,0), (1759013820,97449761595664,1), (1759660200,121067842031614,1), 
  (1766402759,121877866879007,0), (1768189500,118868530041739,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 121801391477567, [
  (3847500,31313019128192,1), (6804000,6913769878817,1), (7654619,86265589180171,1), (9841619,108336698865796,1), (13608000,18135633656942,0), (19156500,88089583973192,1), 
  (19493579,79634377568146,0), (22453319,46449203320921,0), (26545439,3673711636996,0), (30496500,106792690270067,1), (30618000,109245035790692,0), (36887519,66009041869171,0), 
  (42457079,122216801201896,1), (49207500,106125444315692,1), (49508939,46256135270746,0), (55768619,67392060756421,0), (58694339,12845310573496,1), (61114500,94236334583192,1), 
  (64516500,36792523783817,1), (65083500,6200307754442,0), (76545119,87903374704546,0), (79825500,93569088628817,1), (80392500,62976872599442,0), (81657839,55427734207246,0), 
  (88047000,91365155021942,0), (91343819,48086988845296,1), (95134500,24236168096942,0), (99508619,4376312961421,0), (104621339,98010157840996,0), (107041500,12347058364442,0), 
  (107163000,14799403885067,1), (113116500,8854849018817,1), (114307319,90669412479046,1), (118399439,47893920795121,1), (118665000,78808799335067,1), (121621500,54409550085692,0), 
  (124659119,69029846280796,0), (127584839,14483096097871,0), (128425500,65631413863817,0), (134311079,40327524983146,0), (136930500,111186114930692,0), (137270819,7142350735921,0), 
  (137659500,125900188054442,0), (141362939,90476344428871,0), (143734500,122407978708817,0), (149283000,66252443648192,0), (151705019,26702189284171,1), (152239500,41853194398817,0), 
  (160744500,87407895465692,1), (168399119,6014098485796,0), (174352500,109851623021942,1), (174668519,69284612917921,0), (179901000,53696087961317,1), (183197819,92307198003421,1), 
  (191362619,48596522119546,0), (194643000,14955383458817,1), (210253439,92114129953246,1), (214326119,91178945753296,0), (216513119,113250055438921,1), (221859000,59842838571317,1), 
  (221980500,62295184091942,0), (225261000,2399027771942,1), (225828000,97916297119442,1), (233216939,8587068210121,1), (237168000,116619403416317,0), (237289500,119071748936942,1), 
  (239476619,29722993695796,0), (242402339,101285728889746,1), (243559019,70922398442296,0), (248791500,56971659010067,0), (252598500,49738828405067,1), (256180439,51169491843871,1), 
  (256446000,85359941432567,0), (266522519,113504822076046,0), (273861000,100570838383817,0), (279409500,44415303323192,1), (282366000,20016054073817,0), (288329339,60341090780371,1), 
  (294718500,101191868168192,0), (295055579,86185519665646,0), (298404000,91506692042567,0), (304479000,88014482696942,1), (308367119,31360779220171,1), (311292839,102923514414121,1), 
  (312984000,7459698386942,0), (320978819,95582769052171,1), (328293000,64236263231942,0), (334256339,19396452670996,1), (343602000,121012828076942,1), (343942319,12055707309046,1), 
  (366905819,54638130942796,1), (367416000,97234608611942,1), (375070619,10927455058921,1), (377257619,32998564744546,0), (382725000,27901688080067,0), (386005500,94115017136942,1), 
  (386572500,63522801107567,1), (393961439,54445062892621,0), (397912500,82225907404442,1), (398034119,53509878692671,0), (401314500,24782096605067,1), (401881500,120299365952567,0), 
  (409536000,22578162998192,0), (409873079,46878667080646,1), (412832819,13693492833421,1), (416623500,81558661450067,1), (427267019,33253331381671,1), (428530500,69669551717567,1), 
  (434605500,66177342371942,0), (435796319,56275916467171,0), (439888439,13500424783246,0), (443110500,111732043438817,0), (449073839,106199085462871,1), (455463000,66798372156317,0), 
  (455800079,5934028971271,0), (458759819,98858340100921,0), (462851939,56082848416996,1), (469111619,77218773902671,0), (470772000,123574937001317,0), (480532500,110397551530067,1), 
  (486081000,54242016469442,1), (489037500,29842767220067,1), (489888119,97730087850796,0), (492075119,119801197536421,0), (495841500,41064630998192,1), (501390000,111018581314442,0), 
  (501727079,91098876238771,0), (504686819,57913701991546,1), (508778939,15138210307621,0), (512730000,3612202234442,1), (512851619,14203026107671,1), (515038619,36274135793296,0), 
  (517964339,107836870987246,0), (519121019,77473540539796,0), (524690579,7571814495646,1), (528160500,62841112600067,0), (531742439,57720633941371,0), (532008000,98462225627567,0), 
  (535815119,56785449741421,1), (543348000,117165331924442,0), (546750000,59721521125067,1), (547317000,29129305095692,0), (547654079,50154238129396,0), (558657000,47832411392567,1), 
  (558778500,50284756913192,0), (558778619,99367873375171,0), (562059000,116498085970067,1), (562626000,85905869940692,1), (563891339,66892232877871,0), (573966000,104608976237567,0), 
  (577368000,47165165438192,0), (577669439,16775995831996,0), (581742119,15840811632046,1), (586854839,109474656511621,0), (600898500,101737796676317,0), (604584000,92052620550692,1), 
  (609818339,25947594768496,1), (610659000,88560411205067,0), (619164000,8005626895067,1), (641277000,76004055518192,0), (655745339,111112442035996,1), (662471579,10847385544396,1), 
  (665091000,52225836053192,0), (665431319,103771696674046,1), (673474500,95328191599442,0), (673596119,60061020790171,1), (675783119,82132130475796,1), (677443500,7292164770692,1), 
  (688394819,20244634930921,0), (688905000,28447616588192,0), (692185500,94660945645067,1), (692486939,103578628623871,1), (698746619,124714554109546,1), (704214000,85224181433192,1), 
  (708398579,96012232811896,1), (718672500,124834327633817,1), (719523000,15891260901317,0), (721710119,41187492366421,0), (722803500,82104589958192,1), (723370500,51512373928817,0), 
  (724635839,112750227560371,0), (725792519,82386897112921,0), (731025000,79900656351317,0), (731362079,12485171068771,1), (734321819,105409482198421,1), (734710500,70215480225692,1), 
  (734832000,72667825746317,1), (742486619,61698806314546,0), (761377439,105216414148246,0), (761643000,67344300664442,0), (764599500,42945051415067,1), (767637119,242854257046,0), 
  (771719519,41442259003546,1), (776952000,124120865509442,1), (780248819,64464844089046,0), (780637500,114435689383817,0), (784340939,21689352405121,1), (786712500,110943480038192,1), 
  (792261000,54787944977567,0), (794683019,84024682637296,0), (795217500,30388695728192,1), (803212319,107047267722796,0), (803722500,75943396795067,1), (810526500,87165260573192,0), 
  (811377119,63336591838921,1), (813564119,85407701524546,0), (816489839,30860951341621,0), (817330500,98387124351317,1), (817646519,497620894171,0), (822312000,72823805320067,0), 
  (822879000,42231589290692,0), (823216079,56705380226896,1), (826175819,23520205979671,0), (830267939,106854199672621,0), (840610019,43080044527921,0), (849649500,120163605953192,0), 
  (853231439,23327137929496,0), (868806000,86451798448817,0), (880146000,105154904745692,0), (880267500,107607250266317,1), (880267619,64974377363296,1), (884115000,17118877916942,1), 
  (885380339,32498736865996,1), (886537019,2135406418546,0), (892106579,58343165751271,1), (895066319,25157991504046,0), (895455000,35821984213817,1), (895576500,38274329734442,0), 
  (909500519,44717830052296,0), (910035000,77884475935067,0), (910764000,92598549058817,0), (910885500,95050894579442,1), (918029819,67740415137796,1), (922121939,24964923453871,0), 
  (922387500,32950804652567,1), (925344000,8551555403192,1), (926073000,23265628526942,0), (928381619,46100848939546,0), (931307339,117663584133496,0), (940993319,110322838771546,0), 
  (945085439,67547347087621,1), (947457000,76549984026317,0), (953005500,20394448965692,1), (954270839,34136522390371,0), (955427519,3773191942921,0), (963956819,26795777028421,0), 
  (968314500,77171013810692,0), (978391019,46355615576671,1), (983960579,102563374909396,0), (986580000,109548329406317,1), (986920319,69378200662171,0), (994963500,26541199575692,1), 
  (995085000,28993545096317,1), (997272119,47738634463921,0), (998365500,95206874153192,0), (1010394000,85770109941317,1), (1013674500,25873953621317,1), (1018048619,68249948412046,1), 
  (1020235619,90321058097671,0), (1025581500,13984843888817,1), (1025703000,16437189409442,0), (1028983500,82650518466317,1), (1029550500,52058302436942,1), (1029887579,61618736800021,1), 
  (1036939439,111767556245746,1), (1040890500,70761408733817,0), (1041012000,73213754254442,1), (1041012119,110832372045796,0), (1044859500,108834867281942,0), (1052514000,11113664327567,1), 
  (1052851079,104201160433771,0), (1059601500,70094162779442,0), (1059902939,28240494502621,1), (1071630000,60657398567567,1), (1082866439,70822918136371,1), (1083132000,124666794017567,1), 
  (1086088500,100267544768192,1), (1086939119,69887733936421,0), (1089126119,91958843622046,0), (1092892500,111489408546317,1), (1093208519,7048762991671,0), (1101397500,30934624236317,0), 
  (1101737819,30071348077171,1), (1102126500,45648697360067,1), (1112089619,8431781878921,0), (1113750000,112110438330692,0), (1123510500,98933052859442,1), (1124701319,72653771710921,1), 
  (1125211500,7156404771317,1), (1137978839,122576940706621,0), (1143801000,4036813296317,1), (1144368000,99554082643817,1), (1144705079,22311884215021,1), (1147324500,75154833394442,0), 
  (1151756939,72460703660746,0), (1155708000,118257188940692,1), (1155829500,120709534461317,1), (1155829619,71525519460796,1), (1158016619,93596629146421,1), (1167668579,64894307848771,0), 
  (1170628319,31709133601546,1), (1171138500,51376613929442,0), (1174720439,115043127294496,0), (1183905839,81632302597246,0), (1190295000,17664806425067,1), (1201635000,36367912721942,1), 
  (1201756500,38820258242567,1), (1201756619,30580881351421,1), (1205037000,105033587299442,0), (1205604000,74441371270067,0), (1206869339,124214726230996,0), (1208026019,93851395783546,1), 
  (1213258500,102829653692567,1), (1213595579,23949669739396,0), (1216944000,93144477566942,0), (1217065500,95596823087567,1), (1224720119,73163304985171,1), (1230989519,10324334040421,0), 
  (1232253000,23811557035067,0), (1232374500,26263902555692,1), (1238328000,20319347689442,0), (1239518819,33346919125921,0), (1243876500,90273298005692,1), (1246833000,65874048756317,1), 
  (1247562000,80588121880067,0), (1247683619,115745728618921,1), (1252796339,83270088121621,1), (1253637000,77095912534442,0), (1253953019,52906757674171,1), (1259522579,109114517006896,0), 
  (1262871000,11255201348192,1), (1266574439,33153851075746,1), (1268946000,7762992002567,0), (1274494500,77716942318817,1), (1285445819,118511766393421,1), (1285956000,98872394136317,1), 
  (1289803500,8384021786942,0), (1292760000,110094257914442,1), (1299564000,121316121692567,0), (1299880019,11962119564796,1), (1304545500,95752802661317,1), (1308069000,40761337382567,0), 
  (1308409319,34984704650296,0), (1316574000,86316038449442,0), (1318761119,13345138452046,0), (1328413079,110752302531271,1), (1331372819,77567128284046,0), (1335163500,83196446974442,0), 
  (1335730500,52604230945067,1), (1339537619,33856452400171,1), (1341724619,55927562085796,1), (1344650339,1380811902871,1), (1347070500,71307337241942,1), (1351039500,109380795790067,0), 
  (1351376579,27225240788146,0), (1358428439,77374060233871,0), (1361650500,113369828963192,0), (1364688119,98509985719546,0), (1366348500,40047875258192,1), (1367613839,43963235536621,1), 
  (1374340079,69807664421896,0), (1377299819,36622490174671,1), (1381090500,1307170755692,1), (1381657500,96824440103192,1), (1392268500,100813473276317,0), (1399072500,112035337054442,1), 
  (1400263319,79204913808421,0), (1408306500,46194625868192,0), (1408428119,35494237924546,1), (1410615119,57565347610171,0), (1413540839,3018597427246,1), (1414381500,42702416522567,0), 
  (1414697519,98764752356671,1), (1420267079,28863026312521,0), (1427318939,79011845758246,0), (1433578619,100147771243921,0), (1435239000,43323446306942,0), (1436504339,45601021060996,1), 
  (1444999500,30146060835692,0), (1446700500,64478898124442,0), (1450548000,100100011151942,1), (1453504500,75700761902567,1), (1459467839,88183444694746,0), (1465290000,61359306649442,0), 
  (1469153819,80842699332796,0), (1473245939,38067207648871,0), (1477197000,49470196916942,0), (1477318500,51922542437567,0), (1479505619,59203133134546,1), (1481166000,87543655465067,1), 
  (1482431339,4656382951621,1), (1483588019,100402537881046,1), (1492627500,108699107282567,1), (1495908000,48802950962567,1), (1496209439,80649631282621,0), (1502469119,101785556768296,0), 
  (1512121079,73083235470646,1), (1519172939,123232054916371,1), (1522395000,78976332951317,0), (1523245619,122296870716421,1), (1525432619,18258495025171,0), (1528358339,89821230219121,0), 
  (1529515019,59457899771671,1), (1534747500,34042661668817,0), (1538044319,82480484857171,0), (1538554500,26809831063817,0), (1542402000,62430944091317,0), (1546209119,38769808973296,0), 
  (1551321839,6294168475996,0), (1553013000,66419977264442,1), (1553742000,81134050388192,0), (1565099939,82287416806996,1), (1565365500,21486305981942,0), (1575126000,8308920510692,1), 
  (1575442019,18513261662296,1), (1581011579,74721020995021,1), (1584360000,68577694701317,1), (1590435000,65085485355692,1), (1595983500,8929950295067,0), (1598940000,110640186422567,0), 
  (1605744000,121862050200692,0), (1606934819,84118270381546,1), (1607445000,30085402112567,1), (1611292500,65706515140067,0), (1617286619,62478704183296,1), (1620212339,7931954000371,0), 
  (1621053000,52529129668817,0), (1621369019,103678108929796,1), (1626034500,26965810637567,1), (1626601500,122483079985067,0), (1629898319,591208638421,0), (1638063000,17529046425692,0), 
  (1640250119,105061127817046,1), (1641343500,83742375482567,0), (1641910500,53150159453192,1), (1643175839,50514377634121,0), (1644332519,20151047186671,0), (1649902079,76358806519396,0), 
  (1656953939,398140588246,0), (1657219500,109926724298192,1), (1661026619,125572441765171,0), (1663213619,21534066073921,0), (1672528500,40593803766317,1), (1672865579,118941230153146,0), 
  (1683868500,59296910063192,0), (1683990000,61749255583817,1), (1683990119,42045380022046,1), (1686177119,64116489707671,1), (1687270500,1853099263817,1), (1689102839,9569739524746,0), 
  (1695829079,35414168410021,0), (1698788819,2228994162796,1), (1699177500,116073474908192,0), (1706953619,84627803655796,1), (1712066339,52152163158496,1), (1713223019,21788832711046,1), 
  (1713757500,32026481252567,0), (1714486500,46740554376317,0), (1714608000,49192899896942,0), (1721752319,44811417796546,0), (1725844439,2035926112621,1), (1729066500,88803046097567,1), 
  (1729917119,1100741912671,0), (1732104119,23171851598296,1), (1735029839,94734586792246,1), (1735870500,100024909875692,0), (1736186519,64371256344796,0), (1744375500,19470125565692,0), 
  (1748807939,44618349746371,1), (1755067619,65754275232046,0), (1756728000,100645939660067,0), (1766488500,87468554188817,0), (1767679319,3866779687171,1), (1768189500,121801391477567,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 55429892118308, [
  (491400,51328014463433,1), (2192519,185503787819704,0), (2235600,13209687716933,0), (2840400,136426425986558,1), (5103000,67804271635808,0), (5133359,89551932420304,1), 
  (5999519,110717359227829,0), (7056360,158648367278108,0), (7700519,112779755814079,0), (8491799,212903763122404,1), (9512399,71217117647029,0), (10546319,190338962038579,1), 
  (11178119,539550486829,1), (11345400,157050391849058,1), (12247319,192401358624829,0), (12879119,2601947073079,1), (13638359,99863915351554,1), (14099400,84326359843433,1), 
  (14200560,80689776317858,0), (16448400,169424771366558,1), (17906519,125154135331579,1), (18809280,52340880342458,1), (20752319,202713341556079,0), (21384119,12913930004329,1), 
  (22143359,110175898282804,0), (22453319,204775738142329,1), (24066360,199896299003108,1), (24348600,66831998959433,0), (24710519,133403721676579,0), (24953400,190048737229058,0), 
  (25501799,233527728984904,0), (27216000,121426582878308,1), (27314280,72964846204958,1), (27808560,113688121697858,1), (29169360,212270678520608,1), (29257319,213025324487329,0), 
  (30648359,120487881214054,0), (31109400,125574291568433,1), (31109519,220564529785954,0), (32319000,133800962395808,1), (32571360,220520264865608,0), (32911560,126062501215358,0), 
  (33215519,143715704607829,1), (34006799,5632906204279,0), (35721000,142050548740808,1), (37913519,228814116130954,0), (39614519,230876512717204,0), (40854359,132862260731554,1), 
  (41416560,146686467077858,1), (41720519,154027687539079,0), (42511799,15944889135529,1), (43421519,156090084125329,1), (44212799,18007285721779,1), (45927000,166799307775808,0), 
  (46461600,120454310201933,0), (46519560,159060846595358,0), (47968319,235711686936079,0), (49359359,143174243662804,1), (51564600,132828689719433,1), (51926519,166402067056579,0), 
  (52169400,17838622277183,1), (53222400,179196602810933,1), (53627519,168464463642829,1), (53738399,124839428889529,1), (55024560,179684812457858,1), (56473319,7816864155454,1), 
  (57864359,153486226594054,0), (58174319,9879260741704,0), (58426560,187934398802858,1), (59787360,48310149913733,1), (60431519,176714049987829,1), (61222799,38631251584279,1), 
  (61727400,199820568673433,0), (62243399,135151411820779,1), (62923799,40693648170529,1), (63035280,159585502827458,0), (64890360,60684529431233,1), (64978319,18128847086704,1), 
  (66369359,163798209525304,1), (66830400,212194948190933,1), (68138280,171959882344958,1), (68292360,68934115776233,0), (68632560,212683157837858,1), (69179400,59086554002183,0), 
  (69727799,48943234515529,1), (70637519,189088429505329,0), (70748399,145463394752029,1), (71442000,228671205363308,0), (74115119,76848224178079,0), (75184319,30503226604204,0), 
  (75335519,35980035316579,0), (76545000,2838779168933,1), (76643280,192583848207458,0), (77441519,197338015850329,0), (78232799,59255217446779,1), (78498360,93682874811233,1), 
  (79142519,199400412436579,1), (79933799,61317614033029,1), (80438400,6986487859058,0), (81988319,38752812949204,1), (82240560,7474697505983,1), (82620119,87160207109329,0), 
  (82655399,159900170855779,1), (82787400,92084899382183,0), (85080359,186484571974054,0), (85148280,213207814069958,0), (87003360,114306840673733,0), (87285600,219449346341933,1), 
  (88438799,71629596964279,0), (89348519,211774791954079,0), (89459399,168149757200779,0), (90153000,35837124548933,1), (91125119,97472190040579,0), (91160399,170212153787029,0), 
  (92194319,51127192466704,0), (93585359,196796554905304,0), (93895319,53189589052954,1), (94147560,36348249713483,0), (95256000,48211504066433,0), (95508360,134930806536233,0), 
  (95790600,1866506492558,0), (96943799,81941579895529,1), (97964399,178461740132029,0), (99250560,48722629230983,1), (99665399,180524136718279,0), (100611360,147305186053733,1), 
  (100699319,61439175397954,0), (100850519,66915984110329,1), (102090359,207108537836554,0), (102551400,60608799101558,1), (103761000,68835469928933,1), (103791359,209170934422804,1), 
  (104013360,155554772398733,1), (104353560,61097008748483,0), (104900400,145707210624683,0), (109116360,167929151916233,0), (109204319,71751158329204,0), (110003400,158081590142183,1), 
  (110905319,73813554915454,0), (111056519,79290363627829,0), (112266000,89459435791433,1), (114219360,180303531433733,1), (114863519,4503935035954,1), (115654799,104627942344279,0), 
  (116159400,93607144481558,0), (117709319,82063141260454,0), (118376399,203210499167029,0), (118508400,178705556004683,0), (119561519,89602346559079,0), (120042119,132532932006829,1), 
  (120869280,61621664980583,0), (121262400,105981523999058,1), (121262519,91664743145329,0), (122724360,200927497296233,1), (123611400,191079935522183,0), (124159799,114939925275529,0), 
  (125180399,211460085512029,0), (126466560,114719319990983,1), (126846119,140782518351829,0), (128066519,99914329490329,1), (129616319,96499917364204,0), (131229360,221551463158733,0), 
  (131511600,88487163115058,1), (132116400,211703901384683,1), (133685399,221772068443279,1), (134379000,143081747033933,0), (135518400,219953487729683,1), (136332360,233925842676233,0), 
  (136420319,104749503709204,0), (138272400,147229455724058,0), (138272519,112288709007829,0), (139482000,155456126551433,0), (139734360,3968623309358,1), (140016600,109111128977558,0), 
  (142884000,163705712896433,0), (143476560,155967251715983,1), (143891399,234146447960779,0), (145076519,120538295352829,1), (145119600,121485508495058,1), (145557119,163468880800579,0), 
  (146626319,117123883226704,0), (146777519,122600691939079,1), (147987000,176080092413933,1), (148017359,24586439953429,0), (148085280,127618355740583,0), (148579560,168341631233483,0), 
  (151880400,180227801104058,1), (153090000,188454471931433,1), (153624600,142109474357558,0), (154062119,173780863731829,0), (154097399,8314021766404,0), (154229400,27119406915308,1), 
  (155763119,175843260318079,0), (156522359,34898422884679,1), (160790519,60188642864704,0), (160901399,16563608111404,1), (161693280,160616701120583,0), (162187560,201339976613483,1), 
  (162602399,18626004697654,1), (165027359,45210405815929,1), (165488400,213226146484058,0), (166698000,221452817311433,0), (166950360,69965314069358,0), (167594519,68438229209704,0), 
  (169406399,26875591042654,0), (170086799,170624633104279,1), (170100000,229702403656433,1), (170198280,181240666983083,1), (171107399,28937987628904,1), (171239400,68367338640308,1), 
  (172053360,82339693586858,1), (172141319,148059832020454,0), (173993400,233850112346558,1), (173993519,155599037319079,1), (175233359,57584785333429,0), (175301280,193615046500583,0), 
  (175737600,195731785600058,1), (175795560,234338321993483,1), (176890799,178874219449279,1), (178605000,12119563807058,0), (179096400,8017686152183,1), (181278119,206779209111829,1), 
  (183738359,67896768264679,1), (184604519,89062195072204,1), (185661360,115338038966858,1), (186305519,91124591658454,0), (188811000,36868322842058,1), (189818399,51624350077654,0), 
  (190852319,170746194469204,1), (191003519,176223003181579,1), (192311280,234862978225583,1), (192704400,41016031532183,0), (192704519,178285399767829,0), (192805560,37379448006608,1), 
  (194166360,135962004829358,0), (194448600,2897704785683,0), (194810519,101436574589704,0), (196106400,49265617877183,0), (196622399,59873936422654,0), (197316000,57492288704558,0), 
  (197414280,9030552031208,1), (197908560,49753827524108,0), (198288119,227403174974329,1), (198455400,134364029400308,0), (199508519,186534986112829,1), (201058319,183120573986704,1), 
  (201209400,61639997394683,0), (201310560,58003413869108,1), (202671360,156585970691858,1), (203558400,146738408917808,0), (204106799,211872564829279,1), (204611400,69889583739683,1), 
  (205127399,70185919353904,0), (205807799,213934961415529,0), (205919280,29654517893708,0), (208013519,196846969044079,1), (208056600,35896050165683,0), (208494119,1570748779954,1), 
  (209714400,82263963257183,0), (211022280,42028897411208,0), (211176360,177209936554358,1), (211516560,82752172904108,1), (212063400,167362374780308,0), (213521519,124122937038454,0), 
  (213632399,80497902285154,0), (214918560,91001759249108,0), (216279360,189584316071858,1), (216367319,201682143262954,0), (216561600,56520016028183,0), (218219519,209221348561579,1), 
  (219459359,111207096575929,0), (222817799,234558927278029,1), (224532000,123488979464558,1), (224872319,211994126194204,1), (225066600,77143981890683,0), (225124560,115750518284108,0), 
  (225504119,22194714642454,0), (226573319,214056522780454,0), (229887360,222582661451858,1), (230169600,89518361408183,1), (230531519,144746902900954,1), (231827400,135886274499683,1), 
  (232343399,103184264733904,0), (233037000,144112945327058,0), (233135280,95651208653708,1), (233629560,136374484146608,0), (234009119,32506697573704,0), (235229519,229845314424079,1), 
  (236469359,131831062438429,0), (236779319,226430902297954,0), (236930400,148260654017183,1), (238140000,156487324844558,0), (239279400,233359065540308,1), (239827799,16976087428654,1), 
  (241528799,19038484014904,1), (241640280,116275174516208,1), (242549399,115558644251404,0), (242681400,3401846173433,0), (243583319,234680488642954,1), (243734519,1950491643454,0), 
  (243777600,122516706788183,1), (244215119,44881077091204,1), (244974359,142143045369679,1), (246645000,177111290707058,1), (246743280,128649554033708,0), (247179600,130766293133183,0), 
  (247541519,165370868763454,1), (247784400,15776225690933,1), (249242519,167433265349704,0), (250047000,185360877052058,0), (250538400,181258999397183,1), (251054399,125870627182654,1), 
  (252000360,37998166982483,1), (252088319,6785665862329,0), (252282600,143140672650683,1), (253940519,14324871160954,0), (255150000,197735256569558,1), (255248280,149273519896208,1), 
  (256837799,37600053291154,1), (257747519,177745248280954,1), (258538799,39662449877404,1), (260253000,210109636087058,0), (262294319,19160045379829,1), (262445519,24636854092204,0), 
  (263753280,169897485758708,0), (264146400,214257344777183,0), (264247560,210620761251608,1), (265608360,70996512362483,1), (265890600,176139018030683,1), (266252519,188057231212204,1), 
  (268064399,146494593045154,0), (269350560,222995140769108,1), (269765399,148556989631404,0), (269897400,69398536933433,0), (272500319,31534424897329,0), (274113360,91620478224983,1), 
  (275000400,81772916450933,0), (275548799,60286415739904,0), (276569399,156806575976404,0), (277249799,62348812326154,0), (277263000,13150762100183,1), (277361280,202895831138708,0), 
  (278270399,158868972562654,0), (278402400,90022502795933,1), (279304319,39784011242329,1), (279455519,45260819954704,1), (279498600,209137363410683,0), (279936119,88191405402454,1), 
  (281156400,17298470790308,1), (282396359,187515770267179,1), (282464280,215270210656208,1), (282900600,217386949755683,1), (283262519,208681197074704,0), (283505400,102396882313433,0), 
  (284053799,70598398671154,1), (285074399,167118558907654,0), (285768000,33774727962683,1), (286259400,29672850307808,1), (287809319,50095994173579,1), (288003600,229761329273183,0), 
  (288608400,114771261830933,1), (289510319,52158390759829,0), (290871000,46149107480183,0), (290901359,197827753198429,0), (290969280,235894176518708,0), (291767519,218993180005954,0), 
  (294764400,50296816170308,0), (295280399,179492938425154,0), (296314319,60407977104829,0), (296981399,181555335011404,1), (297113400,135395227693433,0), (299406359,208139736129679,1), 
  (299867400,62671195687808,0), (299867519,70009578989704,1), (301611600,24552868941308,1), (302216400,147769607210933,0), (303269400,70920782032808,0), (303674519,233429956109704,1), 
  (304479000,79147452860183,0), (304577280,30685716186833,0), (305071560,71408991679733,0), (305618400,156019193555933,1), (306520319,72782356622329,0), (307152119,121189750782454,0), 
  (308473560,79658578024733,1), (309582000,91521832377683,0), (310116600,45176834803808,1), (310478519,3472736742829,1), (310721400,168393573073433,1), (312290399,200116904287654,1), 
  (312970799,105659140637404,0), (312984000,99771418722683,0), (313082280,51309682049333,0), (314123400,176643159418433,1), (315219600,57551214321308,0), (318087000,112145798240183,1), 
  (318117359,230826098578429,1), (318339360,198865100709983,1), (318679560,104407337059733,1), (318983519,13784719674079,0), (319226400,189017538935933,1), (319774799,113908726982404,0), 
  (320684519,15847116260329,1), (321980400,116293506930308,1), (323681519,98883131197204,1), (324162119,141813716644954,0), (325231319,95468719071079,1), (325382519,100945527783454,1), 
  (326690280,84308027429333,0), (327488519,24096702605329,0), (328279799,124220709913654,0), (328545360,223613859744983,0), (329980799,126283106499904,0), (332667119,152125699576204,0), 
  (333736319,105780702002329,0), (334368119,154188096162454,1), (335195280,104931993291833,0), (337050360,6031019895608,1), (337694519,36471082122829,0), (337937400,234390263833433,1), 
  (338485799,136595089431154,1), (339395519,38533478709079,0), (339506399,233115249667654,1), (340792560,158029648302233,1), (341339400,4433044466558,0), (342873119,164500079093704,1), 
  (343632359,23555241660304,0), (344093400,169915818172808,0), (345303000,178142489000183,0), (346199519,46783065054079,0), (348011399,5220426887029,0), (348691799,148969468948654,1), 
  (349297560,178653614164733,0), (349844400,25057010329058,1), (350897519,131881476577204,0), (351378119,174812062024954,0), (352137359,33867224591554,1), (352598400,190539784035308,1), 
  (352598519,133943873163454,0), (353808000,198766454862683,1), (353906280,150304718189333,0), (354400560,191027993682233,0), (356405519,59157444571579,0), (357701400,202914163552808,1), 
  (357802560,199277580027233,0), (358217399,17594806404529,0), (359251319,136716650796079,1), (359402519,142193459508454,0), (359883119,185124044956204,1), (360050400,49805769364058,0), 
  (360952319,138779047382329,0), (361103519,144255856094704,1), (362313000,219390420725183,0), (362343359,46241604109054,0), (362411280,170928684051833,1), (362905560,211651959544733,0), 
  (364000799,167531038224904,1), (364910519,69469427502829,1), (365701799,169593434811154,1), (366722399,27906789335779,0), (368388119,195436027887454,0), (369457319,149091030313579,0), 
  (369608519,154567839025954,0), (370089119,197498424473704,1), (370848359,56553587040304,0), (371410560,232275925407233,0), (372771360,92651676518108,0), (373658400,82804114744058,0), 
  (375227399,38218772267029,0), (376019280,203927029431833,0), (376513560,6443499212858,0), (376893119,205748010818704,1), (377060400,91053701089058,0), (378113519,164879821957204,1), 
  (379915560,14693085557858,0), (381276360,113275642380608,0), (381558600,218418148048808,0), (381920519,90093393365329,0), (382711799,190217400673654,1), (383216400,26579255428433,1), 
  (384426000,34805926255808,0), (386618519,175191804888454,1), (386661600,230792527566308,1), (387099119,218122390336204,1), (387858359,77177552902804,0), (389529000,47180305773308,1), 
  (389559359,79239949489054,1), (389781360,133899608243108,0), (390063600,835308199433,0), (390121560,39441844592858,0), (390668400,124052046469058,1), (392931000,55429892118308,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 371019880040156, [
  (777600,1927215955599281,1), (7144319,1206786074373553,0), (22453319,111653487074803,0), (23133719,1015808150486803,1), (31917240,1600972314275681,0), (50145599,36334763744953,1), 
  (56667719,1475427961136803,1), (61236000,185404187277656,1), (62013600,1741600262836781,0), (62269679,915886017976603,1), (62535240,1508164467894431,0), (68380319,1113978227992303,1), 
  (84369719,923000304105553,0), (87625919,1881101369652178,0), (105134879,2137237276353853,1), (111381599,2087388168770578,0), (117903719,1382620114755553,0), (129616319,1021170381611053,1), 
  (137100600,1003556913043031,1), (144925319,2069899045719178,0), (148861919,1788293523270928,0), (166370879,2044429429972603,0), (172617599,1994580322389328,1), (184741679,730270325214103,1), 
  (188069040,698880047449931,1), (189695520,863190201382856,1), (194448719,194679681075553,1), (198336600,817941220280531,0), (199454400,1849051124980406,0), (206841719,737384611343053,1), 
  (210097919,1695485676889678,1), (214326000,1865226206778281,0), (225406919,600353089590928,1), (230072400,1756243278599156,0), (230412600,1231157107739906,1), (230934240,997721312797556,1), 
  (240375719,1197004421993053,0), (250931520,677574508620356,0), (260690400,1663435432217906,0), (261030600,1138349261358656,1), (261286679,1686191142940978,0), (279923040,420456508306181,0), 
  (283386719,1693305429069928,0), (290190600,539517681136781,1), (291308400,1570627585836656,1), (292170240,812105620035056,0), (307213679,544654632451603,0), (321489000,1540398744443906,0), 
  (344622719,1600497582688678,0), (347878919,414737396828428,0), (353406240,626489927272556,1), (371634599,621024195946828,0), (383502600,767117875833656,1), (383758679,1500575450178478,1), 
  (414642240,440874234510056,0), (417704040,2821199590556,0), (426623879,578065457148853,1), (441932879,1626794121256978,0), (443961000,1169167358918906,1), (451105319,1605859813812928,1), 
  (466414319,510727226514178,1), (474579000,1076359512537656,0), (480566520,2125376912167856,0), (487859879,485257610767603,0), (490325400,967376584358531,1), (494106599,435408503184328,1), 
  (500628719,1874501700576178,0), (505197000,983551666156406,0), (506230679,1314959757415978,0), (511184520,2032569065786606,1), (515937719,779369113277428,0), (519825600,1987320084684281,1), 
  (527650319,417919380132928,1), (541802520,1939761219405356,1), (550443600,1894512238303031,1), (551561400,781760891596031,1), (552423240,23238925794431,1), (570794040,1682643219091181,0), 
  (581061600,1801704391921781,0), (582519600,163866874355531,1), (582775679,127019323735978,0), (588886319,325111533751678,0), (589566719,1229266197163678,1), (601412040,1589835372709931,1), 
  (603038520,1754145526642856,1), (613659240,1981484484438806,1), (623100719,1688886007813678,0), (628702679,1129344064653478,0), (631887599,1298521474529953,1), (642297600,1616088699159281,0), 
  (643755600,2122112432999906,1), (650122319,232303687370428,0), (665431319,1281032351478553,1), (666111719,41325763483678,0), (669367919,999426829030303,1), (674895240,1795868791676306,1), 
  (686876879,1255562735731978,0), (705247679,2085264882380353,0), (705513240,1703060945295056,1), (727347719,2092379168509303,1), (734832000,287492818297031,1), (748112879,1162754889350728,0), 
  (754359599,1112905781767453,1), (760881719,408137727752428,1), (763421879,67622302051978,0), (765450000,194684971915781,0), (766483679,1992457035999103,0), (769811040,1079392217613056,1), 
  (772594319,46687994607928,0), (788583719,1999571322128053,1), (791839919,813811136267803,1), (802055520,1150894525164731,1), (809348879,1069947042969478,1), (812154600,1611669277903031,0), 
  (815595599,1020097935386203,0), (832673520,1058086678783481,1), (868384919,1769731953994678,1), (870584879,977139196588228,0), (871932600,920029851299906,0), (873050400,1951139755999781,0), 
  (873390600,1426053585140531,0), (885893879,2025867860696353,0), (892283040,708160832088056,1), (893909520,872470986020981,0), (902550600,827222004918656,1), (903668400,1858331909618531,1), 
  (904008600,1333245738759281,1), (904264679,711708755937853,0), (910375319,909800965953553,0), (922901040,615352985706806,1), (929620919,1676924107613428,1), (933168600,734414158537406,1), 
  (934286400,1765524063237281,1), (934626600,1240437892378031,1), (944589719,129714188608678,1), (971611319,816993119572303,1), (986920319,1865721783680428,1), (987600719,626015195685553,1), 
  (995862600,1054822199615531,0), (996384240,821386404673181,0), (1008365879,1840252167933853,0), (1014612599,1790403060350578,0), (1021134719,1085635006335553,0), (1026736679,526093063175353,1), 
  (1027002240,728578558291931,0), (1032847319,724185273191053,0), (1048836719,533207349304303,0), (1056321000,1456871682700781,0), (1060682040,197717676991181,1), (1069601879,1747444321552603,0), 
  (1082370719,992827159954303,1), (1084910879,652311734253853,1), (1109392319,1680106090917928,1), (1113328919,1398500568469678,0), (1117557000,1271255989938281,1), (1121918040,12101984228681,0), 
  (1130837879,1654636475171353,0), (1133643600,637186890899906,0), (1143606719,900019313573053,1), (1149208679,340477370412853,0), (1154162520,83604291780356,1), (1170628319,1587298244536678,1), 
  (1184780520,2134657696805981,0), (1189873919,210560134789678,1), (1193421600,2089408715703656,1), (1194539400,976657368996656,0), (1195401240,218135403195056,0), (1210444679,247669524031603,0), 
  (1213629599,416846933908078,1), (1213772040,1877539696491806,1), (1215398520,2041849850424731,1), (1225157400,883849522615406,0), (1225753679,1296398188139728,0), (1232544719,254783810160553,1), 
  (1244390040,1784731850110556,1), (1246016520,1949042004043481,1), (1254657600,1903793022941156,0), (1255775400,791041676234156,1), (1256115600,265955505374906,1), (1256637240,32519710432556,0), 
  (1268618879,373888195110103,1), (1274865599,324039087526828,1), (1285275600,1810985176559906,0), (1293100319,1401682551774178,0), (1309089719,1210704627887428,1), (1315893600,1718177330178656,0), 
  (1317873240,1990765269076931,1), (1336101599,231231241145578,0), (1342623719,1670324438537428,0), (1347969600,2131393217638031,0), (1354336319,1308874705392928,0), (1377810000,482389295697656,1), 
  (1379109240,1805149576314431,1), (1382171040,1367096541394931,0), (1403859719,1577516592156178,0), (1408428000,389581449316406,1), (1409461679,1017974648995978,1), (1415572319,1216066859011678,1), 
  (1431561719,1025088935124928,0), (1439046000,296773602935156,1), (1458573599,45615548383078,0), (1465095719,1484708745774928,0), (1469664000,203965756553906,1), (1475651520,1252983156184106,1), 
  (1480404719,389576158476178,0), (1485410400,94982828374781,0), (1492117319,28126425331678,1), (1492797719,932281088743678,1), (1504643040,995865155869931,1), (1513562879,2656809585103,1), 
  (1514910600,1114926328700531,0), (1526331719,1391900899393678,0), (1531933679,832358956233478,0), (1535261040,903057309488681,0), (1536887520,1067367463421606,1), (1546646400,2053228387019156,0), 
  (1546986600,1528142216159906,1), (1553353319,2079179830357303,1), (1554033719,839473242362428,0), (1565879040,810249463107431,0), (1567505520,974559617040356,1), (1577604600,1435334369778656,0), 
  (1590107879,958577627311978,0), (1596354599,908728519728703,0), (1596497040,717441616726181,1), (1602876719,203960465713678,0), (1606764600,836502789556781,0), (1607445000,1930191699245156,1), 
  (1608222600,1342526523397406,0), (1629898319,891239396677303,0), (1630578719,1795394060089303,0), (1633834919,609633874229053,0), (1638840600,1249718677016156,0), (1639362240,1016282882073806,0), 
  (1669980240,923475035692556,1), (1695070919,516826027847803,1), (1699299000,1651768160101406,1), (1700598240,830667189311306,1), (1703660040,392614154391806,0), (1718826599,723112826966203,1), 
  (1745663400,1449977385541031,0), (1752370319,705623703914803,1), (1756306919,424018181466553,1), (1760535000,1466152467338906,0), (1766522520,371308615562231,1), (1773815879,680154088168228,0), 
  (1776621600,832083368300531,0), (1786584719,2069398177976803,1), (1789124879,1728882752276353,0), (1791153000,1373344620957656,0), (1792186679,1509856234816603,0), (1795514040,114190615248056,0), 
  (1797140520,278500769180981,1), (1801893719,974265590678053,0), (1814286719,1516970520945553,1), (1817542919,331210335085303,0), (1821771000,1280536774576406,1), (1827758520,185692922799731,1), 
  (1837857600,646467675538031,1), (1838379240,413031880595681,1), (1853422679,1417048388435353,1), (1856607599,1586225798311828,1), (1867017600,47636095316156,0), (1868475600,553659829156781,0), 
  (1875522719,1424162674564303,0), (1888994520,77230037231,0), (1894087919,1287131152812178,1), (1899615240,227416187833181,0), (1909056719,1883782485214303,0), (1911596879,1543267059513853,1), 
  (1917986040,1886820481129931,1), (1924365719,788649897915553,0), (1952067719,236222240884303,0), (1955323919,1194323306430928,1), (1958871600,1913073807579281,1), (1960851240,41800495070681,1), 
  (1972832879,1450459213132603,0), (1979079599,1400610105549328,0), (1985601719,695842051534303,0), (1990170000,770093619479531,1), (1990947600,182428443631781,0), (1991203679,136300108374103,1), 
  (2016559919,1101515460049678,1), (2020788000,677285773098281,1), (2022087240,2000046053715056,1), (2034068879,1357651366751353,0), (2049377879,262518779452603,1), (2051406000,584477926717031,0), 
  (2055767040,1469185172414306,1), (2066034600,1588246345244906,1), (2082024000,491670080335781,1), (2088011520,1540687479965981,1), (2089848719,1099335212229928,0), (2097770400,382687152156656,1), 
  (2098110600,2001462232704281,0), (2117003040,1283569479651806,1), (2128388400,289879305775406,1), (2135095319,1197505289735428,1), (2135775719,2101659953147428,0), (2139031919,915899767287178,1), 
  (2143260000,306054387573281,0), (2147621040,1190761633270556,1), (2149247520,1355071787203481,1), (2157888600,1309822806101156,1), (2159006400,197071459394156,1), (2159868240,1582410744999431,0), 
  (2178096599,27053979106828,0), (2178239040,1097953786889306,0), (2189964600,1723038693560531,0), (2190220679,906605233338478,1), (2212320719,913719519467428,1), (2215576919,1871820585014053,0), 
  (2219124600,1124207113338656,1), (2220242400,11455766631656,0), (2220582600,1630230847179281,0), (2221104240,1396795052236931,1), (2230545719,324610666009303,0), (2239332599,2078107384132453,0), 
  (2245854719,1373339330117428,1), (2249742600,1031399266957406,0), (2250423000,2125088176645781,0), (2251200600,1537423000798031,0), (2251722240,1303987205855681,1), (2257567319,1011889596972928,0), 
  (2272876319,2060618261081053,0), (2281818600,1444615154416781,0), (2300568599,1985299537751203,1), (2307090719,1280531483736178,1), (2311659000,1939472483883281,0), (2312436600,1351807308035531,0), 
  (2312692679,720989540575978,1), (2338048919,1686204892251553,0), (2342277000,1846664637502031,0), (2355557879,1942340798953228,0), (2377256040,494702785411181,0), (2388641400,1644873862941656,0), 
  (2395348319,1875002568318553,0), (2403513000,1661048944739531,1), (2407874040,401894939029931,0), (2409500520,566205092962856,0), (2416793879,1849532952571978,0), (2423040599,1799683844988703,1), 
  (2432102879,754400365273228,0), (2434131000,1568241098358281,0), (2435164679,535373847813478,0), (2444871719,2143644455081803,1), (2448759600,428148265479281,0), (2456584319,1782194721937303,0), 
  (2457264719,542488133942428,0), (2464749000,1475433251977031,0), (2475829919,405456612190303,0), (2479377600,335340419098031,0), (2480835600,841364152938656,0), (2481357240,607928357996306,0), 
  (2493338879,661592518891978,0), (2499585599,611743411308703,1), (2499728040,123471399886181,0), (2501354520,287781553819106,1), (2511113400,1273642477416656,0), (2511709679,1491294665540353,1), 
  (2530346040,30663553504931,0), (2531972520,194973707437856,0), (2552034719,909300098211178,1), (2557636679,349758155050978,1), (2571912000,1150605789642656,1), (2573211240,329504818852556,1), 
  (2601849600,2107970284979906,0), (2603307600,470132767413656,1), (2628579719,1865220915938053,0), (2633148000,964990096880156,0), (2634181679,1305678972777853,0), (2634447240,143889126090056,1), 
  (2640292319,1503771182793553,0), (2656281719,1312793258906803,0), (2677046879,383168979748228,1), (2683293599,333319872164953,0), (2689815719,1772413069556803,0), (2695417679,1212871126396603,0), 
  (2710130400,670391475938531,1), (2720773919,34225226665303,0), (2729363040,1571273803433681,0), (2732826719,124852825226803,0), (2738282879,290361133366978,0), (2741088600,52497458698031,1), 
  (2744529599,240512025783703,0), (2751051719,1679605223175553,0), (2753591879,1339089797475103,1), (2761607520,1642776110985356,0), (2771366400,484775783176031,0), (2778073319,223022902732303,0), 
  (2800866600,1504719283501781,1), (2812287719,1586797376794303,1), (2821074599,1196432843510578,1), (2821217040,1292850264289931,0), (2822843520,1457160418222856,1), (2831484600,1411911437120531,1), 
  (2839309319,130215056351053,0), (2839989719,1034369719763053,0), (2855298719,2083098383871178,0), (2863220400,206352244032281,0), (2864082240,1591691529637556,1), (2873523719,1493989530413053,0), 
  (2879125679,934447587252853,1), (2882310599,1103624997129328,1), (2882453040,1107234571527431,0), (2893401000,176123402639531,0), (2894178600,1732319478198656,1), (2900545319,37407209969803,0), 
  (2915854319,1086135874077928,0), (2923338600,1133487897976781,0), (2950068719,306049096733053,1), (2954637000,2134368961283906,1), (2955414600,1546703785436156,0), (2961781319,2088460614995428,1), 
  (2981026919,711722505248428,1), (2985255000,2041561114902656,0), (2998535879,967858411950103,1), (3004782599,918009304366828,0), (3031619400,1839770340342281,0), (3038326319,900520181315428,1), 
  (3039006719,1804674844727428,0), (3042262919,618914658867178,0), (3054315719,709542257428678,0), (3059771879,875050565568853,1), (3072540719,120433403970553,1), (3077109000,1763137575758906,1), 
  (3078142679,1704752712217228,0), (3092855400,1654154647579781,0), (3103498919,526106812485928,0), (3113714520,575485877600981,1), (3118807919,1574835476594053,1), (3122355600,530236896498656,0), 
  (3124335240,802824835396931,1), (3136316879,1830971383295728,1), (3139378679,1611944865835978,1), (3142706040,318367877286806,1), (3154431600,943452783958031,1), (3173324040,225560030905556,1), 
  (3174950520,389870184838481,1), (3185049600,850644937576781,1), (3185571240,617209142634431,0), (3200614679,1519137019454728,1), (3203799599,1688314429331203,1), (3210321719,983546375316178,1), 
  (3214209600,251813357354906,0), (3214890000,1345502267043281,1), (3215667600,757837091195531,0), (3216189240,524401296253181,0), (3222034319,622096642171678,0), (3237343319,1670825306279803,0), 
  (3238023719,431118718284928,0), (3241279919,1389219783831553,0), (3244827600,159005510973656,1), (3276126000,1159886574280781,1), (3277159679,331196585774728,1), (3308043240,245977757109431,0), 
  (3311105040,1951785973596806,1), (3320024879,1552547844151978,1), (3326271599,1502698736568703,1), (3335333879,457415256853228,0), (3344506319,436480949409178,1), (3351990600,1978039300046156,1), 
  (3353108400,865287953339156,1), (3360495719,245503025522428,0), (3367980000,881463035137031,1), (3372341040,1766170280834306,1), (3383726400,772480106957906,0), (3384066600,247393936098656,1), 
  (3399631679,145580893012228,0), (3409338719,1753851500280553,1), (3413226600,1792423607283656,1), (3421051319,1392401767136053,1), (3421731719,152695179141178,1), (3424987919,1110796244687803,0), 
  (3429216000,695847342374531,1), (3433577040,1580554588071806,1), (3435203520,1744864742004731,0), (3442496879,1366932151389478,1), (3445302600,61778243336156,0), (3455265719,612314989791178,0), 
  (3457805879,271799564090728,0), (3460867679,52773046630978,1), (3464195040,1487746741690556,1), (3475580400,494056567814156,1), (3476176679,1101501710739103,1), (3494813040,1394938895309306,0), 
  (3498276719,1108615996868053,1), (3507060240,1786588007038181,1), (3525288599,129142610126203,1), (3531810719,1568235807518053,0), (3535698600,1421192221758656,0), (3536379000,371019880040156,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 1, [
  (22453319,758038567073288,0), (25272119,484063911994163,1), (30352439,335268872951513,1), (54846839,689794846127888,1), (83689319,572422874310788,0), (85464839,596986999746638,1), 
  (86508119,298448219231663,1), (87188519,10537655791163,1), (90085079,1725013830502463,1), (91588439,149653180189013,1), (115668119,2047655152455413,1), (117126119,205640372850413,0), 
  (152824439,2107898738833388,1), (176904119,1862039459692913,1), (177318839,318563460602888,0), (181939079,1446590291358713,0), (207522119,1769231613311663,0), (207936839,225755614221638,0), 
  (209660519,1783167521673038,0), (212557079,1353782444977463,0), (214060439,1922283046070888,0), (236779319,108383642404538,0), (238140119,1676423766930413,1), (239598119,1978270238732288,0), 
  (343942319,1927417431477038,0), (346761119,1653442776397913,0), (351841439,1504647737355263,0), (406953839,1766365864150388,0), (408677519,1179916520194913,0), (413077439,1319032044592763,0), 
  (437157119,1073172765452288,0), (438615119,1375019237254163,0), (442192079,657723597118088,0), (466414319,1556186045952038,0), (469233119,1282211390872913,1), (469913519,994300827432413,1), 
  (474313439,1133416351830263,1), (497032319,1463378199570788,1), (498807839,1487942325006638,1), (499851119,1189403544491663,0), (503428079,472107904355588,1), (504931439,1040608505449013,1), 
  (527650319,1370570353189538,1), (529011119,794749226308538,1), (530469119,1096595698110413,0), (560043839,1302326632244138,0), (561087119,1003787851729163,1), (561767519,715877288288663,1), 
  (729486119,493344696632288,1), (730166519,205434133191788,1), (757285319,674511505330163,0), (787903319,581703658948913,0), (789264119,5882532067913,0), (791402519,19818440429288,0), 
  (794299079,1734294615140588,1), (795802439,158933964827138,1), (820296839,513459938003513,1), (826420439,66126118445888,1), (850914839,420652091622263,0), (851958119,122113311107288,0), 
  (855535079,1548678922378088,0), (881118119,1871320244331038,1), (988281119,1546492781996663,0), (988695839,3016782906638,0), (989739119,1848339253798538,1), (994819439,1699544214755888,1), 
  (1049931839,1961262341551013,0), (1051655519,1374812997595538,0), (1056055439,1513928521993388,1), (1078774319,1843890369733913,1), (1080135119,1268069242852913,0), (1082273519,1282005151214288,0), 
  (1111167839,1775646648788513,0), (1115788079,759812228137463,0), (1117291439,1328312829230888,0), (1140010319,1658274676971413,1), (1141371119,1082453550090413,0), (1141785839,1682838802407263,1), 
  (1142829119,1384300021892288,0), (1171989119,989645703709163,1), (1172403839,1590030956026013,0), (1174127519,1003581612070538,1), (1178527439,1142697136468388,0), (1204065119,1198684329129788,1), 
  (1371006119,386394702231038,1), (1400263319,869407982730788,1), (1401624119,293586855849788,0), (1402038839,893972108166638,1), (1403082119,595433327651663,0), (1406659079,2021998938922463,1), 
  (1430881319,776600136349538,1), (1433700119,502625481270413,1), (1434380519,214714917829913,1), (1438780439,353830442227763,0), (1461499319,683792289968288,0), (1464318119,409817634889163,1), 
  (1464998519,121907071448663,1), (1467895079,1836383246159963,0), (1469398439,261022595846513,1), (1492117319,590984443587038,1), (1493892839,615548569022888,0), (1495616519,29099225067413,0), 
  (1500016439,168214749465263,1), (1524096119,2066216721731663,1), (1526234519,2080152630093038,0), (1629898319,173349134871413,0), (1631673839,197913260307263,0), (1632717119,2043235731199163,0), 
  (1637797439,1894440692156513,1), (1693953119,1857620038436663,1), (1697530079,1140324398300588,0), (1699033439,1708824999394013,1), (1721752319,2038786847134538,1), (1723113119,1462965720253538,1), 
  (1725251519,1476901628614913,0), (1728148079,1047516551919338,0), (1753731119,1370157873872288,1), (1758766079,954708705538088,1), (1760269439,1523209306631513,0), (1782988319,1853171154372038,1), 
  (1784763839,1877735279807888,1), (1785807119,1579196499292913,1), (1786487519,1291285935852413,1), (1813606319,1760363307990788,1), (1815381839,1784927433426638,1), (1820002079,769093012775588,0), 
  (1821505439,1337593613869013,0), (1844224319,1667555461609538,1), (1845585119,1091734334728538,1), (1847043119,1393580806530413,0), (1959286439,919958305153388,0), (1983780839,1274484278329763,1), 
  (2012623319,1157112306512663,0), (2015442119,883137651433538,0), (2019019079,165842011297463,1), (2020522439,734342612390888,0), (2043241319,1064304460131413,1), (2044602119,488483333250413,1), 
  (2046060119,790329805052288,0), (2049637079,73034164916213,0), (2051140439,641534766009638,0), (2073859319,971496613750163,0), (2104477319,878688767368913,0), (2106252839,903252892804763,0), 
  (2107976519,316803548849288,1), (2110873079,2031279723560588,0), (2136456119,210059794106663,1), (2136870839,810445046423513,0), (2138594519,223995702468038,0), (2165713319,693073074606413,0), 
  (2167074119,117251947725413,1), (2168532119,419098419527288,0), (2169212519,131187856086788,0), (2272876319,368245612272038,0), (2274237119,1936285736797913,0), (2274651839,392809737707888,1), 
  (2280775439,2089337169557138,1), (2334112319,182629919509538,0), (2335473119,1750670044035413,1), (2335887839,207194044945388,1), (2364730319,89822073128288,0), (2367549119,1959708669456038,0), 
  (2371126079,1242413029319963,0), (2372629439,1810913630413388,1), (2401744079,1149605182938713,0), (2425966319,2048067631772663,1), (2427741839,2072631757208513,0), (2428785119,1774092976693538,1), 
  (2429465519,1486182413253038,1), (2432362079,1056797336557463,1), (2433865439,1625297937650888,1), (2456584319,1955259785391413,0), (2457945119,1379438658510413,0), (2458359839,1979823910827263,0), 
  (2460083519,1393374566871788,1), (2462980079,963989490176213,0), (2487202319,1862451939010163,0), (2490701519,1300566720490538,1), (2594365319,1537624476675788,1), (2595726119,961803349794788,1), 
  (2596140839,1562188602111638,0), (2597184119,1263649821596663,0), (2655601319,1352008783913288,0), (2656962119,776187657032288,0), (2658420119,1078034128834163,0), (2663500439,929239089791513,0), 
  (2689038119,985226282452913,1), (2692615079,267930642316838,0), (2718612839,1190957216586638,0), (2719656119,892418436071663,1), (2720336519,604507872631163,1), (2748816119,497764117888538,1), 
  (2749230839,1098149370205388,0), (2753851079,82314949554338,1), (2779848839,1005341523824138,1), (2780892119,706802743309163,0), (2781572519,418892179868663,1), (2784469079,2133368354579963,1), 
  (2810466839,912533677442888,0), (2915854319,563142089672663,0), (2917629839,587706215108513,1), (2918673119,289167434593538,0), (2923753439,140372395550888,0), (2977090319,377526396910163,1), 
  (2978451119,1945566521436038,1), (2980589519,1959502429797413,1), (2983486079,1530117353101838,1), (2984989439,2098617954195263,1), (3007708319,284718550528913,0), (3009069119,1852758675054788,0), 
  (3009483839,309282675964763,1), (3014104079,1437309506720588,1), (3015607439,2005810107814013,1), (3039687119,1759950828673538,0), (3041145119,2061797300475413,1), (3044722079,1344501660339338,1), 
  (3099562319,6295011385163,0), (3100923119,1574335135911038,0), (3105958079,1158885967576838,1), (3107461439,1727386568670263,0), (3131955839,2081912541846638,1), (3132999119,1783373761331663,1), 
  (3237343319,1732520954076413,1), (3269736839,1664277233131013,1), (3298579319,1546905261313913,0), (3304975079,555634966098713,1), (3306478439,1124135567192138,1), (3330558119,878276288051663,0), 
  (3330972839,1478661540368513,1), (3332016119,1180122759853538,0), (3332696519,892212196413038,0), (3361176119,785468441670413,1), (3361590839,1385853693987263,0), (3362634119,1087314913472288,0), 
  (3363314519,799404350031788,0), (3366211079,370019273336213,0), (3367714439,938519874429638,1), (3390433319,1268481722170163,0), (3391794119,692660595289163,0), (3392208839,1293045847606013,1), 
  (3393252119,994507067091038,1), (3393932519,706596503650538,1), (3398332439,845712028048388,1), (3423870119,901699220709788,1), (3451669319,1082866029407663,0), (3455168519,520980810888038,1), 
  (3536379000,1,1)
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

private def list22_0 : List ℕ := [6930, 7800, 9368, 16928, 25830, 26378, 26700, 26910, 27804, 28268, 35700, 36150, 47168, 54600, 54728, 56154, 64050, 64178, 64710, 65604, 66068, 73080, 73500, 73950, 225150, 225360, 233730, 243180, 243600, 244260, 245154, 245618, 253178, 255068, 262628, 262950, 264054, 271950, 423150, 432180]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,1),(2,0,1),(7,0,130),(18,0,59),(8,0,45),(16,0,14),(19,0,5),(13,0,17),(3,0,129),(4,0,119),(9,0,18),(10,0,16),(20,0,8),(21,0,8),(11,0,60),(12,0,56),(17,0,10),(22,0,26),(23,0,3),(24,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,1),(2,32,28),(7,91,12),(18,273,347),(8,280,349),(16,342,364),(19,455,465),(13,38,57),(3,73,214),(4,276,65),(9,204,218),(10,268,283),(20,297,307),(21,252,259),(11,225,287),(12,304,360),(17,76,85),(22,344,378),(23,247,254),(24,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,1),(2,26,25),(7,132,40),(18,26,110),(8,58,128),(16,141,164),(19,445,459),(14,0,13),(5,0,64),(6,0,74),(9,82,101),(10,333,354),(20,172,177),(21,270,275),(11,38,112),(12,335,409),(17,475,5),(22,173,206),(23,36,41),(24,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,1),(2,23,7),(7,142,55),(18,130,281),(8,362,27),(16,227,273),(19,472,4),(14,139,17),(5,68,40),(6,65,45),(9,292,325),(10,66,105),(20,379,393),(21,1,17),(11,275,414),(12,317,456),(17,224,251),(22,266,333),(23,335,343),(24,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,9,22),(7,99,89),(18,258,126),(8,75,250),(16,431,39),(19,295,314),(13,257,36),(3,78,181),(4,211,308),(9,302,356),(10,389,33),(20,31,52),(21,11,33),(11,111,314),(12,430,160),(17,391,429),(22,481,90),(23,8,20),(24,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(2,11,1),(7,118,108),(18,259,134),(8,399,142),(16,210,285),(19,135,158),(14,64,102),(5,16,51),(6,38,88),(9,221,289),(10,262,322),(20,391,414),(21,6,29),(11,331,57),(12,301,35),(17,440,480),(22,19,125),(23,339,355),(24,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,1),(2,8,16),(7,41,123),(18,166,40),(8,363,112),(16,321,392),(19,269,293),(13,14,80),(3,148,252),(4,128,250),(9,75,134),(10,231,297),(20,327,345),(21,260,285),(11,336,65),(12,268,1),(17,471,24),(22,334,443),(23,259,272),(24,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,1),(2,29,10),(7,37,26),(18,168,45),(8,176,383),(16,313,383),(19,227,252),(13,93,161),(3,154,264),(4,35,146),(9,326,384),(10,52,109),(20,192,222),(21,291,318),(11,425,154),(12,158,366),(17,88,119),(22,352,464),(23,336,351),(24,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,1),(2,15,25),(7,125,63),(18,207,93),(8,372,123),(16,420,38),(19,306,336),(15,0,12),(3,255,41),(4,18,144),(9,45,106),(10,19,80),(20,367,389),(21,109,135),(11,346,84),(12,8,226),(17,266,314),(22,231,350),(23,340,356),(24,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,1),(2,2,13),(7,82,149),(18,283,175),(8,131,339),(16,120,188),(19,262,289),(14,134,27),(5,28,86),(6,94,1),(9,376,22),(10,302,364),(20,197,228),(21,276,303),(11,149,374),(12,297,46),(17,381,423),(22,162,272),(23,46,54),(24,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,1),(2,6,4),(7,67,102),(18,22,350),(8,190,11),(16,400,31),(19,365,395),(13,258,62),(3,295,218),(4,287,199),(9,316,397),(10,216,304),(20,266,295),(21,77,100),(11,339,138),(12,200,7),(17,305,357),(22,259,408),(23,165,185),(24,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,1),(2,29,10),(7,15,26),(18,294,257),(8,400,200),(16,311,403),(19,413,446),(13,140,236),(3,3,279),(4,67,341),(9,10,91),(10,8,90),(20,336,369),(21,266,299),(11,383,200),(12,245,54),(17,176,213),(22,84,226),(23,264,279),(24,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(2,11,1),(7,31,108),(18,176,235),(8,191,106),(16,96,214),(19,77,116),(14,122,38),(5,54,108),(6,36,84),(9,250,357),(10,271,380),(20,229,267),(21,286,332),(11,252,150),(12,258,147),(17,291,359),(22,154,338),(23,51,69),(24,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,1),(2,15,25),(7,16,63),(18,279,44),(8,256,218),(16,376,54),(19,176,224),(13,228,87),(3,14,260),(4,143,42),(9,189,314),(10,185,316),(20,288,338),(21,85,123),(11,453,398),(12,159,105),(17,207,289),(22,247,474),(23,177,199),(24,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,1),(2,8,16),(7,41,123),(18,274,40),(8,43,1),(16,172,319),(19,97,147),(14,117,43),(5,133,85),(6,102,52),(9,26,157),(10,6,125),(20,425,471),(21,20,68),(11,9,448),(12,240,195),(17,80,143),(22,242,469),(23,357,375),(24,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,1),(2,12,7),(7,48,76),(18,229,7),(8,18,442),(16,390,72),(19,273,320),(15,20,52),(3,198,117),(4,155,79),(9,282,407),(10,180,315),(20,403,450),(21,120,162),(11,32,477),(12,418,379),(17,390,472),(22,470,200),(23,358,376),(24,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,1),(2,3,19),(7,141,117),(18,43,261),(8,295,327),(16,359,65),(19,327,383),(13,67,238),(3,229,284),(4,75,129),(9,121,273),(10,384,108),(20,306,363),(21,87,139),(11,23,45),(12,138,167),(17,426,30),(22,1,256),(23,183,208),(24,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,1),(2,29,10),(7,15,26),(18,37,257),(8,83,114),(16,161,332),(19,246,302),(14,33,121),(5,70,96),(6,69,96),(9,385,112),(10,198,348),(20,440,14),(21,23,78),(11,66,87),(12,220,249),(17,256,354),(22,490,253),(23,361,383),(24,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,1),(2,14,19),(7,86,94),(18,316,171),(8,313,351),(16,268,425),(19,343,397),(13,30,204),(3,292,10),(4,103,168),(9,69,219),(10,409,134),(20,244,301),(21,309,373),(11,159,192),(12,74,103),(17,396,6),(22,329,102),(23,359,380),(24,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(2,0,1),(7,22,130),(18,359,217),(8,53,97),(16,379,80),(19,417,475),(15,49,24),(3,53,141),(4,91,165),(9,214,363),(10,378,107),(20,416,468),(21,125,175),(11,79,121),(12,401,436),(17,109,183),(22,216,485),(23,362,385),(24,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,20,22),(7,131,68),(18,60,297),(8,258,299),(16,76,240),(19,376,429),(14,106,49),(5,88,130),(6,115,7),(9,122,278),(10,239,392),(20,250,310),(21,292,356),(11,363,410),(12,216,260),(17,195,293),(22,142,411),(23,55,88),(24,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,1),(2,15,25),(7,125,63),(18,167,93),(8,236,338),(16,372,93),(19,70,133),(13,40,235),(3,81,294),(4,216,78),(9,398,145),(10,101,273),(20,88,153),(21,31,90),(11,378,479),(12,326,422),(17,421,38),(22,202,12),(23,32,60),(24,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,1),(2,24,13),(7,116,21),(18,173,101),(8,337,438),(16,348,77),(19,474,53),(13,198,104),(3,92,308),(4,4,228),(9,56,230),(10,154,327),(20,317,382),(21,89,153),(11,74,174),(12,115,221),(17,141,218),(22,232,46),(23,186,219),(24,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,1),(2,14,19),(7,65,94),(18,70,15),(8,84,178),(16,264,446),(19,42,109),(13,84,277),(3,153,23),(4,131,20),(9,180,345),(10,366,113),(20,385,449),(21,284,351),(11,119,227),(12,164,270),(17,18,110),(22,61,366),(23,281,317),(24,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,20,22),(7,109,68),(18,298,143),(8,185,66),(16,73,175),(19,8,204),(13,142,158),(3,15,65),(4,71,120),(9,418,95),(10,115,217),(20,106,303),(21,353,83),(11,31,371),(12,308,174),(17,283,107),(22,473,403),(23,353,444),(24,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,1),(2,8,16),(7,104,123),(18,301,150),(8,12,336),(16,61,165),(19,444,163),(13,218,239),(3,19,76),(4,316,27),(9,247,348),(10,359,39),(20,456,171),(21,384,107),(11,113,466),(12,203,64),(17,389,191),(22,489,416),(23,419,33),(24,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,9,22),(7,143,89),(18,157,67),(8,401,323),(16,163,302),(19,178,387),(13,229,269),(3,164,4),(4,76,275),(9,156,281),(10,49,168),(20,304,30),(21,92,288),(11,340,267),(12,460,382),(17,417,226),(22,363,323),(23,101,207),(24,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,1),(2,30,16),(7,119,144),(18,278,288),(8,429,432),(16,151,312),(19,329,58),(13,68,132),(3,17,27),(4,5,22),(9,90,235),(10,242,386),(20,316,50),(21,95,301),(11,389,399),(12,432,438),(17,130,455),(22,112,115),(23,106,218),(24,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,1),(2,6,4),(7,110,102),(18,287,295),(8,71,80),(16,135,293),(19,248,467),(13,231,11),(3,24,48),(4,152,163),(9,176,319),(10,300,22),(20,63,274),(21,159,369),(11,81,88),(12,224,231),(17,329,170),(22,145,149),(23,263,374),(24,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,1),(2,17,4),(7,56,81),(18,187,203),(8,87,103),(16,40,189),(19,261,477),(13,193,260),(3,97,128),(4,181,209),(9,119,270),(10,326,50),(20,480,220),(21,394,134),(11,221,239),(12,161,176),(17,299,146),(22,477,484),(23,428,50),(24,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,1),(2,3,19),(7,141,117),(18,234,261),(8,263,285),(16,143,310),(19,346,76),(15,21,39),(3,209,245),(4,160,206),(9,267,409),(10,295,21),(20,167,387),(21,198,416),(11,152,168),(12,10,30),(17,23,341),(22,365,372),(23,430,52),(24,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,1),(2,23,7),(7,98,55),(18,312,340),(8,30,56),(16,307,11),(19,297,29),(14,42,79),(5,8,27),(6,5,27),(9,177,322),(10,151,305),(20,6,227),(21,377,117),(11,432,463),(12,299,320),(17,120,450),(22,279,294),(23,140,251),(24,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,20,22),(7,109,68),(18,42,143),(8,333,417),(16,389,109),(19,315,55),(14,34,84),(5,73,10),(6,73,141),(9,371,116),(10,313,55),(20,206,431),(21,97,311),(11,183,266),(12,281,358),(17,374,215),(22,381,423),(23,436,57),(24,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(2,11,1),(7,75,108),(18,64,184),(8,74,163),(16,299,21),(19,440,190),(14,107,5),(5,91,35),(6,121,67),(9,105,284),(10,351,97),(20,17,243),(21,381,129),(11,1,99),(12,279,374),(17,315,172),(22,35,85),(23,145,261),(24,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,1),(2,8,16),(7,84,123),(18,172,353),(8,374,69),(16,378,119),(19,469,217),(14,103,9),(5,22,21),(6,42,40),(9,312,76),(10,83,274),(20,226,453),(21,102,327),(11,242,397),(12,263,416),(17,96,441),(22,134,205),(23,438,64),(24,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,1),(2,5,31),(7,7,135),(18,77,266),(8,334,29),(16,26,229),(19,115,351),(13,86,201),(3,166,168),(4,136,142),(9,167,349),(10,57,243),(20,152,386),(21,368,124),(11,244,408),(12,227,380),(17,117,473),(22,450,43),(23,368,480),(24,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,1),(2,12,7),(7,90,76),(18,127,322),(8,346,47),(16,123,333),(19,155,389),(15,13,44),(3,270,296),(4,30,45),(9,135,327),(10,265,36),(20,193,427),(21,208,444),(11,256,434),(12,445,133),(17,416,270),(22,351,437),(23,439,66),(24,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,1),(2,3,19),(7,34,117),(18,307,201),(8,170,402),(16,98,325),(19,212,452),(13,43,184),(3,307,124),(4,291,101),(9,403,192),(10,44,248),(20,95,337),(21,163,408),(11,248,481),(12,162,388),(17,448,318),(22,373,2),(23,275,398),(24,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,9,22),(7,79,89),(18,164,338),(8,276,267),(16,366,60),(19,169,60),(13,101,63),(3,188,163),(4,226,203),(9,224,361),(10,212,353),(20,294,182),(21,230,131),(11,157,140),(12,305,298),(17,228,316),(22,282,39),(23,347,43),(24,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,1),(2,21,28),(7,62,35),(18,284,174),(8,223,277),(16,381,87),(19,399,298),(13,69,58),(3,28,171),(4,10,145),(9,79,241),(10,356,91),(20,83,462),(21,170,86),(11,35,89),(12,24,79),(17,221,324),(22,5,278),(23,192,390),(24,0,86),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [432600, 432728, 433050, 434154, 441630, 442500, 442710, 444068, 451080, 451950, 452160, 453054, 453518, 460530, 461078, 461610, 462968, 470400, 471060, 604718, 612278, 621180, 622050, 623154, 623618, 630630, 631050, 631500, 632604, 633068, 640080, 649530, 650078, 650610, 651504, 659400, 659528, 660060, 668430, 668850]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,7,1),(2,30,16),(7,54,144),(18,292,183),(8,315,389),(16,354,71),(19,318,218),(13,233,217),(3,40,189),(4,156,296),(9,164,321),(10,410,145),(20,311,208),(21,236,146),(11,209,271),(12,284,344),(17,442,55),(22,38,316),(23,352,49),(24,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,1),(2,23,7),(7,78,55),(18,286,181),(8,108,161),(16,156,335),(19,239,140),(14,118,115),(5,140,48),(6,103,12),(9,3,169),(10,226,387),(20,446,348),(21,168,84),(11,249,315),(12,359,427),(17,277,375),(22,34,312),(23,25,223),(24,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,20,22),(7,1,68),(18,189,87),(8,67,130),(16,271,441),(19,375,275),(13,110,103),(3,102,246),(4,289,92),(9,283,15),(10,197,360),(20,381,279),(21,445,345),(11,254,324),(12,328,397),(17,309,406),(22,354,143),(23,437,143),(24,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,1),(2,27,31),(7,85,6),(18,239,148),(8,77,148),(16,370,83),(19,407,310),(15,22,18),(3,220,30),(4,162,334),(9,252,414),(10,402,143),(20,421,326),(21,280,184),(11,269,345),(12,67,144),(17,125,203),(22,255,48),(23,26,224),(24,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,9,22),(7,36,89),(18,46,20),(8,253,397),(16,363,100),(19,62,458),(13,200,213),(3,241,195),(4,292,241),(9,14,195),(10,121,311),(20,94,4),(21,174,91),(11,83,224),(12,5,136),(17,438,64),(22,240,66),(23,196,397),(24,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,1),(2,8,16),(7,127,123),(18,324,304),(8,109,227),(16,257,1),(19,36,427),(13,245,259),(3,310,269),(4,222,183),(9,217,396),(10,395,152),(20,392,298),(21,453,358),(11,307,461),(12,311,453),(17,34,134),(22,104,419),(23,440,151),(24,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,1),(2,29,10),(7,124,26),(18,325,310),(8,377,52),(16,246,443),(19,1,390),(13,35,50),(3,315,280),(4,117,85),(9,40,229),(10,209,394),(20,262,169),(21,14,392),(11,395,62),(12,207,342),(17,128,216),(22,121,436),(23,29,232),(24,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,1),(2,2,13),(7,17,149),(18,71,63),(8,318,14),(16,58,262),(19,32,421),(14,109,119),(5,97,93),(6,123,118),(9,94,288),(10,41,223),(20,269,176),(21,471,375),(11,120,279),(12,337,19),(17,432,58),(22,418,251),(23,234,427),(24,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,1),(2,30,16),(7,10,144),(18,177,233),(8,292,40),(16,352,111),(19,214,126),(13,44,81),(3,104,219),(4,224,332),(9,370,153),(10,323,104),(20,112,28),(21,177,105),(11,139,351),(12,463,193),(17,151,259),(22,486,345),(23,200,408),(24,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,1),(2,29,10),(7,100,26),(18,83,154),(8,139,340),(16,243,10),(19,189,104),(13,89,122),(3,178,297),(4,148,277),(9,151,354),(10,167,372),(20,406,322),(21,458,370),(11,365,95),(12,289,31),(17,211,342),(22,337,204),(23,447,159),(24,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,1),(2,17,4),(7,97,81),(18,85,159),(8,410,162),(16,233,3),(19,148,61),(13,165,206),(3,185,301),(4,47,171),(9,401,188),(10,404,188),(20,275,190),(21,19,403),(11,457,195),(12,188,402),(17,322,447),(22,360,222),(23,34,236),(24,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,1),(2,3,19),(7,34,117),(18,133,201),(8,147,360),(16,344,110),(19,226,145),(15,14,25),(3,285,85),(4,33,167),(9,123,332),(10,374,157),(20,445,366),(21,287,212),(11,377,124),(12,34,257),(17,44,156),(22,241,116),(23,38,240),(24,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,1),(2,23,7),(7,142,55),(18,198,281),(8,362,122),(16,50,273),(19,183,99),(14,28,50),(5,37,104),(6,101,9),(9,29,244),(10,233,23),(20,281,196),(21,1,386),(11,175,414),(12,317,71),(17,144,251),(22,168,44),(23,235,435),(24,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,1),(2,18,10),(7,134,49),(18,305,81),(8,335,152),(16,338,124),(19,363,288),(13,169,237),(3,313,238),(4,154,81),(9,310,108),(10,98,321),(20,120,46),(21,187,116),(11,203,482),(12,434,244),(17,352,4),(22,227,137),(23,203,414),(24,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,20,22),(7,1,68),(18,306,87),(8,192,24),(16,122,373),(19,203,125),(14,18,56),(5,113,81),(6,11,126),(9,236,31),(10,391,193),(20,1,408),(21,180,113),(11,418,223),(12,303,111),(17,402,50),(22,262,165),(23,42,246),(24,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,1),(2,5,31),(7,73,135),(18,210,3),(8,445,254),(16,219,12),(19,296,220),(13,8,70),(3,36,329),(4,320,266),(9,337,139),(10,178,405),(20,285,215),(21,22,415),(11,26,318),(12,165,457),(17,49,171),(22,108,13),(23,39,243),(24,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(2,11,1),(7,118,108),(18,335,134),(8,399,221),(16,37,285),(19,331,256),(14,96,127),(5,131,116),(6,66,49),(9,389,199),(10,12,238),(20,291,223),(21,6,398),(11,234,57),(12,301,124),(17,340,480),(22,412,319),(23,238,442),(24,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,1),(2,15,25),(7,101,63),(18,66,308),(8,8,358),(16,309,114),(19,428,366),(13,171,263),(3,190,276),(4,227,318),(9,328,152),(10,349,174),(20,362,290),(21,250,188),(11,427,304),(12,208,88),(17,260,412),(22,18,448),(23,367,83),(24,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,1),(2,26,25),(7,47,40),(18,344,213),(8,23,378),(16,205,23),(19,439,380),(13,133,225),(3,244,2),(4,257,12),(9,277,98),(10,375,202),(20,299,237),(21,27,428),(11,75,454),(12,143,36),(17,227,383),(22,347,287),(23,45,256),(24,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,1),(2,29,10),(7,37,26),(18,56,45),(8,16,3),(16,315,7),(19,141,195),(14,58,135),(5,136,123),(6,70,60),(9,280,412),(10,408,118),(20,479,54),(21,70,111),(11,77,71),(12,477,458),(17,428,246),(22,82,75),(23,306,81),(24,0,131),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,1),(2,26,25),(7,47,40),(18,163,213),(8,310,364),(16,396,104),(19,161,221),(14,51,137),(5,52,98),(6,127,33),(9,52,209),(10,139,299),(20,202,260),(21,247,304),(11,317,366),(12,452,21),(17,184,48),(22,176,199),(23,108,387),(24,0,132),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,1),(2,12,7),(7,3,76),(18,291,55),(8,26,143),(16,139,330),(19,471,50),(13,71,273),(3,44,299),(4,23,280),(9,67,245),(10,47,218),(20,335,402),(21,253,322),(11,158,272),(12,84,205),(17,346,190),(22,392,451),(23,280,61),(24,0,133),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(2,11,1),(7,95,108),(18,192,341),(8,311,435),(16,33,221),(19,438,28),(13,112,27),(3,114,31),(4,293,220),(9,271,20),(10,312,65),(20,146,216),(21,60,118),(11,376,21),(12,391,45),(17,425,268),(22,244,309),(23,35,319),(24,0,134),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,1),(2,18,10),(7,28,49),(18,247,27),(8,321,450),(16,131,326),(19,3,69),(15,23,2),(3,230,174),(4,169,114),(9,242,417),(10,95,277),(20,184,256),(21,366,438),(11,388,42),(12,134,271),(17,217,102),(22,151,215),(23,112,393),(24,0,135),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,1),(2,5,31),(7,136,135),(18,320,102),(8,91,204),(16,290,29),(19,434,23),(14,44,141),(5,19,142),(6,6,131),(9,147,330),(10,377,130),(20,27,90),(21,76,137),(11,197,330),(12,421,82),(17,337,186),(22,70,144),(23,316,98),(24,0,136),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(2,0,1),(7,129,130),(18,50,271),(8,68,233),(16,126,337),(19,134,211),(13,203,136),(3,250,321),(4,297,24),(9,0,202),(10,240,16),(20,346,422),(21,256,335),(11,210,401),(12,63,259),(17,69,420),(22,141,229),(23,284,73),(24,0,137),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,9,22),(7,122,89),(18,54,280),(8,158,342),(16,106,320),(19,52,129),(13,73,15),(3,261,336),(4,96,164),(9,81,287),(10,296,71),(20,89,160),(21,324,400),(11,379,92),(12,325,49),(17,255,139),(22,170,270),(23,432,231),(24,0,138),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,1),(2,32,28),(7,71,12),(18,331,185),(8,357,90),(16,19,234),(19,108,186),(13,246,183),(3,320,59),(4,225,310),(9,204,399),(10,82,283),(20,157,238),(21,65,132),(11,435,151),(12,369,94),(17,138,17),(22,491,97),(23,40,328),(24,0,139),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,1),(2,6,4),(7,2,102),(18,8,246),(8,365,111),(16,116,336),(19,151,225),(15,50,40),(3,94,199),(4,104,208),(9,178,372),(10,291,69),(20,200,278),(21,372,451),(11,451,169),(12,108,316),(17,437,302),(22,393,6),(23,116,404),(24,0,140),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,1),(2,26,25),(7,111,40),(18,78,323),(8,124,316),(16,280,43),(19,103,181),(14,110,80),(5,103,6),(6,124,28),(9,82,293),(10,148,354),(20,40,115),(21,79,152),(11,245,465),(12,403,141),(17,62,413),(22,313,421),(23,323,107),(24,0,141),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,1),(2,21,28),(7,103,35),(18,182,121),(8,110,354),(16,112,351),(19,286,371),(13,45,7),(3,118,341),(4,229,112),(9,359,158),(10,13,228),(20,361,443),(21,261,347),(11,259,48),(12,48,310),(17,250,145),(22,379,23),(23,288,82),(24,0,142),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,9,22),(7,79,89),(18,313,338),(8,140,2),(16,102,362),(19,430,39),(13,172,159),(3,322,20),(4,157,207),(9,302,113),(10,208,33),(20,374,460),(21,267,362),(11,316,176),(12,26,356),(17,462,358),(22,131,299),(23,291,92),(24,0,143),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(2,11,1),(7,95,108),(18,314,341),(8,6,329),(16,343,144),(19,277,368),(14,19,11),(5,118,141),(6,15,41),(9,221,37),(10,79,322),(20,252,343),(21,263,360),(11,53,400),(12,364,235),(17,31,408),(22,158,331),(23,123,417),(24,0,144),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,1),(2,29,10),(7,15,26),(18,216,257),(8,232,121),(16,440,250),(19,370,460),(13,10,284),(3,49,119),(4,328,51),(9,326,146),(10,293,109),(20,58,149),(21,96,182),(11,144,14),(12,229,96),(17,150,57),(22,3,180),(23,120,415),(24,0,145),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,1),(2,15,25),(7,101,63),(18,265,308),(8,431,309),(16,92,361),(19,443,54),(15,47,45),(3,165,239),(4,313,48),(9,45,300),(10,259,80),(20,230,321),(21,379,7),(11,73,436),(12,72,423),(17,345,232),(22,380,67),(23,124,418),(24,0,146),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,1),(2,6,4),(7,46,102),(18,73,188),(8,249,195),(16,70,355),(19,20,118),(13,174,186),(3,202,64),(4,233,102),(9,316,155),(10,40,304),(20,130,233),(21,338,441),(11,67,2),(12,273,213),(17,376,280),(22,404,128),(23,445,255),(24,0,147),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,1),(2,32,28),(7,71,12),(18,65,185),(8,35,440),(16,334,159),(19,419,38),(14,90,97),(5,53,5),(6,129,79),(9,160,419),(10,279,114),(20,265,368),(21,269,371),(11,106,47),(12,343,287),(17,208,135),(22,399,123),(23,130,424),(24,0,148),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,1),(2,17,4),(7,140,81),(18,348,98),(8,268,219),(16,430,263),(19,31,132),(13,134,151),(3,257,143),(4,261,135),(9,264,100),(10,63,330),(20,71,166),(21,101,193),(11,204,141),(12,210,149),(17,349,248),(22,236,461),(23,126,422),(24,0,149),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,1),(2,18,10),(7,28,49),(18,193,27),(8,194,203),(16,78,391),(19,245,357),(13,144,181),(3,47,71),(4,26,46),(9,173,27),(10,177,42),(20,396,25),(21,274,385),(11,428,438),(12,465,480),(17,372,290),(22,119,369),(23,301,109),(24,0,150),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,1),(2,27,31),(7,20,6),(18,200,38),(8,290,304),(16,59,367),(19,167,279),(13,18,52),(3,55,93),(4,161,194),(9,249,111),(10,230,96),(20,140,249),(21,342,454),(11,115,127),(12,250,264),(17,100,22),(22,152,405),(23,453,265),(24,0,151),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [669300, 669510, 800730, 801150, 801278, 801600, 819630, 820050, 820500, 822068, 829950, 831054, 839078, 839400, 839610, 848400, 848528, 849954, 857978, 858300, 858510, 859404, 867428, 999180, 1009178, 1018080, 1020054, 1020518, 1027950, 1028078, 1028400, 1028610, 1037400, 1037528, 1037850, 1038060, 1038954, 1039418, 1046430, 1046850]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,11,1),(2,17,4),(7,120,81),(18,103,315),(8,36,57),(16,427,284),(19,219,332),(13,187,224),(3,120,160),(4,295,333),(9,365,232),(10,26,310),(20,209,319),(21,81,173),(11,164,182),(12,294,309),(17,451,368),(22,468,224),(23,53,363),(24,0,152),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,1),(2,5,31),(7,115,135),(18,106,319),(8,305,330),(16,417,274),(19,182,290),(13,266,19),(3,125,170),(4,192,235),(9,197,63),(10,260,119),(20,80,188),(21,106,209),(11,251,273),(12,191,209),(17,74,478),(22,483,243),(23,133,429),(24,0,153),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,1),(2,15,25),(7,125,63),(18,167,93),(8,236,338),(16,372,93),(19,392,133),(13,234,41),(3,201,61),(4,97,311),(9,115,295),(10,383,124),(20,88,315),(21,336,90),(11,219,321),(12,173,275),(17,242,356),(22,45,335),(23,365,230),(24,0,179),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,1),(2,24,13),(7,116,21),(18,173,101),(8,337,438),(16,348,77),(19,309,53),(13,102,202),(3,210,80),(4,240,111),(9,200,367),(10,18,183),(20,317,64),(21,399,153),(11,390,17),(12,431,58),(17,461,83),(22,73,374),(23,19,382),(24,0,180),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,1),(2,17,4),(7,140,81),(18,169,98),(8,120,202),(16,150,340),(19,233,462),(14,52,104),(5,58,13),(6,132,91),(9,39,216),(10,253,5),(20,451,195),(21,334,88),(11,439,63),(12,40,142),(17,301,405),(22,69,370),(23,194,58),(24,0,181),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,1),(2,14,19),(7,65,94),(18,70,15),(8,84,178),(16,264,446),(19,369,109),(13,276,90),(3,263,150),(4,25,253),(9,318,65),(10,225,396),(20,385,131),(21,130,351),(11,447,70),(12,6,102),(17,326,433),(22,394,195),(23,114,470),(24,0,182),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,1),(2,24,13),(7,74,21),(18,53,160),(8,312,105),(16,347,117),(19,205,447),(13,205,61),(3,265,110),(4,304,147),(9,411,205),(10,352,140),(20,117,358),(21,344,110),(11,332,93),(12,127,373),(17,169,287),(22,32,407),(23,370,242),(24,0,183),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(2,0,1),(7,66,130),(18,58,170),(8,412,186),(16,324,99),(19,124,374),(13,74,220),(3,272,130),(4,100,299),(9,71,291),(10,406,199),(20,340,100),(21,410,166),(11,24,276),(12,389,169),(17,371,20),(22,62,439),(23,28,399),(24,0,184),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,1),(2,23,7),(7,13,55),(18,334,69),(8,155,398),(16,238,16),(19,180,420),(13,248,105),(3,333,200),(4,230,93),(9,191,404),(10,194,411),(20,411,168),(21,140,376),(11,72,326),(12,435,218),(17,231,364),(22,382,264),(23,121,490),(24,0,185),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,1),(2,17,4),(7,56,81),(18,84,203),(8,381,172),(16,44,279),(19,173,416),(14,112,40),(5,110,56),(6,125,87),(9,72,299),(10,264,58),(20,284,51),(21,155,395),(11,367,155),(12,479,262),(17,161,281),(22,203,98),(23,401,282),(24,0,186),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(2,11,1),(7,138,108),(18,91,289),(8,181,42),(16,226,28),(19,330,96),(13,92,261),(3,203,222),(4,158,185),(9,125,360),(10,390,204),(20,423,189),(21,144,389),(11,122,464),(12,412,274),(17,446,103),(22,135,52),(23,127,7),(24,0,187),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,1),(2,18,10),(7,72,49),(18,142,346),(8,189,65),(16,329,130),(19,372,138),(15,15,53),(3,309,344),(4,40,84),(9,96,336),(10,176,416),(20,461,236),(21,466,225),(11,136,478),(12,157,16),(17,241,397),(22,33,454),(23,204,89),(24,0,188),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,1),(2,2,13),(7,39,149),(18,317,224),(8,246,179),(16,107,393),(19,349,120),(14,20,124),(5,124,46),(6,18,99),(9,208,43),(10,190,34),(20,22,280),(21,349,133),(11,171,90),(12,429,350),(17,136,269),(22,49,11),(23,209,97),(24,0,189),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,1),(2,32,28),(7,113,12),(18,219,137),(8,217,153),(16,209,42),(19,476,254),(13,215,124),(3,57,240),(4,94,281),(9,61,320),(10,164,3),(20,435,212),(21,150,401),(11,177,101),(12,394,318),(17,159,304),(22,371,330),(23,134,17),(24,0,190),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,20,22),(7,109,68),(18,220,143),(8,39,427),(16,198,30),(19,433,216),(13,12,209),(3,62,248),(4,339,176),(9,313,150),(10,400,241),(20,309,84),(21,171,437),(11,262,198),(12,291,219),(17,247,411),(22,387,348),(23,206,95),(24,0,191),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,1),(2,30,16),(7,139,144),(18,80,74),(8,64,61),(16,292,136),(19,89,360),(13,175,107),(3,213,205),(4,242,232),(9,305,163),(10,146,10),(20,380,159),(21,420,205),(11,184,178),(12,330,324),(17,11,163),(22,291,288),(23,44,421),(24,0,192),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,1),(2,23,7),(7,13,55),(18,72,69),(8,287,282),(16,91,404),(19,14,282),(14,91,57),(5,60,55),(6,134,128),(9,142,1),(10,388,246),(20,35,300),(21,354,149),(11,229,226),(12,410,407),(17,330,19),(22,286,283),(23,214,102),(24,0,193),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,1),(2,27,31),(7,20,6),(18,28,38),(8,255,266),(16,305,148),(19,185,453),(15,7,55),(3,29,51),(4,254,265),(9,391,255),(10,142,7),(20,7,276),(21,472,249),(11,247,255),(12,114,120),(17,168,331),(22,22,25),(23,215,103),(24,0,194),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(2,11,1),(7,138,108),(18,199,289),(8,324,403),(16,81,414),(19,157,432),(14,1,131),(5,7,69),(6,107,24),(9,80,379),(10,159,43),(20,48,324),(21,359,157),(11,282,353),(12,387,471),(17,53,204),(22,42,74),(23,220,113),(24,0,195),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,1),(2,8,16),(7,64,123),(18,111,191),(8,288,367),(16,186,63),(19,292,84),(13,189,148),(3,134,287),(4,301,113),(9,355,238),(10,127,14),(20,459,253),(21,156,425),(11,288,361),(12,352,424),(17,82,234),(22,361,400),(23,139,37),(24,0,196),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,1),(2,29,10),(7,60,26),(18,112,197),(8,117,180),(16,174,52),(19,251,43),(13,267,230),(3,139,298),(4,195,16),(9,187,66),(10,370,251),(20,331,128),(21,179,467),(11,375,455),(12,252,322),(17,173,348),(22,375,414),(23,216,111),(24,0,197),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,1),(2,15,25),(7,146,63),(18,161,256),(8,294,386),(16,295,160),(19,334,122),(15,42,31),(3,242,75),(4,184,11),(9,329,212),(10,343,220),(20,20,296),(21,5,264),(11,299,382),(12,95,182),(17,367,68),(22,260,303),(23,221,115),(24,0,198),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,1),(2,32,28),(7,113,12),(18,337,137),(8,368,44),(16,74,424),(19,304,107),(14,73,67),(5,90,77),(6,77,63),(9,16,341),(10,358,258),(20,62,342),(21,364,161),(11,337,483),(12,367,41),(17,233,436),(22,276,356),(23,225,118),(24,0,199),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,1),(2,27,31),(7,42,6),(18,300,190),(8,85,291),(16,118,345),(19,127,45),(13,75,116),(3,66,226),(4,34,186),(9,36,248),(10,269,54),(20,354,271),(21,423,343),(11,393,145),(12,217,443),(17,87,444),(22,175,290),(23,446,409),(24,0,223),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,1),(2,17,4),(7,33,81),(18,57,49),(8,443,269),(16,350,140),(19,117,44),(14,37,72),(5,95,84),(6,80,72),(9,324,131),(10,337,141),(20,248,170),(21,424,352),(11,190,15),(12,59,361),(17,323,202),(22,445,114),(23,289,249),(24,0,224),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,1),(2,3,19),(7,141,117),(18,186,261),(8,156,55),(16,94,371),(19,422,362),(13,47,141),(3,142,267),(4,243,28),(9,334,170),(10,234,67),(20,378,313),(21,432,367),(11,25,405),(12,175,69),(17,2,380),(22,166,362),(23,454,420),(24,0,225),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,9,22),(7,14,89),(18,149,228),(8,447,373),(16,86,368),(19,436,379),(15,16,41),(3,319,140),(4,49,212),(9,83,340),(10,289,116),(20,235,165),(21,75,13),(11,258,172),(12,223,137),(17,362,262),(22,417,132),(23,292,262),(24,0,226),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,1),(2,29,10),(7,124,26),(18,214,310),(8,201,136),(16,249,68),(19,394,333),(14,30,81),(5,50,129),(6,104,31),(9,415,253),(10,144,401),(20,70,5),(21,235,172),(11,61,467),(12,38,428),(17,476,373),(22,336,53),(23,488,455),(24,0,227),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(2,0,1),(7,107,130),(18,327,114),(8,272,248),(16,64,360),(19,15,435),(13,48,168),(3,6,305),(4,314,263),(9,350,206),(10,64,344),(20,135,75),(21,36,447),(11,250,231),(12,411,390),(17,400,310),(22,438,182),(23,119,94),(24,0,228),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,1),(2,26,25),(7,132,40),(18,321,110),(8,58,31),(16,328,164),(19,411,361),(14,21,88),(5,127,106),(6,19,145),(9,196,48),(10,307,153),(20,272,219),(21,435,378),(11,292,274),(12,20,2),(17,229,155),(22,433,177),(23,296,270),(24,0,229),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,1),(2,23,7),(7,58,55),(18,225,21),(8,22,5),(16,435,278),(19,65,12),(13,216,51),(3,68,22),(4,99,60),(9,46,323),(10,278,122),(20,204,147),(21,219,167),(11,297,280),(12,467,442),(17,257,180),(22,263,9),(23,217,189),(24,0,230),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(2,11,1),(7,53,108),(18,227,24),(8,289,270),(16,422,269),(19,24,454),(13,13,127),(3,74,32),(4,342,305),(9,304,154),(10,93,367),(20,73,19),(21,255,200),(11,381,369),(12,349,334),(17,366,275),(22,275,24),(23,294,267),(24,0,231),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,1),(2,21,28),(7,83,35),(18,86,332),(8,307,369),(16,53,377),(19,159,110),(13,177,34),(3,225,332),(4,251,8),(9,296,168),(10,261,129),(20,143,97),(21,41,463),(11,301,355),(12,393,449),(17,113,45),(22,187,463),(23,125,100),(24,0,232),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,1),(2,14,19),(7,106,94),(18,79,330),(8,99,146),(16,317,176),(19,81,33),(14,92,14),(5,66,119),(6,137,43),(9,130,7),(10,74,373),(20,282,239),(21,440,391),(11,347,402),(12,4,55),(17,443,365),(22,186,460),(23,302,277),(24,0,233),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(2,11,1),(7,31,108),(18,354,235),(8,59,115),(16,419,288),(19,215,165),(13,59,208),(3,277,52),(4,32,149),(9,406,286),(10,51,347),(20,221,162),(21,227,178),(11,352,416),(12,439,18),(17,474,399),(22,14,281),(23,222,195),(24,0,234),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,1),(2,32,28),(7,27,12),(18,356,240),(8,328,391),(16,412,281),(19,172,123),(13,139,3),(3,283,60),(4,278,55),(9,237,109),(10,290,163),(20,87,44),(21,257,215),(11,443,18),(12,333,386),(17,90,21),(22,28,302),(23,297,274),(24,0,235),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,1),(2,18,10),(7,114,49),(18,34,293),(8,70,129),(16,66,395),(19,253,206),(15,8,46),(3,46,192),(4,258,50),(9,377,258),(10,255,128),(20,257,211),(21,82,40),(11,372,437),(12,185,246),(17,267,196),(22,409,194),(23,303,278),(24,0,236),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,1),(2,5,31),(7,73,135),(18,104,3),(8,274,348),(16,223,89),(19,207,160),(14,10,94),(5,83,3),(6,47,108),(9,297,172),(10,112,419),(20,91,49),(21,243,197),(11,165,240),(12,482,60),(17,382,313),(22,328,122),(23,5,469),(24,0,237),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(2,0,1),(7,66,130),(18,204,170),(8,247,379),(16,62,408),(19,388,352),(13,146,28),(3,70,337),(4,36,302),(9,140,32),(10,398,298),(20,417,377),(21,446,405),(11,188,306),(12,106,233),(17,111,56),(22,396,212),(23,465,449),(24,0,238),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,9,22),(7,59,89),(18,211,179),(8,353,17),(16,45,388),(19,307,271),(13,22,190),(3,83,5),(4,177,106),(9,224,120),(10,38,353),(20,156,119),(21,48,3),(11,357,3),(12,371,25),(17,307,237),(22,428,245),(23,132,110),(24,0,239),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [1046978, 1047300, 1047510, 1048868, 1056750, 1065330, 1066410, 1197630, 1198500, 1200068, 1217078, 1217610, 1218968, 1226400, 1226850, 1227954, 1235430, 1236300, 1236510, 1237868, 1244880, 1245428, 1245750, 1246854, 1247318, 1254330, 1254750, 1255200, 1264328, 1264650, 1264860, 1396500, 1396628, 1396950, 1398518, 1415528, 1416060, 1417418, 1424430, 1424850]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,8,1),(2,2,13),(7,82,149),(18,205,175),(8,131,237),(16,304,188),(19,230,193),(14,3,98),(5,14,128),(6,110,83),(9,68,383),(10,275,169),(20,293,255),(21,443,402),(11,404,50),(12,459,100),(17,154,104),(22,424,239),(23,308,286),(24,0,240),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,1),(2,32,28),(7,4,12),(18,116,82),(8,100,206),(16,411,303),(19,364,324),(13,191,72),(3,145,77),(4,309,245),(9,342,243),(10,244,138),(20,234,185),(21,231,192),(11,412,59),(12,417,68),(17,178,123),(22,250,71),(23,229,202),(24,0,241),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,20,22),(7,1,68),(18,119,87),(8,370,32),(16,402,291),(19,323,285),(13,270,154),(3,149,87),(4,204,138),(9,175,70),(10,61,382),(20,99,67),(21,262,224),(11,12,147),(12,314,447),(17,273,210),(22,269,89),(23,305,283),(24,0,242),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,1),(2,26,25),(7,47,40),(18,236,213),(8,310,449),(16,207,104),(19,359,317),(14,82,22),(5,25,15),(6,14,140),(9,225,126),(10,314,210),(20,108,69),(21,247,214),(11,220,366),(12,452,113),(17,105,48),(22,77,402),(23,11,482),(24,0,243),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,20,22),(7,131,68),(18,249,297),(8,132,317),(16,401,314),(19,27,480),(13,29,227),(3,343,101),(4,238,335),(9,283,198),(10,20,360),(20,241,210),(21,237,206),(11,471,189),(12,399,122),(17,379,333),(22,4,353),(23,233,212),(24,0,244),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,9,22),(7,14,89),(18,95,228),(8,326,135),(16,41,429),(19,202,177),(13,115,49),(3,146,39),(4,246,134),(9,14,374),(10,368,311),(20,439,419),(21,459,431),(11,291,82),(12,66,336),(17,29,477),(22,386,274),(23,475,461),(24,0,245),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,1),(2,29,10),(7,100,26),(18,12,154),(8,439,238),(16,380,316),(19,137,112),(13,242,173),(3,221,138),(4,68,326),(9,40,408),(10,35,394),(20,126,105),(21,272,248),(11,118,406),(12,277,73),(17,185,164),(22,257,159),(23,314,300),(24,0,246),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,1),(2,6,4),(7,110,102),(18,61,295),(8,375,245),(16,331,138),(19,353,437),(13,207,196),(3,288,25),(4,315,61),(9,382,211),(10,150,397),(20,133,232),(21,49,128),(11,85,458),(12,261,140),(17,388,52),(22,310,246),(23,48,93),(24,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,1),(2,5,31),(7,51,135),(18,342,208),(8,193,107),(16,216,36),(19,322,414),(13,251,243),(3,7,116),(4,244,344),(9,167,410),(10,420,243),(20,428,45),(21,296,396),(11,309,205),(12,89,455),(17,468,121),(22,167,110),(23,295,346),(24,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,1),(2,32,28),(7,91,12),(18,92,347),(8,428,332),(16,22,298),(19,313,406),(14,114,113),(5,121,26),(6,130,46),(9,42,303),(10,62,317),(20,308,404),(21,313,412),(11,123,28),(12,118,22),(17,378,47),(22,488,432),(23,77,128),(24,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,1),(2,17,4),(7,77,81),(18,326,364),(8,301,344),(16,85,409),(19,7,114),(14,23,46),(5,135,20),(6,21,56),(9,185,50),(10,415,285),(20,42,150),(21,53,154),(11,421,456),(12,81,116),(17,351,41),(22,327,343),(23,381,434),(24,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,1),(2,2,13),(7,147,149),(18,231,276),(8,102,134),(16,181,51),(19,95,208),(13,16,54),(3,90,177),(4,1,89),(9,294,159),(10,203,72),(20,328,437),(21,341,456),(11,30,68),(12,414,461),(17,1,162),(22,174,193),(23,379,431),(24,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,1),(2,8,16),(7,41,123),(18,351,40),(8,43,96),(16,2,319),(19,128,242),(14,99,120),(5,4,42),(6,76,119),(9,339,215),(10,37,328),(20,330,444),(21,323,439),(11,237,284),(12,75,126),(17,288,469),(22,476,10),(23,86,144),(24,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,1),(2,12,7),(7,25,76),(18,89,212),(8,119,210),(16,275,147),(19,232,355),(13,178,249),(3,232,121),(4,255,133),(9,279,171),(10,371,266),(20,398,36),(21,112,221),(11,429,54),(12,464,90),(17,205,403),(22,80,140),(23,211,273),(24,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,1),(2,2,13),(7,126,149),(18,360,122),(8,302,419),(16,179,67),(19,287,401),(13,60,125),(3,291,193),(4,37,283),(9,392,290),(10,158,53),(20,464,107),(21,306,433),(11,475,103),(12,29,139),(17,97,263),(22,401,458),(23,309,369),(24,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,9,22),(7,59,89),(18,39,179),(8,314,434),(16,286,166),(19,326,442),(15,9,26),(3,56,318),(4,262,175),(9,364,263),(10,365,263),(20,29,145),(21,158,271),(11,8,125),(12,247,357),(17,387,92),(22,296,364),(23,388,443),(24,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,1),(2,24,13),(7,8,21),(18,209,51),(8,60,220),(16,283,180),(19,461,105),(13,147,241),(3,86,131),(4,38,86),(9,129,38),(10,89,4),(20,178,312),(21,61,169),(11,302,4),(12,179,347),(17,201,410),(22,284,383),(23,59,129),(24,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,1),(2,23,7),(7,98,55),(18,123,340),(8,350,73),(16,167,79),(19,431,78),(13,192,1),(3,157,215),(4,312,29),(9,331,246),(10,357,272),(20,477,125),(21,315,448),(11,46,238),(12,9,194),(17,286,7),(22,148,237),(23,315,377),(24,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(2,11,1),(7,95,108),(18,125,341),(8,166,345),(16,157,69),(19,393,37),(13,272,77),(3,162,223),(4,215,271),(9,161,74),(10,173,86),(20,351,476),(21,348,12),(11,130,322),(12,375,85),(17,393,106),(22,163,258),(23,389,452),(24,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,1),(2,17,4),(7,140,81),(18,242,98),(8,120,297),(16,432,340),(19,425,73),(14,83,128),(5,31,65),(6,17,53),(9,213,128),(10,2,345),(20,357,3),(21,334,469),(11,342,63),(12,40,236),(17,192,405),(22,467,72),(23,96,160),(24,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,1),(2,12,7),(7,133,76),(18,343,269),(8,101,331),(16,272,192),(19,121,259),(13,278,106),(3,293,155),(4,317,172),(9,67,420),(10,288,218),(20,194,332),(21,66,185),(11,360,131),(12,153,404),(17,419,140),(22,40,169),(23,62,136),(24,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,1),(2,14,19),(7,150,94),(18,345,272),(8,420,196),(16,56,442),(19,449,102),(14,75,133),(5,101,41),(6,89,25),(9,413,347),(10,156,92),(20,74,214),(21,63,181),(11,91,354),(12,23,280),(17,470,182),(22,65,196),(23,394,458),(24,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(2,11,1),(7,75,108),(18,252,184),(8,387,174),(16,155,88),(19,98,236),(13,31,152),(3,12,235),(4,247,116),(9,271,203),(10,123,65),(20,10,142),(21,319,464),(11,97,364),(12,473,248),(17,15,197),(22,389,29),(23,322,386),(24,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,1),(2,18,10),(7,5,49),(18,296,238),(8,396,184),(16,266,191),(19,139,280),(15,3,32),(3,133,16),(4,122,15),(9,242,181),(10,338,277),(20,53,183),(21,160,293),(11,114,384),(12,206,481),(17,296,33),(22,285,427),(23,395,459),(24,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,1),(2,5,31),(7,115,135),(18,4,319),(8,154,414),(16,418,353),(19,92,231),(14,142,63),(5,122,75),(6,133,97),(9,147,86),(10,195,130),(20,371,26),(21,337,9),(11,394,196),(12,17,290),(17,409,131),(22,211,355),(23,99,168),(24,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(2,0,1),(7,107,130),(18,99,114),(8,133,441),(16,261,204),(19,276,415),(13,117,262),(3,159,182),(4,252,267),(9,0,378),(10,59,16),(20,205,353),(21,71,195),(11,420,261),(12,131,466),(17,133,347),(22,273,447),(23,68,146),(24,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,9,22),(7,99,89),(18,108,126),(8,213,86),(16,236,185),(19,196,341),(13,279,129),(3,169,197),(4,43,72),(9,81,35),(10,111,71),(20,434,96),(21,122,258),(11,107,444),(12,396,254),(17,332,77),(22,311,482),(23,227,299),(24,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,1),(2,32,28),(7,50,12),(18,16,29),(8,421,273),(16,142,103),(19,247,391),(13,162,20),(3,228,253),(4,170,210),(9,204,162),(10,324,283),(20,24,161),(21,325,4),(11,160,11),(12,444,300),(17,189,427),(22,138,307),(23,326,392),(24,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,1),(2,23,7),(7,98,55),(18,232,340),(8,30,423),(16,34,11),(19,263,412),(14,59,140),(5,137,63),(6,22,105),(9,292,268),(10,120,105),(20,103,254),(21,73,207),(11,207,128),(12,462,381),(17,377,124),(22,56,265),(23,405,478),(24,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,20,22),(7,23,68),(18,144,248),(8,451,393),(16,137,113),(19,396,66),(13,6,170),(3,89,281),(4,105,303),(9,137,114),(10,99,75),(20,38,180),(21,331,16),(11,211,135),(12,419,346),(17,407,149),(22,376,94),(23,330,402),(24,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,1),(2,8,16),(7,19,123),(18,146,251),(8,261,197),(16,125,105),(19,358,25),(13,85,254),(3,95,289),(4,2,202),(9,386,366),(10,339,318),(20,388,66),(21,363,52),(11,295,232),(12,315,251),(17,28,239),(22,395,113),(23,400,474),(24,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,1),(2,27,31),(7,20,6),(18,200,38),(8,290,304),(16,59,367),(19,9,279),(13,210,149),(3,179,211),(4,54,83),(9,388,257),(10,94,379),(20,140,409),(21,176,454),(11,440,462),(12,87,97),(17,418,335),(22,480,233),(23,290,423),(24,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,20,22),(7,45,68),(18,194,35),(8,79,93),(16,322,169),(19,404,197),(14,105,74),(5,43,59),(6,57,75),(9,236,97),(10,331,193),(20,277,68),(21,119,383),(11,480,19),(12,170,189),(17,249,179),(22,475,228),(23,457,105),(24,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,1),(2,17,4),(7,120,81),(18,103,315),(8,36,57),(16,427,284),(19,56,332),(13,94,32),(3,234,268),(4,180,223),(9,85,368),(10,306,166),(20,209,478),(21,387,173),(11,5,27),(12,129,148),(17,279,193),(22,298,63),(23,384,27),(24,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(2,11,1),(7,9,108),(18,226,76),(8,252,284),(16,230,82),(19,49,325),(14,31,145),(5,61,92),(6,109,135),(9,389,261),(10,369,238),(20,86,360),(21,404,189),(11,298,334),(12,166,197),(17,188,127),(22,133,391),(23,167,310),(24,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,1),(2,29,10),(7,145,26),(18,88,94),(8,149,293),(16,301,194),(19,223,26),(14,93,89),(5,76,80),(6,138,2),(9,102,13),(10,301,207),(20,305,110),(21,126,409),(11,109,277),(12,125,292),(17,174,122),(22,466,297),(23,466,122),(24,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,1),(2,14,19),(7,65,94),(18,1,15),(8,390,94),(16,397,300),(19,312,119),(13,143,130),(3,304,327),(4,288,307),(9,210,117),(10,88,421),(20,109,394),(21,429,229),(11,206,373),(12,469,151),(17,295,236),(22,306,150),(23,463,117),(24,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,20,22),(7,109,68),(18,117,143),(8,333,46),(16,200,109),(19,354,154),(14,12,8),(5,94,115),(6,48,71),(9,266,179),(10,342,249),(20,113,400),(21,413,217),(11,415,108),(12,119,302),(17,118,78),(22,120,459),(23,180,331),(24,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,1),(2,15,25),(7,101,63),(18,215,308),(8,303,82),(16,48,421),(19,46,347),(13,150,164),(3,98,258),(4,44,213),(9,115,44),(10,201,124),(20,433,246),(21,136,422),(11,430,181),(12,241,483),(17,320,274),(22,183,57),(23,148,298),(24,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,1),(2,24,13),(7,93,21),(18,221,318),(8,408,175),(16,24,406),(19,451,264),(13,24,37),(3,105,274),(4,188,9),(9,200,127),(10,256,183),(20,175,467),(21,191,21),(11,116,358),(12,27,266),(17,51,13),(22,213,91),(23,304,451),(24,0,71),(0,0,0)]
] = true := by decide +kernel

private def list22_4 : List ℕ := [1425510, 1434428, 1435854, 1436318, 1443330, 1443750, 1443878, 1444200, 1453200, 1453328, 1453860, 1455218, 1463100, 1594530, 1595078, 1595400, 1596968, 1614300, 1615404, 1615868, 1622880, 1623300, 1623960, 1624854, 1632750, 1634304, 1634768, 1641780, 1642328, 1642650, 1642860, 1651230, 1651778, 1653204, 1653668, 1660680, 1661100, 1661550, 1792980, 1793400]
private lemma col22_ok_4 : checkRows22 orbitTable list22_4 [
  [(0,0,0),(0,0,1),(1,8,1),(2,2,13),(7,39,149),(18,129,224),(8,422,188),(16,384,308),(19,468,281),(13,274,5),(3,175,345),(4,221,57),(9,144,77),(10,286,211),(20,118,415),(21,434,245),(11,253,20),(12,440,211),(17,25,465),(22,55,426),(23,467,131),(24,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,1),(2,5,31),(7,92,135),(18,349,162),(8,207,62),(16,277,222),(19,35,345),(14,77,100),(5,109,102),(6,92,85),(9,400,352),(10,270,219),(20,329,148),(21,138,436),(11,215,51),(12,83,398),(17,95,67),(22,456,368),(23,476,141),(24,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,9,22),(7,99,89),(18,303,126),(8,183,41),(16,27,434),(19,209,30),(15,4,10),(3,144,158),(4,126,137),(9,226,183),(10,31,399),(20,302,124),(21,242,80),(11,241,78),(12,272,107),(17,414,385),(22,185,105),(23,477,142),(24,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,1),(2,29,10),(7,60,26),(18,10,197),(8,409,251),(16,177,134),(19,162,470),(14,144,24),(5,126,138),(6,136,143),(9,133,89),(10,309,267),(20,136,442),(21,419,241),(11,36,368),(12,78,408),(17,39,16),(22,107,31),(23,187,345),(24,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,1),(2,24,13),(7,52,21),(18,105,2),(8,388,283),(16,20,445),(19,348,171),(13,118,185),(3,172,306),(4,256,52),(9,411,380),(10,171,140),(20,457,286),(21,145,452),(11,55,445),(12,199,98),(17,225,209),(22,172,127),(23,155,324),(24,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(2,0,1),(7,44,130),(18,113,14),(8,19,395),(16,4,426),(19,266,93),(13,280,55),(3,183,323),(4,56,197),(9,71,41),(10,224,199),(20,203,33),(21,201,50),(11,230,133),(12,470,368),(17,445,431),(22,201,160),(23,313,464),(24,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,1),(2,26,25),(7,69,40),(18,107,9),(8,241,167),(16,265,235),(19,188,17),(14,138,29),(5,45,114),(6,59,116),(9,335,311),(10,45,17),(20,339,164),(21,142,450),(11,270,180),(12,62,454),(17,282,264),(22,198,157),(23,483,150),(24,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,1),(2,23,7),(7,142,55),(18,18,281),(8,208,138),(16,369,339),(19,316,149),(13,163,232),(3,237,43),(4,182,338),(9,191,166),(10,15,411),(20,273,102),(21,411,238),(11,278,194),(12,33,415),(17,312,294),(22,30,478),(23,407,67),(24,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,1),(2,21,28),(7,18,35),(18,245,222),(8,54,38),(16,444,438),(19,408,249),(13,119,212),(3,34,342),(4,323,294),(9,5,421),(10,1,418),(20,218,56),(21,204,58),(11,283,263),(12,441,420),(17,157,152),(22,444,435),(23,320,473),(24,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,1),(2,14,19),(7,43,94),(18,237,218),(8,279,262),(16,253,248),(19,337,170),(14,60,108),(5,139,125),(6,26,8),(9,276,272),(10,236,229),(20,355,187),(21,148,465),(11,327,308),(12,47,32),(17,12,8),(22,442,431),(23,486,157),(24,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,1),(2,32,28),(7,113,12),(18,152,137),(8,76,63),(16,346,341),(19,424,265),(13,88,176),(3,103,79),(4,6,330),(9,373,369),(10,32,28),(20,154,472),(21,449,281),(11,424,409),(12,376,362),(17,132,129),(22,280,277),(23,484,154),(24,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,1),(2,5,31),(7,7,135),(18,267,266),(8,21,20),(16,154,153),(19,464,300),(14,129,35),(5,12,11),(6,81,78),(9,6,4),(10,281,280),(20,158,481),(21,430,265),(11,143,142),(12,44,43),(17,435,434),(22,96,95),(23,193,364),(24,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,1),(2,32,28),(7,91,12),(18,273,347),(8,280,349),(16,342,364),(19,130,465),(13,131,252),(3,303,96),(4,41,173),(9,61,78),(10,403,3),(20,297,141),(21,417,259),(11,380,450),(12,475,51),(17,214,222),(22,20,50),(23,413,87),(24,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,1),(2,30,16),(7,96,144),(18,336,132),(8,37,171),(16,287,173),(19,303,267),(13,180,65),(3,33,340),(4,189,151),(9,233,132),(10,346,245),(20,174,138),(21,203,164),(11,441,96),(12,339,12),(17,43,206),(22,88,161),(23,228,450),(24,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,1),(2,32,28),(7,113,12),(18,337,137),(8,368,44),(16,74,424),(19,146,107),(14,25,116),(5,143,132),(6,32,16),(9,160,60),(10,213,114),(20,62,23),(21,199,161),(11,173,323),(12,214,354),(17,91,261),(22,118,191),(23,56,287),(24,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,1),(2,29,10),(7,37,26),(18,241,45),(8,325,15),(16,171,75),(19,283,240),(13,219,108),(3,106,84),(4,115,95),(9,10,333),(10,186,90),(20,469,436),(21,10,442),(11,179,333),(12,180,321),(17,112,292),(22,434,21),(23,468,205),(24,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,1),(2,23,7),(7,78,55),(18,361,181),(8,108,240),(16,437,335),(19,274,237),(14,101,45),(5,17,18),(6,86,90),(9,317,220),(10,254,161),(20,350,314),(21,25,461),(11,476,161),(12,212,363),(17,35,199),(22,261,340),(23,260,485),(24,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,1),(2,5,31),(7,136,135),(18,135,102),(8,405,222),(16,149,95),(19,91,72),(13,194,128),(3,184,135),(4,319,284),(9,307,251),(10,155,103),(20,16,473),(21,18,470),(11,290,104),(12,132,426),(17,32,220),(22,425,86),(23,479,226),(24,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,1),(2,12,7),(7,70,76),(18,180,165),(8,411,234),(16,259,196),(19,131,111),(15,43,27),(3,290,262),(4,205,178),(9,282,227),(10,363,315),(20,60,41),(21,321,300),(11,300,126),(12,345,184),(17,317,59),(22,325,487),(23,63,307),(24,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,1),(2,32,28),(7,27,12),(18,253,240),(8,169,10),(16,415,357),(19,86,68),(14,85,54),(5,38,33),(6,20,13),(9,190,136),(10,221,175),(20,376,356),(21,35,15),(11,100,419),(12,168,3),(17,430,153),(22,249,413),(23,268,10),(24,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,1),(2,27,31),(7,20,6),(18,352,38),(8,150,34),(16,255,212),(19,268,255),(13,281,244),(3,316,69),(4,325,87),(9,36,8),(10,85,54),(20,217,201),(21,216,202),(11,117,7),(12,282,171),(17,148,370),(22,317,15),(23,237,472),(24,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,1),(2,3,19),(7,11,117),(18,358,48),(8,229,141),(16,231,190),(19,191,175),(13,153,113),(3,325,91),(4,123,234),(9,121,88),(10,137,108),(20,441,426),(21,277,268),(11,293,185),(12,65,433),(17,355,98),(22,349,47),(23,391,138),(24,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,1),(2,14,19),(7,106,94),(18,263,330),(8,243,157),(16,132,97),(19,201,192),(13,111,79),(3,42,167),(4,153,274),(9,69,33),(10,170,134),(20,383,372),(21,56,47),(11,433,325),(12,11,377),(17,319,75),(22,189,384),(23,65,312),(24,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(2,0,1),(7,44,130),(18,309,14),(8,446,356),(16,244,208),(19,284,272),(15,5,56),(3,156,286),(4,130,270),(9,214,186),(10,132,107),(20,72,65),(21,328,314),(11,356,257),(12,329,234),(17,42,253),(22,76,271),(23,70,318),(24,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,1),(2,24,13),(7,137,21),(18,120,264),(8,264,231),(16,215,201),(19,339,335),(13,282,271),(3,194,112),(4,62,322),(9,56,47),(10,340,327),(20,452,448),(21,282,278),(11,348,311),(12,50,15),(17,79,297),(22,99,324),(23,396,147),(24,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,1),(2,21,28),(7,18,35),(18,62,222),(8,25,4),(16,232,225),(19,426,423),(15,35,33),(3,11,311),(4,69,19),(9,148,138),(10,334,325),(20,82,79),(21,333,330),(11,417,385),(12,312,285),(17,219,481),(22,318,58),(23,74,327),(24,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,1),(2,8,16),(7,127,123),(18,145,304),(8,230,214),(16,394,386),(19,385,382),(14,68,65),(5,71,49),(6,112,98),(9,57,49),(10,191,184),(20,401,399),(21,46,44),(11,212,199),(12,121,101),(17,339,101),(22,235,479),(23,276,24),(24,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,1),(2,3,19),(7,121,117),(18,243,97),(8,209,239),(16,228,239),(19,80,85),(13,253,264),(3,38,122),(4,190,268),(9,334,344),(10,56,67),(20,240,245),(21,220,226),(11,233,264),(12,242,278),(17,72,311),(22,304,78),(23,244,2),(24,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,1),(2,5,31),(7,136,135),(18,244,102),(8,91,127),(16,13,29),(19,403,405),(14,61,70),(5,145,32),(6,34,68),(9,262,275),(10,350,361),(20,121,127),(21,218,223),(11,452,6),(12,104,146),(17,114,360),(22,332,111),(23,78,334),(24,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,1),(2,2,13),(7,61,149),(18,155,17),(8,49,98),(16,115,133),(19,51,57),(13,9,23),(3,109,207),(4,118,214),(9,110,124),(10,320,336),(20,57,61),(21,30,37),(11,459,13),(12,70,110),(17,142,386),(22,164,430),(23,1,248),(24,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,1),(2,23,7),(7,58,55),(18,158,21),(8,319,371),(16,108,121),(19,18,21),(13,91,100),(3,115,216),(4,14,110),(9,362,375),(10,133,149),(20,407,412),(21,62,69),(11,58,98),(12,446,14),(17,223,14),(22,179,449),(23,76,332),(24,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,1),(2,24,13),(7,93,21),(18,5,318),(8,242,359),(16,213,254),(19,229,241),(13,95,126),(3,247,147),(4,121,17),(9,274,306),(10,250,284),(20,251,263),(21,228,240),(11,285,391),(12,222,327),(17,254,46),(22,54,359),(23,250,12),(24,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,1),(2,26,25),(7,111,40),(18,6,323),(8,124,226),(16,5,43),(19,71,83),(14,125,143),(5,82,39),(6,142,106),(9,196,231),(10,117,153),(20,134,144),(21,222,239),(11,22,132),(12,86,204),(17,308,94),(22,83,390),(23,84,341),(24,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,1),(2,30,16),(7,119,144),(18,329,288),(8,104,205),(16,203,252),(19,243,257),(15,28,38),(3,88,8),(4,282,201),(9,21,55),(10,303,341),(20,111,122),(21,339,355),(11,40,166),(12,276,392),(17,147,415),(22,305,129),(23,85,342),(24,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,1),(2,17,4),(7,77,81),(18,30,364),(8,301,433),(16,365,409),(19,198,213),(14,53,76),(5,100,72),(6,51,23),(9,351,387),(10,162,200),(20,424,438),(21,53,64),(11,319,456),(12,81,215),(17,240,41),(22,225,51),(23,285,47),(24,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,1),(2,12,7),(7,70,76),(18,136,165),(8,281,9),(16,199,267),(19,381,398),(13,221,2),(3,111,173),(4,58,107),(9,207,265),(10,29,76),(20,264,283),(21,232,251),(11,338,41),(12,201,378),(17,467,238),(22,292,146),(23,257,18),(24,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,1),(2,21,28),(7,62,35),(18,140,174),(8,384,113),(16,178,241),(19,299,319),(13,96,157),(3,123,191),(4,193,259),(9,296,343),(10,78,129),(20,9,32),(21,294,317),(11,33,217),(12,474,178),(17,177,457),(22,326,178),(23,410,174),(24,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(2,11,1),(7,9,108),(18,41,76),(8,125,298),(16,90,152),(19,356,377),(13,265,42),(3,187,249),(4,321,53),(9,406,34),(10,292,347),(20,77,98),(21,43,59),(11,76,268),(12,37,225),(17,61,321),(22,155,7),(23,9,269),(24,0,130),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,9,22),(7,14,89),(18,95,228),(8,326,135),(16,41,429),(19,40,177),(13,25,145),(3,254,161),(4,124,31),(9,156,93),(10,227,168),(20,439,93),(21,289,431),(11,129,411),(12,383,187),(17,344,306),(22,220,117),(23,321,137),(24,0,154),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,1),(2,18,10),(7,5,49),(18,100,238),(8,425,224),(16,17,410),(19,441,100),(13,182,21),(3,266,180),(4,269,174),(9,239,182),(10,287,222),(20,179,325),(21,357,28),(11,303,102),(12,177,450),(17,71,36),(22,252,153),(23,462,293),(24,0,155),(0,0,0)]
] = true := by decide +kernel

private def list22_5 : List ℕ := [1793528, 1795418, 1811880, 1812300, 1812428, 1821330, 1822200, 1823304, 1823768, 1832754, 1840230, 1840778, 1841100, 1841310, 1842204, 1842668, 1849680, 1850100, 1850228, 1850760, 1851654, 1859130, 1860210, 1991430, 1991978, 1992300, 1993868, 2010330, 2010750, 2011410, 2012304, 2012768, 2019780, 2020200, 2020328, 2021754, 2022218, 2029650, 2030100, 2031204]
private lemma col22_ok_5 : checkRows22 orbitTable list22_5 [
  [(0,0,0),(0,0,1),(1,0,1),(2,11,1),(7,31,108),(18,96,235),(8,191,7),(16,282,214),(19,367,22),(14,95,2),(5,87,44),(6,3,111),(9,80,23),(10,100,43),(20,323,458),(21,286,426),(11,350,150),(12,258,57),(17,394,359),(22,248,147),(23,149,460),(24,0,156),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,1),(2,2,13),(7,147,149),(18,128,276),(8,394,199),(16,183,127),(19,11,150),(14,15,86),(5,105,78),(6,54,35),(9,240,184),(10,136,84),(20,132,270),(21,103,234),(11,167,472),(12,253,61),(17,334,298),(22,398,295),(23,354,173),(24,0,157),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,1),(2,18,10),(7,114,49),(18,355,293),(8,406,347),(16,15,451),(19,340,13),(13,283,167),(3,328,212),(4,336,217),(9,25,11),(10,196,179),(20,463,137),(21,297,460),(11,243,186),(12,341,288),(17,245,235),(22,207,181),(23,329,153),(24,0,158),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,1),(2,27,31),(7,105,6),(18,362,302),(8,33,444),(16,448,433),(19,258,409),(13,155,39),(3,335,227),(4,127,13),(9,104,92),(10,252,237),(20,207,365),(21,365,55),(11,422,362),(12,130,76),(17,466,454),(22,238,214),(23,471,311),(24,0,159),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,20,22),(7,131,68),(18,357,297),(8,258,211),(16,258,240),(19,179,338),(14,78,16),(5,120,67),(6,95,44),(9,371,358),(10,68,55),(20,347,18),(21,292,455),(11,469,410),(12,216,163),(17,303,293),(22,234,209),(23,156,481),(24,0,160),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,1),(2,6,4),(7,88,102),(18,118,141),(8,437,448),(16,6,9),(19,6,166),(13,120,33),(3,196,231),(4,264,306),(9,382,390),(10,393,397),(20,474,155),(21,302,473),(11,294,312),(12,323,338),(17,460,463),(22,453,462),(23,333,162),(24,0,161),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,1),(2,5,31),(7,29,135),(18,25,52),(8,259,286),(16,349,356),(19,463,142),(13,166,78),(3,256,312),(4,191,248),(9,167,174),(10,235,243),(20,289,455),(21,99,254),(11,37,64),(12,155,186),(17,54,60),(22,308,320),(23,80,411),(24,0,162),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,1),(2,12,7),(7,112,76),(18,68,109),(8,271,300),(16,450,8),(19,19,184),(15,36,11),(3,21,100),(4,73,141),(9,135,143),(10,25,36),(20,333,15),(21,414,104),(11,52,80),(12,370,405),(17,343,350),(22,208,223),(23,161,489),(24,0,163),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,1),(2,32,28),(7,71,12),(18,151,185),(8,35,78),(16,145,159),(19,456,136),(14,69,26),(5,74,112),(6,113,144),(9,42,53),(10,308,317),(20,163,334),(21,114,273),(11,335,370),(12,192,228),(17,453,458),(22,136,156),(23,366,197),(24,0,164),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(2,0,1),(7,87,130),(18,196,328),(8,306,418),(16,439,18),(19,164,342),(15,58,48),(3,236,126),(4,3,239),(9,73,99),(10,214,247),(20,344,39),(21,418,115),(11,105,213),(12,348,468),(17,66,86),(22,455,17),(23,163,6),(24,0,165),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,1),(2,15,25),(7,38,63),(18,11,195),(8,50,198),(16,436,35),(19,301,481),(13,97,53),(3,259,275),(4,125,139),(9,260,308),(10,362,412),(20,21,199),(21,307,26),(11,407,86),(12,283,451),(17,369,404),(22,440,36),(23,338,184),(24,0,166),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,1),(2,17,4),(7,56,81),(18,13,203),(8,381,88),(16,217,279),(19,143,321),(14,126,111),(5,89,99),(6,4,10),(9,185,234),(10,232,285),(20,384,81),(21,305,24),(11,137,310),(12,150,319),(17,424,452),(22,471,64),(23,170,15),(24,0,167),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,1),(2,14,19),(7,128,94),(18,282,115),(8,341,48),(16,327,385),(19,278,457),(13,135,99),(3,330,9),(4,59,88),(9,30,84),(10,205,257),(20,318,12),(21,108,279),(11,146,320),(12,112,286),(17,449,482),(22,293,388),(23,91,425),(24,0,168),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,1),(2,2,13),(7,126,149),(18,285,122),(8,160,320),(16,318,375),(19,235,410),(13,214,179),(3,334,18),(4,300,331),(9,294,338),(10,27,72),(20,181,370),(21,141,312),(11,235,413),(12,13,190),(17,70,99),(22,315,406),(23,166,14),(24,0,169),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,1),(2,21,28),(7,62,35),(18,333,174),(8,352,72),(16,428,32),(19,311,16),(15,29,17),(3,99,151),(4,286,329),(9,9,62),(10,413,46),(20,359,59),(21,421,127),(11,162,344),(12,332,39),(17,244,284),(22,197,289),(23,171,16),(24,0,170),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,1),(2,8,16),(7,19,123),(18,36,251),(8,116,278),(16,128,182),(19,270,450),(14,55,36),(5,107,134),(6,58,82),(9,339,394),(10,276,328),(20,191,375),(21,121,295),(11,442,148),(12,145,331),(17,361,395),(22,126,219),(23,372,213),(24,0,171),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,1),(2,3,19),(7,11,117),(18,138,48),(8,92,308),(16,423,47),(19,448,153),(13,223,211),(3,127,300),(4,63,237),(9,194,269),(10,131,206),(20,34,224),(21,316,42),(11,468,218),(12,267,28),(17,93,126),(22,188,314),(23,344,191),(24,0,172),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,1),(2,12,7),(7,3,76),(18,147,55),(8,177,416),(16,405,25),(19,373,75),(13,98,82),(3,137,317),(4,198,39),(9,279,346),(10,189,266),(20,259,447),(21,382,93),(11,153,396),(12,53,296),(17,285,327),(22,221,346),(23,491,349),(24,0,173),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,1),(2,5,31),(7,29,135),(18,139,52),(8,415,182),(16,202,289),(19,291,479),(14,47,41),(5,30,111),(6,117,50),(9,118,193),(10,9,77),(20,397,104),(21,310,38),(11,202,446),(12,128,372),(17,137,175),(22,218,339),(23,175,22),(24,0,174),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,1),(2,23,7),(7,98,55),(18,47,340),(8,187,430),(16,306,387),(19,384,88),(13,56,46),(3,204,45),(4,231,80),(9,222,301),(10,215,294),(20,198,390),(21,147,329),(11,286,56),(12,476,238),(17,252,300),(22,59,190),(23,172,21),(24,0,175),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,9,22),(7,36,89),(18,90,20),(8,392,173),(16,416,46),(19,466,168),(15,54,51),(3,302,176),(4,219,77),(9,364,19),(10,182,263),(20,373,76),(21,427,143),(11,214,474),(12,313,91),(17,459,26),(22,441,79),(23,176,23),(24,0,176),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,1),(2,24,13),(7,137,21),(18,268,264),(8,126,426),(16,413,57),(19,113,308),(13,64,76),(3,331,324),(4,340,327),(9,129,223),(10,332,4),(20,47,242),(21,320,54),(11,34,349),(12,243,77),(17,278,338),(22,429,100),(23,350,198),(24,0,177),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(2,11,1),(7,75,108),(18,178,184),(8,225,89),(16,297,399),(19,48,244),(13,188,199),(3,58,67),(4,159,166),(9,161,256),(10,414,86),(20,213,410),(21,151,340),(11,341,187),(12,448,293),(17,464,40),(22,301,472),(23,178,31),(24,0,178),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,1),(2,21,28),(7,83,35),(18,230,332),(8,165,95),(16,247,218),(19,260,90),(13,156,222),(3,136,314),(4,66,249),(9,79,54),(10,110,91),(20,225,55),(21,380,213),(11,305,236),(12,425,351),(17,167,401),(22,357,68),(23,406,325),(24,0,200),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,1),(2,23,7),(7,98,55),(18,232,340),(8,30,423),(16,34,11),(19,101,412),(14,6,48),(5,34,117),(6,120,61),(9,3,405),(10,407,387),(20,103,418),(21,377,207),(11,43,463),(12,299,230),(17,200,450),(22,385,103),(23,239,152),(24,0,201),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,20,22),(7,23,68),(18,144,248),(8,451,393),(16,137,113),(19,234,66),(13,195,268),(3,206,50),(4,337,187),(9,283,259),(10,381,360),(20,38,349),(21,165,16),(11,49,470),(12,265,196),(17,230,479),(22,210,422),(23,158,71),(24,0,202),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,1),(2,14,19),(7,65,94),(18,262,15),(8,216,168),(16,398,382),(19,228,59),(14,87,123),(5,47,2),(6,30,122),(9,165,141),(10,30,11),(20,395,231),(21,183,34),(11,343,289),(12,295,239),(17,160,392),(22,41,254),(23,433,360),(24,0,203),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,1),(2,30,16),(7,32,144),(18,124,23),(8,228,296),(16,220,245),(19,74,402),(13,121,247),(3,208,13),(4,272,90),(9,370,395),(10,81,104),(20,247,92),(21,388,233),(11,423,10),(12,385,472),(17,89,336),(22,341,139),(23,412,337),(24,0,204),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,1),(2,6,4),(7,24,102),(18,131,33),(8,322,407),(16,195,224),(19,478,328),(13,285,114),(3,217,26),(4,70,236),(9,28,51),(10,135,160),(20,466,320),(21,457,298),(11,110,191),(12,181,256),(17,276,63),(22,377,171),(23,72,487),(24,0,205),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,1),(2,17,4),(7,120,81),(18,31,315),(8,343,424),(16,101,129),(19,10,344),(13,250,83),(3,273,107),(4,98,279),(9,401,2),(10,165,188),(20,413,261),(21,210,74),(11,246,329),(12,109,198),(17,243,37),(22,217,16),(23,241,164),(24,0,206),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,1),(2,3,19),(7,57,117),(18,75,363),(8,81,164),(16,211,242),(19,87,418),(15,37,57),(3,35,233),(4,82,273),(9,123,149),(10,126,157),(20,101,432),(21,32,346),(11,170,260),(12,437,52),(17,456,212),(22,106,397),(23,245,169),(24,0,207),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,1),(2,23,7),(7,13,55),(18,156,69),(8,287,385),(16,374,404),(19,41,378),(14,71,130),(5,79,23),(6,114,55),(9,29,59),(10,417,23),(20,420,268),(21,190,57),(11,460,69),(12,255,340),(17,84,328),(22,27,321),(23,441,371),(24,0,208),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,1),(2,18,10),(7,5,49),(18,254,238),(8,260,413),(16,206,260),(19,222,79),(13,255,109),(3,63,37),(4,200,179),(9,310,353),(10,282,321),(20,258,116),(21,393,246),(11,473,134),(12,365,42),(17,272,73),(22,92,415),(23,416,348),(24,0,209),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,1),(2,27,31),(7,148,6),(18,260,250),(8,366,51),(16,184,237),(19,144,2),(13,123,275),(3,72,54),(4,345,324),(9,388,12),(10,335,379),(20,2,341),(21,462,308),(11,163,313),(12,154,306),(17,9,258),(22,130,452),(23,75,4),(24,0,210),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,1),(2,20,22),(7,23,68),(18,255,248),(8,144,275),(16,449,49),(19,63,400),(14,62,136),(5,9,1),(6,37,29),(9,236,285),(10,147,193),(20,139,475),(21,390,244),(11,208,359),(12,237,384),(17,325,115),(22,124,446),(23,252,181),(24,0,211),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,1),(2,24,13),(7,30,21),(18,202,206),(8,118,257),(16,197,256),(19,238,94),(15,59,34),(3,243,251),(4,7,21),(9,58,103),(10,329,376),(20,114,454),(21,39,361),(11,228,387),(12,413,99),(17,166,439),(22,342,184),(23,253,182),(24,0,212),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(2,11,1),(7,138,108),(18,277,289),(8,324,28),(16,358,414),(19,194,47),(14,132,66),(5,24,29),(6,93,100),(9,389,17),(10,187,238),(20,430,287),(21,194,72),(11,29,201),(12,232,400),(17,265,65),(22,267,109),(23,448,378),(24,0,213),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,1),(2,15,25),(7,125,63),(18,19,93),(8,404,159),(16,170,251),(19,294,156),(13,256,138),(3,282,82),(4,285,74),(9,328,393),(10,106,174),(20,13,364),(21,468,326),(11,216,449),(12,135,355),(17,187,3),(22,367,230),(23,79,13),(24,0,214),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,1),(2,5,31),(7,73,135),(18,290,3),(8,145,361),(16,84,158),(19,350,210),(13,137,26),(3,338,152),(4,64,218),(9,24,87),(10,319,385),(20,85,429),(21,186,67),(11,265,16),(12,183,406),(17,81,353),(22,192,60),(23,179,104),(24,0,215),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,1),(2,12,7),(7,3,76),(18,339,55),(8,151,380),(16,187,270),(19,386,250),(15,30,1),(3,108,278),(4,290,109),(9,416,64),(10,102,172),(20,129,470),(21,45,374),(11,281,39),(12,395,156),(17,363,165),(22,93,465),(23,258,188),(24,0,216),(0,0,0)]
] = true := by decide +kernel

private def list22_6 : List ℕ := [2048130, 2048550, 2050104, 2050568, 2058128, 2058450]
private lemma col22_ok_6 : checkRows22 orbitTable list22_6 [
  [(0,0,0),(0,0,1),(1,4,1),(2,15,25),(7,80,63),(18,270,153),(8,382,265),(16,168,296),(19,187,67),(13,66,4),(3,339,113),(4,343,108),(9,115,228),(10,24,124),(20,292,173),(21,406,283),(11,156,44),(12,307,202),(17,398,198),(22,322,268),(23,426,373),(24,0,217),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,1),(2,24,13),(7,74,21),(18,275,160),(8,13,376),(16,146,276),(19,106,473),(13,226,160),(3,1,132),(4,132,260),(9,200,309),(10,73,183),(20,43,405),(21,2,350),(11,328,222),(12,93,478),(17,116,422),(22,358,300),(23,90,30),(24,0,218),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,1),(2,21,28),(7,103,35),(18,223,121),(8,212,137),(16,162,294),(19,200,82),(15,19,6),(3,186,326),(4,150,298),(9,298,402),(10,70,181),(20,151,37),(21,51,397),(11,386,296),(12,353,269),(17,271,108),(22,81,37),(23,266,201),(24,0,219),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,1),(2,8,16),(7,64,123),(18,299,191),(8,436,355),(16,323,447),(19,152,34),(14,39,4),(5,144,57),(6,139,64),(9,201,315),(10,355,48),(20,465,352),(21,211,98),(11,193,94),(12,172,80),(17,384,194),(22,8,457),(23,456,403),(24,0,220),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,1),(2,5,31),(7,73,135),(18,32,3),(8,274,244),(16,407,89),(19,174,64),(14,32,7),(5,62,36),(6,62,39),(9,400,107),(10,87,219),(20,186,78),(21,407,290),(11,426,392),(12,152,123),(17,158,483),(22,101,87),(23,271,210),(24,0,221),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,1),(2,2,13),(7,147,149),(18,311,276),(8,235,215),(16,55,193),(19,305,199),(13,240,197),(3,271,224),(4,196,140),(9,254,381),(10,60,192),(20,123,11),(21,196,94),(11,431,403),(12,117,92),(17,181,27),(22,420,410),(23,190,135),(24,0,222),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3 ++ (list22_4 ++ (list22_5 ++ (list22_6))))))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (forall_append (checkRows22_sound orbitTable_ok col22_ok_3) (forall_append (checkRows22_sound orbitTable_ok col22_ok_4) (forall_append (checkRows22_sound orbitTable_ok col22_ok_5) (checkRows22_sound orbitTable_ok col22_ok_6))))))

set_option maxRecDepth 4096 in
private def list23 : List ℕ := [44730, 45150, 45810, 54180, 55050, 63630, 64500, 205928, 207818, 224280, 226254, 234600, 234810, 236168, 243728, 244050, 252630, 253050, 253710, 262500, 263160, 271530, 272078, 272400, 404700, 413828, 423278, 425168, 442050, 443604, 461400, 462504, 602280, 602828, 622260, 631178, 640628, 640950, 642054, 642518, 649950, 651968, 659850, 660954, 820178, 820710, 821604, 829080, 829628, 838950, 840968, 847980, 848850, 849060, 850418, 866880, 867300, 867960, 999600, 999728, 1001618, 1018628, 1027530, 1029504, 1036980, 1056300, 1056428, 1057854, 1058318, 1198178, 1207628, 1216950, 1227060, 1228418, 1235850, 1237404, 1245300, 1254878, 1255410, 1256304, 1263780, 1396080, 1406078, 1414980, 1425300, 1426404, 1426868, 1434300, 1434750, 1445304, 1445768, 1462230, 1462778, 1463310, 1613978, 1623428, 1623750, 1625318, 1632330, 1633200, 1633410, 1642200, 1652310, 1661760, 1793850, 1802978, 1812960, 1813854, 1821878, 1830780, 1831328, 1831860, 1833218, 1852118, 1859678, 2010878, 2011200, 2030310, 2038680, 2039100, 2039228, 2039550, 2040654, 2049210, 2057580]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [7350, 7478, 26250, 35280, 35828, 36360, 37254, 37718, 45278, 45600, 46704, 55260, 56618, 73628, 74160, 205380, 205800, 206250, 215378, 224700, 224828, 226718, 234150, 234278, 235704, 253500, 254604, 262080, 264518, 272610, 403830, 404250, 404378, 406268, 422730, 423600, 423810, 424704, 433260, 434618, 442178, 451500, 451628, 460950, 469980, 470528, 470850, 602700, 603150, 621600, 621728, 631710, 640500, 641160, 650400, 658980, 661418, 668978, 803168, 810728, 829500, 830160, 831518, 838530, 840504, 857430, 857850, 859868, 867750, 1000050, 1018500, 1018950, 1019160, 1029968, 1048404, 1055880, 1056960, 1065750, 1065878, 1066200, 1198050, 1216530, 1217400, 1218504, 1225980, 1226528, 1235978, 1245960, 1256768, 1264200, 1415400, 1415850, 1416954, 1424978, 1433880, 1434960, 1444410, 1452780, 1453650, 1454754, 1462650, 1594950, 1604528, 1613430, 1613850, 1614510, 1632878, 1643754, 1644218, 1651650, 1652100, 1661228, 1812750, 1814318, 1821750, 1822410, 1831200, 1831650, 1840650, 1850550, 1859550, 1860000, 1991850, 2001428, 2020650, 2020860, 2029230, 2029778, 2031668, 2039760, 2041118, 2048678, 2049000, 2058000, 2058660]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([6930, 7350, 7478, 7800, 9368, 16928, 25830, 26250, 26378, 26700, 26910, 27804, 28268, 35280, 35700, 35828, 36150, 36360, 37254, 37718, 44730, 45150, 45278, 45600, 45810, 46704, 47168, 54180, 54600, 54728, 55050, 55260, 56154, 56618, 63630, 64050, 64178, 64500, 64710, 65604, 66068, 73080, 73500, 73628, 73950, 74160] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([6930, 7350, 7478, 7800, 9368, 16928, 25830, 26250, 26378, 26700, 26910, 27804, 28268, 35280, 35700, 35828, 36150, 36360, 37254, 37718, 44730, 45150, 45278, 45600, 45810, 46704, 47168, 54180, 54600, 54728, 55050, 55260, 56154, 56618, 63630, 64050, 64178, 64500, 64710, 65604, 66068, 73080, 73500, 73628, 73950, 74160] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([44730, 45150, 45810, 54180, 55050, 63630, 64500, 205928, 207818, 224280, 226254, 234600, 234810, 236168, 243728, 244050, 252630, 253050, 253710, 262500, 263160, 271530, 272078, 272400, 404700, 413828, 423278, 425168, 442050, 443604, 461400, 462504, 602280, 602828, 622260, 631178, 640628, 640950, 642054, 642518, 649950, 651968, 659850, 660954, 820178, 820710, 821604, 829080, 829628, 838950, 840968, 847980, 848850, 849060, 850418, 866880, 867300, 867960, 999600, 999728, 1001618, 1018628, 1027530, 1029504, 1036980, 1056300, 1056428, 1057854, 1058318, 1198178, 1207628, 1216950, 1227060, 1228418, 1235850, 1237404, 1245300, 1254878, 1255410, 1256304, 1263780, 1396080, 1406078, 1414980, 1425300, 1426404, 1426868, 1434300, 1434750, 1445304, 1445768, 1462230, 1462778, 1463310, 1613978, 1623428, 1623750, 1625318, 1632330, 1633200, 1633410, 1642200, 1652310, 1661760, 1793850, 1802978, 1812960, 1813854, 1821878, 1830780, 1831328, 1831860, 1833218, 1852118, 1859678, 2010878, 2011200, 2030310, 2038680, 2039100, 2039228, 2039550, 2040654, 2049210, 2057580] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([7350, 7478, 26250, 35280, 35828, 36360, 37254, 37718, 45278, 45600, 46704, 55260, 56618, 73628, 74160, 205380, 205800, 206250, 215378, 224700, 224828, 226718, 234150, 234278, 235704, 253500, 254604, 262080, 264518, 272610, 403830, 404250, 404378, 406268, 422730, 423600, 423810, 424704, 433260, 434618, 442178, 451500, 451628, 460950, 469980, 470528, 470850, 602700, 603150, 621600, 621728, 631710, 640500, 641160, 650400, 658980, 661418, 668978, 803168, 810728, 829500, 830160, 831518, 838530, 840504, 857430, 857850, 859868, 867750, 1000050, 1018500, 1018950, 1019160, 1029968, 1048404, 1055880, 1056960, 1065750, 1065878, 1066200, 1198050, 1216530, 1217400, 1218504, 1225980, 1226528, 1235978, 1245960, 1256768, 1264200, 1415400, 1415850, 1416954, 1424978, 1433880, 1434960, 1444410, 1452780, 1453650, 1454754, 1462650, 1594950, 1604528, 1613430, 1613850, 1614510, 1632878, 1643754, 1644218, 1651650, 1652100, 1661228, 1812750, 1814318, 1821750, 1822410, 1831200, 1831650, 1840650, 1850550, 1859550, 1860000, 1991850, 2001428, 2020650, 2020860, 2029230, 2029778, 2031668, 2039760, 2041118, 2048678, 2049000, 2058000, 2058660] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro h23 hrem q hq
  have hq' : q % 198450 ∈ ([6930, 7350, 7478, 7800, 9368, 16928, 25830, 26250, 26378, 26700, 26910, 27804, 28268, 35280, 35700, 35828, 36150, 36360, 37254, 37718, 44730, 45150, 45278, 45600, 45810, 46704, 47168, 54180, 54600, 54728, 55050, 55260, 56154, 56618, 63630, 64050, 64178, 64500, 64710, 65604, 66068, 73080, 73500, 73628, 73950, 74160] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
