import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and column-23 reduction
   for OeisA249609 progression 3240*q + 209 on 47 classes mod 198450.
   Unconditionally proves 264/517 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (113 finite column-23 checks) and H2 (140 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1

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
private def orb1 : Orbit := (3556553, 513782, [
  (360,3423689,1), (479,2945577,1), (720,2777043,1), (1080,2130397,1), (1440,1483751,1), (1800,837105,0), 
  (2160,190459,1), (2520,3100366,1), (2880,2453720,0), (3240,1807074,1), (3600,1160428,0), (3960,513782,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 2200922606, [
  (6480,9664834061,1), (6599,2027036953,0), (7560,5867405426,0), (14040,3248489126,0), (14159,3860278363,0), (15120,9533888246,0), 
  (21600,6914971946,1), (21719,5693519773,1), (22680,3117543311,1), (29160,498627011,0), (29279,7526761183,0), (30240,6784026131,1), 
  (36720,4165109831,0), (36839,9360002593,0), (37800,367681196,1), (44280,7831592651,0), (44399,1110416248,1), (45360,4034164016,0), 
  (51840,1415247716,1), (51959,2943657658,0), (52920,7700646836,1), (59400,5081730536,1), (59519,4776899068,0), (60480,1284301901,1), 
  (66960,8748213356,1), (67079,6610140478,1), (68040,4950784721,0), (74520,2331868421,0), (74639,8443381888,0), (75600,8617267541,0), 
  (82080,5998351241,0), (82199,193795543,0), (83160,2200922606,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 331372948831, [
  (82919,318774947453,1), (371459,37387598903,1), (439380,187739412631,1), (541800,216518853706,0), (654959,76271395778,0), (721019,228362096078,0), 
  (865919,272188455578,1), (882900,347726362831,1), (1004519,267245892953,0), (1006380,343274600131,1), (1216800,247699955581,1), (1223219,163792773953,1), 
  (1417500,1638351331,0), (1506719,202676570828,1), (1856880,217291098256,1), (1959300,246070539331,1), (2138519,63494797328,1), (2422019,102378594203,0), 
  (2835000,31190036956,0), (2924219,37809272078,0), (3150900,251294546581,0), (3201419,27924146828,0), (3484800,151268139331,1), (3685500,264492818206,1), 
  (3700919,301740141203,1), (4341719,232228256453,1), (4618919,222343131203,0), (5077800,23655221206,0), (5401919,175756639328,0), (5418900,154862730331,1), 
  (5759219,67360957703,0), (5953500,168061001956,0), (6042719,106244754578,1), (6319800,210371510581,0), (6392880,24427465756,1), (6520500,323596189456,1), 
  (6535919,331291826828,0), (6674519,326349264203,0), (6819419,10889340578,0), (6836400,184414415956,0), (7460219,300663738953,0), (7686900,58430914081,0), 
  (7742459,329793751403,0), (7810380,53979151381,0), (7912800,82758592456,0), (8375519,200365762328,0), (8587800,113939694331,1), (8788500,227164373206,1), 
  (9104400,87982599706,1), (9154919,125911314953,1), (9330300,112310278081,0), (9443459,203810249528,1), (9639000,101180871331,1), (9937919,79324823078,1), 
  (10005300,143491379956,1), (10078380,316833618256,1), (10206000,256716058831,1), (10521900,117534285331,0), (10572419,320330299328,0), (11056500,130732556956,1), 
  (11355419,273743807453,1), (11372400,350837066581,0), (11494019,268801244828,0), (11495880,346385303881,0), (11598300,15878461831,1), (12278459,233361935153,1), 
  (12448800,249181243081,1), (12474000,160284242581,0), (12561959,272245732028,0), (12628019,65050149203,1), (12772919,108876508703,1), (12789900,21102469081,1), 
  (12911519,103933946078,0), (12913380,16650706381,0), (13407419,349881984953,1), (13640400,254405250331,0), (13763880,249953487631,1), (13866300,278732928706,1), 
  (14207400,50654154706,1), (14329019,298352930453,1), (14541300,309914030581,0), (14716800,152749426831,0), (14742000,63852426331,1), (14824919,185014686203,0), 
  (15108419,223898483078,1), (15181380,279505173256,0), (15283800,308284614331,1), (15391800,183930528706,1), (15592500,297155207581,1), (15607919,138428194328,1), 
  (15746519,133485631703,0), (15958800,339465716206,1), (16031880,153521671381,0), (16134300,182301112456,1), (16159500,93404111956,0), (16242419,20147387453,0), 
  (16248719,68916309578,0), (16525919,59031184328,0), (17025419,332847178703,1), (17164019,327904616078,0), (17308919,12444692453,0), (17551800,211852798081,1), 
  (18226800,243033899956,0), (18402300,85869296206,0), (18427500,356258578831,1), (18515459,10946617028,1), (18581519,163037317328,0), (18726419,206863676828,1), 
  (18743400,217076805331,0), (19717380,86641540756,1), (19819800,115420981831,0), (19932959,205365601403,1), (19999019,357456301703,0), (20143919,41996378078,0), 
  (20282519,37053815453,1), (20778419,283001854328,0), (20784719,331770776453,0), (21134880,116193226381,1), (21237300,144972667456,1), (21546000,133843260706,1), 
  (21561419,236415362453,0), (21844919,275299159328,1), (21912300,176153769331,0), (22428900,150196674706,1), (22938300,252291946831,0), (22963500,163394946331,1), 
  (22978919,71548063703,1), (23051459,273801083903,1), (23279400,24213172831,1), (23505300,48540851206,0), (23619719,2036178953,1), (23896919,351437336828,0), 
  (23903219,40919975828,0), (24180300,79721953081,1), (24355800,281843632456,1), (24381000,192946631956,1), (24396419,265967048078,0), (24679919,304850844953,1), 
  (24818519,299908282328,1), (24820380,49313095756,1), (25030800,313024734331,0), (25037219,196455163328,0), (25320719,235338960203,1), (25670880,282615877006,0), 
  (25773300,311395318081,0), (26097419,139983546203,1), (26114400,83316544081,1), (26521380,156632375131,1), (26649000,96514815706,1), (26731919,21702739328,1), 
  (26738219,70471661453,0), (27088380,312167562631,0), (27298800,216592918081,1), (27303959,138485470778,1), (27798419,14000044328,1), (27865800,12841822456,0), 
  (28149419,216121723703,0), (28155719,264890645828,0), (28382400,346171010956,0), (28432919,255005520578,0), (28891800,88979999956,0), (28917000,82999456,1), 
  (28932419,169535231828,1), (29004959,12501968903,1), (29356380,215735746381,1), (29573219,100023347078,1), (29850419,90138221828,0), (30206880,89752244506,0), 
  (30334500,29634685081,1), (30349919,4667933078,1), (30488519,359011653578,1), (30650400,249739194706,0), (30772019,38609167328,1), (30773880,245287432006,1), 
  (30990719,294442331453,0), (31267919,284557206203,0), (31274219,333326128328,0), (31500900,123755692831,1), (31556459,3169857653,1), (31726800,148083371206,1), 
  (32050919,237970714328,0), (32189519,233028151703,0), (32577300,22099869331,0), (32602500,292489151956,0), (32918400,153307378456,0), (32968919,158573704328,1), 
  (33041880,148855615756,1), (33144300,177635056831,0), (33252300,53280971206,0), (33257459,236472638903,1), (33468419,73103415578,1), (34102919,314108891828,0), 
  (34109219,3591530828,1), (34335900,182859064081,0), (34674959,71605340153,0), (34845300,284954336206,1), (34870500,196057335706,0), (34885919,267522399953,0), 
  (34958459,110489137028,0), (35169419,306406196828,1), (35309880,52423799506,1), (35412300,81203240581,0), (36087300,112384342456,1), (36262800,314506021831,0), 
  (36303419,102655101203,1), (36442019,97712538578,0), (36586919,141538898078,1), (36725519,136596335453,0), (36937800,345687123706,0), (36944219,33143216453,1), 
  (37138500,99625519456,1), (37227719,72027013328,1), (37454400,319730029081,0), (37577880,315278266381,0), (37859519,292131522953,1), (38021400,115978933456,0), 
  (38556000,129177205081,0), (38645219,266445997703,0), (39097800,14323109956,0), (39210959,334459807028,1), (39406500,3193703206,0), (39421919,171090583703,0), 
  (39560519,166148021078,0), (40056419,52809776828,0), (40623300,278806993081,0), (40628459,169592508278,1), (40798800,121642389331,0), (40911959,208476305153,1), 
  (40978019,1280722328,1), (41261519,40164519203,1), (41263380,248398135756,1), (42040800,308358678706,1), (42045959,4725209528,0), (42216300,151194074956,1), 
  (42241500,62297074456,0), (42256919,200642269328,1), (42329459,43609006403,0), (42540419,239526066203,0), (42679019,234583503578,0), (42891300,182375176831,0), 
  (42897719,131130384578,1), (43092000,295599855706,1), (43407900,156418082206,0), (43633800,180745760581,0), (43746959,238027990778,0), (43813019,30832407953,0), 
  (44096519,69716204828,1), (44381880,25982817631,1), (44509500,325151541331,0), (44592419,315664243703,0), (44598719,5146882703,1), (44825400,185969767831,1), 
  (44875919,354548040578,1), (44948880,181518005131,0), (45164459,73160692028,1), (45375419,269077751828,0), (45514019,264135189203,1), (45658919,307961548703,0), 
  (45726300,241478548081,0), (45799380,55534503256,1), (45901800,84313944331,0), (45927000,354703226956,0), (46016219,199565867078,1), (46242900,215521453456,1), 
  (46293419,189680741828,0), (46581959,267579676403,1), (46865459,306463473278,1), (47093400,89537951581,1), (47628000,102736223206,0), (47994300,145046731831,0), 
  (47999459,102712377653,0), (48195000,258271410706,1), (48210419,298629437453,0), (48632519,332570671703,0), (48634380,114637874506,1), (49416959,297131362028,1), 
  (49484880,347940655756,1), (49700459,336015158903,0), (50050019,167703372953,1), (50335380,221957153881,0), (50437800,250736594956,0), (50463000,161839594456,0), 
  (50902380,18206058256,0), (51117959,171147860153,0), (51313500,35856092581,0), (51328919,7778636828,0), (51612419,46662433703,0), (51679800,78166601206,0), 
  (51880500,191391280081,1), (51963419,248784113078,0), (51969719,297553035203,1), (52196400,52209506581,0), (52246919,287667909953,0), (52530300,311469382456,0), 
  (52705800,154304778706,1), (52885019,197255058578,0), (53029919,241081418078,0), (53168519,236138855453,0), (53387219,132685736453,0), (53581500,298710559456,1), 
  (53670719,171569533328,0), (53947800,341021068081,1), (54020880,155077023256,1), (54123300,183856464331,1), (54148500,94959463831,1), (54236459,239583342653,1), 
  (54302519,32387759828,0), (54447419,76214119328,1), (54464400,315063973456,0), (54586019,71271556703,0), (54804719,327104720828,0), (55081919,317219595578,1), 
  (55088219,6702234578,0), (55314900,189080471581,1), (55370459,35832247028,1), (55438380,184628708881,1), (55540800,213408149956,0), (55653959,74716043903,0), 
  (56003519,265690541078,0), (56215800,244589251831,1), (56288880,58645207006,1), (56499419,152352296828,0), (56505719,201121218953,0), (56732400,218632157206,0), 
  (56782919,191236093703,1), (57066300,118605749956,1), (57071459,269135028278,1), (57565919,144649601828,1), (58200419,26368794953,1), (58483800,148157435581,1), 
  (58488959,104267729528,1), (58772459,143151526403,0), (59123880,117748578256,1), (59340719,230672904578,1), (59535000,135398612581,0), (59901300,177709121206,0), 
  (60102000,290933800081,0), (60189959,337570510778,1), (60400919,174201287453,0), (60417900,151752026581,1), (60539519,169258724828,0), (60541380,147300263881,1), 
  (60751800,51725619331,1), (60758219,65805605828,0), (61035419,55920480578,1), (61268400,25768524706,1), (61323959,133819415153,0), (61494300,50096203081,0), 
  (61607459,172703212028,1), (61673519,324793912328,0), (61957019,4391426078,0), (62242380,254619543256,0), (62344800,283398984331,0), (62370000,194501983831,0), 
  (62459219,299108387078,1), (62685900,55320210331,0), (62911800,79647888706,1), (63019800,314580086206,1), (63024959,7835913278,1), (63220500,68518481956,1), 
  (63374519,198810410453,0), (63659880,284171228881,0), (63762300,312950669956,1), (63870419,85472166203,0), (64153919,124355963078,0), (64437300,344131771831,0), 
  (64953900,318174677206,0), (65075519,72826908578,1), (65179800,342502355581,0), (65488500,331372948831,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 209600129818, [
  (146099,319814489534,0), (268319,280419154709,1), (469919,37646008709,0), (721019,171539585834,1), (996599,193830987659,1), (1004519,9782990834,0), 
  (1348200,76323755818,1), (1417500,29179312318,1), (1603919,109192194959,0), (1631520,310993271668,1), (1672319,283455794084,0), (1847099,67847485784,0), 
  (1915020,346766364793,1), (2138519,81329177084,0), (2397600,286301196568,1), (2765700,255189221443,0), (2806319,355001980334,1), (3049020,130572454168,0), 
  (4183020,273664826668,1), (4819500,99170146693,1), (4949100,248972751568,1), (5033700,182087683318,0), (5103000,134943239818,1), (5317020,57470916043,0), 
  (5371319,243090709709,1), (5938200,262003143943,1), (6083100,32778840943,1), (6099599,156502542659,0), (6237000,278035612318,0), (6391019,169984233959,0), 
  (6451200,1666865818,0), (6505319,314636895959,0), (6674519,8227638959,1), (6706919,71863749959,0), (6958019,205757327084,0), (6990419,269393438084,0), 
  (7217100,175871213443,0), (7233599,228048728909,0), (7241519,44000732084,0), (7273919,107636843084,1), (7301700,108986145193,0), (7342319,281900442209,0), 
  (7371000,61841701693,0), (7517099,66292133909,1), (7557419,305166531209,0), (7625819,120143847209,0), (7840919,143409936209,1), (8192819,155916940334,0), 
  (8206200,188901605818,0), (8476319,353446628459,0), (8719020,127461750418,0), (8719200,287851610818,0), (9002520,163234843543,0), (9853200,71657700193,1), 
  (10773000,131832536068,0), (10902600,281635140943,0), (11041319,241535357834,1), (11270520,90133305418,0), (11324819,79778762834,1), (11891700,294665533318,0), 
  (12036600,65441230318,1), (12121200,357842445193,1), (12190500,310698001693,0), (12336599,190720283909,1), (12344519,6672287084,0), (12376919,70308398084,1), 
  (12458819,151324949084,0), (12620099,28963688909,0), (12628019,204201975209,1), (12903599,226493377034,1), (12911519,42445380209,0), (12943919,106081491209,0), 
  (13012319,280345090334,1), (13025700,78471622693,0), (13170600,208533602818,0), (13187099,64736782034,0), (13255200,141648534568,0), (13324500,94504091068,0), 
  (13538520,17031767293,1), (13579319,316118183459,0), (13762019,275748161459,1), (13794419,339384272459,1), (13862819,154361588459,1), (14146319,351891276584,0), 
  (14304600,351625975318,0), (14458500,237596463568,0), (14588100,28112785318,0), (14672520,160124139793,1), (14672700,320514000193,0), (16090020,338989605418,0), 
  (16856100,314297530318,0), (16994819,78223410959,1), (17278319,275753099084,1), (17561700,291554829568,1), (18074700,31218551443,1), (18128819,149769597209,1), 
  (18290099,27408337034,0), (18358020,265888067293,0), (18358200,66991644568,1), (18613919,104526139334,0), (18865019,238419716459,0), (18897419,302055827459,0), 
  (18979200,111134012068,0), (19124100,241195992193,0), (19148519,76663121459,1), (19180919,140299232459,0), (19278000,127166480443,1), (19424099,98954523284,0), 
  (19432019,274192809584,0), (19464419,337828920584,1), (19492020,49694156668,0), (19492200,210084017068,1), (19532819,152806236584,1), (19707599,296484211409,0), 
  (19775520,85467249793,1), (20541600,60775174693,1), (20626200,353176389568,1), (20666819,224352422834,1), (21247200,38032473943,0), (21546000,54064942318,0), 
  (21675600,203867547193,0), (22381200,181124846443,0), (22809600,346959919693,0), (22948319,274197747209,0), (22963500,232930407943,0), (23177520,155458084168,1), 
  (23798700,704028943,1), (23814000,340249687318,0), (23943600,130766009068,0), (23960099,25852985159,1), (24082319,345743933459,1), (24097500,16736497318,1), 
  (24243599,223382673284,1), (24311520,298550456668,0), (24311700,99654033943,1), (24535019,236864364584,0), (24567419,300500475584,1), (24810599,259155766409,1), 
  (24818519,75107769584,1), (24850919,138743880584,0), (24919319,313007479709,0), (24932700,143796401443,1), (25102019,272637457709,1), (25231500,159828869818,1), 
  (25377599,294928859534,0), (25445700,242746406443,1), (25486319,348780572834,1), (25661099,133172264534,1), (25669019,308410550834,1), (25701419,12760378709,0), 
  (25729020,118129639168,0), (26053319,25267382834,1), (26211600,57664470943,1), (26336819,222797070959,1), (26495100,93437564068,1), (26579700,26552495818,0), 
  (26863020,261222011668,0), (27200700,70694863318,1), (27713700,169644868318,0), (28847700,312737240818,1), (28901819,110885800334,1), (29131020,188120473543,1), 
  (29185319,308415488459,0), (29468700,356879608318,1), (29767500,13625793568,1), (29897100,163428398443,1), (30051000,49398886693,0), (30197099,60070726409,1), 
  (30265200,132316423318,0), (30480599,257600414534,0), (30488519,73552417709,1), (30520919,137188528709,1), (30764099,95843819534,0), (30804419,334718216834,1), 
  (30872819,149695532834,0), (30886200,176458790818,1), (31031100,306520770943,0), (31055519,109325510834,1), (31087919,172961621834,1), (31115700,239635702693,0), 
  (31185000,192491259193,0), (31399200,275408795818,1), (31614599,329146600784,0), (31654919,208734714959,1), (31682520,150792028543,1), (31723319,23712030959,0), 
  (32533020,258111307918,0), (32533200,59214885193,1), (32816520,293884401043,1), (33154200,103357252693,1), (33453000,119389721068,0), (33582600,269192325943,0), 
  (33950520,77690490418,1), (34288200,246449625193,1), (34587000,262482093568,1), (34716600,52998415318,0), (35422200,30255714568,1), (35422319,342633229709,0), 
  (35721000,46288182943,0), (35850600,196090787818,1), (35867099,58515374534,1), (35935200,129205719568,1), (36004500,82061276068,0), (36218700,164978812693,0), 
  (36272819,216649727834,0), (36442019,269526753959,1), (36725519,107770158959,1), (36757919,171406269959,1), (36826319,345669869084,1), (36839700,209121180193,0), 
  (37041419,9649674959,0), (37069200,272298092068,1), (37109819,183913274084,1), (37138500,225153648568,1), (37352700,308071185193,1), (37393319,22156679084,0), 
  (37568099,165834653909,1), (37576019,341072940209,0), (37960319,57929772209,0), (37973700,352213552693,1), (38118600,122989249693,1), (38272500,8959737943,0), 
  (38527319,93702865334,0), (39904020,110352879793,0), (40540500,295144482943,0), (40670100,85660804693,1), (40754700,18775736443,1), (40824000,330917576068,1), 
  (41092319,341077877834,0), (41375700,62918103943,1), (41659200,98691197068,0), (41659319,17564687834,1), (41804100,228753177193,1), (41820599,254489710784,1), 
  (41958000,114723665443,0), (42104099,92733115784,0), (42112019,267971402084,1), (42172020,37251341668,1), (42226319,53337780959,0), (42395519,106214807084,0), 
  (42427919,169850918084,0), (42671099,128506208909,1), (42679019,303744495209,1), (42793200,241783569568,0), (42938100,12559266568,1), (42954599,326035897034,0), 
  (42994919,205624011209,1), (43278419,43867416209,1), (43529519,177760993334,0), (43589520,216116807293,0), (43813019,16004398334,0), (44072100,155651639068,1), 
  (44197319,92147513459,1), (44226000,41622127318,0), (44440020,323436086668,1), (44480819,289677201584,0), (44723520,359209179793,1), (45489600,334517104693,0), 
  (46195200,311774403943,0), (46623600,118323194068,1), (46708200,51438125818,0), (46762319,339522525959,1), (46991520,286107641668,0), (47045819,177765930959,1), 
  (47329200,95580493318,1), (47612700,131353586443,0), (47896319,51782429084,0), (47911500,147386054818,0), (48057599,288707452034,0), (48065519,104659455209,1), 
  (48179819,249312117209,0), (48341099,126950857034,1), (48349019,302189143334,0), (48381419,6538971209,0), (48624599,324480545159,1), (48632519,140432548334,1), 
  (48664919,204068659334,0), (48733319,19045975334,1), (48948419,42312064334,0), (49016819,216575663459,0), (49045500,290478427318,0), (49191599,967355159,0), 
  (49300319,54819068459,1), (49483019,14449046459,1), (49515419,78085157459,0), (49543020,248779196668,0), (49766519,211978734584,1), (49867319,90592161584,0), 
  (50179500,74284516693,0), (50393520,356098476043,0), (50393700,157202053318,1), (50434319,126365254709,1), (51313500,217376889193,1), (51443100,7893210943,0), 
  (51527700,300294425818,1), (52148700,344436793318,1), (52447500,1182978568,1), (52661700,84100515193,0), (52715819,176210579084,1), (52945020,318770031043,0), 
  (53282819,211983672209,1), (53566319,50227077209,1), (53727599,287152100159,0), (53865000,180048444193,0), (54051419,4983619334,1), (54294599,322925193284,1), 
  (54578099,161168598284,1), (54586019,336406884584,1), (54686819,215020311584,0), (54700200,307108348318,0), (54929700,10998977068,1), (54970319,53263716584,1), 
  (54999000,323140816693,0), (55153019,12893694584,0), (55213020,245668492918,0), (55253819,250793404709,1), (55436519,210423382709,1), (55468919,274059493709,0), 
  (55720019,48666787709,1), (55820819,286566497834,0), (55979100,220976417818,0), (56104319,124809902834,0), (56347200,189864442693,0), (56387819,322339590959,1), 
  (57396600,40555600318,0), (57764520,208340047918,1), (58401000,33845367943,1), (58615200,116762904568,1), (58684500,69618461068,0), (58898520,351432420418,0), 
  (58952819,210428320334,0), (59236319,48671725334,0), (59519700,196678365193,0), (59519819,246201413459,0), (59535000,176937740443,1), (59749200,259855277068,1), 
  (59803319,84444818459,0), (59818500,212710833568,0), (60032520,135238509793,1), (60032700,295628370193,1), (60086819,281974506584,0), (60248099,159613246409,1), 
  (60256019,334851532709,0), (60531599,357142934534,1), (60653700,339770737693,1), (60815099,195386339534,1), (60923819,249238052834,1), (61106519,208868030834,0), 
  (61138919,272504141834,1), (61166700,79434459568,0), (61207319,87481457834,1), (61390019,47111435834,0), (61422419,110747546834,1), (61490819,285011145959,1), 
  (61673519,244641123959,1), (61774319,123254550959,1), (61787700,123576827068,1), (61932600,253638807193,1), (62300700,222526832068,1), (62584020,97910064793,0), 
  (62921700,266669199568,0), (63350100,73217989693,1), (64055700,50475288943,1), (64354500,66507757318,0), (64568700,149425293943,1), (64852020,24808526668,1), 
  (64906319,47116373459,1), (65189700,193567661443,0), (65473319,82889466584,1), (65488500,209600129818,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 115480891681, [
  (188039,345921351353,1), (584939,184786897103,1), (1757700,22781919931,1), (1889039,219937849478,0), (2285939,58803395228,0), (2324700,178317107431,0), 
  (3023039,16186753853,0), (3175200,52333605556,1), (3306539,55070550728,0), (4592700,81885291181,1), (4724039,249489535103,1), (5443200,315188072431,0), 
  (6141539,84622236353,1), (6520500,107704132306,0), (6860700,344739758056,1), (7711200,218756256181,1), (7842539,317925017603,1), (8976539,114173921978,1), 
  (9639000,244575097306,0), (9979200,122324439931,1), (10394039,308592906353,1), (10546200,277859627431,1), (11357939,225226045853,1), (12814200,181427811181,1), 
  (13512539,17742105728,1), (13664700,55444309306,1), (14192939,254777731478,0), (14930039,212161090103,0), (15082200,84995994931,0), (15213539,251044886978,1), 
  (15592500,81263150431,0), (15932700,318298776181,0), (16159500,236798337931,0), (16499700,114547680556,1), (17311439,323213213978,1), (17350200,347850461806,1), 
  (18427500,140366521681,1), (18767700,18115864306,1), (19278000,14383019806,0), (19618200,251418645556,1), (20695500,43934705431,1), (20883539,310148258228,0), 
  (21035700,280970331181,1), (21167039,349032055103,0), (21563939,187897600853,0), (21847439,226781397728,0), (21886200,154986829306,1), (22301039,145280959478,1), 
  (22453200,310522016806,0), (22584539,184164756353,0), (22963500,306789172306,0), (23814000,180805670431,0), (24721200,214090200556,1), (25571700,88106698681,1), 
  (26837039,48849143228,0), (26989200,117658384306,1), (27120539,87732940103,0), (27499500,113925539806,0), (27800939,324768565853,1), (28538039,282151924478,0), 
  (28917000,143477225431,0), (29218439,159901267103,0), (29257200,21226568056,0), (29955539,117284625728,1), (30334500,173028911056,0), (30635939,354320251478,1), 
  (30674700,50778253681,0), (31373039,311703610103,0), (31656539,350587406978,1), (32053439,189452952728,1), (32602500,76597094806,1), (32790539,146836311353,0), 
  (32942700,313632720556,1), (33074039,185720108228,1), (34020000,106148780431,0), (34208039,341255295728,0), (34360200,343184406181,1), (34491539,20852809478,0), 
  (34888439,219004638353,0), (35171939,257888435228,0), (35909039,215271793853,1), (36288000,9716964181,1), (36305939,54137339603,0), (36589439,93021136478,0), 
  (36628200,246752589931,0), (37478700,120769088056,1), (38045700,276304275556,0), (38556000,272571431056,1), (38744039,244823479478,0), (39027539,283707276353,0), 
  (39424439,122572822103,0), (39746700,24337271806,0), (39973500,302123116681,1), (40313700,179872459306,1), (40445039,118839977603,0), (40824000,176139614806,0), 
  (40841939,316991806478,0), (41164200,53888957431,1), (42542939,191008304603,1), (42581700,83440643056,0), (43092000,79707798556,0), (43432200,316743424306,1), 
  (43960439,26141005853,0), (43999200,112992328681,1), (44697539,342810647603,1), (44849700,346295109931,1), (44981039,22408161353,0), (45700200,220311608056,1), 
  (46115039,177943348853,0), (46398539,216827145728,0), (47816039,51959846978,1), (48195000,42379353556,0), (49233539,246378831353,1), (49385700,153431477431,1), 
  (49517039,285262628228,1), (49952700,308966664931,0), (50651039,81511532603,1), (50934539,120395329478,0), (51331439,318547158353,1), (51614939,357430955228,0), 
  (51653700,56999661181,0), (52220700,212534848681,0), (52352039,314814313853,1), (52731000,208802004181,1), (52748939,153679859603,0), (53769539,149947015103,0), 
  (54488700,116103032431,1), (54999000,112370187931,0), (55339200,349405813681,1), (55470539,23963513228,0), (55867439,222115342103,1), (55906200,145654718056,0), 
  (56416500,141921873556,1), (57267000,15938371681,1), (57568439,96131840228,0), (57834000,171473559181,0), (58022039,14631401978,0), (58305539,53515198853,0), 
  (58684500,45490057306,1), (58702439,251667027728,0), (59723039,247934183228,0), (60403439,125683525853,0), (60442200,312077368681,0), (61140539,83066884478,0), 
  (61292700,186093866806,1), (61820939,320102510228,0), (62558039,277485868853,1), (62710200,215645552431,0), (63220500,211912707931,1), (63521939,194119008353,1), 
  (63787500,8161612306,0), (63975539,112618570103,1), (64127700,245197238056,1), (64259039,151502366978,0), (64638000,241464393556,0), (64655939,349654195853,0), 
  (64939439,29251709603,0), (65488500,115480891681,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 150374634643, [
  (17939,98366616734,0), (226800,322707622393,1), (358139,47973215984,1), (510300,358480715518,1), (584939,134139709859,0), (641639,245502904109,0), 
  (1644300,142286804893,1), (2778300,285379177393,1), (4819500,39944651518,1), (5046300,212277639268,1), (5120939,61038171734,1), (5177639,172401365984,1), 
  (5329800,248050732393,0), (5744639,208174459109,1), (6028139,46417864109,1), (6180300,355370011768,1), (6254939,132584357984,1), (6311639,243947552234,0), 
  (6463800,31856821768,0), (7597800,174949194268,1), (9639000,288800951518,1), (10999800,244940028643,1), (11131139,9089419109,0), (11357939,95255912984,0), 
  (11414639,206619107234,0), (11698139,44862512234,1), (11907000,215699413393,1), (11924939,131029006109,0), (12265139,80635605359,1), (12417300,64519211143,0), 
  (14458500,178370968393,1), (14685300,350703956143,1), (15819300,134510045518,1), (16744439,255457156109,0), (16801139,7534067234,1), (16953300,277602418018,0), 
  (17010000,141042523393,0), (17084639,205063755359,0), (17311439,291230249234,0), (17368139,43307160359,0), (17935139,79080253484,0), (18087300,61408507393,1), 
  (18144000,284134895893,1), (18218639,276609941609,1), (18370800,97181600518,0), (18502139,114853346609,0), (19278000,67940985268,1), (19504800,240273973018,0), 
  (20412000,211033357768,0), (20638800,24080062393,0), (21546000,354125730268,1), (21772800,167172434893,1), (22754639,203508403484,1), (22906800,310264807393,1), 
  (23038139,41751808484,0), (23548439,325447990484,1), (23605139,77524901609,1), (24040800,94070896768,1), (24097500,316797285268,0), (24172139,113297994734,0), 
  (24324300,129843989893,0), (24398939,199464488609,0), (24455639,310827682859,1), (25458300,272936362393,1), (26365500,243695747143,0), (26592300,56742451768,1), 
  (27499500,27501836518,1), (27726300,199834824268,0), (28633500,170594209018,0), (28708139,40196456609,0), (28917000,206367302143,1), (28934939,126362950484,1), 
  (29275139,75969549734,0), (29501939,162136043609,1), (29842139,111742642859,1), (30125639,309272330984,0), (30277800,162506379268,1), (30409139,147515735984,1), 
  (31411800,305598751768,0), (32319000,276358136518,1), (33679800,232497213643,1), (34604939,124807598609,1), (34661639,236170792859,0), (34813800,16303303018,1), 
  (34945139,74414197859,1), (35097300,52076396143,1), (35171939,160580691734,0), (35228639,271943885984,0), (35947800,159395675518,1), (36004500,22835780893,1), 
  (36022439,34597189859,0), (36079139,145960384109,1), (40540500,235918987768,1), (40558439,320781934859,1), (40767300,48965692393,0), (40824000,271692080893,1), 
  (40841939,159025339859,1), (40898639,270388534109,1), (41050800,84738785518,0), (41182139,108631939109,0), (41408939,194798432984,1), (41465639,306161627234,1), 
  (41692439,33041837984,0), (41749139,144405032234,0), (41958000,55498170268,1), (41975939,230571526109,1), (42032639,341934720359,1), (43092000,198590542768,1), 
  (43318800,11637247393,1), (44226000,341682915268,1), (44452800,154729619893,1), (46494000,268581377143,1), (46568639,268833182234,1), (46720800,81628081768,1), 
  (47004300,117401174893,0), (47135639,304606275359,1), (47419139,142849680359,0), (47911500,88160559643,0), (47986139,178622773484,1), (48138300,260493547393,1), 
  (49045500,231252932143,0), (49272300,44299636768,1), (52674300,114290471143,1), (52731000,337016859643,1), (52748939,191687729234,1), (52805639,303050923484,1), 
  (53089139,141294328484,1), (53315939,227460822359,0), (53808300,257382843643,0), (53882939,263233915484,0), (54091800,293155936768,1), (54223139,212840514734,0), 
  (55225800,76962026143,0), (56359800,220054398643,1), (58418939,190132377359,1), (58627800,146952860518,0), (58702439,28375782359,0), (59042639,337268664734,0), 
  (59269439,64148875484,0), (59326139,175512069734,0), (59836439,99921968609,0), (59893139,211285162859,1), (60176639,49528567859,1), (60952500,296577710893,1), 
  (61179300,109624415518,1), (62086500,80383800268,0), (62313300,252716788018,0), (64354500,7282262143,0), (64372439,26820430484,0), (64581300,179615249893,0), 
  (64638000,43055355268,1), (64712639,335713312859,0), (64864800,215388343018,1), (64939439,62593523609,1), (64996139,173956717859,1), (65222939,260123211734,1), 
  (65279639,12200122859,1), (65488500,150374634643,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 52118221499, [
  (6480,301569999074,0), (6599,541298347762,1), (22680,395850985874,0), (29160,645302763449,0), (45360,739583750249,0), (51840,989035527824,1), 
  (68040,24619600349,1), (74520,274071377924,0), (74639,527549037187,1), (90720,368352364724,0), (97200,617804142299,1), (113400,712085129099,0), 
  (119880,961536906674,1), (136080,1055817893474,1), (142560,246572756774,1), (158760,340853743574,1), (165240,590305521149,0), (165359,156317651662,0), 
  (181440,684586507949,1), (187920,934038285524,0), (204120,1028319272324,0), (210600,219074135624,0), (226800,313355122424,1), (233280,562806899999,0), 
  (233399,142568341087,0), (249480,657087886799,1), (255960,906539664374,0), (272160,1000820651174,0), (278640,191575514474,0), (294840,285856501274,0), 
  (301320,535308278849,1), (317520,629589265649,1), (324119,830033869837,1), (340200,973322030024,0), (346680,164076893324,1), (362880,258357880124,1), 
  (369360,507809657699,0), (385560,602090644499,1), (392040,851542422074,0), (392159,816284559262,1), (408240,945823408874,0), (430920,230859258974,1), 
  (437400,480311036549,1), (453600,574592023349,0), (460080,824043800924,0), (476280,918324787724,1), (482760,109079651024,1), (482879,445053173737,1), 
  (498960,203360637824,0), (505440,452812415399,0), (521640,547093402199,1), (544320,890826166574,0), (550919,431303863162,1), (567000,175862016674,1), 
  (573480,425313794249,1), (589680,519594781049,1), (596160,769046558624,0), (612360,863327545424,0), (618840,54082408724,1), (635040,148363395524,1), 
  (641520,397815173099,0), (641639,60072477637,1), (657720,492096159899,1), (664200,741547937474,1), (680400,835828924274,1), (686880,26583787574,1), 
  (703080,120864774374,1), (709560,370316551949,0), (709679,46323167062,1), (725760,464597538749,0), (732240,714049316324,1), (748440,808330303124,0), 
  (754920,1057782080699,0), (771120,93366153224,1), (777600,342817930799,1), (793800,437098917599,0), (800280,686550695174,0), (800399,733788695812,0), 
  (816480,780831681974,0), (822960,1030283459549,1), (839160,65867532074,0), (845640,315319309649,1), (861840,409600296449,1), (868439,720039385237,1), 
  (891000,1002784838399,0), (907200,38368910924,1), (913680,287820688499,0), (929880,382101675299,1), (952560,725834439674,0), (959040,975286217249,0), 
  (959159,348807999712,0), (975240,10870289774,1), (981720,260322067349,1), (997920,354603054149,1), (1004400,604054831724,1), (1020600,698335818524,0), 
  (1027199,335058689137,0), (1043280,1042068582899,0), (1065960,327104432999,1), (1072440,576556210574,1), (1088640,670837197374,1), (1095120,920288974949,0), 
  (1111320,1014569961749,0), (1117919,1022524217887,1), (1134000,299605811849,1), (1140480,549057589424,1), (1156680,643338576224,1), (1163160,892790353799,1), 
  (1179360,987071340599,1), (1185840,177826203899,0), (1185959,1008774907312,1), (1202040,272107190699,1), (1208520,521558968274,1), (1224720,615839955074,0), 
  (1231200,865291732649,0), (1247400,959572719449,0), (1253880,150327582749,0), (1270080,244608569549,0), (1276560,494060347124,0), (1276679,637543521787,0), 
  (1292760,588341333924,0), (1299240,837793111499,0), (1315440,932074098299,0), (1321920,122828961599,0), (1338120,217109948399,0), (1344600,466561725974,0), 
  (1344719,623794211212,0), (1360800,560842712774,1), (1383480,904575477149,1), (1406160,189611327249,1), (1428840,533344091624,1), (1435320,782795869199,0), 
  (1435439,252562825687,0), (1451520,877076855999,0), (1458000,67831719299,1), (1474200,162112706099,0), (1480680,411564483674,0), (1496880,505845470474,1), 
  (1503360,755297248049,0), (1503479,238813515112,1), (1519560,849578234849,0), (1542240,134614084949,0), (1548720,384065862524,0), (1564920,478346849324,0), 
  (1571400,727798626899,0), (1587600,822079613699,0), (1594080,12834476999,1), (1594199,926279043862,0), (1610280,107115463799,0), (1616760,356567241374,1), 
  (1632960,450848228174,0), (1639440,700300005749,0), (1655640,794580992549,0), (1662239,912529733287,1), (1678320,79616842649,0), (1707480,672801384599,0), 
  (1723680,767082371399,0), (1730160,1016534148974,0), (1746360,52118221499,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 285845012524, [
  (301439,22831912562,0), (1312319,14219707037,0), (1414379,878746493237,1), (1458119,479358794912,0), (1587600,714811059649,0), (1701000,360501902524,1), 
  (1822500,57874866274,1), (2551500,397830347524,1), (3965879,934739160737,0), (4009619,535351462412,0), (4374000,169860201274,0), (5103000,509815682524,1), 
  (5540519,568947062912,1), (5734800,229585713274,0), (6075000,244517091274,1), (6415319,126205042037,1), (6425039,157214314562,1), (6561119,591344129912,0), 
  (6690600,938781729649,0), (6804000,584472572524,1), (7654500,621801017524,1), (7955939,190809915062,1), (8092019,624939730412,0), (8286300,341571048274,1), 
  (8626500,356502426274,1), (9068879,1046724495737,0), (9242100,1050767064649,0), (9477000,393830871274,0), (10837800,453556383274,0), (11528039,269199649562,1), 
  (11793600,84893550274,0), (11907000,808443242524,1), (12028500,505816206274,1), (12028619,249388910537,0), (13195019,736925065412,0), (14069819,294183044537,1), 
  (14215619,759322132412,0), (14345100,196878885274,0), (14580000,617801541274,1), (14580119,305381578037,0), (15309000,957757022524,0), (16281000,692458431274,1), 
  (16767119,815314799912,0), (17010000,1032413912524,0), (17131500,729786876274,1), (17860500,1069742357524,0), (18298019,848910400412,0), (19182539,437177652062,0), 
  (19318619,871307467412,0), (19448100,420849555274,0), (19683000,841772211274,0), (20412000,103868843149,1), (20713439,470773252562,0), (20849519,904903067912,0), 
  (21043800,901497723274,0), (21724319,462161047037,1), (21826379,248828983862,0), (21870119,927300134912,0), (21999600,532834890274,0), (22113000,178525733149,0), 
  (22234500,953757546274,1), (22234619,473359580537,1), (22963500,215854178149,0), (23264939,526765920062,0), (23935500,1028414436274,0), (24275819,518153714537,0), 
  (24377879,304821651362,0), (24551100,644820225274,0), (24786119,529352248037,0), (25515000,327839513149,1), (25816439,582758587562,1), (26487000,62540921899,1), 
  (26827319,574146382037,1), (26929379,360814318862,0), (26973119,1039285469912,0), (27102600,756805560274,1), (27337619,585344915537,1), (28367939,638751255062,0), 
  (28504019,1072881070412,1), (29480879,416806986362,1), (29654100,868790895274,0), (29767500,514481738149,0), (29889000,211854701899,1), (31055519,51014888537,1), 
  (31249800,271580213899,0), (31590000,286511591899,1), (32076119,73411955537,0), (32319000,626467073149,1), (32440500,323840036899,0), (32440619,697330250537,1), 
  (33470939,750736590062,0), (33801300,383565548899,0), (34141500,398496926899,1), (34481819,742124384537,1), (34583879,528792321362,0), (34627619,129404623037,0), 
  (34757100,14902715899,1), (36158519,163000223537,0), (36352800,495550883899,1), (36693000,510482261899,0), (37135379,584784988862,0), (37308600,126888050899,1), 
  (37422000,850437743149,1), (38573939,862721925062,1), (38710019,218992891037,0), (39244500,622467596899,0), (39594539,885118992062,1), (39730619,241389958037,1), 
  (39860100,238873385899,0), (40095119,865308253037,0), (40824000,999751523149,0), (41261519,274985558537,1), (41455800,719521553899,1), (42146039,941111659562,1), 
  (42411600,350858720899,0), (42525000,1074408413149,0), (43676939,974707260062,0), (44687819,966095054537,1), (44697539,997104327062,0), (44789879,752762991362,0), 
  (44963100,462844055899,1), (45076500,108534898774,1), (45198000,883766711899,0), (46228439,1030699927562,1), (46364519,386970893537,0), (47514600,574829390899,1), 
  (48779939,8833745687,1), (48916019,442963561037,0), (49450500,1070408936899,1), (49892879,864748326362,0), (50066100,686814725899,0), (50179500,332505568774,1), 
  (50301119,11420073662,1), (51030000,369834013774,0), (51331439,64826413187,0), (51467519,498956228537,0), (51661800,89604044524,0), (52002000,104535422524,1), 
  (52342319,56214207662,1), (52444379,920740993862,1), (52488119,521353295537,0), (52617600,798800060899,0), (52852500,141863867524,1), (53882939,120819080687,0), 
  (54553500,216520757524,1), (54903539,143216147687,0), (54995879,976733661362,1), (55039619,577345963037,1), (55169100,910785395899,0), (55404000,253849202524,1), 
  (56434439,176811748187,0), (56764800,313574714524,0), (57591119,633338630537,1), (57720600,1022770730899,1), (57955500,365834537524,1), (58684500,705790018774,0), 
  (58985939,232804415687,1), (59122019,666934231037,1), (59316300,425560049524,1), (60272100,56897216524,1), (61236000,817775353774,0), (61537439,288797083187,1), 
  (61673519,722926898537,0), (62548319,280184877662,0), (62558039,311194150187,0), (62823600,168882551524,0), (65375100,280867886524,0), (65488500,1004417578774,0), 
  (66640439,400782418187,0), (66776519,834912233537,1), (66970800,761516054524,0), (67311000,776447432524,1), (67797119,857309300537,0), (67926600,392853221524,0), 
  (68040000,38544064399,0), (68161500,813775877524,1), (69191939,456775085687,1), (69328019,890904901037,0), (69862500,888432767524,0), (70212539,479172152687,0), 
  (70304879,234830816987,1), (70478100,504838556524,1), (70713000,925761212524,0), (72764039,535164820187,1), (72900119,969294635537,1), (73029600,616823891524,0), 
  (73143000,262514734399,0), (73264619,515354081162,1), (74294939,568760420687,0), (74625300,19613210149,1), (74965500,34544588149,0), (75315539,591157487687,0), 
  (75407879,346816151987,1), (75581100,728809226524,0), (75694500,374500069399,1), (75816000,71873033149,0), (76846439,624753088187,0), (76982519,1058882903537,1), 
  (77857319,616140882662,1), (77959379,402808819487,1), (78367619,627339416162,1), (79096500,523813849399,1), (79728300,243583880149,0), (80408819,672133550162,1), 
  (80510879,458801486987,0), (80797500,598470739399,0), (80919000,295843703149,1), (80919119,683332083662,0), (83062379,514794154487,1), (83106119,115406456162,0), 
  (83235600,1064765231524,1), (84637019,149002056662,0), (84831300,467554550149,1), (85171500,482485928149,0), (85521539,815128157687,0), (85787100,98891717149,1), 
  (85900500,822441409399,0), (86022119,795317418662,0), (86751000,859769854399,0), (87052439,848723758187,0), (87723000,594471263149,0), (88063319,840111552662,1), 
  (88073039,871120825187,1), (88165379,626779489487,1), (88209119,227391791162,0), (88573500,631799708149,1), (89603939,904716425687,1), (89740019,260987391662,0), 
  (89934300,691525220149,0), (90614819,896104220162,1), (90716879,682772156987,0), (90760619,283384458662,1), (90890100,322862387149,1), (91125119,907302753662,1), 
  (92155439,960709093187,0), (92826000,818441933149,1), (93166319,952096887662,1), (93176039,983106160187,1), (94405500,117867010024,1), (94706939,1016701760687,0), 
  (95377500,930427268149,0), (95717819,1008089555162,0), (95863619,395369793662,1), (95993100,546833057149,0), (96106500,192523900024,0), (96228119,1019288088662,0), 
  (96957000,229852345024,0), (97258439,1072694428187,0), (97394519,428965394162,0), (97929000,1042412603149,1), (98544600,658818392149,0), (98658000,304509235024,0), 
  (98779619,1075280756162,0), (99809939,50828246312,1), (100140300,61607710774,0), (100922879,906742826987,1), (100966619,507355128662,0), (101096100,770803727149,0), 
  (101331000,113867533774,1), (101331119,53414574287,0), (102060000,453823015024,1), (102497519,540950729162,1), (103372319,98208708287,0), (103382039,129217980812,1), 
  (103474379,962735494487,1), (103647600,882789062149,1), (103761000,528479905024,1), (104611500,565808350024,1), (104912939,162813581312,1), (105933539,185210648312,1), 
  (106069619,619340463662,0), (106312500,640465240024,0), (106434000,337838203774,1), (107600519,652936064162,1), (107794800,397563715774,0), (108485039,241203315812,1), 
  (108621119,675333131162,0), (108750600,28900882774,0), (108864000,752450575024,1), (109714500,789779020024,1), (110015939,274798916312,1), (110346300,509549050774,0), 
  (110686500,524480428774,1), (111026819,266186710787,1), (111036539,297195983312,1), (111537000,561808873774,1), (112266000,901764355024,1), (112567439,330791583812,0), 
  (112703519,764921399162,1), (113578319,322179378287,1), (113588039,353188650812,0), (113680379,108847315112,0), (114817500,1013749690024,1), (115255019,820914066662,0), 
  (115449300,733519720774,0), (115789500,748451098774,1), (116405100,364856887774,1), (116518500,10547730649,0), (117369000,47876175649,0), (117670439,442776918812,0), 
  (118691039,465173985812,0), (118783379,220832650112,0), (118956600,476842222774,1), (119920500,159861510649,0), (121232819,490157380787,0), (121334879,276825317612,0), 
  (121378619,955296468662,0), (121621500,234518400649,0), (121743119,501355914287,1), (122472000,271846845649,1), (122773439,554762253812,0), (122909519,988892069162,0), 
  (123444000,6548254399,0), (123794039,577159320812,0), (123886379,332817985112,0), (123930119,1011289136162,1), (124059600,700812892774,1), (125461019,1044884736662,0), 
  (125655300,103602211399,1), (126437879,388810652612,1), (126481619,1067281803662,0), (126611100,812798227774,0), (126724500,458489070649,0), (126846000,155862034399,0), 
  (126846119,613341249287,1), (127575000,495817515649,0), (127876439,666747588812,0), (128012519,23018554787,1), (128206800,215587546399,1), (128887319,658135383287,1), 
  (128989379,444803320112,1), (129162600,924783562774,1), (129276000,570474405649,1), (129397500,267847369399,0), (130126500,607802850649,1), (130427939,722740256312,0), 
  (130564019,79011222287,0), (131098500,342504259399,1), (131448539,745137323312,0), (131584619,101408289287,1), (131714100,1036768897774,0), (131949119,725326584287,0), 
  (132678000,719788185649,0), (132979439,778732923812,1), (133309800,439558216399,0), (133650000,454489594399,1), (134265600,70895383399,0), (136687619,213393624287,0), 
  (136817100,182880718399,0), (137052000,603803374399,1), (138218519,246989224787,1), (138412800,663528886399,0), (138753000,678460264399,0), (139093319,882106053287,0), 
  (139103039,913115325812,0), (139195379,668773990112,0), (139368600,294866053399,0), (139482000,1018415745649,1), (139603500,715788709399,0), (139603619,893304586787,1), 
  (140332500,1055744190649,1), (140633939,946710926312,1), (140964300,775514221399,0), (141644819,938098720787,1), (141654539,969107993312,0), (141746879,724766657612,1), 
  (141790619,325378959287,0), (141920100,406851388399,1), (142884000,89870676274,0), (143185439,1002703593812,0), (143321519,358974559787,1), (144471600,518836723399,1), 
  (144585000,164527566274,1), (144706619,1005289921787,1), (145736939,1058696261312,0), (146067300,999484891399,1), (146747819,1050084055787,1), (146893619,437364294287,1), 
  (147023100,630822058399,0), (147987000,313841346274,0), (148424519,470959894787,1), (148618800,33611377024,0), (148959000,48542755024,0), (149309039,59227146437,0), 
  (149401379,892744660112,0), (149574600,742807393399,1), (149688000,388498236274,1), (149809619,39416407412,1), (150839939,92822746937,0), (150976019,526952562287,1), 
  (151996619,549349629287,0), (152126100,854792728399,0), (152239500,500483571274,1), (152361119,95409074912,0), (153090000,537812016274,1), (153721800,257582047024,0), 
  (154504379,1004729995112,0), (154677600,966778063399,0), (154791000,612468906274,0), (154912500,309841870024,0), (154912619,151401742412,0), (155942939,204808081937,1), 
  (156079019,638937897287,1), (156613500,384498760024,1), (156953819,196195876412,0), (157099619,661334964287,0), (157342500,724454241274,0), (157464000,421827205024,1), 
  (157464119,207394409912,0), (158193000,761782686274,1), (158494439,260800749437,1), (158824800,481552717024,1), (159165000,496484095024,0), (159505319,252188543912,1), 
  (159607379,38856480737,1), (159780600,112889884024,1), (159894000,836439576274,0), (160744500,873768021274,1), (161045939,316793416937,1), (162202619,773320299287,0), 
  (162332100,224875219024,0), (162567119,319379744912,0), (163597439,372786084437,0), (163927800,705523387024,1), (164608319,364173878912,0), (164618039,395183151437,1), 
  (164710379,150841815737,1), (164754119,829312966787,0), (164883600,336860554024,1), (164997000,1060410246274,1), (165847500,19879841899,1), (166285019,862908567287,1), 
  (167159819,420166546412,1), (167305619,885305634287,1), (167548500,94536731899,1), (167670119,431365079912,0), (168399000,131865176899,0), (168700439,484771419437,0), 
  (169371000,944425435024,0), (169711319,476159213912,1), (169813379,262827150737,0), (170100000,206522066899,0), (170221619,487357747412,1), (170950500,243850511899,0), 
  (171251939,540764086937,1), (171388019,974893902287,1), (171582300,1041479392024,1), (172408619,997290969287,0), (172538100,672816559024,1), (172773000,15880365649,0), 
  (173803439,596756754437,0), (173939519,1030886569787,1), (174133800,75605877649,1), (174824039,619153821437,0), (175089600,784801894024,1), (175324500,127865700649,0), 
  (175324619,599343082412,0), (176685300,187591212649,1), (177025500,202522590649,1), (177365819,644137216412,0), (177876000,239851035649,0), (178605000,579806516899,1), 
  (179042519,65013055412,1), (179236800,299576547649,0), (179577000,314507925649,0), (179917319,700129883912,0), (179927039,731139156437,1), (180019379,486797820737,0), 
  (180063119,87410122412,1), (180192600,1008772564024,0), (180306000,654463406899,1), (180427500,351836370649,1), (181457939,764734756937,0), (181594019,121005722912,0), 
  (181788300,411561882649,0), (182468819,756122551412,0), (182478539,787131823937,0), (182744100,42899049649,1), (182979000,463821705649,1), (182979119,767321084912,0), 
  (184009439,820727424437,1), (184145519,176998390412,0), (185295600,154884384649,0), (185409000,878434076899,0), (186259500,915762521899,1), (187571819,868107886412,0), 
  (187717619,255388124912,1), (187847100,266869719649,0), (188082119,879306419912,0), (188811000,1027747856899,0), (189112439,932712759437,1), (189442800,747517887649,0), 
  (190133039,955109826437,0), (190225379,710768490737,0), (190269119,311380792412,0), (190398600,378855054649,1), (190512000,24545897524,1), (190633619,935299087412,1), 
  (191362500,61874342524,0), (191994300,859503222649,1), (192820619,367373459912,1), (192950100,490840389649,0), (193063500,136531232524,0), (193185000,911763045649,0), 
  (194215439,1044698094437,1), (194351519,400969060412,1), (194545800,971488557649,0), (195226319,1036085888912,1), (195328379,822753825737,1), (195501600,602825724649,0), 
  (196465500,285845012524,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 967029851026, [
  (437519,2289029630738,0), (2154600,3132390731401,0), (2169720,2205877988476,1), (5540519,343284435113,0), (5556600,1615922653276,0), (10068959,1270543746938,1), 
  (13211219,2279119817363,1), (13267800,1196599787776,1), (14889539,2055957930338,0), (15309119,2808561595613,1), (15746519,2918947140113,1), (16458120,2950580466226,1), 
  (17860500,281119674151,0), (18314219,333374621738,1), (19764659,483846768563,0), (20030220,1519967811601,0), (20274959,612629903813,1), (20412119,862816399988,1), 
  (20849519,973201944488,0), (21761460,525496560751,1), (23417100,930012476401,0), (24867659,1771678121063,1), (25377959,1900461256313,0), (25515119,2150647752488,1), 
  (25952519,2261033296988,1), (28277219,2847712024238,1), (29970659,3059509473563,1), (30618119,204902556863,0), (31128300,510689610901,1), (34318620,2264670289351,0), 
  (35073659,1113764277938,1), (35583959,1242547413188,1), (35721000,2828786045401,1), (37890720,834057634726,0), (38483219,2189798181113,1), (38726219,2251123483613,0), 
  (39621960,3073162932001,1), (40176659,2401595630438,1), (41277600,244102299526,1), (48059039,726132077213,1), (48689219,1531884337988,1), (48916019,1589121286988,0), 
  (52179120,1578760112476,1), (53162039,2013963429713,1), (54019019,2876952639488,0), (55736100,1074660200776,1), (55751220,148147457851,1), (57482460,2387252755126,0), 
  (58265039,68218234088,1), (58684619,820821899363,1), (59138100,2791768670776,1), (63787619,2108653251863,0), (64225019,2219038796363,1), (66792719,2867042826113,0), 
  (66849300,2372445805276,1), (68753459,3146298108188,1), (68890619,162908056238,1), (70039620,892849935601,1), (71442000,1456965691651,1), (71895719,921297630488,1), 
  (73346159,1071769777313,0), (73596600,388750023901,0), (73611720,2695813829101,0), (73856459,1200552912563,1), (73993619,1450739408738,0), (75342960,1701342578251,0), 
  (76998600,2105858493901,0), (78959459,2488384265063,0), (81858719,202058484863,0), (82101719,263383787363,1), (84199619,792825565613,1), (84709800,1686535628401,1), 
  (87900120,206939758726,0), (88655159,1701687286688,0), (89165459,1830470421938,0), (89302500,771055514776,1), (91434539,1971968929088,1), (91472220,2009903652226,1), 
  (92307719,2839046492363,1), (93203460,1015432401376,1), (94859100,1419948317026,1), (96537539,26223733463,1), (97167719,831975994238,1), (101640539,1314055085963,0), 
  (102570300,1000625451526,0), (105760620,2754606129976,1), (106743539,2601886438463,0), (107163000,85145337901,0), (107600519,231299100113,1), (111063960,329522224501,1), 
  (112703519,1519130452613,0), (112719600,734038140151,0), (117231959,2446389764438,1), (117369119,2696576260613,1), (120430800,314715274651,0), (122052539,3231803947838,0), 
  (122334959,500644568813,1), (122472119,750831064988,1), (123621120,2068695953101,1), (125023500,2632811709151,1), (125234219,1447895336738,0), (125477219,1509220639238,1), 
  (126927659,1659692786063,0), (127178100,1564596041401,0), (127193220,638083298476,0), (127437959,1788475921313,1), (127575119,2038662417488,1), (128012519,2149047961988,0), 
  (130337219,2735726689238,0), (130580100,48127963276,0), (130580219,2797051991738,0), (132030659,2947524138563,1), (132540959,3076307273813,0), (133115519,203302766363,0), 
  (135440219,789981493613,0), (137133659,1001778942938,1), (137781119,1380748574363,0), (138291300,2862381645901,0), (140543219,2077812846113,0), (141481620,1382785776226,1), 
  (142236659,2289610295438,1), (142746959,2418393430688,1), (145038600,878685864526,0), (145053720,3185749669726,0), (145646219,132067650488,0), (145889219,193392952988,1), 
  (146784960,2191278418876,0), (147849959,472648235063,0), (148440600,2595794334526,1), (152442659,1631696452313,0), (155222039,1901978094713,0), (155852219,2707730355488,1), 
  (162899100,192775687651,1), (164645460,1505368242001,0), (165428039,1244064251588,1), (166285019,2107053461363,1), (166301100,1909884157651,0), (170531039,2531895604088,1), 
  (170950619,50922721238,1), (173955719,809312295488,1), (175916459,1088567577563,1), (176053619,1338754073738,0), (177202620,10965422476,1), (178605000,575081178526,0), 
  (178815719,2035818345488,0), (180509159,2247615794813,1), (180759600,2740442058901,1), (180774720,1813929315976,1), (181594019,2736970970738,1), (182505960,819458065126,0), 
  (183918719,90073149863,0), (184161600,1223973980776,1), (186122459,430653734438,0), (191225459,1718485086938,1), (191872800,804651115276,0), (194367719,2727061157363,1), 
  (195063120,2558631793726,1), (196328459,3006316439438,1), (196465500,3122747549776,1), (198597539,3147814946588,1), (198620100,2054531882026,0), (199227719,719990659238,1), 
  (200366460,133547888251,0), (201431459,1060571243813,1), (202022100,538063803901,1), (203700539,1202069750963,0), (209733300,118740938401,1), (212923620,1872721616851,1), 
  (213906539,544155907838,1), (214326000,2436837372901,1), (214763519,1407145117613,1), (216480600,1368621705151,1), (216495720,442108962226,1), (219866519,2694976470113,1), 
  (224532119,638845729988,0), (224969519,749231274488,0), (227537219,1397235304238,0), (229215539,1174073417213,1), (229497959,1676490586313,0), (230784120,1186811439976,0), 
  (232186500,1750927196026,1), (232640219,2685066656738,1), (234090659,2835538803563,0), (234341100,682711528276,1), (234356220,2989775333476,1), (234600959,2964321938813,1), 
  (236087460,1995304082626,1), (237743100,2399819998276,0), (237743219,739321461113,1), (239703959,1018576743188,0), (242603219,1965827511113,0), (242846219,2027152813613,1), 
  (244806959,2306408095688,1), (244944119,2556594591863,0), (245454300,1980497132776,1), (247706219,20082315488,0), (247949219,81407617988,0), (248644620,500901263101,0), 
  (250047000,1065017019151,1), (252809219,1307913667988,0), (253052219,1369238970488,0), (253947960,1309393905751,1), (255603600,1713909821401,1), (259605659,2807542469813,0), 
  (262385039,3077824112213,1), (263015219,649999824863,0), (263242019,707236773863,1), (263314800,1294586955901,1), (266505120,3048567634351,0), (267907500,379106842276,1), 
  (268345019,1995068126363,0), (271808460,623483728876,1), (272591039,2419910269088,0), (273448019,49322930738,1), (277976459,976582242563,1), (281118719,1985158312988,0), 
  (282797039,1761996425963,0), (283216619,2514600091238,0), (284365620,2362657457476,0), (285768000,2926773213526,1), (285978719,3211664362988,1), (287937720,932044802851,0), 
  (288319619,568854895613,1), (291081719,1265919167363,1), (291324600,342089467651,1), (291324719,1327244469863,0), (293422619,1856686248113,1), (293860019,1967071792613,1), 
  (296184719,2553750519863,1), (299035800,3156343150276,0), (302226120,1676747280601,0), (302981159,819802773563,0), (303491459,948585908813,1), (305760539,1090084415963,0), 
  (305783100,1172647368901,1), (306390719,1895836676738,1), (307529460,2485239923251,0), (309185100,2889755838901,0), (316596719,1237922833613,0), (316896300,2470432973401,0), 
  (320086620,990837103726,0), (321069539,1720001925338,1), (321489000,1554952859776,1), (321926519,2582991135113,1), (323658720,2793800997226,0), (326592119,526860394988,1), 
  (327029519,637245939488,1), (331275539,1062088082213,0), (331557959,1564505251313,0), (332132519,1925077291988,1), (336660959,2852336603813,0), (336798119,3102523099988,1), 
  (337947120,304926926851,1), (339349500,869042682901,0), (339560219,566010823613,1), (339803219,627336126113,0), (341504100,3034403563276,0), (341519220,2107890820351,0), 
  (341763959,906591408188,0), (342338519,1267163448863,0), (343250460,1113419569501,1), (344906100,1517935485151,1), (346356659,2065639625438,0), (347004119,2444609256863,1), 
  (349766219,3141673528613,0), (350009219,3202998831113,0), (354869219,1195928332988,1), (355112219,1257253635488,0), (355807620,2852593298101,0), (356562659,1407725782313,1), 
  (357072959,1536508917563,1), (357210000,183132506026,0), (359379720,1421980643476,0), (361110960,427509392626,0), (361665659,2695557134813,0), (362175959,2824340270063,1), 
  (362766600,832025308276,0), (364445039,2965838777213,1), (365075219,538014489863,1), (366768659,749811939188,1), (370178219,1825845842363,0), (370477800,412702442776,0), 
  (373668120,2166683121226,0), (374651039,2307924934088,1), (375070500,2730798877276,1), (375508019,3170914143863,0), (377225100,1662583209526,1), (377240220,736070466601,0), 
  (378971460,2975175763876,1), (380173619,1114783403738,0), (380611019,1225168948238,1), (380627100,146115131401,1), (384857039,1650011090963,0), (385714019,2513000300738,1), 
  (388338300,2960368814026,0), (390817019,567255105113,0), (391528620,1480772944351,0), (392931000,2044888700401,0), (393141719,1153933832363,0), (393384719,1215259134863,1), 
  (395085600,976673032651,0), (395100720,50160289726,0), (395345459,1494514416938,0), (395482619,1744700913113,0), (395920019,1855086457613,1), (396831960,2289265587001,1), 
  (398244719,2441765184863,1), (398487600,2693781502651,0), (399938159,2653562634188,0), (400448459,2782345769438,0), (400585619,3032532265613,0), (403347719,496019989238,0), 
  (403590719,557345291738,0), (406198800,2274458637151,0), (408693719,1845176644238,0), (409389120,794862767476,1), (410654459,2124431926313,1), (410791500,1358978523526,1), 
  (412946100,290762855776,0), (413796719,3133007996738,0), (414692460,1603355410126,1), (415757459,178686730688,0), (416348100,2007871325776,0), (418026539,320185237838,1), 
  (420350159,1337734947938,0), (423986519,2471005800113,0), (424059300,1588548460276,1), (427249620,108952590601,1), (428232539,2895847942838,0), (428652000,673068346651,1), 
  (429089519,525260604488,0), (430806600,2838429227026,0), (430821720,1911916484101,0), (432552960,917445233251,1), (434208600,1321961148901,0), (438438539,2237934099713,1), 
  (438720959,2740351268813,1), (441863219,515350791113,1), (441919800,902638283401,1), (443541539,292188904088,0), (443823959,794606073188,1), (443961119,1044792569363,0), 
  (446512500,3220734717901,1), (446723219,1741856841113,1), (446966219,1803182143613,1), (448667100,2152519050151,1), (448682220,1226006307226,1), (448926959,2082437425688,1), 
  (449064119,2332623921863,1), (449501519,2443009466363,1), (450413460,231535056376,0), (451826219,3029688193613,0), (452069100,636050972026,1), (453519659,7909094813,0), 
  (454167119,386878726238,0), (454604519,497264270738,0), (456929219,1083942997988,1), (458622659,1295740447313,0), (459270119,1674710078738,1), (459780300,216728106526,0), 
  (462275219,2433099652988,0), (462970620,1970708784976,1), (464235959,2712354935063,1), (464373000,2534824541026,1), (466505039,2853853442213,0), (466527600,1466608873276,0), 
  (466542720,540096130351,1), (467378219,487354457363,0), (469929600,3183717343276,0), (472238219,1713860507363,1), (477341219,3001691859863,0), (477568019,3058928808863,0), 
  (477640800,2764394477776,1), (480831120,1284798608101,1), (481814039,250194403463,0), (482233500,1848914364151,1), (482671019,1113183613238,0), (484388100,780698696401,1), 
  (486134460,2093291250751,0), (486917039,1538025755963,1), (487774019,2401014965738,1), (487790100,2497807166401,0), (492439619,344884225613,0), (497405459,1382529081938,0), 
  (500094000,1163004187276,0), (500547719,2391105152363,0), (502248600,94788519526,1), (502263720,2401852324726,0), (502508459,2670360434438,0), (503083019,3030932475113,0), 
  (503994960,1407381073876,1), (505650600,1811896989526,1), (507611459,724615238813,0), (512204159,1883663456063,1), (512714459,2012446591313,1), (512851619,2262633087488,1), 
  (513361800,1392574124026,1), (516552120,3146554802476,1), (517307159,3171494808563,1), (517817459,66701395688,1), (517954500,477094010401,1), (520086539,208199902838,0), 
  (520109100,2642454890776,1), (520124220,1715942147851,0), (520716719,1013952163613,1), (521855460,721470897001,1), (522920459,1354532748188,0), (525189539,1496031255338,0), 
  (527513159,2513580965438,0), (530292539,2783862607838,1), (532616159,567835769813,0), (535815000,3024760381651,1), (537969600,1956544713901,0), (537984720,1030031970976,1), 
  (541355519,2988937974488,1), (541371600,440076635776,1), (546021119,932807234363,1), (549082800,20753770276,0), (550986959,1970452090688,1), (551561519,2331024131363,1), 
  (552273120,1774734448726,0), (553675500,2338850204776,1), (555845220,344121794101,1), (556089959,24706895063,1), (559232100,2987743007026,1), (561767519,1673110288238,0), 
  (564092219,2259789015488,0), (566295959,2600369600063,0), (566433119,2850556096238,1), (566943300,2568420141526,1), (570133620,1088824271851,0), (571398959,654624404438,0), 
  (571536000,1652940027901,1), (573668039,796122911588,1), (573690600,584724360151,1), (573705720,2891788165351,0), (574298219,1601875172363,0), (575436960,1897316914501,0), 
  (575991659,1813672621688,1), (576501959,1942455756938,1), (578771039,2083954264088,1), (579401219,2889706524863,0), (584803800,1882509964651,0), (586197659,1155758778563,1), 
  (588977039,1426040420963,1), (589396500,967029851026,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 30166190224, [
  (1435439,3113005135787,1), (1968300,1832330188474,1), (3288600,2894813273599,1), (3896219,5287661387,0), (4493459,199748121812,1), (5103000,3025773901474,1), 
  (7071300,1594361351599,0), (8092019,1739816072387,1), (8307360,652875754624,1), (8391600,2656844436724,0), (10206000,2787805064599,1), (12174300,1356392514724,1), 
  (13251719,2212331972012,1), (13410360,414906917749,0), (13494600,2418875599849,1), (15209759,434917325312,0), (17277300,1118423677849,0), (21756719,397236333887,1), 
  (23616360,3172545792124,1), (25515000,2073898553974,1), (26009100,1142376096724,0), (26701920,3197007773899,1), (31112219,2604280644512,0), (31804920,2959038937024,1), 
  (33070259,826865997812,1), (33822360,2696608118374,1), (36907920,2721070100149,0), (37156439,663325932662,0), (38925360,2458639281499,1), (40214459,983645466812,1), 
  (41318100,428469586099,0), (43813019,2523713417387,0), (46421100,190500749224,0), (46664100,2488866434224,0), (47113920,2245132426399,0), (48134520,904108039774,1), 
  (48972719,2996229317012,1), (49936619,1734216805637,1), (50446800,1188414512224,1), (50930759,1218814670312,1), (51767100,2250897597349,0), (52216920,2007163589524,0), 
  (55016939,1055274605162,1), (57319920,1769194752649,0), (58074959,1375594139312,0), (58340520,428170366024,1), (58684500,2143889388349,0), (60652800,712476838474,0), 
  (61673519,2915662089887,0), (61973100,1774959923599,0), (65755800,474508001599,0), (66833219,154601441387,0), (68890500,1667951714599,1), (70858800,236539164724,0), 
  (72179100,1299022249849,1), (72877439,1447223277662,1), (73993500,1429982877724,1), (74487600,498460420474,1), (75338219,1573082351387,1), (75935459,1767542811812,1), 
  (77197860,2290661278999,1), (79096500,1192014040849,1), (79534019,74034214262,1), (79590600,260491583599,0), (82300860,2052692442124,0), (84693719,546550113887,0), 
  (85386420,2077154423899,0), (85657619,2518114150637,0), (86651759,2002712015312,0), (92506860,1576754768374,0), (93198719,1965031023887,1), (93795959,2159491484312,1), 
  (94899600,2780161621099,1), (95142600,1844950757974,0), (95592420,1601216750149,1), (97394519,465982886762,0), (100002600,2542192784224,1), (100245600,1606981921099,0), 
  (100695420,1363247913274,1), (102554219,938498786387,1), (103518119,2910062823137,0), (104028300,306529999099,0), (104512259,2394660687812,0), (105348600,1369013084224,0), 
  (107163000,1499973712099,0), (110901420,887310239524,1), (111059219,2356979696387,0), (111656459,2551440156812,1), (112266000,1262004875224,0), (115255019,857931559262,1), 
  (115470360,2122683276499,1), (115554600,893075410474,0), (117369000,1024036038349,1), (119337300,2826200036599,1), (120414719,1330447458887,0), (120573360,1884714439624,1), 
  (120657600,655106573599,1), (122372759,2786609360312,1), (125760600,417137736724,1), (126458939,2623069295162,0), (127575000,548098364599,1), (128069100,2850152455474,1), 
  (128919719,2748928368887,0), (129516959,2943388829312,1), (129543300,2350262362849,1), (133115519,1249880231762,1), (138275219,1722396131387,0), (138967920,1195269910774,0), 
  (140233259,3178558032812,1), (140985360,932839092124,1), (144319439,3015017967662,0), (145091520,2849853235399,0), (146780219,3140877041387,0), (148481100,1898277107974,1), 
  (148724100,963066244849,0), (149173920,719332237024,1), (150976019,1641828904262,0), (153584100,1660308271099,0), (154276920,481363400149,1), (155297520,2373915561649,0), 
  (156135719,2114344803887,0), (157099619,852332292512,1), (159379920,243394563274,1), (162179939,173390092037,0), (162712800,2420253197224,0), (164640719,299249165762,0), 
  (165237959,493709626187,1), (167815800,2182284360349,1), (168836519,2033777576762,0), (169136100,11190897349,1), (170950500,142151525224,1), (173996219,2506293476387,1), 
  (174154860,1002829926499,1), (174960119,1244280965012,0), (175954259,728878829687,1), (176053500,3137759236474,0), (178021800,1706346686599,0), (180040439,565338764537,1), 
  (181156500,2899790399599,0), (181650600,1968267942349,1), (183098459,885658298687,0), (184360860,526892252749,1), (186697019,2425726249262,0), (189463860,288923415874,0), 
  (191856600,1492330268599,1), (191856719,2898242148887,0), (192549420,313385397649,0), (192820619,1636229637512,0), (193570020,2205937559149,1), (193814759,1120827502187,1), 
  (194566860,50954578999,0), (197652420,75416560774,0), (197900939,957287437037,1), (198673020,1967968722274,0), (200361719,1083146510762,1), (202062600,1016392594849,1), 
  (202305600,81181731724,1), (202755420,3071024272024,0), (203776020,1729999885399,0), (207858420,2833055435149,1), (210681119,2028178310012,1), (211191300,1776337520974,0), 
  (212511600,2838820606099,1), (212961420,2595086598274,0), (213982020,1254062211649,1), (214326000,2969781233974,0), (215761439,1349236109537,1), (216294300,1538368684099,1), 
  (218819459,1669555643687,1), (219085020,1016093374774,0), (219429000,2731812397099,1), (221397300,1300399847224,1), (222418019,3209623594262,0), (222717600,2362882932349,1), 
  (226500300,1062431010349,1), (227577719,448562945762,1), (227820600,2124914095474,0), (228541619,2420126982512,0), (229535759,1904724847187,0), (231603300,824462173474,1), 
  (232839360,3116553124624,1), (232923600,1886945258599,0), (234738000,2017905886474,0), (235232100,1086383429224,0), (237942360,2878584287749,1), (239841000,1779937049599,1), 
  (240278519,367995718637,1), (243045360,2640615450874,0), (244944000,1541968212724,1), (245438219,840511618262,0), (246130920,2665077432649,1), (246402119,2812075655012,0), 
  (247151520,1324053046024,0), (247396259,2296673519687,1), (248148360,2402646613999,0), (251233920,2427108595774,1), (251482439,2133133454537,1), (253943219,2258992528262,0), 
  (255644100,134508081724,0), (256336920,2189139758899,1), (258139019,759944391137,0), (264262619,3204024327512,1), (265256759,2688622192187,0), (266093100,1956936092974,0), 
  (266542920,1713202085149,0), (267563520,372177698524,0), (269342939,2525082127037,1), (271196100,1718967256099,1), (272400959,2845401661187,1), (273010500,1849927883974,0), 
  (274978800,418515334099,0), (275999519,1151893063637,0), (276299100,1480998419224,0), (280081800,180546497224,0), (281159219,1624408963262,0), (283117259,3080570864687,1), 
  (286420860,2234668611499,1), (286505100,1005060745474,1), (287203439,2917030799537,0), (288319500,1136021373349,1), (288813600,204498916099,1), (289664219,3042889873262,1), 
  (290261459,3773785562,0), (291523860,1996699774624,1), (293422500,898052536474,0), (293860019,1543841736137,1), (298525500,660083699599,1), (299712420,1783192919524,0), 
  (299983619,754345124387,0), (300733020,442168532899,0), (300977759,238942989062,0), (301729860,1520762100874,0), (304122600,2724168953599,1), (305063939,75402923912,0), 
  (306832860,1282793263999,1), (308121959,395722458062,0), (309468600,1550989253599,1), (311720519,1935790408637,0), (314571600,1313020416724,0), (315021420,1069286408899,0), 
  (316042020,2961838570399,1), (316880219,2408306308262,0), (317844119,1146293796887,1), (318838259,630891661562,1), (320124420,831317572024,1), (321489000,1206012207724,0), 
  (322924439,467351596412,0), (323457300,3008176205974,1), (325227420,593348735149,0), (325385219,593210670137,1), (325982459,787671130562,1), (326248020,2485900896649,0), 
  (326592000,968043370849,0), (329581019,2327739081137,0), (334740719,2800254980762,0), (334899360,1590752935249,0), (335704619,1538242469387,1), (336698759,1022840334062,0), 
  (340002360,1352784098374,1), (341901000,254136860224,0), (343245719,985159342637,0), (343842959,1179619803062,0), (343869300,2056300858474,1), (347004000,16168023349,0), 
  (347441519,2719687753637,1), (347498100,2318222114224,0), (348190920,1139277243274,0), (349211520,3031829404774,1), (352107000,3011775734599,0), (352601100,2080253277349,0), 
  (353293920,901308406399,1), (353565119,1930191141887,1), (354559259,1414789006562,0), (358645439,1251248941412,0), (359417520,2555891731024,1), (360414360,400908750874,1), 
  (362807100,1604315603599,0), (363499920,425370732649,0), (364520520,2317922894149,0), (368153100,431135903599,1), (368602920,187401895774,1), (369623520,2079954057274,0), 
  (370461719,350575777637,1), (371425619,2322139814387,0), (371935800,2364260529724,1), (372419759,1806737679062,1), (373256100,193167066724,0), (373705920,3183009607024,1), 
  (378966719,1769056687637,0), (379563959,1963517148062,1), (379829520,1604016383524,1), (382141800,1888322855974,1), (383162519,270008550512,1), (383377860,946837258999,1), 
  (383462100,2950805941099,1), (387244800,1650354019099,0), (388322219,742524450137,0), (388565100,2712837104224,0), (389286119,2714088486887,1), (390280259,2198686351562,1), 
  (390379500,2843797732099,1), (392347800,1412385182224,1), (394366439,2035146286412,1), (395482500,2605828895224,1), (397424459,2355465820562,0), (400585500,2367860058349,1), 
  (401023019,661957223012,1), (401772420,257392730149,1), (405688500,2129891221474,1), (406875420,19423893274,0), (407146619,3106037159387,0), (408140759,2590635024062,1), 
  (411978420,3015031604524,0), (412226939,2427094958912,0), (413995860,2752600785874,1), (414687719,2552954032637,0), (415284959,2747414493062,1), (416388600,722431090474,0), 
  (416631600,3020796775474,0), (418102020,1436038381024,0), (418883519,1053905895512,1), (421491600,484462253599,1), (422184420,2539093930774,0), (424043219,1526421795137,1), 
  (425007119,264409283762,1), (425517300,1482376016599,0), (426001259,2982583696562,0), (426837600,2544859101724,1), (428308020,960100707274,0), (430087439,2819043631412,0), 
  (430620300,1244407179724,0), (432390420,2063156257024,0), (432548219,2944902705137,0), (433145459,3139363165562,0), (433755000,2437850892724,0), (436744019,1445854568012,0), 
  (436959360,64952745874,1), (437043600,2068921427974,1), (441903719,1918370467637,0), (442146600,1830952591099,1), (442867619,656357956262,1), (447249600,1592983754224,1), 
  (447947939,3210992303912,1), (449064000,1723944382099,0), (449558100,792421924849,0), (450408719,103274829512,1), (452268360,2584622783374,1), (454167000,1485975545224,0), 
  (454604519,1837803240512,1), (454661100,554453087974,1), (455353920,2609084765149,1), (459764100,316484251099,1), (459764219,2310319140137,1), (460456920,2371115928274,1), 
  (460728119,1048306628762,1), (461477520,1030091541649,1), (461722259,532904493437,0), (464867100,78515414224,0), (465808439,369364428287,0), (467577360,1870716272749,0), 
  (468269219,495223502012,1), (468866459,689683962437,0), (469970100,3074123125474,0), (470213100,2138912262349,1), (470662920,1895178254524,1), (471683520,554153867899,1), 
  (472465019,2229751913012,1), (475765920,1657209417649,0), (477624719,2702267812637,1), (478588619,1440255301262,1), (479098800,600491503474,1), (479582759,924853165937,1), 
  (481889520,78216194149,0), (482233500,1793935216474,0), (483668939,761313100787,1), (486129719,887172174512,1), (486726959,1081632634937,0), (486992520,3073823905399,0), 
  (490325519,2621700585512,1), (490540860,2416644780874,1), (490625100,1187036914849,0), (494407800,3120161540974,0), (495485219,3094216485137,1), (496449119,1832203973762,1), 
  (499510800,2882192704099,1), (501529439,1153261773287,0), (502645500,842059868974,0), (505849860,1702738270249,0), (507748500,604091032099,1), (508242600,2906145122974,0), 
  (508935420,1727200252024,0), (509956020,386175865399,1), (510952860,1464769433374,1), (513345719,252588609512,1), (514038420,1489231415149,1), (515303759,1708750510937,1), 
  (516055860,1226800596499,0), (519389939,1545210445787,0), (521850719,1671069519512,1), (522447959,1865529979937,0), (524244420,1013293741399,0), (525265020,2905845902899,0), 
  (526046519,172021382387,1), (528654600,1954269775474,0), (531206219,644537282012,1), (532680300,2952183538474,1), (533164259,2100699183437,0), (534450420,537356067649,1), 
  (539103600,543121238599,1), (539553420,299387230774,0), (539711219,2063018192012,1), (540308459,2257478652437,1), (543907019,563970054887,0), (549066719,1036485954512,1), 
  (551024759,2492647855937,0), (551124000,198144192724,1), (554328360,1058822593999,1), (554412600,3062791276099,0), (557571719,2454966864512,1), (558168959,2649427324937,0), 
  (558195300,1762339354099,0), (559431360,820853757124,0), (561330000,2955783067099,1), (561767519,955918727387,1), (562516920,845315738899,1), (564534360,582884920249,0), 
  (566927100,1786291772974,1), (566927219,1428434627012,0), (567891119,166422115637,1), (568640520,2499899063524,0), (568885259,2884596528437,0), (572030100,1548322936099,1), 
  (572971439,2721056463287,0), (575432219,2846915537012,0), (576029459,3041375997437,1), (578846520,2023961389774,0), (579628019,1347867399887,0), (582236100,1072385262349,0), 
  (582928920,3127016939524,0), (584787719,1820383299512,1), (585751619,558370788137,0), (586745759,42968652812,0), (587582100,3132782110474,1), (588031920,2889048102649,1), 
  (589052520,1548023716024,1), (589396500,30166190224,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 5376736842874, [
  (194519,10057820286212,0), (302400,9637675149499,0), (950519,204147707462,1), (1045019,2475479895587,1), (1351019,13833745564337,1), (1774440,8710501752349,0), 
  (1786680,11985661990699,0), (1800900,9608790043249,0), (1801019,6633972358712,1), (2405700,4118501614624,1), (2637180,10833146251324,1), (2651400,8456274303874,0), 
  (2746019,1322964156212,1), (2989019,11167008366212,0), (3052019,12681229824962,0), (3256200,2965985875249,1), (3461519,8511504264962,0), (3704400,5027612191999,1), 
  (3839519,3584667975587,1), (3902519,5098889434337,1), (4168080,8758617920449,0), (4312019,929163874337,1), (4554900,3875096452624,0), (4690019,10014492626837,0), 
  (4753019,11528714085587,1), (6013019,13788813176837,1), (6053400,3846211346374,0), (6658200,12368087959624,0), (6863519,6206472786212,0), (6889680,5070567554449,0), 
  (6903900,2693695606999,0), (7241519,1279636496837,0), (7654500,9016260230374,0), (8092019,7709461148087,1), (8807400,12124682797624,0), (10279440,11197509400474,0), 
  (11129940,10044993661099,0), (11156400,10943281951999,0), (12763019,3877370385587,1), (13523580,10093109829199,1), (14464019,2724854646212,1), (14531940,5434930703599,1), 
  (15314519,9154679297462,1), (15394680,7557575202574,0), (16013700,13702579868374,1), (16245180,6405059463199,1), (16354019,6115003283087,1), (17010000,10350752139124,0), 
  (17510519,9890928561212,1), (17860500,9198236399749,1), (17960519,2691155355587,0), (18361019,2308588170587,1), (18811019,9120980006837,1), (19211519,8738412821837,1), 
  (19634940,12532001309224,1), (19647180,1794996505699,1), (19661519,1538639616212,1), (20471519,10998511913087,0), (20497680,642480766324,1), (20512019,7968464267462,1), 
  (20606519,10239796455587,1), (20849519,6071675623712,1), (21178080,13732633216699,1), (21262500,4588173442249,0), (21362519,386123876837,0), (21564900,8849111748874,1), 
  (21700019,12501500274962,0), (21763019,3556691837,0), (22113000,3435657702874,1), (22172519,9845996173712,0), (22550519,4919159884337,1), (23023019,2263655783087,0), 
  (23464019,12863205994337,1), (23873519,8693480434337,1), (23887440,6769422612349,1), (23899680,10044582850699,0), (23913900,7667710903249,1), (25102019,10196468796212,1), 
  (25515000,12837759787249,0), (25817400,3086533051999,0), (25952519,2614128405587,1), (26015519,4128349864337,1), (26281080,6817538780449,1), (29002680,3129488414449,1), 
  (29621700,9274493080249,0), (32324519,11641686945587,1), (33175019,4059346554962,1), (33255180,11379074759449,0), (33269400,9002202811999,1), (33874200,3511914383374,1), 
  (34025519,10489171206212,0), (34870500,160086654124,0), (35172900,4421024960749,1), (35636580,8152030689199,1), (35721000,13019735956624,0), (35821019,11607987654962,1), 
  (36023400,3268509221374,1), (36221519,11225420469962,1), (37072019,3643080079337,0), (37495440,2341335824224,1), (37507680,5616496062574,1), (37521900,3239624115124,0), 
  (37522019,10455471915587,0), (37616519,12726804103712,0), (37922519,10072904730587,1), (38126700,11761500728374,0), (38358180,4463980323199,1), (38372400,2087108375749,1), 
  (38372519,2873131524962,1), (38467019,5144463713087,1), (38773019,2490564339962,0), (38977200,10608984988999,1), (39038580,3541967731699,1), (39123000,8409672999124,0), 
  (39425400,12670611305749,0), (39623519,8920388991212,0), (39889080,2389451992324,1), (40033019,4750663431212,0), (40411019,13835992183712,0), (41324519,7767873251837,1), 
  (41760180,13866082407574,1), (42112019,12683476444337,1), (42379200,5998922031499,1), (42598440,9438406429849,1), (42962519,5101136053712,0), (43229700,4846406292124,0), 
  (43435019,2445631952462,0), (43813019,11530960704962,1), (44141580,10639038337324,0), (44528400,5755516869499,1), (46000440,4828343472349,0), (47482200,13095992637124,1), 
  (48484019,7698869942462,1), (48780900,14005103214499,0), (50252940,13077929817349,0), (51035519,12976178854337,1), (51115680,1188409274449,1), (51129900,12823702368874,0), 
  (52075019,9936502839962,1), (52646580,13126045985449,1), (52731000,3981586210999,0), (53033400,8242524517624,0), (53231519,13712428118087,1), (53497080,11973530246074,1), 
  (53581500,2829070471624,0), (53587019,4241322724337,0), (53681519,6512654912462,0), (53883900,7090008778249,0), (54932519,12559912378712,0), (55355940,6162835381099,0), 
  (55368180,9437995619449,0), (55382400,7061123671999,0), (55477019,7631471361212,0), (55783019,4977571988087,0), (55987200,1570835243374,1), (56192519,807846428087,1), 
  (56218680,8285479880074,0), (56232900,5908607932624,0), (56633519,11407396639337,1), (56837700,418319503999,0), (56983500,12231172555999,0), (57083519,4207623433712,0), 
  (57421019,2310834789962,0), (57484019,3825056248712,1), (57893519,13667495730587,1), (58136400,1327430081374,1), (58334519,10254880899962,1), (59594519,12514979991212,0), 
  (59620680,3675416922574,0), (59972519,7588143701837,0), (60445019,4932639600587,0), (60458940,13259905986724,0), (60485400,146029235749,0), (60823019,5803311212,1), 
  (60886019,1520024769962,0), (61673519,6435627962462,1), (63860940,8649843029224,0), (64723680,10772487528199,0), (65342700,2905327152124,1), (66344519,2603537199962,1), 
  (68963940,1734748592974,0), (68976180,5009908831324,1), (69746519,298505721212,0), (69826680,3857393091949,1), (70591500,7803085767874,1), (70597019,6728330372462,0), 
  (70691519,8999662560587,1), (70786019,11270994748712,0), (70893900,12064024074499,0), (71542019,1417322169962,1), (71636519,3688654358087,0), (71744400,10911508335124,0), 
  (71942519,1034754984962,1), (72487019,10118479009337,0), (72793019,7464579636212,0), (73242900,10882623228874,1), (73337519,2536138618712,1), (73847700,5392334800249,1), 
  (74053019,9724678727462,1), (74079180,12106979436949,1), (74093400,9730107489499,1), (74188019,8965963269962,0), (74494019,6312063896837,0), (74698200,4239819060874,1), 
  (74844000,2040507070999,1), (74944019,13124455733087,0), (75146400,6301445377624,1), (75281519,11227667089337,0), (75344519,12741888548087,0), (75694500,887991331624,1), 
  (76132019,3645326698712,1), (76195019,5159548157462,1), (76604519,989822597462,0), (77045519,11589372808712,0), (77468940,4221756241099,0), (77481180,7496916479449,1), 
  (77495400,5120044531999,0), (77896019,4007032418087,1), (78319440,3069240501724,1), (78345900,3967528792624,1), (78746519,10436857069337,0), (78950700,12489405405874,1), 
  (79534019,1340295219962,0), (79947000,9137577676624,1), (80249400,13398515983249,1), (81721440,12471342586099,1), (82571940,11318826846724,1), (82584180,581822043199,0), 
  (83203200,6726826708999,0), (84115080,12519458754199,1), (84965580,11366943014824,1), (85055519,3938029108712,0), (85906019,10367853759962,0), (85973940,6708763889224,1), 
  (86756519,2785513369337,0), (86824440,5556248149849,1), (86836680,8831408388199,1), (87607019,9215338020587,0), (87687180,7678892648824,1), (87796019,13758002396837,1), 
  (88367580,6756880057324,0), (88452000,11624585324749,1), (88552019,3904329818087,1), (88754400,1873358589499,1), (89402519,10334154469337,0), (89497019,12605486657462,0), 
  (89604900,720842850124,1), (90653519,2369246893712,0), (91076940,13805834494849,1), (91089180,3068829691324,0), (91103400,691957743874,1), (91504019,8799071544962,0), 
  (91913519,4629345984962,1), (91939680,1916313951949,1), (91954019,1599298339337,0), (92048519,3870630527462,0), (92291519,13714674737462,1), (92620080,994301360449,1), 
  (92704500,5862006627874,1), (92764019,11059170636212,0), (93142019,6132334346837,1), (93205019,7646555805587,0), (93555000,4709490888499,0), (93614519,3476830245587,0), 
  (93992519,12562158998087,1), (94055519,64215414962,0), (94843019,4979818607462,1), (95315519,2324314506212,0), (95329440,8043255797974,1), (95355900,8941544088874,1), 
  (96179940,6890740058599,0), (96192180,10165900296949,1), (96811200,2298739920874,0), (96957000,99427930999,1), (97016519,1171798766837,0), (97259400,4360366237624,0), 
  (99581940,2280677101099,0), (100444680,4403321600074,1), (102916019,12854861408087,0), (103834440,10530263446099,1), (104711400,10276035997624,0), (105316200,4785747568999,0), 
  (105547680,11500392205699,1), (106228080,10578379614199,0), (106318019,10549829929337,1), (106412519,12821162117462,0), (106507019,1080329263712,0), (106614900,5694858146374,1), 
  (107168519,2967489538712,1), (107357519,7510153914962,1), (107663519,4856254541837,1), (108208019,13939978566212,1), (108514019,11286079193087,0), (108937440,3615169009849,1), 
  (108963900,4513457300749,1), (109058519,6357638175587,0), (109364519,3703738802462,0), (109568700,13035333913999,0), (109800180,5737813508824,1), (109814519,10516130638712,1), 
  (110152019,8619341994962,1), (111002519,1037001604337,1), (111065519,2551223063087,1), (111331080,3663285177949,1), (111415500,8530990445374,0), (111717900,12791928751999,1), 
  (111853019,7466826255587,0), (111916019,8981047714337,0), (112766519,1398707323712,0), (113189940,11864755354849,1), (113216400,12763043645749,1), (114026519,3658806414962,0), 
  (114066900,11610527906374,1), (114404519,12744135167462,0), (114467519,246191584337,0), (114671700,6120239477749,1), (114817500,3920927487874,1), (114877019,10088631066212,1), 
  (115119900,8181865794499,1), (115583580,11912871522949,0), (115970400,7029350055124,0), (118305180,8224821156949,1), (118924200,357660780874,0), (119920500,11017998093499,0), 
  (119926019,1329704014337,0), (120776519,7759528665587,0), (122477519,6607012926212,1), (122545440,13199247263599,0), (122557680,2462242460074,0), (124173000,5255419396624,1), 
  (124178519,5454497186837,0), (124273019,7725829374962,0), (124367519,9997161563087,1), (124475400,9516357703249,1), (125029019,11884321838087,1), (125123519,143488984337,0), 
  (125218019,2414821172462,0), (125524019,13773086841212,0), (126810180,10711828805074,0), (127225019,12620571101837,0), (127634519,8450845541837,0), (127660680,9559313065699,0), 
  (127769519,7692130084337,1), (128075519,5038230711212,1), (128279700,1692152689624,1), (128425500,13505005741624,0), (128485019,868505151212,0), (128926019,11468055362462,1), 
  (129276000,12352490002249,1), (129335519,7298329802462,1), (129713519,2371493513087,0), (130564019,8801318164337,1), (130627019,10315539623087,1), (131036519,6145814063087,1), 
  (131076900,2572378160749,1), (131414519,1218977773712,0), (131913180,3796734368824,0), (132328019,9163023883712,1), (132737519,4993298323712,1), (133444080,1722206037949,0), 
  (133830900,10850849611999,0), (136179900,9669448766374,0), (137696580,9971792382949,1), (137781000,827332608499,0), (138083400,5088270915124,0), (138637019,2664195923087,1), 
  (139487519,9094020574337,0), (139555440,4161097517974,1), (140338019,1511680183712,1), (140418180,6283742016949,1), (141037200,12428746682749,1), (141949080,4209213686074,0), 
  (142033500,9076918953499,1), (142228019,4901828820587,1), (142335900,13337857260124,1), (142799580,3056697946699,0), (142889519,6788989095587,1), (143078519,11331653471837,0), 
  (143186400,12185341520749,1), (143384519,8677754098712,1), (143834519,1477980893087,1), (143929019,3749313081212,0), (144235019,1095413708087,0), (144658440,11258168123599,0), 
  (144670680,521163320074,0), (144684900,12156456414499,1), (145085519,7525238359337,0), (145495019,3355512799337,1), (145521180,13380812622574,0), (145535400,11003940675124,1), 
  (145630019,2596797341837,1), (145936019,13955063010587,0), (146140200,5513652246499,0), (146201580,12458800031074,0), (146286000,3314340256624,1), (146345519,9785337450587,0), 
  (146386019,6755289804962,1), (146723519,4858501161212,0), (146786519,6372722619962,1), (147136500,2161824517249,1), (147196019,2202997059962,1), (147438900,6422762823874,0), 
  (147574019,11288325812462,1), (147637019,12802547271212,0), (148424519,3705985421837,0), (148487519,5220206880587,1), (148897019,1050481320587,1), (149338019,11650031531837,1), 
  (149747519,7480305971837,1), (149761440,4343073687349,1), (150125519,2553469682462,1), (150598019,13910130623087,0), (150840900,1812699866374,0), (151039019,10497515792462,1), 
  (151304580,5543705594824,1), (151389000,10411410862249,1), (154013940,12592660032349,1), (154026180,1855655228824,0), (154040400,13490948323249,0), (154645200,8000659894624,1), 
  (155557080,13793291939824,0), (155641500,4648832165374,0), (155647019,5151203571212,1), (158897700,2238081197749,0), (159894000,12898418510374,1), (160196400,3147191775124,0), 
  (160394519,11164761746837,1), (160750019,1693656353087,0), (160844519,3964988541212,0), (160939019,6236320729337,0), (161245019,3582421356212,1), (161789519,12666145380587,0), 
  (162095519,10012246007462,0), (162545400,1965790929499,0), (162545519,2812472801837,0), (163381680,3190147137574,1), (163395900,813275190124,1), (163796519,8859730268087,0), 
  (164062080,2268134546074,0), (164146500,7135839813499,0), (164206019,4690004708087,1), (164246519,1659957062462,1), (164448900,11396778120124,1), (164584019,13775333460587,1), 
  (164647019,1277389877462,1), (165056519,11119829359337,1), (165497519,7707214528712,0), (165907019,3537488968712,0), (166285019,12622817721212,1), (166757519,9967313619962,1), 
  (166771440,9317088983599,1), (167402700,4725088845874,0), (167634180,11439733482574,0), (168049019,12984523440587,0), (168253200,3572573106499,1), (168701400,5634199423249,1), 
  (169249500,220745377249,0), (169551900,4481683683874,0), (171874440,2401994547349,1), (171886680,5677154785699,1), (171900900,3300282838249,1), (173507519,55870828712,0), 
  (174358019,6485695479962,0), (176059019,5333179740587,1), (176126940,10651580892349,0), (176139180,13926741130699,1), (176758200,6059580754624,0), (176909519,11763004391837,1), 
  (176989680,12774225391324,1), (177670080,11852212799824,0), (177754500,2707753025374,0), (177854519,6451996189337,1), (177949019,8723328377462,1), (178255019,6069429004337,0), 
  (178520580,10699697060449,1), (178605000,1555237285999,0), (178705019,12881820840587,1), (179105519,12499253655587,0), (179650019,7570812638087,1), (180379440,4889002195474,1), 
  (180391680,8164162433824,1), (180500519,14000637289337,1), (180806519,11346737916212,0), (181010700,297002057749,1), (181256519,4146964710587,0), (181861200,13156651360249,1), 
  (182007000,10957339370374,1), (182107019,10576789361837,0), (182444519,8680000718087,0), (182507519,10194222176837,0), (182857500,9804823630999,1), (182917019,6024496616837,1), 
  (183295019,1097660327462,0), (183358019,2611881786212,0), (184644180,2401583736949,1), (185059019,1459366046837,1), (185508900,12884361091999,1), (185846519,6374969239337,0), 
  (186319019,3719465138087,1), (186561900,9455698980124,0), (187025580,13186704708574,1), (187412400,8303183240749,1), (188884440,7376009843599,0), (191278080,7424126011699,1), 
  (191362500,12291831279124,0), (191664900,2540604543874,0), (192218519,1390362737462,1), (193069019,7820187388712,1), (193136940,1613431146724,1), (193919519,237846998087,1), 
  (193999680,3736075645699,1), (194618700,9881080311499,0), (194850180,2583559906324,0), (195620519,13097496300587,1), (195715019,1356663446837,1), (195809519,3627995634962,0), 
  (195917400,10790190888874,0), (196115519,974096261837,1), (196381080,509031575449,0), (196465500,5376736842874,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 10069157641028, [
  (27000,9995982038528,0), (27119,11366710551439,1), (544979,9730812187339,0), (612900,8408071464278,1), (1271639,9368875387114,1), (1312319,4954409531314,1), 
  (1323000,6483553118528,0), (1701000,5459094683528,0), (1930619,8787270563314,0), (2989019,2682307073689,1), (4279619,5604131854564,0), (5647979,2815717751089,1), 
  (5694239,3375793542364,1), (5959800,3258306343778,1), (6810300,953274865028,1), (7241519,10931893418689,0), (8267400,1674953197403,1), (8532000,957832292903,1), 
  (8977500,13762599893528,0), (9117900,13382086760528,0), (9355500,12738141458528,1), (9382500,12664965856028,1), (9817319,7441417179439,1), (9828000,11457568414778,1), 
  (9900479,11065304096089,1), (9968400,11077055281778,0), (10233000,10359934377278,1), (10627139,10703367295864,1), (10678500,9152536936028,1), (10818900,8772023803028,1), 
  (11056500,8128078501028,0), (11494019,5169314721814,0), (12344519,4016798982439,0), (14069819,1678838482564,1), (14152979,5302725399214,1), (14464800,8232321640028,1), 
  (14688119,5511699514564,0), (14879639,4940788598989,1), (15315300,5927290161278,0), (15430500,10285795937903,1), (15538619,4359183775189,1), (15730139,3788272859614,1), 
  (16281000,7980764459153,0), (16597019,12266385327439,0), (17037000,5931847589153,0), (17037119,2328560805814,0), (17482500,4724450147903,1), (17622900,4343937014903,0), 
  (17887619,1176045066439,0), (18738000,1321784631653,0), (18940619,13761285859564,1), (19132139,13190374943989,0), (19172819,8775909088189,1), (19302239,12959871796114,0), 
  (19323900,13746039099278,0), (20152739,11807356056739,1), (20412000,10797062318528,0), (20849519,6503806630564,1), (21289619,10578147150814,0), (22140119,9425631411439,1), 
  (22657979,7789733047339,1), (22969800,13206336936278,0), (23425319,3013330391314,0), (23820300,10901305457528,1), (24043619,6846191423314,1), (24235139,6275280507739,1), 
  (24670800,8596273978778,0), (25102019,741227933689,0), (25636500,10649748276653,0), (25987500,9698465444153,1), (26392500,8600831406653,0), (26838000,7393433965403,0), 
  (26910479,2027154350464,1), (27688500,5088402486653,0), (27828900,4707889353653,1), (28093500,3990768449153,1), (28487639,512701810864,0), (28657739,282198662989,0), 
  (28679400,2402857874903,1), (29338139,13372351113364,1), (29354519,8990814278689,0), (30624300,6473218669403,1), (31474800,4168187190653,1), (32013479,9124224956089,0), 
  (32325300,1863155711903,1), (32548619,9333199071439,0), (32780819,4347822300064,1), (32910239,8531785007989,1), (33175800,13570289275028,0), (33291000,3916630009778,0), 
  (33399119,8180683332064,0), (33590639,7609772416489,1), (34026300,11265257796278,0), (34141500,1611598531028,0), (34457519,2075719842439,0), (34897500,13574846702903,0), 
  (34897619,6150060362689,1), (34992000,13318732094153,0), (35748000,11269815224153,0), (36333900,9681904649903,0), (36598500,8964783745403,1), (36992639,2999709458989,1), 
  (37044000,7757386304153,1), (37184400,7376873171153,1), (37422000,6732927869153,0), (38013239,1616690571739,0), (38272500,4427896390403,1), (39129300,11447233965653,1), 
  (39150119,387481665814,0), (40518479,11611232604214,1), (40830300,6837171008153,1), (41053619,11820206719564,1), (41368979,10458716864839,1), (41680800,4532139529403,1), 
  (42095639,10096780064614,1), (42265739,9866276916739,0), (42531300,2227108050653,1), (42646500,6585613827278,1), (42962519,4562727490564,1), (43381800,13934241613778,1), 
  (43497000,4280582348528,1), (43813019,3410211751189,1), (44698500,1024268037278,0), (44770979,5848653907339,0), (44838900,643754904278,1), (45103500,13938799041653,1), 
  (45538319,1072251251314,0), (45549000,12731401600403,1), (45927000,11706943165403,0), (46348139,4334201367739,1), (46399500,10426370121653,0), (46777500,9401911686653,0), 
  (47198639,3181685628364,1), (47215019,12812313835564,1), (48065519,11659798096189,1), (48505619,1721973574564,0), (49335300,11811186304403,0), (49873979,12945724512964,1), 
  (50185800,9506154825653,1), (50409119,13154698628314,0), (50600639,12583787712739,1), (50641319,8169321856939,1), (51036300,7201123346903,0), (51151500,11559629123528,1), 
  (51451139,11431271973364,1), (51621239,11200768825489,0), (51886800,4896091868153,1), (52758119,9971559919564,1), (52852500,6949566166028,0), (53203500,5998283333528,1), 
  (53581500,4973824898528,0), (54126479,7183145816089,0), (54194400,3312738721778,1), (54459000,2595617817278,0), (55282500,363761941028,0), (55512119,6239604192064,0), 
  (55703639,5668693276489,1), (56570519,134640702439,1), (56989800,5078068037528,1), (57010619,4208981222689,0), (57840300,2773036558778,1), (57861119,3056465483314,0), 
  (58914119,1629541234564,0), (59146319,10656329505064,1), (59275739,828127171114,0), (59541300,12175138643153,0), (59764619,477025495189,0), (59956139,13918279621489,0), 
  (60391800,9870107164403,1), (60507000,216447899153,0), (61673519,7231711308064,1), (61708500,10972298629778,1), (61848900,10591785496778,1), (62113500,9874664592278,1), 
  (62208000,9618549983528,1), (62937000,7642808716028,1), (63398819,4893750808189,0), (63409500,6362235672278,1), (63549900,5981722539278,1), (64260000,4057204193528,0), 
  (64378739,7925197776739,0), (64638000,3032745758528,0), (65059139,7003185185239,0), (66345300,7747051855028,1), (67734479,2755059027964,0), (68046300,3136988897528,1), 
  (68269619,2964033143314,0), (68896800,831957418778,0), (69012000,5190463195403,0), (69311639,1240606488364,1), (69328019,10871234695564,1), (69747300,12539090981903,1), 
  (69862500,2885431716653,1), (70713000,580400237903,0), (71204400,13260769314278,0), (71903819,7380758456314,1), (71914500,11336250968528,1), (72054900,10955737835528,1), 
  (72754319,6228242716939,1), (72765000,9031219489778,1), (72837479,9852129633589,0), (72905400,8650706356778,0), (73143000,8006761054778,0), (73734239,9259689685489,0), 
  (74871119,8030480779564,1), (76239479,5242066676089,1), (76551300,8111004193778,0), (77136239,4649626727989,0), (77625119,4298525052064,0), (77816639,3727614136489,0), 
  (77986739,3497110988614,0), (78252300,3500941236278,0), (78367500,7859447012903,1), (78683519,12205726604314,0), (79102800,1195909757528,1), (79218000,5554415534153,0), 
  (79534019,11053210864939,0), (79709400,4222619568653,1), (79974000,3505498664153,1), (79974119,1115386343314,1), (80491979,13491653021089,0), (80559900,1917588089903,1), 
  (80797500,1273642787903,0), (81259319,8715250365064,0), (81270000,14005234786028,0), (81675000,12907600748528,1), (81877619,12548111397064,1), (82069139,11977200481489,0), 
  (82239239,11746697333614,0), (82260900,11319690174278,0), (82498500,10675744872278,0), (82936019,6443147907439,0), (83786519,5290632168064,0), (84205800,1377885926903,1), 
  (85511819,2952671668189,0), (85594979,6576558584839,1), (85906800,10779988011278,1), (86130119,6785532700189,1), (86321639,6214621784614,1), (86362319,1800155928814,0), 
  (86980619,5633016960814,0), (87172139,5062106045239,0), (87188519,680569210564,0), (88479000,8479513960403,1), (88479119,3602393991439,0), (88573500,8223399351653,0), 
  (88924500,7272116519153,0), (89329500,6174482481653,0), (89329619,2449878252064,0), (90153000,3942626605403,0), (90180000,3869451002903,1), (90625500,2662053561653,1), 
  (90697979,13673629190464,1), (90744239,221539939864,1), (90765900,2281540428653,1), (91233119,13882603305814,1), (91424639,13311692390239,1), (91594739,13081189242364,1), 
  (91854000,13344728689778,0), (94099979,9063566232964,1), (94411800,1741838265653,0), (94635119,9272540348314,1), (96112800,11143940350028,1), (96228000,1490281084778,0), 
  (96544019,2015061119314,1), (96963300,8838908871278,0), (97078500,13197414647903,1), (97394519,862545379939,0), (97834619,4936885900189,0), (99119819,12536749921939,1), 
  (99202979,2148471796714,1), (99929639,1786534996489,0), (100359000,4306578944153,0), (100796519,10264647464314,1), (102916800,6715853561903,0), (103372319,6774171225064,0), 
  (103767300,4410822083153,1), (103990619,10607032257064,0), (104182139,10036121341489,1), (104222819,5621655485689,0), (104617800,2105790604403,0), (105032639,8883605602114,1), 
  (105468300,13812924167528,1), (106339619,7423893548314,0), (107163000,13890657197903,0), (107190119,6271377808939,1), (107624819,1011592528189,1), (107635500,12610084154153,1), 
  (107707979,4635479444839,0), (107775900,12229571021153,1), (108013500,11585625719153,1), (108040500,11512450116653,1), (108243119,4844453560189,0), (108558479,3482963705464,1), 
  (108864000,9280594240403,0), (111960479,12885065789839,0), (112272300,9384837379403,1), (112495619,13094039905189,0), (112810979,11732550050464,1), (113122800,7079805900653,0), 
  (113346119,11941524165814,0), (113537639,11370613250239,0), (113973300,4774774421903,1), (114404519,5836560676189,0), (114939000,6828248719778,0), (115255019,4684044936814,1), 
  (115290000,5876965887278,0), (115430400,5496452754278,1), (115695119,8758385457064,1), (116140500,3571934408528,0), (116212979,7122487092964,0), (116518500,2547475973528,1), 
  (116980319,2346084436939,1), (116991000,1266902929778,1), (117063479,5969971353589,1), (117981900,12593523359903,0), (118219500,11949578057903,0), (118657019,73981979314,1), 
  (119926800,2651719112528,0), (120777300,346687633778,0), (121315979,207392656714,0), (121627800,12053821196903,1), (122212739,13627117750489,0), (122893139,12705105158989,1), 
  (123063239,12474602011114,0), (123444000,11802264016028,0), (124200000,9753347146028,0), (124294500,9497232537278,1), (124645500,8545949704778,0), (125568479,8456979001714,0), 
  (125636400,5860405093028,0), (125901000,5143284188528,1), (126418979,7304463262339,1), (126465239,7864539053614,0), (126724500,2911428312278,0), (127145639,6942526462114,0), 
  (129303119,4330298668939,0), (129820979,2694400304839,1), (130356119,2903374420189,1), (130588319,11930162690689,0), (130717739,2101960356739,1), (130983300,710639972528,0), 
  (131206619,1750858680814,0), (131398139,1179947765239,1), (131833800,12417773535653,0), (132265019,9658060233064,1), (132799500,459082791653,1), (134001000,11214933522278,0), 
  (134073479,10943986649839,0), (134141400,10834420389278,0), (134840819,6167583993814,1), (134851500,8909902043528,1), (135229500,7885443608528,0), (135256500,7812268006028,0), 
  (135459119,10000445025814,0), (135650639,9429534110239,0), (136080000,5580412129778,1), (136501139,8277018370864,1), (136517519,3895481536189,1), (137368019,2742965796814,0), 
  (138637800,7989686747528,0), (139093319,405005296939,1), (139176479,4028892213589,1), (139488300,5684655268778,1), (139711619,4237866328939,1), (139903139,3666955413364,0), 
  (139943819,13264654599439,1), (140338800,3379623790028,1), (140454000,7738129566653,1), (140562119,3085350589564,0), (141189300,1074592311278,1), (141304500,5433098087903,0), 
  (141620519,10992552141814,0), (142060500,3384181217903,0), (142060619,1054727620189,0), (142155000,3128066609153,1), (142884000,1152325341653,0), (142911119,13914376922689,0), 
  (143345819,8654591641939,0), (143356500,13883917339778,0), (143428979,12278478558589,0), (143496900,13503404206778,1), (143761500,12786283302278,0), (143964119,12487452673939,1), 
  (144155639,11916541758364,0), (144196319,7502075902564,0), (144325739,11686038610489,0), (144347400,11198372728028,0), (144585000,10554427426028,1), (144814619,11334936934564,1), 
  (146313119,9304313965189,1), (147163619,8151798225814,0), (147993300,10658670565028,0), (148448819,1739497205689,0), (149067119,5572358237689,1), (149428739,4770944174239,1), 
  (150125519,13479559789939,1), (150544800,3743576128778,0), (151011000,7150799072903,0), (151151400,6770285939903,0), (151416119,2389219528939,1), (151510500,5797050426653,0), 
  (151861500,4845767594153,1), (152239500,3821309159153,0), (152712000,2540736115403,0), (152784479,13612970467339,0), (152852400,2160222982403,0), (153090000,1516277680403,0), 
  (153117000,1443102077903,1), (153511139,13251033667114,1), (153562500,235704636653,1), (153681239,13020530519239,1), (153702900,13867356545528,1), (154361639,12098517927739,0), 
  (154378019,7716981093064,1), (155228519,6564465353689,1), (155647800,3925552298153,0), (156953819,4226504853814,1), (157348800,13327654382528,0), (157763639,7488454970239,1), 
  (157804319,3073989114439,0), (158614139,6335939230864,1), (158630519,1954402396189,0), (159049800,8717591425028,0), (159165000,13076097201653,1), (159921000,11027180331653,0), 
  (160744500,8795324455403,0), (161357400,7134238278653,1), (161595000,6490292976653,1), (161824619,2296787188939,1), (162445500,4185261497903,1), (162866639,573360533989,1), 
  (163296000,1880230019153,0), (164173619,13125813522064,0), (165003300,6594536115653,1), (165853800,4289504636903,0), (166077119,10546373533939,0), (166309319,5560996762564,0), 
  (167554800,13691606721278,1), (168871500,781633144778,0), (169371000,13440049540403,1), (169722000,12488766707903,0), (169794479,4574820721714,1), (170100000,11464308272903,0), 
  (170572500,10183735229153,1), (170977500,9086101191653,0), (171371639,3060368182114,1), (171423000,7878703750403,0), (171541739,2829865034239,0), (171801000,6854245315403,1), 
  (172222139,1907852442739,0), (173089019,10385964910564,1), (173529119,448140388939,0), (174358800,9263519933153,1), (174814319,8048004410689,0), (174897479,11671891327339,0), 
  (175209300,6958488454403,0), (175432619,11880865442689,1), (175624139,11309954527114,0), (175664819,6895488671314,0), (175794239,11079451379239,0), (176175000,9011962752278,1), 
  (176283119,10728349703314,1), (176474639,10157438787739,0), (176491019,5775901953064,1), (176910300,2348425496903,0), (177781619,8697726733939,0), (178367400,3070103829278,0), 
  (178632000,2352982924778,0), (178632119,7545210994564,1), (179482500,47951446028,0), (179685119,6118286745814,0), (179876639,5547375830239,0), (179917319,1132909974439,1), 
  (179928000,12852719046653,0), (180000479,4756796891089,0), (180046739,5316872682364,0), (180068400,12472205913653,0), (180306000,11828260611653,0), (180897239,4164356942989,0), 
  (181594019,12872972558689,0), (182863800,225370187528,0), (183714300,11932503750653,0), (184169819,9382496319439,0), (184252979,13006383236089,1), (184299239,13566459027364,1), 
  (184564800,9627472271903,0), (184788119,13215357351439,0), (184979639,12644446435864,1), (185530500,11680946569778,1), (185846519,7110393861814,0), (186265800,5017409314403,0), 
  (186381000,9375915091028,0), (186732000,8424632258528,0), (187137000,7326998221028,0), (187960500,5095142344778,0), (187987500,5021966742278,0), (188573400,3434056168028,1), 
  (188811000,2790110866028,1), (189040619,7452778654564,0), (189232139,6881867738989,1), (189283500,1509537822278,1), (189402239,6651364591114,1), (189423900,1129024689278,1), 
  (189661500,485079387278,1), (190099019,1347815164939,0), (190949519,195299425564,0), (191389619,4269639945814,1), (193069800,589322526278,1), (193293119,1690199957689,1), 
  (193484639,1119289042114,0), (193654739,888785894239,1), (193920300,12296456089403,0), (194035500,2642796824153,1), (194143619,537684218314,0), (194335139,13978938344614,0), 
  (194770800,9991424610653,0), (195642119,12519226290814,1), (196227900,10713102943028,1), (196465500,10069157641028,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 2807822222437, [
  (1059599,14456644117031,0), (2012040,25200249829987,0), (3032759,9596667220256,1), (5073840,6638680553737,0), (6332580,16382897836537,1), (7183199,21116971916156,0), 
  (8135640,13299008352862,1), (9156359,16256995019381,0), (9394380,23043225635662,1), (10925280,13762440997537,0), (12456180,4481656359412,0), (13306799,2555402639906,1), 
  (16222799,21340542638531,0), (19284599,12059758000406,0), (22346399,2778973362281,1), (24421619,8539125710231,1), (25996259,3045525122756,0), (26025300,21587762901937,0), 
  (27692280,15405425841037,1), (28469999,9439301161406,0), (29087100,3026193625687,1), (30146699,14565829818656,1), (30545219,15199453509356,1), (32148900,9686521424812,0), 
  (33208499,5285045180531,0), (33607019,5918668871231,0), (34593599,16099628960531,1), (36668819,21859781308481,1), (37222740,13517379756112,0), (38243459,16366180721006,1), 
  (38481480,23261597038912,1), (38753640,4236595117987,0), (40284540,20177707555237,0), (41815440,10896922917112,1), (45455699,18605700778781,0), (53508719,8648311411856,0), 
  (54495299,18829271501156,0), (55112400,21806134305187,0), (56570519,24589423849106,0), (56643300,12525349667062,1), (56779380,15623797244287,0), (59632319,15308639210981,0), 
  (59705100,19185677466187,1), (59841180,22284125043412,1), (62295599,5394230882156,0), (62902980,3722555767162,1), (64268759,534253985381,0), (65357399,21335343319406,0), 
  (65755919,21968967010106,0), (66742499,6928030024031,0), (67330559,16475366422631,1), (67840740,4454966521237,0), (69099480,14199183804037,0), (70630380,4918399165912,1), 
  (73964340,17775622119487,1), (74542799,18714886480406,1), (76753980,18239054764162,1), (77604599,9434101842281,0), (80520599,2997344765531,1), (83582399,18938457202781,0), 
  (85657619,24698609550731,0), (85866480,15842168647537,1), (86644199,9657672564656,0), (87397380,6561384009412,0), (88928280,22502496446662,1), (90323100,10123264231312,1), 
  (90459180,13221711808537,0), (91990080,3940927170412,1), (92767799,16318000363781,1), (93355859,643439687006,1), (94444499,21444529021031,0), (94843019,22078152711731,1), 
  (94915800,7502807392312,1), (95051880,10601254969537,0), (95829599,7037215725656,1), (96417659,16584552124256,1), (97506299,12163744382906,0), (97904819,12797368073606,0), 
  (98458740,20614450361737,1), (98891399,22978328162906,1), (99479459,7303767486131,1), (99989640,11333665723612,0), (100966619,3516583435481,1), (101520540,2052881085487,0), 
  (102541259,23244879923381,0), (102779280,11797098368287,1), (103051440,17993993522737,1), (104310180,2516313730162,1), (105603059,13964095285256,0), (106113240,24654321321862,0), 
  (106691699,9543287543906,1), (108902880,25117753966537,1), (112669499,19047642904406,0), (117806519,15527010614231,0), (118793099,486073628156,0), (119410200,10341635634562,1), 
  (120941100,1060850996437,1), (121077180,4159298573662,1), (122472000,17001963433687,0), (122608080,20100411010912,1), (123930119,22187338413356,1), (124138980,10819626372787,1), 
  (124916699,7146401427281,0), (125504759,16693737825881,1), (126593399,12272930084531,1), (127200780,17479954171912,1), (127978499,23087513864531,1), (128595600,5100721956562,1), 
  (131628359,23354065625006,0), (132138540,18212364925987,0), (132716999,18933257883656,0), (133397280,2734685133412,0), (133669440,8931580287862,1), (134690159,14073280986881,0), 
  (134928180,18675797570662,0), (135778799,9652473245531,0), (136459080,9395012932537,1), (137989980,114228294412,1), (139520880,16055340731662,0), (141051780,6774556093537,1), 
  (147880199,595259329781,0), (149955419,6355411677731,1), (150164280,4377669976912,0), (150941999,16536371767031,1), (153017219,22296524114981,0), (153090000,7939550198812,0), 
  (153226080,11037997776037,0), (154003799,7255587128906,1), (154591859,16802923527506,1), (154620900,23880662636062,0), (154756980,1757213137912,0), (156151800,14599877997937,1), 
  (157065599,23196699566156,0), (157682700,5319093359812,1), (157818780,8417540937037,1), (158742299,3101331148031,1), (159213600,21260205797062,0), (159349680,24358653374287,0), 
  (160715459,23463251326631,1), (165264419,10395282637856,0), (165818340,15810279490237,1), (167077080,332599697662,0), (167349240,6529494852112,0), (168880140,22470607289362,1), 
  (169900859,20842794487631,0), (170138880,6992927496787,1), (170989499,16421986746281,0), (171669780,22934039934037,1), (176967299,704445031406,1), (182104319,22405709816606,1), 
  (182313180,11256369179287,1), (183708000,24099034039312,1), (183844080,1975584541162,1), (185166119,13124925178481,1), (185238900,14818249401187,1), (185374980,17916696978412,1), 
  (186152699,23305885267781,0), (186769800,5537464763062,1), (189802559,23572437028256,1), (189967680,15296240139412,0), (191362500,2917007924062,0), (191498580,6015455501287,1), 
  (192864359,14291652390131,1), (193952999,9870844648781,0), (194351519,10504468339481,0), (194905440,16028650893487,0), (195926159,5010867752006,1), (197014799,590060010656,1), 
  (197695080,16492083538162,1), (199225980,7211298900037,0), (199498140,13408194054487,0), (200076599,16531172447906,0), (201029040,4127409416362,1), (202049759,11671195551131,0), 
  (203138399,7250387809781,0), (203818680,4590842061037,0), (205349580,20531954498287,1), (206200199,23191500247031,0), (211191419,22514895518231,1), (214253219,13234110880106,0), 
  (215239799,23415070969406,0), (217315019,3953326241981,0), (217387800,21696948603562,1), (217523880,24795396180787,0), (218918700,12416163965437,1), (220376819,19894438679231,1), 
  (220585680,6233826904537,1), (221951459,14400838091756,0), (221980500,19076491764562,0), (222116580,22174939341787,0), (223040099,9980030350406,1), (223511400,9795707126437,1), 
  (225013259,5120053453631,0), (225042300,514922488312,0), (226101899,699245712281,0), (227486999,11513829492281,1), (228075059,21061165890881,1), (228585240,13626565457737,0), 
  (231136859,11780381252756,1), (234708840,1725323980612,0), (241265099,7583144233781,1), (243340319,13343296581731,1), (244326899,23524256671031,1), (246402119,4062511943606,1), 
  (247388699,14243472032906,0), (249463919,20003624380856,1), (249536700,3353750730562,0), (249672780,6452198307787,1), (251038559,14510023793381,0), (251067600,19294863167812,1), 
  (253512299,20903799832031,1), (254265480,3831741468787,1), (255660300,16674406328812,1), (257191200,7393621690687,0), (258250799,16749543851156,1), (258649319,17383167541856,1), 
  (259635899,2342230555781,1), (261711119,8102382903731,1), (261992880,5027584867537,1), (262265040,11224480021987,0), (263523780,20968697304787,1), (263795940,1943695383862,1), 
  (264374399,23409871650281,0), (265326840,17884807821112,1), (266347559,18549894753506,0), (266585580,2407128028537,1), (266857740,8604023182987,0), (267436199,14129087012156,0), 
  (269647380,9067455827662,0), (275489219,4171697645231,1), (276475799,14352657734531,1), (278551019,20112810082481,1), (278759880,6670569711037,0), (279537599,5071873096406,0), 
  (280290780,22611682148287,0), (281612819,10832025444356,0), (281685600,10232449932937,1), (283216500,951665294812,0), (284747400,16892777732062,0), (284883480,19991225309287,0), 
  (285661199,11732200895531,0), (286249259,21279537294131,1), (288722999,2451416257406,0), (289311059,11998752656006,1), (290798219,8211568605356,0), (292883040,2162066787112,1), 
  (293461499,23519057351906,1), (294141780,11906284069912,1), (294413940,18103179224362,0), (295944840,8822394586237,0), (298496459,9378295817006,1), (299006640,15482722385362,0), 
  (300265380,5042592787,1), (302646899,20898600512906,0), (307638119,20221995784106,0), (310699919,10941211145981,0), (310908780,13549268913412,0), (312439680,4268484275287,0), 
  (313761719,1660426507856,1), (313834500,17111149135312,1), (313970580,20209596712537,0), (315365400,7830364497187,0), (316896300,23771476934437,1), (317032380,1648027436287,0), 
  (319958100,5209907658187,0), (320094180,8308355235412,1), (320871899,18501714396281,1), (322548599,23628243053531,1), (322947119,24261866744231,0), (323933699,9220929758156,1), 
  (325031940,9040765989487,0), (326008919,14981082106106,0), (326290680,18784983272287,1), (327583559,9487481518631,1), (329352480,223413996037,1), (330645359,206696880506,1), 
  (331155540,22361421587737,1), (334795799,11727001576406,0), (337711799,5290244499656,0), (343057680,20427968115787,0), (343835399,11950572298781,1), (344452500,8048735900437,1), 
  (344588580,11147183477662,0), (345910619,17710724646731,0), (345983400,23989848337687,1), (346119480,1866398839537,1), (346897199,2669787660656,1), (348972419,8429940008606,0), 
  (349958999,18610900097906,1), (350547059,2936339421131,1), (352034219,24371052445856,0), (352107000,12088606860562,1), (353608859,18877451858381,1), (353637900,2807822222437,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 7439884076857, [
  (7082759,16984922804966,1), (8919839,6372072607016,1), (10144559,7704138166841,1), (10410120,4863101518507,1), (11941020,20804213955757,1), (13206359,23645250604091,1), 
  (13471920,11523429317632,0), (18064620,8902972478632,0), (19329959,5083681327841,0), (19595520,24844084915882,0), (22697939,2441387348516,0), (22963500,19559496957232,1), 
  (24494400,10278712319107,0), (25759739,18382499785766,0), (26025300,997927680982,1), (27556200,16939040118232,1), (29087100,7658255480107,1), (31883339,25042827584891,1), 
  (36169859,17094108506591,0), (38006939,6481258308641,1), (42293459,23754436305716,1), (42559020,11741800720882,0), (44089920,2461016082757,0), (45355259,14473651667591,0), 
  (45620820,18402128520007,0), (50213520,15781671681007,1), (51478859,21133979466716,0), (55112400,1216299084232,1), (56643300,17157411521482,0), (57908639,9210900849266,0), 
  (58174200,7876626883357,0), (59705100,23817739320607,1), (62766900,5256170044357,1), (64032239,15871228648391,1), (68318759,7922509570091,0), (71380559,23863622007341,1), 
  (74442359,14582837369216,0), (76238820,9339715285132,0), (77769720,58930647007,0), (80565959,21243165168341,0), (80831520,6719258446132,1), (82362420,22660370883382,0), 
  (83627759,11962380530216,0), (83893320,13379586245257,0), (86689559,2681595892091,0), (86995739,9320086550891,0), (87261300,8094998286607,1), (93119339,15980414350016,0), 
  (94915800,12134869246732,0), (96181139,6699629711891,0), (99242939,22640742149141,1), (103529459,14692023070841,1), (105366539,4079172872891,0), (106591259,5411238432716,1), 
  (108387720,16218414487507,0), (109918620,6937629849382,1), (111449520,22878742286632,0), (114511320,4317173010382,1), (118838459,18731894030966,1), (119144639,148487614391,0), 
  (120941100,5692912850857,0), (124002900,12353240649982,1), (125268239,6808815413516,1), (125533800,3072456011857,0), (127064700,19013568449107,0), (132616559,14801208772466,0), 
  (134453639,4188358574516,1), (135678359,5520424134341,0), (140536620,23097113689882,0), (141801959,12180751933466,0), (143598420,4535544413632,1), (145129320,20476656850882,0), 
  (146660220,11195872212757,0), (147925559,18841079732591,0), (148191120,1915087574632,1), (150987359,9560295094466,0), (153090000,12571612053232,0), (154355339,6918001115141,1), 
  (154620900,3290827415107,1), (166602539,20238656713391,1), (170889059,12289937635091,0), (171154620,14034700455007,1), (173950859,3009152996966,1), (178809120,18074571415132,1), 
  (180074459,9669480796091,1), (183136259,388696157966,0), (183442439,7027186816766,0), (186504239,22968299254016,1), (189831600,16829854416607,0), (192627839,4406729977766,0), 
  (192893400,23490182215732,0), (195689639,20347842415016,1), (196914359,21679907974841,1), (198751439,11067057776891,0), (203037959,3118338698591,0), (206365320,2351830381132,1), 
  (207896220,18292942818382,1), (209161559,9778666497716,1), (210958020,24953270617507,0), (212223359,497881859591,1), (212488920,15672485979382,0), (215285159,16438994296841,1), 
  (215856900,10387898020732,1), (220449600,7767441181732,1), (221714939,4515915679391,1), (227838539,11176243478516,1), (232125059,3227524400216,0), (235186859,19168636837466,0), 
  (236983320,18511314221632,1), (238248659,9887852199341,1), (238514220,9230529583507,1), (240045120,25171642020757,1), (241576020,15890857382632,0), (243106920,6610072744507,1), 
  (244372259,16548179998466,0), (244637820,22551185181757,0), (247434059,7267395360341,1), (248005800,17266597223107,0), (261212159,3336710101841,0), (264273959,19277822539091,1), 
  (267335759,9997037900966,1), (267601320,9448900986757,0), (270663120,16109228785882,0), (272194020,6828444147757,0), (275255820,13488771946882,0), (276521159,7376581061966,1), 
  (279889139,4734287082641,1), (284747400,21524839586482,1), (286012739,11394614881766,1), (296422859,10106223602591,0), (299750220,16327600189132,1), (301281120,7046815551007,0), 
  (302546459,16766551401716,1), (302812020,22987927988257,1), (304342920,13707143350132,1), (305608259,7485766763591,1), (307404720,20367471149257,1), (308670059,23426879200841,0), 
  (308935620,11086686511132,1), (313834500,21743210989732,1), (315099839,11503800583391,1), (319958100,9841969512607,1), (321223439,18164128382516,0), (327347039,24824456181641,1), 
  (328571759,934624666091,0), (331633559,16875737103341,1), (333430020,13925514753382,0), (334695359,7594952465216,0), (334960920,4644730115257,0), (336491820,20585842552507,1), 
  (337757159,23536064902466,1), (338022720,11305057914382,0), (340818959,14255280264341,1), (347514300,19341125553982,0), (349045200,10060340915857,1), (352107000,16720668714982,0), 
  (353372339,8992529446016,0), (353637900,7439884076857,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 22694316660247, [
  (1530900,13413532022122,1), (2823779,11005405406111,0), (12009179,8384948567111,1), (25787279,4454263308611,1), (27556200,6971575626247,1), (29087100,22912688063497,1), 
  (32148900,4351118787247,1), (34972679,1833806469611,0), (36741600,1730661948247,1), (44158079,24435246705986,1), (57936179,20504561447486,0), (59705100,13850274828622,0), 
  (61236000,4569490190497,1), (62766900,20510602627747,1), (64297800,11229817989622,1), (68890500,8609361150622,0), (76306979,15263647769486,0), (90085079,11332962510986,1), 
  (91854000,20728974030997,0), (93384900,11448189392872,1), (96446700,18108517191997,0), (101039400,15488060352997,0), (102332279,24653618109236,0), (105394079,15372833471111,1), 
  (122233979,2161363574486,0), (124002900,2385776157997,0), (125295779,18102476011736,0), (128595600,24987216394372,1), (131419379,24762803810861,1), (131657400,6425647118122,1), 
  (134481179,15482019172736,0), (157444679,8930877075236,0), (157682700,25205587797622,1), (160506479,24871989512486,0), (160744500,6644018521372,1), (163568279,15591204874361,1), 
  (163806300,13304346320497,0), (165337200,4023561682372,1), (166630079,6310420236236,1), (188300700,16143174562747,0), (189593579,24981175214111,1), (189831600,6862389924622,1), 
  (191362500,22803502361872,1), (192655379,15700390575986,0), (195717179,6419605937861,1), (201840779,13079933736986,0), (221742479,15809576277611,1), (223511400,4460304488872,0), 
  (225042300,20401416926122,0), (226573200,11120632287997,1), (233989679,3908334800486,0), (237051479,19849447237736,1), (250829579,15918761979236,0), (255660300,11339003691247,1), 
  (256953179,22579089778361,1), (258722100,17999331490372,0), (260014979,13298305140236,1), (260253000,8718546852247,1), (282978479,6747163042736,0), (286040279,22688275479986,1), 
  (287809200,18217702893622,1), (290871000,24878030692747,0), (292163879,4126706203736,0), (293932800,6316461416497,0), (298287479,10787034002861,0), (301349279,1506249364736,0), 
  (318427200,9155289658747,1), (321250979,4235891905361,0), (321489000,15815617457872,1), (324312779,20177004342611,0), (324550800,22475945256997,1), (327374579,10896219704486,0), 
  (349045200,92876423872,0), (350338079,4345077606986,0), (353399879,20286190044236,1), (353637900,22694316660247,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 39045354527558, [
  (218700,18175287559808,1), (3960900,16040100505808,0), (4811519,7904728971829,1), (5321819,11580647593204,0), (5783400,24281021318933,1), (6996780,14671870792958,1), 
  (7654500,23213427791933,0), (8092019,19525207216204,1), (8262119,34762678465204,1), (8527680,36727382521208,1), (12466019,21007013166829,1), (14651280,40876439182958,0), 
  (15916619,5828467534579,1), (18298019,8970589392454,1), (20120519,34109297361829,0), (20630819,37785215983204,1), (22305780,25044512447333,1), (22399740,32269948465133,1), 
  (22672019,10452395343079,0), (23571119,18930751729579,1), (25952519,22072873587454,0), (26924400,10580815424558,0), (27775019,5175086431204,1), (29960280,9212585711708,0), 
  (30618000,17754142710683,0), (30836700,38920570868558,1), (31225619,32033035924579,0), (33607019,35175157782454,0), (34578900,36785383814558,1), (35429519,18277370626204,1), 
  (37708740,606094993883,1), (37981019,36656963733079,1), (38272500,1922215975058,1), (38491200,23088644132933,1), (38710019,29897848870579,0), (38880119,3098824993954,0), 
  (45363240,26810663383883,0), (45635519,7722752802454,1), (46364519,963637939954,1), (46534619,16201109188954,0), (49887900,5121530343308,1), (50738519,2445443890579,0), 
  (53017740,10978736648258,0), (53581500,12294857629433,0), (53800200,33461285787308,1), (54189119,29303393383954,1), (54454680,25808812358708,1), (56570519,32445515241829,1), 
  (58903319,19223646706954,0), (59364900,39567019546433,1), (61454700,17629359051683,0), (61673519,27168206329954,1), (61843619,369182453329,1), (62109180,9976885623083,0), 
  (64225019,3511304311204,0), (65196900,15494171997683,0), (66047519,28650012280579,1), (68232780,14125942284833,1), (68326740,21351378302633,1), (68890500,22667499283808,0), 
  (69328019,40270490524954,1), (69498119,13471466648329,0), (69763680,36181454013083,0), (74673900,7903166075183,0), (75887280,40330510674833,0), (76253519,18095394456829,1), 
  (76545000,6835572548183,1), (76763700,28002000706058,0), (76982519,11336279594329,0), (77152619,26573750843329,0), (77418180,20349527277458,0), (79534019,29715872701204,0), 
  (80505900,25866813652058,0), (81356519,12818085544954,1), (83541780,24498583939208,0), (83908019,31197678651829,1), (84199500,33040140938183,0), (84418200,12170073970433,0), 
  (84807119,39676035038329,1), (85072680,4517600541833,0), (87188519,781661770579,1), (88160400,10034886916433,0), (89011019,25920369739954,0), (89521319,29596288361329,0), 
  (89982900,18275807729558,1), (91196280,8666657203583,0), (91562519,2263467721204,1), (91854000,17208214202558,1), (92072700,38374642360433,0), (92291519,37540847984329,0), 
  (92461619,10741824107704,0), (95814900,36239455306433,0), (97637400,2443880993933,1), (98850780,34871225593583,0), (98944740,60166485758,0), (99508500,1376287466933,1), 
  (99946019,8606637053704,0), (100116119,23844108302704,0), (100381680,14890242196208,0), (102497519,26986230160579,1), (103469400,20407528570808,1), (104830319,13764361625704,0), 
  (106505280,19039298857958,1), (106871519,28468036111204,0), (107770619,36946392497704,1), (111123900,4575601835183,1), (111974519,23190727199329,1), (112484819,26866645820704,1), 
  (114526019,41570320306204,1), (115425119,8012181567079,1), (119629019,36293011394329,0), (120139319,39968930015704,1), (120600900,39021091038308,0), (121814280,29411940512333,0), 
  (122690700,17083430543558,1), (122909519,5876994513079,0), (123079619,21114465762079,1), (127283519,7358800463704,1), (128255400,23189164302683,1), (129468780,13580013776708,1), 
  (129835019,25738393570579,0), (130345200,1251503807933,1), (130734119,34216749957079,0), (134938019,20461084658704,0), (135448319,24137003280079,1), (135909900,7357237567058,0), 
  (137123280,39784582166708,0), (137217240,4973523058883,0), (137489519,38840677765579,0), (137781000,6289644040058,0), (138388619,5282539026454,1), (138654180,19803598769333,0), 
  (140770019,8424660884329,1), (143564400,33561805957058,0), (145435500,32494212430058,0), (145654200,11624145462308,0), (145873019,3147351972454,0), (148424519,21526945079329,0), 
  (152432280,8120728695458,1), (152526240,15346164713258,1), (153527519,16249636167454,0), (156079019,34629229274329,0), (157050900,35693526798308,1), (158411819,21407360739454,1), 
  (158873400,1897952485808,0), (160086780,34325297085458,0), (160180740,41550733103258,1), (161182019,29351920362454,1), (161617680,14344313688083,0), (163733519,5695018343704,0), 
  (165556019,30833726313079,0), (166527900,28102520875808,0), (167741280,18493370349833,0), (167835240,25718806367633,1), (168107519,7176824294329,0), (169006619,15655180680829,0), 
  (169272180,40548882078083,0), (171388019,18797302538704,1), (173210519,1899515382454,0), (175395780,2661443614208,0), (175489740,9886879632008,1), (176053500,11203000613183,0), 
  (176272200,32369428771058,0), (176491019,13519993626829,0), (176661119,28757464875829,0), (179042519,31899586733704,0), (181836900,38475162530183,0), (183050280,28866012004208,0), 
  (184315619,41859749070829,1), (189491400,22643235794558,0), (190704780,13034085268583,0), (190798740,20259521286383,0), (191071019,4447181753704,1), (191362500,21575642267558,0), 
  (191581200,705575299808,0), (191970119,12925538140204,0), (192235680,35089596996833,0), (194351519,16067659998079,1), (198359280,39238653658583,0), (198725519,17549465948704,0), 
  (199454519,10790351086204,0), (199624619,26027822335204,1), (199890180,19257670261208,1), (202006019,29169944193079,1), (206107740,30632162940758,1), (206671500,31948283921933,1), 
  (209660519,235733262454,1), (211993319,29050359853204,1), (212454900,17183950713308,1), (214326000,16116357186308,0), (214544700,37282785344183,1), (214763519,36994919476204,1), 
  (214933619,10195895599579,0), (215199180,29630311915583,0), (218286900,35147598290183,1), (219137519,38476725426829,0), (220109400,1352023977683,1), (221416740,41004804595133,0), 
  (221980500,284430450683,1), (222199200,21450858608558,1), (222418019,8060708545579,1), (222588119,23298179794579,1), (222853680,13798385179958,0), (226792019,9542514496204,1), 
  (227302319,13218433117579,0), (229071240,25172877859508,0), (230072519,21162992740579,1), (230242619,36400463989579,1), (232624019,39542585847454,0), (234956819,26320717312579,1), 
  (236631780,2115515106083,0), (236998019,41024391798079,1), (237727019,34265276935579,0), (237897119,7466253058954,1), (240278519,10608374916829,0), (241250400,29688313208933,0), 
  (242101019,35747082886204,1), (242611319,39423001507579,0), (243072900,37929234022058,1), (244286280,28320083496083,0), (244380240,35545519513883,1), (244652519,12090180867454,1), 
  (244944000,36861640495058,1), (245162700,15991573527308,0), (245551619,20568537253954,0), (247933019,23710659111829,0), (248904900,13856386473308,0), (250727400,22097307286433,1), 
  (252034740,19713592778258,0), (252598500,21029713759433,1), (253471680,34543668488708,1), (258381900,6265380550808,0), (259595280,38692725150458,1), (259689240,3881666042633,0), 
  (259961519,38294749257454,1), (260253000,5197787023808,0), (260690519,31535634394954,1), (260860619,4736610518329,0), (263242019,7878732376204,1), (264213900,24229028127683,0), 
  (265574819,36693358966954,0), (266036400,32469948940808,0), (267249780,22860798414833,1), (267616019,9360538326829,0), (268345019,2601423464329,1), (273229319,7759148036329,1), 
  (274998240,14254307697008,0), (275270519,22462822521829,0), (275562000,15570428678183,0), (276169619,30941178908329,0), (276435180,29084383407458,1), (278551019,34083300766204,1), 
  (279522900,34601669782058,1), (280373519,17185513609954,1), (280883819,20861432231329,0), (281345400,806095469558,0), (282652740,40458876087008,0), (283216500,41774997068183,1), 
  (283435200,20904930100433,1), (283824119,2006967977704,0), (288028019,30287797804954,1), (290213280,17401513333583,0), (290307240,24626949351383,0), (290579519,6630895786204,0), 
  (290871000,25943070332558,1), (291089700,5073003364808,1), (291308519,41908276049329,0), (291478619,15109252172704,1), (297867780,1569586597958,0), (297961740,8795022615758,1), 
  (298525500,10111143596933,0), (298744200,31277571754808,1), (298963019,12974065118704,0), (299133119,28211536367704,1), (299398680,23625098326208,0), (303337019,14455871069329,1), 
  (303847319,18131789690704,1), (304308900,37383305513933,0), (305522280,27774154987958,1), (306180000,36315711986933,1), (306398700,15445645019183,0), (306787619,41313820562704,0), 
  (309169019,2419447294954,1), (310140900,13310457965183,1), (313176780,11942228252333,0), (313270740,19167664270133,0), (313543019,3901253245579,1), (313834500,20483785251308,0), 
  (314272019,39178633508704,0), (316823519,15521731489954,1), (319156319,2299862955079,0), (319617900,5719452042683,0), (320831280,38146796642333,0), (321707700,25818286673558,0), 
  (321926519,10244422578079,1), (322096619,25481893827079,0), (322362180,18165813244958,0), (326300519,11726228528704,0), (327272400,31924020432683,1), (328485780,22314869906708,0), 
  (328852019,30105821635579,1), (333104400,7851172883933,0), (334465319,28504431345079,0), (334926900,16092093697058,1), (336140280,6482943171083,0), (337235519,36448990968079,0), 
  (337405619,9649967091454,1), (341609519,37930796918704,0), (343794780,32687511561083,1), (343888740,39912947578883,0), (344671200,20359001592308,0), (344890019,7514780037454,1), 
  (345060119,22752251286454,0), (345325680,12706528163708,1), (349264019,8996585988079,0), (351449280,16855584825458,0), (352107000,25397141824433,0), (352544519,20617064232454,0), 
  (352714619,35854535481454,1), (355096019,38996657339329,0), (356067900,2391887802683,0), (357428819,25774788804454,1), (357890400,10632808615808,1), (359470019,40478463289954,1), 
  (359980200,30731643246683,1), (360199019,33719348427454,1), (360369119,6920324550829,0), (362750519,10062446408704,0), (363722400,28596456192683,1), (365083319,38877072999454,1), 
  (366758280,27228226479833,1), (366852240,34453662497633,1), (367416000,35769783478808,0), (368023619,20022608745829,0), (370405019,23164730603704,1), (372227519,6266943447454,0), 
  (375070500,19937856743183,1), (375678119,33124892940829,1), (375943680,33451811472458,0), (378059519,36267014798704,1), (379031400,38969097847058,0), (380392319,23045146263829,1), 
  (380853900,5173523534558,0), (382161240,2789809026383,0), (383162519,30989705886829,1), (383332619,4190682010204,0), (385714019,7332803868079,0), (388508400,31378091924558,1), 
  (389815740,28994377416383,0), (390379500,30310498397558,0), (390817019,2055494956204,0), (390987119,17292966205204,0), (391252680,1787958001208,1), (395191019,3537300906829,0), 
  (397376280,5937014662958,1), (397742519,21916894013704,1), (398034000,14478571661933,1), (398252700,35644999819808,1), (398641619,30395250400204,1), (401023019,33537372258079,0), 
  (401994900,33509812765808,0), (403355819,20315503723204,1), (403817400,41750733578933,1), (405030780,32141583052958,1), (406126019,28260063346204,0), (411471900,25918806843308,1), 
  (412685280,16309656317333,0), (412779240,23535092335133,0), (413051519,6084967278079,1), (416332019,17705445522454,0), (417303900,1845959294558,0), (419126400,10086880107683,0), 
  (420339780,477729581708,1), (420997500,9019286580683,1), (421435019,12428136610579,0), (421605119,27665607859579,0), (421870680,22533241309958,1), (423986519,30807729717454,1), 
  (424958400,28050527684558,1), (425809019,13909942561204,1), (428088240,33907733989508,0), (428652000,35223854970683,1), (428870700,14353788002933,0), (429259619,40767892054579,1), 
  (433973819,30688145377579,1), (434435400,20459521762058,0), (435648780,10850371236083,1), (436015019,3355324737454,0), (436306500,19391928235058,1), (441118019,40114510951204,0), 
  (442089900,4627595026433,0), (443303280,37054939626083,1), (443397240,2243880518258,0), (444179700,24726429657308,0), (444568619,24935965318954,1), (444834180,17073956228708,0), 
  (446950019,28078087176829,0), (449282819,14856218641954,0), (451324019,29559893127454,0), (452223119,38038249513954,1), (454604519,41180371371829,1), (456427019,24282584215579,1), 
  (456937319,27958502836954,1), (458978519,625682196829,1), (459270000,13932643153808,1), (459877619,9104038583329,1), (460143180,27446597883083,0), (462259019,12246160441204,0), 
  (463230900,32963884257683,1), (464081519,37384868410579,1), (464591819,41060787031954,0), (466360740,38821090562633,0), (466633019,13727966391829,1), (466924500,40137211543808,0), 
  (467143200,19267144576058,1), (467532119,22206322778329,0), (467797680,11614671147458,1), (469913519,25348444636204,1), (472246319,12126576101329,1), (472707900,25372878335183,0), 
  (473921280,15763727809208,0), (474015240,22989163827008,1), (474287519,26830250586829,0), (474579000,24305284808183,1), (475016519,20071135724329,1), (475186619,35308606973329,1), 
  (477568019,38450728831204,0), (478539900,1300030786433,0), (481669740,7157237091383,0), (482452200,29639786230433,1), (482841119,6374396042704,1), (486194400,27504599176433,0), 
  (487045019,34655225869954,1), (487555319,38331144491329,1), (488016900,35745519989558,1), (490106700,13807859494808,0), (490495619,19476680237704,1), (495209819,9396933560704,0), 
  (495671400,19913593253933,1), (496884780,10304442727958,0), (497761200,40012427884808,1), (497980019,17341493183704,0), (498150119,32578964432704,0), (498415680,32359954456208,1), 
  (502864319,22499217755704,1), (504539280,36509011117958,0), (504633240,1697952010133,1), (505634519,30443777378704,1), (505804619,3644753502079,0), (510980400,30286234908308,0), 
  (512287740,27902520400133,0), (512560019,8268681310579,0), (513070200,8348574413558,1), (515840519,19889159554954,1), (518173319,6667291020079,1), (519848280,4845157646708,0), 
  (519942240,12070593664508,0), (520724700,34553142803558,1), (521379180,26900669374958,0), (525827819,19769575215079,0), (526289400,40658876562683,0), (528160500,39591283035683,1), 
  (528598019,27714134838079,1), (528768119,915110961454,1), (532121400,16586029013933,0), (535157280,15217799301083,0), (535251240,22443235318883,1), (535523519,5539038769954,1), 
  (536422619,14017395156454,0), (539775900,754102278308,0), (541136819,3937648479454,0), (541598400,8995023091433,0), (543178019,18641322964954,1), (543907019,11882208102454,1), 
  (548281019,13364014053079,1), (550466280,25590440955458,1), (551731619,40221963546454,0), (556445819,30142216869454,1), (558120780,9758514219833,1), (558997200,39466499376683,1), 
  (559216019,38086776492454,0), (559386119,11287752615829,0), (564561900,3535738010183,0), (565775280,35963082609833,0), (566141519,15911680424329,0), (566433000,2468144483183,1), 
  (566651700,23634572641058,0), (567040619,24390036810829,1), (567306180,15982099212458,1), (569422019,27532158668704,0), (570393900,21499385587058,1), (571754819,14310290133829,0), 
  (572216400,29740306400183,1), (573429780,20131155874208,1), (574087500,28672712873183,1), (574525019,22254849756829,0), (574695119,37492321005829,0), (574960680,150172476833,1), 
  (577076519,40634442863704,0), (578048400,5667458851433,1), (579409319,27412574328829,0), (581450519,79753688704,0), (581742000,12840786137558,0), (582179519,35357133951829,1), 
  (582349619,8558110075204,0), (582615180,26354740866833,1), (584731019,11700231933079,0), (585702900,31872027241433,1), (587063819,40514858523829,1), (588832740,37729233546383,1), 
  (589396500,39045354527558,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 17778295416016, [
  (5540519,24906455114108,1), (10000919,46161479077358,1), (10206000,2310321019141,1), (11287080,25388362546066,1), (12976200,14603111221141,0), (15103919,28551785148608,1), 
  (15309000,22061734479766,1), (15924719,28336983648233,1), (16151400,29336026321891,1), (18581519,34874705280983,1), (21493080,9920388149191,1), (25952519,9438480717233,1), 
  (26357400,13868051925016,0), (30326519,33609315434108,0), (31055519,46799588106608,1), (34133400,38730129453766,1), (35515919,13083810751733,0), (38993519,19406730884108,1), 
  (40884480,40999118245066,0), (48311640,8935222346416,0), (50171519,20097973695983,0), (51467519,31331613709733,1), (55927919,52586637672983,0), (56133000,15160638210391,0), 
  (59405519,3938756487233,1), (61030919,34976943744233,0), (67420080,22770705340441,1), (69109200,11985454015516,0), (70583519,4629999299108,0), (71150519,2673366640358,0), 
  (75686519,41991106688483,0), (76339919,37118663276108,1), (77160719,36903861775733,0), (77626080,7302730943566,1), (80060400,51580446645016,0), (81442919,19508969347358,0), 
  (85163400,16361058787516,0), (91914480,18630047578816,0), (92291519,395664915983,0), (96098519,26523132291608,0), (102120480,3162073181941,0), (102675719,3826193450108,1), 
  (105332519,10363915082858,0), (107163000,47762368862266,1), (109547640,26068978601416,0), (111974519,26708219164733,0), (112703519,39898491837233,0), (118450080,401634674191,0), 
  (120139200,44587184667391,1), (122266919,43543821871733,1), (122472000,52045807926016,1), (123087719,43329020371358,1), (123314400,4349298450016,0), (123553080,20153048134816,0), 
  (125242200,9367796809891,0), (125744519,49866742004108,1), (127369919,25934127942983,0), (131090400,29211375978766,1), (133520400,43852125371266,0), (136922519,50557984815983,1), 
  (138218519,6820823511608,0), (141296400,13743401581891,0), (147781919,10466153546108,0), (153150480,35763803833816,0), (157334519,35090010419108,1), (157901519,33133377760358,0), 
  (158630519,46323650432858,1), (163296000,45144711656641,0), (163911719,12393071577608,1), (166066200,2466700540516,0), (166568519,18930793210358,0), (169014719,49754178966983,1), 
  (170783640,43202734856416,0), (171169200,22218114001141,1), (173502000,29676737259766,1), (177746519,19622036022233,0), (178313519,17665403363483,1), (182120400,6842305312516,0), 
  (182849519,2012342093483,0), (183502919,52110699999233,0), (184789080,37286804389816,0), (186980519,3462818813483,1), (188605919,34501006070483,0), (192326400,46345132233766,0), 
  (197429400,11125744376266,1), (203261519,41515169014733,0), (203914919,36642725602358,1), (204180480,13394733167566,1), (209017919,19033031673608,1), (209838719,18818230173233,0), 
  (212495519,25355951805983,1), (219137519,41700255887858,0), (219429000,42527054451016,1), (222199200,54819844653016,1), (223673519,26047194617858,1), (224532000,7307666593516,1), 
  (224969519,37280834631608,0), (225613080,30385708120441,0), (227302200,19600456795516,1), (229429919,3565057276733,0), (232907519,9887977409108,1), (234532919,40926164666108,1), 
  (235819080,14917733723566,1), (240683400,18865397499391,0), (243356400,23976061567516,0), (244652519,8622587562233,0), (245381519,21812860234733,0), (248459400,43727475028141,0), 
  (249841919,43067884197983,0), (254944919,25458190269233,0), (260313480,10777075961941,0), (265064519,48125414483483,1), (265793519,6344885837858,0), (270253919,27599909801108,1), 
  (272843640,53435394842041,1), (273229200,32450773986766,1), (273731519,33922829933483,0), (275356919,9990215872358,0), (278332200,52202187447391,0), (280665000,4690009387891,0), 
  (281746080,27768050914816,1), (283435200,16982799589891,0), (286610400,31715714690641,1), (286849080,47519464375441,0), (289283400,36826378758766,1), (291486719,11917133903858,1), 
  (291952080,12300076517941,0), (294386400,1606990901266,0), (295768919,49493042793608,1), (296589719,49278241293233,1), (296816400,16247740293766,0), (299489400,21358404361891,1), 
  (304592400,41109817822516,1), (310424519,1536404419733,1), (311077919,51634762325483,0), (314555519,2986881139733,0), (319658519,40347988529108,0), (323873640,31066324175791,0), 
  (326592000,17540326579141,1), (331695000,37291740039766,1), (334465200,49584530241766,0), (336592919,18557093999858,1), (337413719,18342292499483,1), (337640400,9346644024391,0), 
  (339568200,14365142384266,0), (340070519,24880014132233,1), (342743400,29098057485016,1), (342982080,44901807169816,0), (348085080,9682419312316,0), (357004919,3089119602983,0), 
  (357270480,1258322486941,1), (357825719,2874318102608,0), (371660519,10103282547233,0), (372227519,8146649888483,0), (372956519,21336922560983,1), (377416919,42591946524233,1), 
  (380392200,7464046114891,1), (380894519,48914866656608,1), (382519919,24982252595483,1), (385109640,48200080430791,1), (385495200,27215459575516,0), (387828000,34674082834141,1), 
  (388909080,2781323042941,1), (390598200,46966873036141,1), (392072519,49606109468483,1), (393368519,5868948164108,0), (394012080,22532736503566,1), (396446400,11839650886891,0), 
  (397828919,27123972127358,1), (398876400,26480400279391,1), (403979400,46231813740016,1), (406409519,15837198330983,1), (406652400,51342477808141,0), (413051519,32181502412858,1), 
  (413780519,45371775085358,1), (417587519,16528441142858,0), (418506480,18392078741941,1), (421718519,17978917862858,0), (423609480,38143492202566,1), (425933640,41298984161416,0), 
  (426821519,369223934108,0), (431036640,6079596303916,1), (433463519,16713528015983,0), (436139640,25831009764541,1), (437999519,1060466745983,1), (438858000,12305012167891,1), 
  (441628200,24597802369891,0), (443755919,33549130722983,1), (444576719,33334329222608,1), (447233519,39872050855358,1), (450145080,19915079297941,1), (452579400,9221993681266,1), 
  (454604519,14435826291608,1), (455009400,23862743073766,1), (455248080,39666492758566,1), (458978519,38606661008483,1), (459707519,51796933680983,1), (462785400,48724820602516,1), 
  (464167919,18081156326108,0), (464433480,31242395933191,1), (467645519,24404076458483,1), (469536480,50993809393816,1), (474639480,15774421536316,0), (479390519,23138686611608,0), 
  (482066640,38681326955791,0), (484579919,2613181929233,1), (484785000,25155329359141,1), (489682919,39974289318608,1), (490503719,39759487818233,1), (492272640,23213352558916,0), 
  (492658200,2228731703641,0), (494991000,9687354962266,0), (496072080,32765396489191,0), (497761200,21980145164266,0), (500531519,20860984887233,0), (500936400,36713060265016,1), 
  (503609400,41823724333141,0), (504338519,46988452262858,1), (506278080,17297422092316,0), (508469519,48438928982858,1), (508712400,6604336475641,1), (510094919,24506314921733,1), 
  (510915719,24291513421358,1), (511142400,21245085868141,1), (513572519,30829235054108,0), (513815400,26355749936266,1), (525669480,48376152188191,1), (528881519,32970954585983,0), 
  (530506919,9038340524858,0), (530772480,13156764330691,0), (531327719,8823539024483,1), (541355519,44895837411608,0), (543302640,844281892666,0), (543688200,34830462355516,0), 
  (546021000,42289085614141,0), (546458519,27286143482858,1), (547102080,10396325822941,0), (550918919,48541167446108,1), (551739719,48326365945733,0), (551966400,14343989598766,0), 
  (554396519,54864087578483,0), (556021919,30931473517358,1), (557069400,34095403059391,0), (557308080,49899152744191,1), (561767519,29427863014733,0), (562411080,14679764886691,1), 
  (564845400,3986679270016,1), (566870519,11818169085983,1), (571330919,33073193049233,1), (576433919,15463499120483,0), (576699480,26007081521941,0), (584126640,48913986941416,0), 
  (585986519,40087355993483,0), (587282519,51320996007233,1), (591742919,17605218652358,1), (594332640,33446012544541,0), (594718200,12461391689266,0), (595220519,23928138784733,1), 
  (597666719,54751524541358,0), (602154000,39671428408516,1), (603235080,7778668617316,1), (607694519,35853021610358,0), (608099400,11726332393141,0), (608338080,27530082077941,0), 
  (612975719,1922442755108,0), (613441080,47281495538566,1), (615632519,8460164387858,0), (617257919,39498351644858,0), (618078719,39283550144483,1), (618305400,51229159314391,1), 
  (620735519,45821271777233,0), (620978400,1369022064391,1), (627377519,7194774540983,1), (627729480,3638010855691,1), (628106519,20385047213483,1), (632566919,41640071176733,1), 
  (645362640,11076941878291,0), (647789519,46697601462233,0), (648518519,4917072816608,0), (650465640,30828355338916,0), (650851200,9843734483641,1), (652892519,29087907533483,0), 
  (654265080,40380399269191,1), (655954200,29595147944266,0), (658081919,8562402851108,1), (658287000,37053771202891,1), (658902719,8347601350733,1), (659129400,44328063045016,0), 
  (659368080,5161011411691,0), (661559519,14885322983483,1), (663184919,45923510240483,1), (664232400,9108675187516,0), (664471080,24912424872316,0), (666905400,14219339255641,0), 
  (669335400,28860088648141,0), (669574080,44663838332941,0), (672737519,15576565795358,1), (678759480,36239741507566,1), (679314719,47850428271983,1), (683596919,30455535843608,0), 
  (694445519,11342231412233,0), (699111000,30152674933516,0), (701881200,42445465135516,1), (704008919,14987561446733,1), (704214000,49904088394141,0), (710398080,37762742063566,0), 
  (712087200,26977490738641,0), (713561519,39611418319733,0), (714128519,37654785660983,0), (715501080,2543354206066,1), (717935400,46821069907516,1), (718664519,22001724390983,1), 
  (720138719,16914479478233,1), (720365400,6491017981891,1), (723038400,11601682050016,1), (724420919,54490388367983,0), (727898519,5842507182233,0), (729789480,13870670841316,0), 
  (733244400,51104508971266,1), (739076519,6533749994108,0), (739729919,1661306581733,1), (743207519,7984226714108,1), (744832919,39022413971108,1), (745653719,38807612470733,0), 
  (752525640,41061015324541,0), (755244000,27535017727891,0), (755681519,19909109539733,0), (757628640,5841627467041,0), (758014200,39827807929891,1), (760055519,44079944256608,1), 
  (760347000,47286431188516,0), (761428080,15393671397316,0), (765244919,23554439574233,0), (765450000,12067043331016,0), (766065719,23339638073858,0), (768722519,29877359706608,0), 
  (770347919,5944745645483,0), (771395400,39092748633766,1), (771634080,54896498318566,1), (776498400,3873360776266,1), (779900519,30568602518483,1), (781196519,41802242532233,0), 
  (785656919,8086465177358,0), (785922480,11253013635691,0), (790759919,45447572566733,1), (791025480,31004427096316,1), (803555640,18691944658291,0), (806889719,47374490598233,0), 
  (811171919,29979598169858,0), (811992719,29764796669483,1), (813761640,3223970261416,1), (816480000,44668773982891,1), (817561080,12776014191691,0), (819250200,1990762866766,0), 
  (821291519,52646822384108,0), (822664080,32527427652316,0), (825827519,36993761114108,1), (827528400,36475091428141,1), (827767080,52278841112941,1), (830201400,41585755496266,1), 
  (835304400,6366367638766,1), (841703519,37178847987233,1), (846239519,21525786717233,0), (847158480,28386769890691,0), (851995919,54014450694233,0), (852261480,48138183351316,0), 
  (854585640,51293675310166,0), (855473519,5366569508483,1), (857304000,37767677713516,1), (859688640,16074287452666,0), (862115519,21710873590358,1), (862844519,34901146262858,1), 
  (866651519,6057812320358,1), (867218519,4101179661608,1), (867510000,22299703316641,1), (867947519,17291452334108,0), (872407919,38546476297358,1), (873228719,38331674796983,0), 
  (873694080,10158356986066,1), (878797080,29909770446691,0), (883900080,49661183907316,0), (887063519,45560639241608,1), (887630519,43604006582858,1), (888359519,1823477937233,0), 
  (892819919,23078501900483,1), (896297519,29401422032858,1), (897922919,5468807971733,0), (903291480,25769112685066,1), (905615640,28924604643916,1), (908042519,28136032185983,0), 
  (908771519,41326304858483,0), (913231919,7610527503608,0), (913437000,35150020507891,1), (914052719,7395726003233,0), (915821640,13456630247041,0), (916207200,47442810709891,1), 
  (918334919,44971634892983,1), (918540000,54901433968516,1), (919155719,44756833392608,0), (921310200,12223422852391,0), (923643000,19682046111016,1), (924724080,42760087637941,1), 
  (928454519,12668057789108,1), (929588400,46707751413766,0), (929827080,7540699780441,1), (937121519,53436274557233,1), (937364400,16599027624391,1), (938746919,29503660496108,0), 
  (939567719,29288858995733,0), (939794400,31239777016891,1), (942224519,35826580628483,1), (947570400,1131053227516,0), (948866519,52170884710358,0), (954055919,31645380027983,0), 
  (959158919,14035686099233,0), (959979719,13820884598858,1), (964467000,12780949841641,1), (966851640,46058360898916,0), (969278519,36702910313483,0), (970007519,49893182985983,1), 
  (971954640,10838973041416,0), (972340200,44825153504266,0), (974467919,16177405631108,0), (974673000,52283776762891,0), (979570919,53538513020483,1), (988394400,49200758276266,1), 
  (990419519,34425208589108,1), (990824400,8870706350641,0), (994793519,3625241987858,0), (995522519,16815514660358,0), (998600400,33732783879391,1), (1000248480,16250359210066,0), 
  (1000803719,37855737123233,1), (1005085919,20460844694858,1), (1005351480,36001772670691,1), (1012778640,3937876772041,1), (1014638519,45084701567858,1), (1015205519,43128068909108,1), 
  (1015934519,1347540263483,1), (1017881640,23689290232666,1), (1020600000,10163292636016,0), (1022984640,43440703693291,1), (1023370200,22456082838016,0), (1023872519,28925484359108,0), 
  (1025497919,4992870297983,1), (1025703000,29914706096641,0), (1026318719,4778068797608,1), (1028087640,8221315835791,1), (1030806000,49666119557266,1), (1031887080,17773359766066,1), 
  (1035050519,29616727170983,1), (1035617519,27660094512233,1), (1036346519,40850367184733,1), (1036751400,21721023541891,0), (1039424400,26831687610016,0), (1040153519,12007033242233,0), 
  (1042093080,2305385369191,0), (1046730719,44280895718858,0), (1046957400,6253049145016,0), (1049630400,11363713213141,1), (1054733400,31115126673766,1), (1056029519,12192120115358,0), 
  (1056381480,13632702004441,0), (1060565519,51509860163483,1), (1064696519,52960336883483,0), (1066321919,29027722822358,0), (1068911640,1320219566416,0), (1071630000,42765023287891,1), 
  (1074014640,21071633027041,0), (1076441519,51694947036608,0), (1079117640,40823046487666,1), (1081836000,27297048891016,0), (1082273519,47275525780358,0), (1084606200,39589839093016,0), 
  (1086733919,13559748425483,1), (1087781400,54322754193766,0), (1088020080,15155702560441,1), (1089709200,4370451235516,0), (1090211519,19882668557858,1), (1093123080,34907116021066,0), 
  (1097582519,49417245312233,0), (1097987400,38854779796891,1), (1100660400,43965443865016,1), (1101956519,18617278710983,0), (1102685519,31807551383483,1), (1107145919,53062575346733,1), 
  (1107966719,52847773846358,1), (1112248919,35452881417983,1), (1112514480,11015044798816,0), (1117617480,30766458259441,1), (1119941640,33921950218291,1), (1122368519,3149304314108,0), 
  (1123097519,16339576986608,0), (1125044640,53673363678916,1), (1127763000,40147366082266,0), (1128378719,37379799449483,0), (1130147640,18453975821416,0), (1131035519,43917521082233,1), 
  (1132660919,19984907021108,1), (1132866000,4927978224766,0), (1135250640,38205389282041,0), (1135636200,17220768426766,1), (1137969000,24679391685391,0), (1139050080,47757433212316,1), 
  (1142213519,44608763894108,0), (1144153080,12538045354816,0), (1148790719,21911825052608,1), (1149256080,32289458815441,1), (1151690400,21596373198766,1), (1153893719,4302131123858,0), 
  (1156550519,10839852756608,1), (1156793400,41347786659391,0), (1158441480,23865361990066,1), (1161896400,6128398801891,1), (1167728519,11531095568483,0), (1171859519,12981572288483,0), 
  (1173484919,44019759545483,0), (1173750480,28148801053816,0), (1176074640,31304293012666,0), (1178793000,17778295416016,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 30997961222854, [
  (194400,35093291586979,1), (437519,38391092629202,0), (1555200,63760604135854,1), (1701000,7280400480979,0), (1723680,72603375022804,1), (1895400,11375730845104,1), 
  (1895519,73599148637327,0), (2138519,66233446543577,0), (3256200,40043043393979,1), (3402000,62965108309729,1), (3424680,48885814280929,1), (3596400,67060438673854,0), 
  (3596519,22039233981077,1), (3664440,24822556587454,0), (3839519,14673531887327,1), (4105080,23518336270054,1), (5103000,39247547567854,1), (5297400,43342877931979,1), 
  (5297519,49881587895452,0), (5540519,42515885801702,0), (6658200,72010190480854,1), (6826680,1450692797179,1), (6998400,19625317190104,1), (6998519,77723941809827,1), 
  (7241519,70358239716077,1), (7484400,69564777385729,1), (7507080,55485483356929,1), (8699400,75310025018854,1), (8699519,26164027153577,0), (8767440,33072142932454,0), 
  (8942519,18798325059827,0), (10228680,33417839884054,1), (10468440,9354582190579,0), (10643519,46640678974202,0), (11761200,857508255229,0), (11907000,23779573170979,1), 
  (11929680,9700279142179,1), (12101400,27874903535104,1), (12101519,2446466411702,1), (12169440,65039290019329,0), (12344519,74483032888577,1), (12587400,77814363730729,1), 
  (13630680,65384986970929,0), (13802400,4157342793229,0), (14045519,22923118232327,0), (15309000,55746720257854,0), (15503519,58131174240452,1), (15746519,50765472146702,1), 
  (15989400,30379242246979,0), (16012080,16299948218179,1), (17010000,32029159515979,1), (17204400,36124489880104,0), (17272440,73288876364329,1), (17447519,78607826061077,1), 
  (17690400,6661681505104,1), (18565200,64791802428979,1), (18733680,73634573315929,0), (18905519,34413613498577,1), (19148519,27047911404827,1), (19414080,48267095305054,1), 
  (20606400,68091636966979,1), (20606519,62255967412952,1), (20849519,54890265319202,0), (21092400,38628828591979,0), (21967200,17356680945229,0), (22113000,40278745860979,1), 
  (22135680,26199451832179,1), (22307519,10696052756702,0), (22375440,2136194138704,0), (22550519,3330350662952,1), (22793400,14911267850104,1), (23814000,16561185119104,1), 
  (24008519,38538406671077,1), (24076440,57820901967454,1), (24251519,31172704577327,0), (24494400,70595975678854,1), (24517080,56516681650054,0), (25709400,76341223311979,1), 
  (25709519,66380760585452,0), (25952519,59015058491702,0), (26195400,46878414936979,0), (27070200,25606267290229,0), (27410519,14820845929202,0), (27653519,7455143835452,1), 
  (28771200,1888706548354,0), (28917000,24810771464104,0), (29111519,42663199843577,0), (29179440,66070488312454,0), (29354519,35297497749827,0), (30640680,66416185264054,1), 
  (30812519,70505553757952,1), (31055519,63139851664202,0), (31298400,55128001281979,1), (32319000,56777918550979,0), (32756519,11579937007952,0), (34042680,18981063780304,1), 
  (34214519,46787993016077,1), (34282440,74320074657454,1), (34457519,39422290922327,1), (34723080,73015854340054,0), (35575200,65823000722104,0), (35721000,9342797067229,1), 
  (35743680,74665771609054,0), (35915519,74630346930452,1), (36158519,67264644836702,0), (36424080,49298293598179,1), (37444680,50948210867179,0), (37616400,69122835260104,1), 
  (37616519,23070432274202,1), (37684440,26884953173704,0), (37859519,15704730180452,0), (39123000,41309944154104,1), (39145680,27230650125304,1), (39317519,50912786188577,1), 
  (39560519,43547084094827,1), (39803400,15942466143229,1), (39826080,1863172114429,1), (40824000,17592383412229,1), (41018400,21687713776354,1), (41018519,78755140102952,0), 
  (41261519,71389438009202,1), (41527080,57547879943179,1), (42379200,50355026325229,1), (42525000,73277091240979,0), (42547680,59197797212179,1), (42719400,77372421605104,1), 
  (42719519,27195225446702,0), (42962519,19829523352952,0), (43205400,47909613230104,1), (44226000,49559530499104,1), (44248680,35480236470304,0), (44420519,55037579361077,0), 
  (44488440,11416978776829,0), (44663519,47671877267327,1), (44929080,10112758459429,0), (45781200,2919904841479,1), (45927000,25841969757229,0), (46121519,3477664704827,0), 
  (46364519,75514231181702,0), (46607400,474491746354,0), (47482200,58604612670229,0), (47650680,67447383557179,1), (47822400,6219739379479,1), (47822519,31320018619202,1), 
  (47890440,43384125863704,0), (48065519,23954316525452,0), (48308400,56159199575104,0), (48331080,42079905546304,0), (49183200,34887051928354,0), (49351680,43729822815304,1), 
  (49523519,59162372533577,0), (49591440,19666565121829,0), (49766519,51796670439827,0), (50009400,32441638833229,0), (50032080,18362344804429,0), (50884200,11169491186479,0), 
  (51030000,34091556102229,1), (51224519,7602457877327,0), (51467519,236755783577,1), (51710400,8724078091354,0), (51733080,74047052633179,1), (52731000,10373995360354,1), 
  (52753680,75696969902179,1), (52925519,35444811791702,1), (52993440,51633712208704,1), (53168519,28079109697952,1), (54286200,43136638273354,0), (54432000,66058703189104,1), 
  (54454680,51979409160304,0), (54626400,70154033553229,1), (54694440,27916151466829,0), (54869519,55921463612327,1), (55135080,26611931149429,0), (56155680,28261848418429,1), 
  (56327519,11727251049827,0), (56570519,4361548956077,0), (56813400,16973664436354,0), (58028519,39569604964202,0), (58096440,59883298553704,1), (58271519,32203902870452,0), 
  (58514400,72658372265104,1), (59389200,51386224618354,1), (59729400,78403619898229,1), (59729519,67411958878577,0), (59972519,60046256784827,1), (60215400,48940811523229,1), 
  (61236000,50590728792229,1), (61258680,36511434763429,1), (61430400,54686059156354,0), (61430519,15852044222327,1), (61673519,8486342128577,0), (61916400,25223250781354,1), 
  (62937000,26873168050354,1), (62959680,12793874021554,0), (63131519,43694398136702,1), (63199440,68132884898704,1), (63617400,1505690039479,0), (65075519,64171049957327,0), 
  (66193200,35918250221479,1), (66339000,58840315137229,0), (66361680,44761021108429,1), (66601440,20697763414954,1), (66776519,12611135301077,0), (67019400,33472837126354,0), 
  (67042080,19393543097554,0), (68062680,21043460366554,0), (68234400,39218084759479,0), (68234519,47819191309202,1), (68477519,40453489215452,0), (68743080,75078250926304,1), 
  (69595200,67885397308354,0), (69935519,75661545223577,1), (70003440,52664910501829,1), (70178519,68295843129827,1), (70421400,65439984213229,1), (70444080,51360690184429,0), 
  (71464680,53010607453429,1), (71636400,71185231846354,0), (71636519,24101630567327,1), (71879519,16735928473577,0), (72122400,41722423471354,1), (72145080,27643129442554,1), 
  (72997200,20450275824604,0), (73143000,43372340740354,0), (73165680,29293046711554,1), (73337400,47467671104479,0), (73337519,51943984481702,0), (73405440,5229789018079,0), 
  (73580519,44578282387952,0), (73823400,18004862729479,1), (73846080,3925568700679,0), (74844000,19654779998479,1), (74866680,5575485969679,1), (75038519,384069825452,0), 
  (75106440,60914496846829,0), (75281519,72420636302327,0), (75524400,73689570558229,1), (76399200,52417422911479,0), (76545000,75339487827229,1), (76567680,61260193798429,0), 
  (76739519,28226423739827,0), (76982519,20860721646077,0), (77225400,49972009816354,1), (78440400,55717257449479,0), (78683519,48703075560452,1), (78926400,26254449074479,1), 
  (80141400,31999696707604,1), (80141519,4508862997952,1), (80209440,69164083191829,1), (80384519,76545429474827,0), (80650080,67859862874429,0), (81648000,4186805601604,1), 
  (81842519,32351216912327,0), (82085519,24985514818577,0), (82328400,58221596161354,1), (82351080,44142302132554,0), (83203200,36949448514604,1), (83371680,45792219401554,1), 
  (83543400,63966843794479,0), (83543519,60193570826702,0), (83611440,21728961708079,0), (83786519,52827868732952,1), (84904200,13231887772729,0), (85072680,22074658659679,1), 
  (85487519,1267954076702,1), (86751000,12436391946604,1), (86773680,77759366488429,1), (86945400,16531722310729,0), (86945519,36476010084827,1), (87013440,53696108794954,1), 
  (87188519,29110307991077,1), (87431400,66471182506354,1), (88452000,68121099775354,1), (88646519,64318363999202,1), (88714440,29978548053079,0), (88889519,56952661905452,0), 
  (90153000,44403539033479,0), (90175680,30324245004679,1), (90347519,12758449342952,1), (90415440,6260987311204,0), (90590519,5392747249202,0), (90833400,19036061022604,1), 
  (92048519,40600803257327,1), (92116440,61945695139954,1), (92291519,33235101163577,0), (92534400,74720768851354,0), (93555000,76370686120354,1), (93749519,68443157171702,1), 
  (93817440,38228134398079,1), (95278680,38573831349679,0), (95450519,16883242515452,1), (95693519,9517540421702,1), (95936400,27285647367604,0), (95959080,13206353338804,0), 
  (96811200,6013499720854,0), (96979680,14856270607804,0), (97151400,33030895000729,1), (97394519,37359894336077,0), (97637400,3568086625729,0), (98512200,61698207549604,0), 
  (98680680,70540978436554,1), (98852400,9313334258854,1), (98852519,72567950344202,1), (98920440,46477720743079,0), (99095519,65202248250452,0), (99338400,59252794454479,0), 
  (100213200,37980646807729,0), (100359000,60902711723479,1), (100381680,46823417694679,1), (100553519,21008035687952,1), (100621440,22760160001204,1), (100796519,13642333594202,0), 
  (101914200,14263086065854,1), (102082680,23105856952804,1), (102322440,78444867829954,0), (102497519,41484687508577,0), (102763080,77140647512554,0), (103783680,78790564781554,1), 
  (103955400,17562920603854,0), (103955519,76692743516702,1), (104023440,54727307088079,0), (104198519,69327041422952,0), (104464080,53423086770679,1), (105462000,69152298068479,0), 
  (105484680,55073004039679,0), (105899519,17767126766702,0), (106165080,29705526028804,0), (107185680,31355443297804,1), (107357519,52975182774827,1), (107600519,45609480681077,1), 
  (107866080,5987965286929,1), (108718200,78197380239604,0), (108886680,7637882555929,1), (109058519,1415268118577,1), (109301519,73451834595452,1), (110419200,54479819497729,0), 
  (110565000,77401884413479,1), (110759519,29257622032952,1), (111002519,21891919939202,1), (111245400,52034406402604,1), (111268080,37955112373804,0), (112120200,30762258755854,0), 
  (112266000,53684323671604,1), (112460519,57099975947327,1), (112703519,49734273853577,0), (112946400,28316845660729,0), (113821200,7044698013979,0), (113989680,15887468900929,0), 
  (114161519,5540061291077,1), (114229440,71226479778079,0), (114404519,77576627767952,1), (114647400,4599284918854,1), (115668000,6249202187854,0), (115690680,71572176729679,0), 
  (115862519,33382415205452,0), (116105519,26016713111702,0), (117369000,61933910016604,1), (117563519,61224769119827,1), (117631440,23791358294329,0), (117806519,53859067026077,1), 
  (118049400,36566432005729,1), (119070000,38216349274729,0), (119092680,24137055245929,1), (119264519,9664854463577,1), (119507519,2299152369827,1), (120625200,70978992187729,1), 
  (120771000,14498788532854,1), (120965400,18594118896979,0), (121033440,55758505381204,0), (121208519,30141506284202,0), (121474080,54454285063804,1), (122326200,47261431445854,1), 
  (122472000,70183496361604,0), (122494680,56104202332804,1), (122666519,65349562292327,1), (122909519,57983860198577,1), (123152400,44816018350729,1), (124027200,23543870703979,0), 
  (124195680,32386641590929,0), (124367400,50561265983854,0), (124367519,13789647636077,0), (124435440,8323383897454,0), (124610519,6423945542327,0), (124876080,7019163580054,1), 
  (125896680,8669080849054,0), (126068400,26843705241979,0), (126136440,64008091726204,0), (126311519,34266299456702,1), (127597680,64353788677804,1), (127769400,3126144500104,1), 
  (127769519,69474355464827,1), (128012519,62108653371077,0), (128255400,53065604695729,1), (128278080,38986310666929,1), (129276000,54715521964729,1), (129298680,40636227935929,1), 
  (129470519,17914440808577,1), (129538440,16572970242454,1), (129713519,10548738714827,0), (130831200,8075896307104,1), (130977000,30997961222854,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 63062533418002, [
  (1968419,100898549143451,0), (3207719,117629958087701,0), (3717900,37341501706627,0), (12052800,49740144713377,0), (14332259,125389421949851,0), (16101180,66571727206102,0), 
  (22963500,30306822930502,1), (26171219,101252102843951,0), (30277800,7729646183377,1), (37295759,109011566706101,1), (41261519,112108281176951,1), (41990400,24785146019752,0), 
  (43023960,88629780823702,1), (44289299,60999667420751,0), (60259259,92633711462351,1), (64953900,118138920909127,1), (65987460,55874070336202,0), (67252799,44621812177001,0), 
  (68550300,121282775873377,0), (70858919,51764983412201,1), (72098219,68496392356451,1), (73288800,4428078539002,0), (83222759,76255856218601,0), (84199500,111104242133002,0), 
  (87188519,79352570689451,1), (90216299,28243956933251,0), (92646180,41459015832352,0), (93822419,35387128168451,1), (95061719,52118537112701,1), (104757419,123671566910951,1), 
  (110152019,62974715445701,0), (115609680,8703305344852,1), (116785919,19009272924701,0), (122630760,42335043334702,1), (139749419,2631417680951,1), (140988719,19362826625201,1), 
  (141498900,93026209535377,1), (145328699,89824692649751,1), (145435500,65792175958627,0), (150684419,90915856423451,0), (152113259,27122290487351,0), (153882180,122256435034852,1), 
  (156079019,30219004958201,1), (160744500,85991530759252,0), (162712919,112363047814076,1), (163952219,2984971381451,1), (164462400,60270499047877,0), (168292199,73446837406001,0), 
  (172797300,72669142054627,0), (173647919,74538001179701,0), (175076759,10744435243601,1), (179042519,13841149714451,0), (182070299,88842021335126,0), (183866760,123132462537202,0), 
  (185676419,95985192570326,1), (192154680,109700079347977,1), (205033799,72464166091376,1), (206671500,20480109784252,1), (208639919,79607337326576,1), (214219199,40691126918501,0), 
  (215118180,76944368860477,0), (219574919,41782290692201,1), (221003759,104098210132976,1), (221980500,40679464584877,0), (225698400,14958432873502,1), (229294800,18102287837752,0), 
  (232842719,79960891027076,1), (234033300,27357075880252,0), (243967259,87720354889226,1), (244944000,7923754097377,1), (245102760,77820396362827,1), (250960799,39708455603876,1), 
  (254566919,46851626839076,1), (255806219,63583035783326,1), (256996800,120710850769627,0), (265501919,9026580204701,0), (266930759,71342499645476,0), (267567300,5545932150877,1), 
  (277530419,30473771595326,0), (283216500,121476883787377,1), (289894259,54964644401726,1), (290530800,98899707040252,1), (293860019,58061358872576,0), (295269300,108154495082752,0), 
  (300493919,14095916351576,1), (302243400,115955206876627,1), (303276960,53690356303702,0), (306073199,101289191320376,0), (306180000,88721173299877,0), (311428919,102380355094076,1), 
  (312857759,38586789157976,1), (314626680,19075946999227,0), (318232800,75398784595252,0), (319851299,116684375249501,1), (323457419,123827546484701,0), (326240460,20934645816202,1), 
  (328803300,86343351353377,0), (337590180,112429721888602,1), (339787019,25305648385076,0), (342814799,100306520005751,0), (344611260,19951974501577,0), (347660219,124181100185201,1), 
  (349203960,114288420705577,0), (356505300,62842428908377,1), (357355919,69624644606576,0), (358784759,5831078670476,1), (364512960,8378290129327,0), (365778299,83928664762001,0), 
  (374963699,52155625589126,0), (380319419,53246789362826,0), (381748259,115562708803601,0), (386442900,37887430214752,1), (388741799,67550809518251,1), (390039300,41031285179002,1), 
  (393587219,91425389697701,0), (397927199,35777770345376,1), (404711759,99184853559851,0), (405688500,30852751438627,0), (411705299,51172954274501,0), (414135180,87317010514852,1), 
  (415311419,58316125509701,1), (416550719,75047534453951,1), (417741300,17530362734002,0), (424715400,25331074527877,0), (425748960,89175709331827,1), (427675259,82806998316101,0), 
  (428311800,28474929492127,0), (428810760,67993683216577,1), (431641019,85903712786951,0), (434668799,34795099030751,0), (437098680,54561300027352,1), (438274919,41938270265951,1), 
  (439514219,58669679210201,1), (447678900,118684849417252,0), (448712460,56419998844327,1), (454604519,69525857543201,1), (462477719,42291823966451,1), (462987900,12774718841002,1), 
  (466584300,15918573805252,1), (466924500,111650170641127,0), (467083260,55437327529702,0), (475371180,42004944340477,0), (480595799,2039388543251,0), (484201919,9182559778451,0), 
  (485951400,106128493730377,0), (486984960,43863643157452,0), (489547800,109272348694627,0), (489781199,96375834747251,0), (490046760,22681617042202,1), (494286300,118527136737127,0), 
  (495136919,97466998520951,1), (496565759,33673432584851,0), (503559299,111771018676376,0), (505355760,42880971842827,1), (507165419,118914189911576,1), (508404719,9536113478951,1), 
  (509948460,11107932669952,1), (512511300,76516638207127,0), (512744699,79997979503501,0), (513643680,29448588653602,1), (518100419,81089143277201,1), (519529259,17295577341101,0), 
  (523495019,20392291811951,0), (524223900,93572138043502,0), (525257460,31307287470577,1), (526522799,95393163432626,0), (528160500,66338104466752,1), (535708199,63620124259751,0), 
  (541063919,64711288033451,1), (543469500,86537459267377,0), (546458519,4014436568201,0), (548220960,124661062359952,0), (549486299,79015308188876,0), (550783800,63960282520252,0), 
  (558671699,47242269016001,0), (566433000,53781748779877,0), (566591760,123678391045327,1), (572449799,62637452945126,0), (577295219,86512033124576,1), (578485800,40459360075252,0), 
  (581635199,30864413772251,0), (586990919,31955577545951,1), (589056300,51403926833377,0), (592385519,97368211457576,0), (597843180,77490297368602,0), (600258719,70134177880826,0), 
  (604705500,41225393093002,0), (609954419,15577722302201,1), (613152180,97689652169227,1), (623222219,53756322637076,0), (623732400,35703716182252,1), (624765960,99548350986202,0), 
  (627562199,124218188661626,0), (632917919,125309352435326,0), (636115680,64933941681727,0), (639721800,121256779277752,1), (641340299,13503887213876,1), (642978000,28669037406127,1), 
  (644946419,20647058449076,0), (646695900,2948005694752,1), (650292300,6091860659002,1), (650791260,45610614383452,0), (655881419,108931497191576,0), (657310259,45137931255476,0), 
  (661276019,48234645726326,1), (665941500,122022812295502,1), (669149219,21000612149576,1), (673255800,99445635548377,1), (678844919,92553641947826,1), (684968400,116501135384752,0), 
  (686001960,54236284811827,0), (696452699,75084622930376,1), (701808419,76175786704076,0), (703237259,12382220767976,0), (704214000,109466456608627,0), (707203019,15478935238826,1), 
  (708965460,21480574324327,0), (710230799,90479806859501,1), (711528300,86889279861502,0), (713836919,97622978094701,0), (715076219,114354387038951,1), (716266800,96144067904002,0), 
  (730166519,125210565371951,0), (733194299,74101951615751,0), (739230300,63388357416502,1), (746204400,71189069210377,1), (747237960,8924218637452,0), (749800800,74332924174627,0), 
  (750299760,113851677899077,0), (753130019,108832710128201,0), (756157799,57724096372001,1), (761003219,81598676551451,0), (770201460,102277993526827,0), (772127759,89358140413601,1), 
  (772764300,41577213687127,1), (777502800,50832001729627,1), (783966719,65220821307701,1), (788413500,31398679946752,1), (788572260,101295322212202,1), (795091259,72980285169851,0), 
  (796860180,87862939022977,0), (802084799,24968385884501,1), (805690919,32111557119701,1), (807440400,25877003036002,0), (808473960,89721637839952,1), (811270199,119304832088501,0), 
  (811535760,68539611724702,1), (815775300,38275646042752,1), (816625919,120395995862201,1), (822020519,59699144396951,1), (826686000,18842324259877,0), (828654419,15733701875951,0), 
  (829893719,32465110820201,1), (831437460,56965927352452,1), (834000300,122374632889627,0), (834233699,102926976844751,1), (844984019,43321289153201,1), (846746460,77165282153077,0), 
  (848011799,118322160773876,0), (849649500,112196099149252,1), (849808260,55983256037827,1), (851617919,125465332009076,0), (858096180,42550872848602,0), (862552919,87640285374701,1), 
  (863981759,23846719438601,0), (864958500,6285968573002,0), (868676400,106674422238502,0), (869709960,44409571665577,0), (872272800,109818277202752,1), (880160699,70171266357251,0), 
  (886945259,7468864194851,1), (887922000,99639743462377,0), (890911019,10565578665701,1), (893938799,85566450286376,1), (898784219,109441030465826,0), (899974800,86317354757752,1), 
  (903124199,53793411113501,0), (911044260,10671189863452,0), (913874519,120297208798826,1), (916902299,69188595042626,1), (920508419,76331766277826,1), (926087699,37415555869751,0), 
  (930945960,125206990868077,1), (931443419,38506719643451,0), (933508800,64506211028377,0), (943471919,59953911034076,0), (945221400,81561710864752,1), (946254960,19296860291827,1), 
  (948817800,84705565829002,0), (954406919,22128864399701,1), (957604680,110791936364227,1), (961210800,41005288583377,0), (962829299,36432884555126,0), (966435419,43576055790326,0), 
  (967674719,60307464734576,1), (969218460,112650635181202,0), (977370419,5751009155951,0), (982765019,71163643067576,0), (985792799,20055029311376,1), (989398919,27198200546576,0), 
  (992181960,79894924693702,0), (994978199,114391475515376,1), (999483300,28448932896502,1), (1007490960,100094279494327,0), (1008756299,3677174067626,1), (1010552760,78912253379077,1), 
  (1017941699,98013620271626,1), (1018840680,65479870189852,1), (1023297419,99104784045326,1), (1025703000,29214965914252,0), (1028692019,38407932580076,0), (1030454460,67338569006827,1), 
  (1036565219,11173899003326,1), (1037755800,15892577209627,1), (1040905199,81635765027876,1), (1047689759,18933362865476,0), (1051655519,22030077336326,1), (1058289419,104174120192201,0), 
  (1059528719,120905529136451,1), (1060719300,109246352099002,1), (1067693400,117047063892877,0), (1070653259,2555507621726,0), (1074619019,5652222092576,1), (1081252919,87796264948451,0), 
  (1087097760,53799542005327,0), (1091690460,22026502832452,0), (1094253300,87435208369627,1), (1095385680,40367158816102,0), (1097582519,115383852225701,0), (1105455719,88149818648951,0), 
  (1105965900,104490708206002,0), (1109562300,107634563170252,0), (1109902500,77256674629252,0), (1110061260,21043831517827,0), (1115151419,33593363070326,1), (1116580259,95909282511101,1), 
  (1120546019,99005996981951,0), (1123573799,47897383225751,0), (1125211500,97456029429877,1), (1127179919,55040554460951,1), (1128419219,71771963405201,0), (1129962960,9470147145577,1), 
  (1139543759,79531427267351,0), (1141312680,100965223217977,0), (1143509519,82628141738201,1), (1146537299,31519527982001,0), (1150143419,38662699217201,1), (1160227800,51377930237752,1), 
  (1168235460,123023276835577,1), (1169500799,15141672738251,0), (1170798300,62322496995877,0), (1171138500,31944608454877,1), (1171297260,101841250720327,0), (1179585180,88408867531102,0), 
  (1189436519,49872431250701,0), (1190165400,26422931544127,0), (1191198960,90267566348077,0), (1192464299,124873302871376,0), (1193761800,29566786508377,1), (1201649699,93100263698501,0), 
  (1209411000,19388252768002,0), (1220273219,6260542430201,0), (1221463800,6065864063377,1), (1228437900,13866575857252,1), (1229471460,77711210661202,0), (1229968919,77813572228451,0), 
  (1231397759,14020006292351,0), (1232034300,17010430821502,0), (1232533260,56529184545952,0), (1235363519,17116720763201,0), (1238391299,92117592383876,1), (1240821180,43096801356727,1), 
  (1247576699,60344553211001,0), (1251401400,107220350746627,1), (1252434960,44955500173702,0), (1256130180,63296156157352,1), (1258327019,738865519451,1), (1261354799,75739737140126,0), 
  (1264960919,82882908375326,1), (1266710400,1310220170377,0), (1267743960,65154854974327,0), (1270306800,4454075134627,0), (1270540199,43966697967251,1), (1270647000,100185671970502,0), 
  (1270805760,43972828859077,1), (1279093680,30540445669852,0), (1282699800,86863283265877,1), (1285956000,120385026771127,1), (1289673900,94663995059752,1), (1290707460,32399144486827,1), 
  (1293503699,27588842723501,1), (1298008800,107062638066502,0), (1302057180,123894220559227,0), (1304254019,94092640408826,1), (1308919500,87629316283627,1), (1310887919,50127197887826,0), 
  (1316233800,65052139536502,1), (1317366180,17984089982977,0), (1327217519,77714785165076,0), (1327946400,82107639372877,1), (1328979960,19842788799952,1), (1330245299,26606171408876,0), 
  (1331542800,85251494337127,1), (1333851419,33749342644076,1), (1340329680,111337864872352,0), (1344786419,122033781386576,0), (1346215259,58240215450476,1), (1347192000,75072960596752,0), 
  (1350181019,61336929921326,0), (1350909900,49351928885377,1), (1351943460,113196563689327,1), (1354506300,52495783849627,0), (1356814919,17371487400326,1), (1369178759,41862360206726,0), 
  (1370155500,42317250109252,1), (1376172299,119959946298251,1), (1393277760,79458181887202,0), (1396108019,28581219433826,0), (1399135799,103582091054501,0), (1408321199,71809051881626,1), 
  (1408428000,29760894422377,1), (1413179460,67884497514952,1), (1415105759,9106649719226,1), (1416874680,86225153498602,1), (1419071519,12203364190076,0), (1420480800,16438505717752,1), 
  (1422099299,87204235810751,0), (1425705419,94347407045951,0), (1426944719,111078815990201,0), (1431051300,27383072475877,0), (1431391500,123114669311752,1), (1431550260,66901826200327,0), 
  (1436640419,56522360411576,1), (1438069259,118838279852351,1), (1442035019,121934994323201,0), (1443444300,109792280607127,0), (1445062799,70826380567001,1), (1449908219,94700960746451,0), 
  (1450418400,117592992401002,0), (1451451960,55328141828077,1), (1454513760,34146115712827,0), (1459603919,40144505167826,0), (1462801680,20713732523602,0), (1464998519,105557139079451,1), 
  (1469822760,54345470513452,0), (1472871719,78323105502701,1), (1477211699,22675486150376,0), (1478110680,40913087324227,1), (1482567419,23766649924076,0), (1483996259,86082569364851,0), 
  (1488690900,105036636714127,0), (1489724460,42771786141202,1), (1490989799,38070670079501,0), (1492287300,108180491678377,0), (1494595919,45213841314701,0), (1500175199,6297630906626,1), 
  (1505530919,7388794680326,0), (1506959759,69704714121101,1), (1507936500,98001957938002,1), (1510925519,72801428591951,0), (1512687960,10016075653702,0), (1513953299,21692814835751,1), 
  (1530900000,65246247450502,1), (1531058760,9033404339077,1), (1536916799,5314959592001,0), (1539346680,121710506526727,0), (1542952800,51923858745877,1), (1549926900,59724570539752,0), 
  (1551457919,100742569569701,0), (1553523300,62868425504002,1), (1562310180,88954796039227,1), (1563486419,122189760960326,0), (1573923960,90813494856202,1), (1575850259,20571148389851,0), 
  (1576486800,30112715016502,1), (1581225300,39367503059002,0), (1582843799,98668734481376,1), (1586449919,105811905716576,0), (1589232960,111012849656827,1), (1591795800,50312069817127,0), 
  (1592136000,19934181276127,1), (1604188800,6611792571502,0), (1605807299,82290879237626,0), (1609413419,89434050472826,1), (1610652719,106165459417076,0), (1614992699,50517840064751,0), 
  (1615258260,57075113054077,1), (1619497800,26811147372127,1), (1621777259,113924923279226,1), (1623546180,43642729864852,1), (1625743019,117021637750076,0), (1630567260,77274467854702,1), 
  (1635159960,45501428681827,0), (1637722800,110910134219002,1), (1637956199,34139984821001,0), (1650468960,65700783482452,0), (1651734299,49535168750126,1), (1653031800,5000003642752,1), 
  (1653530760,44518757367202,1), (1667704259,81169212791726,1), (1671670019,84265927262576,1), (1673432460,32945072994952,0), (1674697799,33157313506376,0), (1675995300,98353778532127,1), 
  (1680733800,107608566574627,0), (1691644500,88175244791752,1), (1700091180,18530018491102,0), (1701267419,23922629497826,0), (1710671400,82653567881002,1), (1711704960,20388717308077,0), 
  (1713631259,48413502304226,0), (1714267800,85797422845252,1), (1717597019,51510216775076,0), (1720624799,401603018876,0), (1723054680,111883793380477,1), (1733634900,49897857393502,0), 
  (1734668460,113742492197452,1), (1735165919,95829212996576,1), (1738363680,5973662804227,0), (1743588299,110133233152001,1), (1747194419,117276404387201,1), (1748433719,7898327954576,0), 
  (1749977460,7832361621202,0), (1752880500,42863178617377,1), (1753039260,112759820882827,1), (1761327180,99327437693602,0), (1766551799,93755377908251,0), (1768189500,63062533418002,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 67020919727239, [
  (11226600,45802498378114,0), (22317120,85985262925039,0), (22963500,109603343360989,0), (25113359,48832632491882,0), (25233239,28792954558607,0), (27002160,115891399910764,0), 
  (28844219,23333322856082,0), (31502520,103018232378539,0), (33607019,41761442941457,1), (34190100,88384922011864,0), (41261519,48858513547082,0), (45927000,26076281617864,1), 
  (48076859,70123844308757,0), (54456300,23876969627989,1), (54466020,19491170635414,1), (61600619,31685162477207,1), (67978559,88576227883382,0), (68890500,68658705251614,1), 
  (77419800,66459393261739,0), (77429520,62073594269164,0), (80117100,47440283902489,1), (86435219,82735543859207,0), (91207620,87623048449414,1), (94089719,89832614464832,0), 
  (100393020,104656017902914,1), (101744219,96929685070457,1), (103080600,90022707536239,0), (105389219,94304028912332,1), (109312859,790923776882,1), (109432739,106860731220482,0), 
  (110152019,112732148997707,1), (113043719,101401099517957,1), (117806519,119829219603332,0), (118856160,34002123692014,1), (123346800,25514755152364,1), (123356520,21128956159789,1), 
  (123857100,110534021484364,1), (124621859,14985064988132,0), (126044100,6495645793114,1), (145800119,109752939139082,1), (146310300,68097178786114,0), (146320020,63711379793539,0), 
  (149007600,49078069426864,1), (153454619,116850009744707,1), (160098120,89260833973789,1), (162980219,27596764538582,0), (164783160,119166970959514,0), (169273800,110679602419864,1), 
  (178289219,41790905749832,1), (178323239,44624881294232,1), (183708000,29351852666614,1), (185977739,51721951899857,0), (187746660,35639909216389,0), (193512359,78858700438757,1), 
  (197243219,53359390802957,0), (208821359,93052841650007,0), (210710160,78222332850139,0), (215200800,69734964310489,0), (217898100,50715854951239,0), (221068559,104408154619007,0), 
  (222345119,54614159818457,1), (228988620,90898619498164,1), (229999619,61711230424082,1), (233673660,120804756483889,1), (236377559,118602295830257,1), (237654119,68808301029707,0), 
  (240861600,93298278584989,1), (254868239,115595587350482,1), (261137520,24404527208539,1), (261638100,113809592533114,0), (262522739,122692657956107,1), (266133719,117233026253582,1), 
  (270057359,23719921118132,0), (270896519,9551660962082,0), (273788219,124330096859207,0), (279600660,79860118374514,1), (281442719,5317682087957,1), (284091300,71372749834864,1), 
  (284101020,66986950842289,1), (284601600,30282530789989,1), (285366359,37914062329382,1), (286788600,52353640475614,1), (297879120,92536405022539,1), (298890119,125584865874707,1), 
  (302564160,122442542008264,1), (305268059,56366445904007,1), (307064520,109569374476039,1), (307565100,72864954423739,1), (314199119,13669521709082,0), (325527660,38915480265139,0), 
  (330018300,30428111725489,1), (330028020,26042312732914,0), (330528600,115447378057489,1), (332715600,11409002366239,1), (339033719,64719903091082,1), (339067739,67553878635482,0), 
  (344452500,75209847349114,0), (346602359,94690627174382,0), (350333219,69191317538582,1), (353492100,31920316314364,0), (354376739,81748019846732,1), (355096019,87619437623957,1), 
  (367416000,117792270982864,0), (370405019,101813578835207,0), (371454660,124080327532639,0), (383089619,77543157159707,1), (389733120,10647128803789,0), (390379500,34265209239739,1), 
  (394418160,40553265789514,1), (397122059,15421807794632,1), (398398619,91737298370957,1), (398918520,27680098257289,1), (399419100,117085163581864,1), (407924219,2484053164832,0), 
  (412696620,53229552437539,0), (415612739,12415099314857,0), (421872300,74648320883614,0), (421882020,70262521891039,0), (423267239,19512169920482,1), (430801859,46648918459382,0), 
  (430921739,26609240526107,1), (438456359,53745989065007,1), (438576239,33706311131732,1), (439295519,39577728908957,0), (440345160,125718113057014,1), (444845520,112844945524789,1), 
  (445346100,76140525472489,0), (446110859,60843059670632,0), (454604519,53771870120207,1), (458358059,72198372639632,1), (458623620,12284914328164,0), (459270000,35902994764114,1), 
  (467289119,29501448444707,1), (467809020,29317883781664,1), (473667059,86392513850882,1), (474943619,36598519050332,1), (481321559,93489584456507,0), (481587120,54867337961914,1), 
  (482233500,78485418397864,1), (486272160,84773474947639,0), (491273100,35195887363114,0), (492123719,80551829826707,1), (493460100,57266997048739,0), (503423219,85023244274207,0), 
  (505197000,121067842031614,0), (507466739,97579946582357,1), (513736020,114482731049164,0), (514236600,77778310996864,0), (515001359,124716695121257,1), (515121239,104677017187982,0), 
  (515840519,110548434965207,1), (518732219,99217385485457,0), (522655859,5704280350007,0), (523495019,117645505570832,0), (531149519,124742576176457,1), (532199160,43828836838264,1), 
  (536689800,35341468298614,0), (542557559,24156663924632,1), (543834119,100472154500957,1), (550212059,31253734530257,0), (550477620,56505123486289,1), (551488619,107569225106582,1), 
  (555162660,86411260472014,0), (559143119,114666295712207,0), (559663020,73538092939789,0), (562350600,58904782573114,0), (568668719,25413050506082,0), (573441120,99087547120039,0), 
  (574087500,122705627555989,0), (576323219,32510121111707,1), (576357239,35344096656107,0), (578126160,2884198728889,1), (582616800,120506315566114,1), (583127100,79416096521239,1), 
  (583977719,39607191717332,0), (584011739,42441167261732,0), (585314100,101487206206864,1), (587622719,36981535559207,1), (597051000,39178565812864,0), (600040019,62506726250207,1), 
  (601089660,45466622362639,0), (605590020,32593454830414,0), (606090600,121998520154989,0), (606855359,83772057011882,1), (619102559,95127369980882,1), (628033619,52430445785957,0), 
  (628553520,75175878464164,0), (629054100,38471458411864,0), (642066059,116418581797757,0), (642331620,100725332644414,1), (642978000,124343413080364,1), (645213719,96383756562332,1), 
  (647016660,4521984253264,1), (651507300,122144101090489,1), (652017600,81053882045614,1), (654204600,103124991731239,0), (660522719,110577897773582,0), (660556739,113411873317982,1), 
  (664167719,107952241615457,0), (665941500,40816351337239,0), (671822219,115049312221082,1), (675745859,21536207085632,1), (675865739,1496529152357,0), (676585019,7367946929582,1), 
  (683400359,28633277691257,1), (691054859,35730348296882,1), (691894019,21562088140832,0), (697434300,81199462981114,0), (697444020,76813663988539,1), (700131600,62180353621864,1), 
  (710956559,54182731871507,0), (711868500,125981198604739,0), (712233119,4388737070957,1), (718611059,61279802477132,0), (719887619,11485807676582,0), (720397800,123781886614864,0), 
  (729413219,48342047847332,0), (740712719,52813462294832,0), (743361300,40254824871739,1), (743871600,125274091203739,1), (744722219,62536189058582,1), (746058600,21235715512489,1), 
  (748367219,59910532900457,0), (752290859,92506913141882,1), (753130019,78338652985832,1), (757149120,61418480059414,0), (759945359,99603983747507,0), (760784519,85435723591457,1), 
  (761834160,91324617045139,1), (763676219,74104674111707,0), (766324800,82837248505489,1), (766835100,41747029460614,0), (767599859,106701054353132,1), (768439019,92532794197082,0), 
  (776093519,99629864802707,1), (779847059,118056367322132,0), (789298020,121033873146664,1), (791985600,106400562779989,1), (803076120,20473841950039,1), (805958219,119312753903582,1), 
  (812261520,37506811403539,0), (813612719,300339132332,0), (814949100,22873501036864,1), (821267219,7397409737957,0), (826039620,63056265583789,1), (826686000,86674346019739,0), 
  (828835859,37368133821257,1), (828955739,17328455887982,1), (836490359,44465204426882,1), (840221219,18965894791082,0), (844984019,37394014876457,0), (849003120,105638689217539,1), 
  (849649500,3147284276614,1), (851799359,58659345638132,1), (852638519,44491085482082,0), (853688160,9435340826389,1), (858188520,122671658671039,0), (860876100,108038348304364,0), 
  (871966620,22111627474414,1), (872613000,45729707910364,1), (880632119,34414805017832,0), (881142300,43530395920489,1), (881152020,39144596927914,1), (894930120,64694051108164,1), 
  (895576500,88312131544114,0), (897812219,78368115794207,0), (897846239,81202091338607,1), (899615160,94600188093889,0), (901457219,75742459636082,0), (904115520,81727020561664,0), 
  (904616100,45022600509364,1), (905500739,88299161944232,1), (909111719,82839530241707,1), (916766219,89936600847332,0), (918540000,4785069800989,1), (920809739,102493303155482,0), 
  (921529019,108364720932707,1), (922578660,11073126350764,1), (927079020,124309444195414,1), (927579600,87605024143114,0), (928344359,3520566317507,0), (936838019,122558862143957,1), 
  (940591559,14875879286507,0), (941503500,47367493434739,1), (945542160,53655549984514,0), (949522619,98288440468457,1), (950032800,45168181444864,1), (952730100,26149072085614,0), 
  (957177119,105385511074082,1), (972996300,87750605078614,0), (973506600,46660386033739,0), (974357219,23229336473582,0), (975693600,68731495719364,0), (982011719,30326407079207,0), 
  (982045739,33160382623607,1), (985656719,27700750921082,0), (987430500,6422855325364,1), (989580359,60297131162507,1), (989700239,40257453229232,1), (991469160,12710911875139,0), 
  (997234859,67394201768132,0), (998074019,53225941612082,1), (1005728519,60323012217707,0), (1010394000,49005278959114,0), (1018933020,42420167976664,0), (1021620600,27786857609989,1), 
  (1032711120,67969622156914,1), (1033357500,91587702592864,1), (1041376619,57343802359082,1), (1041886800,89388390602989,1), (1044584100,70369281243739,0), (1050902219,94200042529832,1), 
  (1058556719,101297113135457,0), (1060359660,14348697399514,0), (1064860020,1475529867289,1), (1067547600,112951704877489,0), (1069856219,105768527582957,0), (1073779859,12255422447507,0), 
  (1073899739,118325229891107,0), (1077510719,112865598188582,0), (1078638120,27024984047539,0), (1081434359,19352493053132,1), (1082273519,5184232897082,1), (1085165219,119962668794207,0), 
  (1087813800,48443752493614,0), (1087823520,44057953501039,1), (1088324100,7353533448739,0), (1089088859,26449563658757,1), (1101336059,37804876627757,1), (1101601620,69607407681289,1), 
  (1102248000,93225488117239,1), (1102612619,114120367204082,1), (1110787020,86640377134789,0), (1111287600,49935957082489,0), (1113474600,72007066768114,1), (1116645059,51999017839007,1), 
  (1124565120,112189831315039,0), (1125211500,9698426374114,0), (1127447219,39061263209207,0), (1133750520,3113315391664,0), (1136438100,114589490401864,1), (1148175000,52280850007864,0), 
  (1150444739,63186450570482,1), (1156714020,45695739025414,1), (1157214600,8991318973114,1), (1157979359,90323199109382,0), (1158818519,76154938953332,1), (1161710219,64823889473582,0), 
  (1174127519,90349080164582,1), (1179667800,92663961651739,1), (1179677520,88278162659164,0), (1185535559,115872653289632,1), (1193190059,122969723895257,0), (1194102000,11336211898489,0), 
  (1194466619,73175729094707,0), (1202641020,4751100916039,0), (1205328600,116227275926239,1), (1219335239,950600644232,0), (1221104160,60206692082014,1), (1222946219,121600454318582,0), 
  (1225594800,51719323542364,1), (1225604520,47333524549789,1), (1226105100,10629104497489,0), (1226955719,5213695705457,0), (1230600719,2588039547332,0), (1234524359,35184419788757,1), 
  (1238255219,9685110152957,0), (1240029000,96501059165989,0), (1242178859,42281490394382,0), (1242298739,22241812461107,0), (1243018019,28113230238332,1), (1248558300,94301747176114,0), 
  (1248568020,89915948183539,1), (1250672519,35210300843957,1), (1258327019,42307371449582,0), (1262346120,115465402363789,1), (1263357119,10939879168457,1), (1267031160,19262053972639,0), 
  (1269735059,67830944574632,1), (1272032100,95793951764989,0), (1274219100,117865061450614,1), (1277389559,74928015180257,0), (1288191719,61990260550457,0), (1289994660,61844477606389,1), 
  (1294995600,12266890021864,1), (1297182600,34337999707489,1), (1307145719,73558745603582,1), (1311069359,106155125845007,0), (1311189239,86115447911732,1), (1312958160,104426901240139,1), 
  (1317458520,91553733707914,1), (1318723859,113252196450632,1), (1319563019,99083936294582,0), (1320146100,76920423341239,0), (1326378359,120349267056257,1), (1331236620,117103187888164,1), 
  (1331883000,14611782947239,1), (1334032859,1336852285007,1), (1340412300,12412470957364,0), (1340422020,8026671964789,1), (1346280059,12692165254007,0), (1347556619,89007655830332,1), 
  (1354846500,57194206580989,1), (1355211119,96104726435957,1), (1361589059,26886306465257,1), (1362865619,103201797041582,0), (1363375800,54994894591114,0), (1363886100,13904675546239,1), 
  (1366073100,35975785231864,0), (1372391219,13948551835457,0), (1381848660,106064686764514,1), (1383690719,18419966282957,0), (1386339300,97577318224864,1), (1386349020,93191519232289,1), 
  (1387700219,28142693046707,1), (1395268859,58113417130007,1), (1396108019,43945156973957,0), (1402923359,65210487735632,1), (1404812160,22537625021389,0), (1406654219,39711178099832,1), 
  (1409312520,9664457489164,0), (1410577859,72307558341257,0), (1411417019,58139298185207,1), (1423090620,35213911669414,1), (1427775660,65120048655139,1), (1430479559,90759941915882,0), 
  (1431756119,40965947115332,0), (1432266300,56632680115489,0), (1432776600,15542461070614,0), (1434963600,37613570756239,1), (1446054120,77796335303164,0), (1448936219,84919257891707,0), 
  (1455229800,99215103749239,1), (1464279239,101947374647357,1), (1467890219,96487742944832,0), (1469664000,17887353995989,1), (1479468359,10071708415007,0), (1480307519,122012933635832,0), 
  (1480890600,122778418023739,1), (1487122859,17168779020632,1), (1491981120,36851697193789,0), (1492627500,60469777629739,1), (1494777359,24265849626257,1), (1495616519,10097589470207,0), 
  (1496666160,66757834179514,1), (1501156800,58270465639864,1), (1503854100,39251356280614,1), (1507024559,35621162595257,1), (1508301119,111936653171582,1), (1514679059,42718233200882,1), 
  (1515591000,103052201263489,0), (1515955619,119033723777207,1), (1524120300,100852889273614,1), (1524130020,96467090281039,1), (1524630600,59762670228739,0), (1526817600,81833779914364,0), 
  (1533135719,36877549176707,1), (1538554500,19525139520364,1), (1540824239,46808595326732,0), (1542593160,25813196070139,1), (1544435219,41348963624207,0), (1547093520,12940028537914,1), 
  (1548444719,51071690387957,1), (1549781100,124416203548114,0), (1552089719,48446034229832,1), (1556133239,61002736537982,0), (1559744219,55543104835457,1), (1560871620,38489482718164,1), 
  (1561518000,62107563154114,0), (1563667859,88139485076882,1), (1563787739,68099807143607,1), (1564507019,73971224920832,1), (1567398719,62640175441082,1), (1570057020,55522452171664,1), 
  (1570557600,18818032119364,0), (1571322359,95236555682507,1), (1588520160,110978043337639,0), (1592500619,63894944456582,0), (1593020520,98104875805414,0), (1607445000,21162925044739,1), 
  (1615974300,18963613054864,1), (1615984020,14577814062289,1), (1616484600,103982879386864,0), (1618671600,126053989072489,0), (1625023739,124876371988607,1), (1632678239,5863957217357,1), 
  (1638947520,57160237696039,0), (1639448100,20455817643739,0), (1640212859,33000705756257,0), (1640332739,12961027822982,1), (1641052019,18832445600207,1), (1641635100,42526927329364,1), 
  (1652725620,82709691876289,0), (1653372000,106327772312239,0), (1656361019,33026586811457,0), (1657410660,112615828862014,1), (1661911020,99742661329789,1), (1675423559,65647230542132,0), 
  (1676335500,22800710569114,1), (1680374160,29088767118889,1), (1683078059,72744301147757,1), (1684864800,20601398579239,1), (1693880219,59806546517957,1), (1698652620,41765053766914,1), 
  (1705179719,64277960965457,0), (1707828300,63183822212989,1), (1707838020,58798023220414,1), (1708338600,22093603168114,0), (1709223239,76834663273607,1), (1710525600,44164712853739,0), 
  (1712834219,71375031571082,0), (1716757859,103971411812507,0), (1720488719,78472102176707,1), (1724412359,111068482418132,0), (1724532239,91028804484857,0), (1725251519,96900222262082,1), 
  (1726301160,114253614386389,0), (1728143219,85569172782332,0), (1730801520,101380446854164,1), (1732066859,118165553023757,1), (1733489100,86747136487489,1), (1740560519,111094363473332,0), 
  (1745226000,24438496093489,1), (1751968559,10508451221507,1), (1753245119,86823941797832,0), (1753765020,17853385111039,0), (1760899619,93921012403457,1), (1768189500,67020919727239,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 54808164551942, [
  (567000,24215948522567,0), (3523500,125926184650067,0), (3863819,77567128284046,1), (12028619,33856452400171,0), (14215619,55927562085796,0), (15309000,111584729396942,1), 
  (15876000,80992513367567,0), (17141339,1380811902871,0), (18298019,97126966832296,0), (23867579,27225240788146,1), (25636500,67815127896317,0), (26827319,120149551917796,0), 
  (27337500,102147965185067,0), (30919439,77374060233871,1), (31185000,11659592835692,0), (41261519,13599905089171,0), (42525000,30362699132567,1), (42646500,32815044653192,1), 
  (46494000,68436157680692,1), (46831079,69807664421896,1), (53882939,119956483867621,1), (61236000,29695453178192,0), (69794579,112390088055646,0), (72754319,79204913808421,1), 
  (73143000,17806343445692,0), (73264500,20258688966317,0), (77112000,55879801993817,0), (83106119,57565347610171,1), (88573500,77035253811317,0), (94527000,71090698945067,0), 
  (95717819,121787337442171,1), (99809939,79011845758246,1), (103761000,5249987758817,1), (103882619,78076661558296,0), (106069619,100147771243921,1), (109836000,1757778413192,0), 
  (115384500,71711728729442,0), (115721579,71445449946271,1), (118341000,47312479480067,1), (118681319,38260275699046,0), (126846119,120659085192046,1), (131958839,88183444694746,1), 
  (140454000,115310908103192,0), (146002500,59155373042567,0), (148959000,34756123793192,0), (151996619,59203133134546,0), (154922339,4656382951621,0), (156079019,100402537881046,0), 
  (160744500,20414668540067,1), (164268000,91532688638192,0), (164608319,123425122966546,1), (168700439,80649631282621,1), (171072000,102754552416317,1), (176620500,46599017355692,0), 
  (177885839,47238806585371,1), (179042519,16875476137921,0), (179577000,22199768106317,1), (184612079,73083235470646,0), (186381000,33421631884442,0), (188082000,67754469173192,0), 
  (191362500,7858312853192,0), (191929500,103375582200692,1), (197923619,18258495025171,1), (200849339,89821230219121,1), (202006019,59457899771671,0), (203269500,122078688497567,0), 
  (207238500,34042661668817,1), (218578500,52745767965692,1), (218700000,55198113486317,0), (221980500,121411442543192,0), (222547500,90819226513817,0), (223812839,6294168475996,1), 
  (224969519,102040323405421,1), (233498819,125062908490921,0), (233887500,109522332810692,1), (237289500,52078522011317,0), (246776339,48876592109746,1), (247933019,18513261662296,0), 
  (249318000,42641757799442,0), (253165500,78262870826942,0), (260554439,124869840440746,1), (264505500,96965977123817,1), (264627119,123934656240796,0), (269739839,91459015743496,0), 
  (270580500,93473767778192,0), (276129000,37318232717567,0), (279425819,84118270381546,0), (287590619,40407594497671,0), (291438000,94094797562567,0), (293860019,103678108929796,0), 
  (295123500,84409621436942,0), (301198500,80917412091317,1), (306481439,83925202331371,0), (306747000,24761877030692,0), (315666839,50514377634121,1), (316507500,11584491559442,0), 
  (322056000,81538441875692,1), (325012500,57139192626317,1), (331816500,68361056404442,0), (333517619,125572441765171,1), (336798000,42797737373192,0), (337365000,12205521343817,0), 
  (338630339,93096801267871,0), (339787019,62733470820421,1), (340321500,113915757471317,0), (345356579,118941230153146,1), (352674000,68982086188817,0), (358668119,64116489707671,0), 
  (361593839,9569739524746,1), (362750519,105315894454171,1), (364014000,87685192485692,1), (364135500,90137538006317,1), (367416000,30241381686317,1), (367983000,125758651033817,1), 
  (371279819,2228994162796,0), (379444500,20804617474442,0), (382725000,87017946531317,0), (383292000,56425730501942,0), (391283579,77996592043771,0), (394632000,75128836798817,0), 
  (398034000,17685025999442,1), (398335439,2035926112621,0), (398601000,113202295346942,1), (407520839,94734586792246,0), (409941000,5795916266942,1), (410062500,8248261787567,0), 
  (413343000,74461590844442,1), (413910000,43869374815067,0), (414247079,120579015677521,0), (424521000,47858407988192,0), (425250000,62572481111942,0), (427558619,65754275232046,1), 
  (430484339,11207525049121,0), (431641019,106953679978546,1), (437210579,37051953934396,0), (439830000,104634972833192,1), (446634000,115856836611317,0), (448335119,86265589180171,0), 
  (450522119,108336698865796,0), (452182500,59701301550692,1), (453447839,53789948682871,1), (454604519,23426618235421,0), (461943000,46523916079442,1), (467225939,3673711636996,1), 
  (471298619,2738527437046,0), (476411339,96372372316621,0), (477252000,103300480924442,1), (477568019,66009041869171,1), (482800500,47144945863817,1), (485757000,22745696614442,1), 
  (486097319,89031626954671,1), (497542500,8404241361317,1), (498109500,103921510708817,1), (499374839,12845310573496,0), (500531519,108591465502921,1), (506101079,38689739458771,0), 
  (509571000,125076962526317,1), (512851500,65180806206317,0), (513418500,34588590176942,0), (517225619,87903374704546,1), (519412619,109974484390171,0), (522338339,55427734207246,1), 
  (523495019,25064403759796,0), (524880000,55744041994442,1), (529064579,81272163092521,0), (532024319,48086988845296,0), (536116439,5311497161371,0), (544036500,22032234490067,1), 
  (552028079,123854586726271,1), (558778500,109401015364442,1), (559345500,78808799335067,0), (565339619,69029846280796,1), (574654500,9475878803192,1), (576760500,94019696286317,1), 
  (585994500,28178985100067,0), (586116000,30631330620692,1), (586116119,89541160228921,0), (592069500,24686775754442,0), (597618000,94640726070692,0), (600574500,70241476821317,0), 
  (600914819,49724774369671,1), (601303500,84955549945067,0), (605006939,6949282685746,0), (611266619,28085208171421,0), (615883500,908556289442,1), (620918579,125492372250646,1), 
  (632043119,48596522119546,1), (637155839,16120881622246,1), (638312519,111867036551671,1), (646841819,8780136260296,0), (655006619,91178945753296,1), (657193619,113250055438921,0), 
  (658854000,69528014696942,0), (660119339,58703305255996,0), (661810500,45128765447567,1), (666845579,84547734141271,1), (668614500,56350629225692,0), (669805319,51362559894046,0), 
  (673897439,8587068210121,0), (674163000,195094165067,1), (680157119,29722993695796,1), (683082839,101285728889746,0), (685503000,18898200461942,0), (685624500,21350545982567,0), 
  (689472000,56971659010067,1), (692768819,93944983527796,1), (704214000,18230954507567,1), (704781000,113748223855067,1), (706046339,17758667146621,0), (712772579,43603096031896,0), 
  (715732319,10417921784671,0), (716121000,6341844775067,0), (716242500,8794190295692,1), (719523000,75007519352567,1), (723897119,92816731277671,1), (726084119,114887840963296,0), 
  (731551500,65570755140692,0), (737505000,59626200274442,0), (746739000,119894974465067,0), (746860500,122347319985692,1), (765751439,52807277368246,1), (773671500,117023794903817,0), 
  (774936839,19396452670996,0), (776628000,92624545654442,1), (781663079,45240881556271,1), (788714939,95389701001996,0), (788980500,47690874371942,0), (792787619,94454516802046,0), 
  (797900339,61978876304746,0), (799057019,31615545857296,1), (803722500,8950169869442,1), (804289500,104467439216942,0), (804626579,87823305190021,1), (814050000,91290053745692,0), 
  (817938119,32998564744546,1), (819598500,35134518685067,0), (820863839,104561299938496,1), (822020519,74197969491046,0), (830549819,97220554576546,1), (831060000,56289970502567,1), 
  (834641939,54445062892621,1), (840901619,75580988378296,0), (843827339,21034238195371,1), (844984019,116780393124796,1), (850216500,22578162998192,1), (850553579,46878667080646,0), 
  (857605439,97027486526371,1), (861556500,41281269295067,1), (864958500,109946943872567,1), (865525500,79354727843192,0), (876987000,100510179660692,1), (880267500,40614023340692,1), 
  (884641619,12565240583296,1), (886828619,34636350268921,1), (889754339,106199085462871,0), (892174500,28724913608192,1), (895576500,97390588185692,0), (899440319,98858340100921,1), 
  (906754500,70787405329442,0), (907483500,85501478453192,1), (907605000,87953823973817,0), (909792119,77218773902671,1), (913558500,82009269107567,1), (913874519,118418178649171,1), 
  (919444079,48516452605021,1), (922063500,1454484797567,1), (922403819,15331278357796,0), (926495939,98665272050746,1), (928867500,12676348575692,0), (930568619,97730087850796,1), 
  (932755619,119801197536421,1), (935681339,65254447353496,1), (936838019,34891116906046,1), (937372500,58231049642567,1), (938101500,72945122766317,1), (944176500,69452913420692,1), 
  (949459439,15138210307621,1), (952681500,115007614487567,1), (959485500,119992888817,1), (959801519,77473540539796,1), (964467000,100666159234442,0), (965034000,70073943205067,1), 
  (967990500,45674693955692,0), (974794500,56896557733817,0), (976495619,56785449741421,0), (978682619,78856559427046,1), (980343000,741022673192,0), (981608339,24309809244121,1), 
  (983299500,102451258800692,0), (991294319,16969063882171,1), (995652000,57517587518192,0), (999459119,99367873375171,1), (1001646119,121438983060796,0), (1004571839,66892232877871,1), 
  (1010961000,114294152363192,0), (1011298079,92736661763146,0), (1018349939,16775995831996,1), (1026270000,44961231831317,0), (1028692019,79111326064171,1), (1037221319,102133911149671,0), 
  (1037731500,66116683648817,0), (1041012000,6220527328817,0), (1041579000,101737796676317,1), (1051655519,121693749697921,0), (1053040500,122893248493817,0), (1057225079,51792023653771,1), 
  (1067499000,36393909317567,1), (1068228000,51107982441317,1), (1068349619,101005658899546,1), (1070536619,123076768585171,0), (1073462339,68530018402246,1), (1080188579,94374447287521,1), 
  (1097582519,80749111588546,1), (1098846000,38551626754442,1), (1103152079,10847385544396,0), (1104921000,35059417408817,0), (1120546019,123331535222296,0), (1125211500,66272663222567,0), 
  (1125778500,35680447193192,1), (1126115579,53429809178146,0), (1128735000,11281197943817,0), (1129075319,20244634930921,1), (1133167439,103578628623871,0), (1135539000,22503061721942,0), 
  (1139427119,124714554109546,0), (1140520500,123049228067567,0), (1141087500,92457012038192,0), (1144044000,68057762788817,0), (1150848000,79279626566942,0), (1152549000,113612463855692,0), 
  (1162390619,41187492366421,1), (1165316339,112750227560371,1), (1166473019,82386897112921,1), (1167736500,41827197803192,0), (1171138500,110492872380692,1), (1172042579,12485171068771,0), 
  (1175002319,105409482198421,0), (1179094439,62633990514496,0), (1183167000,101056108168817,0), (1185354119,83769916000171,0), (1186447500,41159951848817,1), (1188279839,29223165817246,0), 
  (1195006079,55067594702521,0), (1197965819,21882420455296,0), (1201756500,97936516693817,0), (1202057939,105216414148246,1), (1202323500,67344300664442,1), (1217969579,97650018336271,1), 
  (1225021439,21689352405121,0), (1228243500,2000413305692,0), (1228972500,16714486429442,1), (1231281119,42825277890796,1), (1234206839,114388013084746,0), (1240596000,83176227400067,0), 
  (1243552500,58776978150692,1), (1244281500,73491051274442,0), (1247984939,64271776038871,1), (1252057619,63336591838921,0), (1257170339,30860951341621,1), (1259590500,4158130742567,0), 
  (1263896579,56705380226896,0), (1270948439,106854199672621,1), (1271214000,70619871713192,0), (1274170500,46220622463817,0), (1280133839,73443374975371,0), (1280974500,57442486241942,0), 
  (1281290519,43080044527921,1), (1286523000,1286951181317,0), (1286860079,99287803860646,0), (1289819819,66102629613421,1), (1300171619,44463063415171,0), (1301265000,88655732055692,1), 
  (1301832000,58063516026317,1), (1303097339,116025798609121,0), (1304254019,85662468161671,1), (1311592500,44886130555067,0), (1312783319,108685053247171,0), (1313293500,79218967843817,0), 
  (1327217519,2135406418546,1), (1328481000,7433701791317,1), (1331883000,76099376368817,0), (1332450000,45507160339442,0), (1332787079,58343165751271,0), (1335746819,25157991504046,1), 
  (1343790000,64210266636317,1), (1343911500,66662612156942,0), (1346098619,3518425305796,0), (1347192000,6766455836942,0), (1347759000,102283725184442,0), (1350181019,44717830052296,1), 
  (1359099000,120986831481317,1), (1359220500,123439177001942,0), (1363068000,32950804652567,0), (1369062119,46100848939546,1), (1373144519,87300253686046,0), (1377810000,120319585526942,1), 
  (1378377000,89727369497567,0), (1378714079,17398527641896,0), (1380483000,48161701603817,1), (1381673819,110322838771546,1), (1386031500,118115651920067,1), (1388988000,93716402670692,0), 
  (1389838619,66612162887671,1), (1392025619,88683272573296,1), (1394951339,34136522390371,1), (1396108019,3773191942921,1), (1401340500,48782731388192,1), (1404637319,26795777028421,1), 
  (1405026000,39097555262567,0), (1408729439,110129770721371,1), (1411101000,35605345916942,0), (1412802119,109194586521421,0), (1414989119,5156210830171,1), (1420335000,95874120107567,1), 
  (1424641079,102563374909396,1), (1426410000,92381910761942,0), (1435765619,25667524778296,0), (1440878339,119301369657871,0), (1442035019,88938039210421,0), (1447604579,19036313166271,0), 
  (1450224000,68603691296942,0), (1450564319,111960624295921,1), (1454656439,69185132611996,1), (1458729119,68249948412046,0), (1462009500,54262236043817,1), (1462576500,23670020014442,1), 
  (1463841839,35774307914746,0), (1464998519,5410977467296,1), (1470568079,61618736800021,0), (1473527819,28433562552796,1), (1474038000,44825471831942,1), (1477318500,111038800888817,0), 
  (1477619939,111767556245746,0), (1477885500,80446584859442,1), (1481692619,110832372045796,1), (1483879619,6793996354546,1), (1486805339,78356731548496,0), (1487962019,47993401101046,1), 
  (1489347000,101602036676942,0), (1492627500,41705880356942,1), (1493531579,104201160433771,1), (1500583439,28240494502621,0), (1504534500,29816770624442,0), (1504656000,32269116145067,0), 
  (1506843119,49376419988296,0), (1507936500,98482445201942,0), (1508503500,67890229172567,0), (1509768839,120939155182246,0), (1519843500,86593335469442,0), (1519965000,89045680990067,1), 
  (1523245500,29149524670067,1), (1523812500,124666794017567,0), (1527619619,69887733936421,1), (1532732339,37412093439121,0), (1535152500,17260414937567,1), (1539121500,55333873485692,0), 
  (1539458579,63256522324396,1), (1541227500,13768205591942,0), (1555695839,79994517072871,1), (1556852519,49631186625421,0), (1565381819,72653771710921,0), (1565770500,4704059250692,0), 
  (1571845500,1211849905067,0), (1573546619,28943095827046,1), (1575733619,51014205512671,0), (1578659339,122576940706621,1), (1579816019,92213610259171,1), (1580350500,46766550971942,0), 
  (1587154500,57988414750067,1), (1592703000,1832879689442,0), (1598697119,93596629146421,0), (1601622839,39049878963496,0), (1602463500,114764979595067,1), (1602779519,8686548516046,1), 
  (1608012000,58609444534442,1), (1610968500,34210195285067,0), (1617772500,45432059063192,0), (1619473619,114107943094546,0), (1622754000,19868740031942,1), (1623321000,115386009379442,0), 
  (1624586339,81632302597246,1), (1626277500,90986760130067,0), (1633081500,102208623908192,0), (1634272319,74291557235296,1), (1638364439,31516065551371,0), (1642437119,30580881351421,0), 
  (1644624119,52651991037046,1), (1648706519,93851395783546,0), (1654276079,23949669739396,1), (1657235819,116873980869046,0), (1665400500,123985105510067,1), (1667587619,95234414670796,0), 
  (1668681000,64088949190067,0), (1669248000,33496733160692,1), (1680588000,52199839457567,1), (1680709500,54652184978192,1), (1683990000,120865514035067,1), (1684557000,90273298005692,0), 
  (1693476839,83270088121621,0), (1694633519,52906757674171,0), (1696018500,111428749823192,1), (1699299000,51532593503192,1), (1707254939,33153851075746,0), (1707520500,49328659896317,1), 
  (1710477000,24929410646942,0), (1711206000,39643483770692,1), (1711327619,32218666875796,0), (1713514619,54289776561421,1), (1716440339,125852511755371,0), (1726515000,96420048615692,0), 
  (1734291119,74801090509546,1), (1736478119,96872200195171,0), (1741824000,27087128083817,0), (1746130079,68169878897521,0), (1747899000,23594918738192,0), (1753447500,93548869054442,1), 
  (1757254619,117383514143296,0), (1759441619,13345138452046,1), (1762367339,84907873645996,0), (1768189500,54808164551942,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 93643154580683, [
  (57960,132249690974108,1), (1153199,8726501083654,0), (3874799,107309057906404,1), (5707800,229234272367808,1), (8068680,112150381343708,0), (8562960,152873656836608,0), 
  (9701759,138018252197179,0), (10206000,118391913615683,1), (10567919,159183679004704,1), (11359199,21100880601154,1), (11863800,164759826707183,1), (12268919,161246075590954,1), 
  (12379799,117621040837654,0), (13073400,172986497534558,1), (13171680,124524760861208,1), (13665960,165248036354108,0), (15265919,6075284815954,1), (15746519,49005870263704,0), 
  (16505759,146267838542179,0), (16573680,132774347206208,0), (16966919,8137681402204,1), (17067960,173497622699108,0), (18206759,148330235128429,0), (18711000,139015879478183,1), 
  (19072919,169495661935954,0), (21676680,145148726723708,1), (22170960,185872002216608,0), (22717800,32275398380933,1), (23770919,16387267747204,0), (24251519,59317853194954,0), 
  (30181680,165772692586208,1), (30574800,210132551604683,0), (30675960,206495968079108,1), (31090799,140307403286404,0), (32036760,66871719189983,1), (32319000,172014224858183,1), 
  (32756519,69629836126204,0), (33825719,23284838552329,1), (33976800,218382137949683,1), (34457519,71692232712454,1), (35284680,178147072103708,1), (35778960,218870347596608,0), 
  (36874199,52036829394904,0), (37139760,79246098707483,0), (39079800,230756517467183,0), (41261519,79941819057454,1), (41428800,77648123278433,1), (43691400,9025968927683,1), 
  (43789680,198771037966208,0), (45927000,205012570238183,1), (46288919,202494007315954,0), (47080199,64411208912404,0), (47584800,13173677617808,1), (48100799,160931369148904,1), 
  (48892680,211145417483708,0), (49386960,13661887264733,1), (49801799,162993765735154,1), (49933800,98272089140933,1), (50835719,43908804414829,0), (50986919,49385613127204,0), 
  (52226759,189578166853429,1), (52788960,21911473609733,0), (53927759,191640563439679,0), (54432000,225636536100683,1), (55036800,110646468658433,0), (56605799,171243352080154,1), 
  (57397680,231769383346208,0), (58306799,173305748666404,1), (58438800,118896055003433,0), (59252760,132868409949983,0), (59340719,54220787346079,1), (60731759,199890149784679,0), 
  (61041719,56283183932329,1), (61192800,46172022997808,0), (61673519,104690578092454,0), (62402400,54398693825183,1), (63298919,223117973178454,1), (64999919,225180369764704,1), 
  (65791199,87097571361154,0), (66396960,54909818989733,0), (66811799,183617731597654,0), (67757760,153492375812483,0), (68040000,20428075768808,0), (68477519,112940164437454,1), 
  (68644800,143644814038433,1), (69697919,72071975575954,0), (70937759,212264529302179,1), (71005680,26560923014333,1), (71442000,28677662113808,1), (72046800,151894400383433,0), 
  (72595199,95347157706154,0), (73504919,235492352695954,0), (74296199,97409554292404,0), (75316799,193929714528904,1), (76010400,87397039205183,1), (76262760,174116341674983,0), 
  (76545000,41052041631308,1), (76982519,123252147368704,0), (77017799,195992111115154,1), (77149800,164268779900933,1), (78051719,76907149794829,1), (79412400,95646625550183,1), 
  (79510680,47184888876833,0), (81143759,224638908819679,0), (81648000,53426421148808,1), (82009919,7597529915329,1), (83710919,9659926501579,0), (83821799,204241697460154,1), 
  (84515400,108021005067683,0), (84613680,59559268394333,0), (85050000,61676007493808,0), (85107960,100282543887233,0), (85522799,206304094046404,0), (85654800,184892745763433,1), 
  (88408800,112168713757808,1), (88509960,108532130232233,0), (89648759,234950891750929,1), (90153000,74050387011308,0), (92215919,19971909432829,1), (93020400,128644970930183,1), 
  (93118680,80183234256833,1), (93612960,120906509749733,1), (94027799,216616076977654,1), (94159800,205516711625933,1), (94973760,219489066572483,0), (95061719,97531115657329,1), 
  (95693519,145938509817454,1), (96762719,99593512243579,0), (96913919,105070320955954,1), (98153759,7056068970304,1), (98221680,92557613774333,1), (99019919,28221495777829,0), 
  (99262800,217891091143433,0), (99811199,128345503086154,1), (100720919,30283892364079,0), (101512199,130407899672404,1), (102016800,145167059137808,0), (102117960,141530475612233,0), 
  (102532799,226928059908904,0), (103478760,1906226723108,0), (103566719,107843098588579,0), (103761000,107048732391308,0), (104198519,156250492748704,0), (105418919,115382303887204,0), 
  (105899519,158312889334954,0), (106628400,161643316310183,1), (107220960,153904855129733,1), (107767800,308251294058,0), (108316199,138657486017404,1), (108581760,14280606240608,1), 
  (110017199,140719882603654,0), (110521800,165791025000308,0), (111037799,237240042840154,0), (112738799,1095633714529,1), (115133400,182267282172683,1), (115725960,174528820992233,1), 
  (116864759,29742431419054,0), (117369000,140047077771308,0), (117730919,50907858226579,0), (119026800,186414990862808,1), (120828960,186903200509733,1), (121243799,11407616645779,0), 
  (121375800,33306596674058,1), (122428919,136006269749704,0), (123668759,37992017764054,0), (124129800,198789370380308,0), (124129919,138068666335954,0), (125874000,160671043633808,1), 
  (127027199,161343848466154,1), (129333960,207527166372233,0), (130782719,140841443968579,1), (130933919,146318252680954,1), (131414519,189248838128704,1), (132173759,48304000695304,1), 
  (132483719,142903840554829,1), (132634800,219413336242808,1), (132634919,148380649267204,0), (133115519,191311234714954,0), (133942680,179178270396833,0), (134096760,76152503828108,1), 
  (134436960,219901545889733,1), (134983800,66304942054058,1), (136441919,73594220675329,1), (137344680,187427856741833,1), (137838960,228151132234733,0), (138253799,32031582508279,0), 
  (139199760,88526883345608,1), (139287719,151153426899829,0), (139482000,193669389013808,0), (139919519,199560821059954,1), (140086800,78679321571558,1), (141620519,201623217646204,0), 
  (142379759,60678380212804,1), (142447680,199802236259333,1), (142941960,2318706040358,0), (144302760,100901262863108,1), (144946919,83906203606579,0), (146758799,42343565439529,1), 
  (147704760,109150849208108,0), (148591800,99303287434058,0), (149493719,163527806417329,1), (150125519,211935200577454,0), (150854400,30681133083308,0), (150884759,70990363144054,1), 
  (151446960,22942671902858,1), (152807760,121525228725608,1), (153451919,94218186537829,1), (154243199,194342193846154,0), (154747800,34828841773433,1), (155152919,96280583124079,1), 
  (155263799,52655548370779,0), (155957400,43055512600808,1), (156055680,232800581639333,1), (156492000,234917320738808,1), (156964799,54717944957029,1), (157998719,173839789348579,0), 
  (159850800,47203221290933,1), (159850919,181378994647204,0), (161595000,9084894544433,0), (162199800,132301632814058,0), (162748199,204654176777404,0), (163657919,106592566055329,0), 
  (163768799,62967531302029,1), (164462400,63679478463308,1), (164560680,15217741789958,1), (165054960,55941017282858,0), (166503719,184151772279829,0), (167135519,232559166439954,1), 
  (168204719,186214168866079,1), (168836519,234621563026204,1), (169565400,76053857980808,1), (169595759,93676725592804,0), (170157960,68315396800358,1), (170461919,114842152400329,0), 
  (171253199,214966159708654,0), (172954199,217028556294904,1), (173065680,35841707652458,0), (173559960,76564983145358,1), (174920760,175147539968108,0), (175640519,4664343659329,1), 
  (176860800,88451153015933,1), (178070400,96677823843308,1), (178100759,103988708524054,1), (178605000,50332826269433,1), (178662960,88939362662858,1), (182479799,85653893750779,1), 
  (184145519,14976326590579,0), (184312800,185923944056558,1), (185214719,206838134728579,0), (185365919,212314943440954,1), (188528760,208145885348108,0), (189964199,237652522157404,0), 
  (190873919,139590911435329,0), (190984799,95965876682029,1), (191678400,129676169223308,1), (192213000,83331171649433,1), (192270960,121937708042858,0), (192685799,98028273268279,1), 
  (193719719,217150117659829,0), (193870919,222626926372204,1), (194351519,27350706108079,0), (195110759,124612674386554,0), (195178680,89464018894958,1), (195571919,224689322958454,1), 
  (197033760,228769851210608,0), (197316000,95705551166933,0), (197677919,147840497780329,0), (197920800,218922289436558,1), (199489799,106277859613279,0), (200281680,101838398412458,0), 
  (200775960,142561673905358,0), (202136760,2937425016233,0), (202856519,37662689039329,0), (203925719,229524497177329,1), (204076800,154447843775933,0), (204076919,235001305889704,0), 
  (205286400,162674514603308,0), (206182919,158152480711579,1), (207883919,160214877297829,1), (209280960,163185639767858,1), (211361519,47974671970579,1), (212430719,1629674396704,1), 
  (213791400,183298480465808,0), (213821759,147299036835304,1), (213889680,134836743792458,0), (214383960,175560019285358,1), (215744760,35935770396233,0), (216388919,170526860229079,1), 
  (217684800,187446189155933,1), (218200799,128964222062029,1), (218894400,195672859983308,1), (219429000,149327862409433,0), (219901799,131026618648279,0), (220033800,34337794967183,1), 
  (222326759,157611019766554,1), (224027759,159673416352804,1), (224893919,180838843160329,0), (226189800,208070155018433,1), (226594919,182901239746579,1), (226705799,139276204993279,0), 
  (227497680,167835089172458,0), (227934000,169951828271933,1), (227991960,208558364665358,0), (228406799,141338601579529,0), (228538800,54961760829683,0), (229440719,22253640259204,1), 
  (229591919,27730448971579,0), (231292800,220444534535933,0), (233037000,182326207789433,0), (233398919,191150826091579,0), (234190199,53068027688029,0), (235099919,193213222677829,1), 
  (235904400,236920791708308,0), (236002680,188459055034958,1), (236911799,151650584510779,1), (237043800,75585726692183,0), (237857760,89558081638733,1), (238096919,38042431902829,1), 
  (238577519,80973017350579,1), (239336759,178234985629054,0), (239646719,34628019776704,1), (239797919,40104828489079,0), (240278519,83035413936829,0), (241037759,180297382215304,1), 
  (241105680,200833434552458,1), (241259760,97807667983733,1), (241542000,202950173651933,0), (241599960,3349904333483,0), (241903919,201462809022829,0), (243604919,203525205609079,0), 
  (244507680,209083020897458,0), (245001960,11599490678483,0), (245416799,161962567442029,0), (246645000,215324553169433,1), (247249800,100334485727183,0), (248151719,44940002707954,1), 
  (248783519,93347396868079,1), (249512400,31712331376433,1), (249542759,190609365146554,0), (249610680,221457400414958,0), (250047000,223574139514433,0), (250104960,23973870195983,0), 
  (253921799,172274550373279,0), (254867760,130806013363733,0), (255622799,174336946959529,1), (256807919,60728794351579,1), (257288519,103659379799329,1), (258017400,52336297238933,1), 
  (258047759,200921348077804,0), (258115680,3874560565583,0), (258609960,44597836058483,1), (260614919,224149171471579,1), (262426799,182586533304529,0), (263120400,64710676756433,0), 
  (263712960,56972215575983,1), (264127799,184648929890779,0), (264259800,141582417452183,0), (265161719,65563968570454,0), (265312919,71040777282829,1), (266620680,24498526428083,1), 
  (267013800,68858385446558,0), (267013919,73103173869079,1), (268758000,30740058700058,1), (270931799,192898516235779,1), (271625400,85334642618933,0), (271723680,36872905945583,1), 
  (272632799,194960912822029,1), (272764800,162206383314683,0), (273817919,81352760214079,1), (274298519,124283345661829,0), (275057759,221545313940304,0), (275518919,83415156800329,1), 
  (276728400,97709022136433,1), (276826680,49247285463083,1), (277263000,51364024562558,1), (277624919,6566331622204,0), (279325919,8628728208454,0), (280621800,101856730826558,0), 
  (280722960,98220147300983,1), (282083760,196802704123733,0), (282366000,63738404080058,1), (282803519,134595328593079,0), (282970800,186955142349683,0), (283872719,88250331019204,0), 
  (284023800,110106317171558,0), (284023919,93727139731579,1), (284504519,136657725179329,1), (286372800,195204728694683,1), (289642799,215584878684529,0), (290588760,217426669986233,1), 
  (290871000,84362369942558,1), (291475800,207579108212183,0), (292377719,98562313950454,0), (292528919,104039122662829,1), (293009519,146969708110579,0), (293768759,6024870677179,1), 
  (295691760,229801049503733,1), (296335919,29252694070954,1), (297127199,129376701379279,0), (298036919,31315090657204,0), (298841400,151331333378933,1), (299376000,104986335805058,0), 
  (299848799,227959258202029,1), (301033919,114351105594079,1), (301514519,157281691041829,0), (302273759,16336853608429,0), (302734800,155479042069058,1), (302835960,151842458543483,1), 
  (303974759,18399250194679,0), (304196760,12218209654358,1), (304840919,39564677002204,1), (305083800,2370647880308,0), (305632199,139688684310529,0), (306541919,41627073588454,0), 
  (307333199,141751080896779,1), (307444680,123493562568083,1), (307938960,164216838060983,1), (310778759,26648836539679,1), (311088719,121248676399204,1), (311239800,176103007931558,0), 
  (312449400,184329678758933,0), (312547680,135867942085583,1), (313041960,176591217578483,1), (313588800,22994613742808,0), (314137199,150000667241779,1), (315046919,51939056519704,1), 
  (315838199,152063063828029,1), (316342800,188477387449058,1), (316858799,10376418352654,1), (317892719,129498262744204,0), (318087000,150359060702558,0), (318524519,177905656904329,0), 
  (319593719,131560659330454,1), (319744800,196726973794058,1), (320225519,179968053490579,0), (320954400,204953644621433,1), (320984759,39023216057179,1), (321489000,158608647047558,1), 
  (321546960,197215183440983,0), (322093800,43618579605308,0), (322907760,57590934551858,1), (324343199,162375046759279,1), (325363799,20688401283904,0), (326057400,217328024138933,0), 
  (326309760,65840520896858,1), (327029519,188217639835579,0), (327064799,22750797870154,0), (327196800,55992959122808,0), (328098719,141872642261704,1), (329459400,225577610483933,0), 
  (331190759,51397595574679,0), (332056919,72563022382204,0), (333868799,31000384215154,1), (334562400,237951990001433,1), (335097000,191606992427558,1), (335569799,33062780801404,1), 
  (335701800,76616924985308,1), (336603719,152184625192954,1), (337994759,59647181919679,0), (338062680,197739839673083,1), (338455800,3892892979683,1), (338556960,256309454108,0), 
  (339917760,98838866276858,0), (343054199,185061409208029,1), (343659960,12630688971608,0), (344206800,97240890847808,0), (345108719,162496608124204,1), (345259919,167973416836579,1), 
  (345740519,210904002284329,0), (347441519,212966398870579,1), (348268680,222488598708083,0), (348705000,224605337807558,1), (349858199,193310995553029,0), (352063800,36891238359683,0), 
  (352164960,33254654834108,1), (353808000,236979717325058,0), (354245519,221215985215579,0), (354412800,121989649882808,0), (355465800,45140824704683,1), (355946519,223278381801829,1), 
  (356675400,53367495532058,1), (356705759,82333544368429,1), (357267960,45629034351608,1), (358363199,203622978484279,1), (362313000,19396877475683,0), (362785799,66061126181404,0), 
  (362917800,142613615745308,0), (363819719,185182970572954,0), (365180400,73991461394558,0), (365210759,92645527299679,1), (367133760,164835557036858,1), (368569199,215997358001779,1), 
  (370381680,37904104238708,0), (370818000,40020843338183,0), (370875960,78627379731608,1), (371290799,76373109112654,1), (371422800,163237581607808,1), (372324719,195494953504204,1), 
  (372475919,200971762216579,0), (372956519,5695541952454,0), (373783680,46153690583708,0), (374176800,90513549602183,0), (374176919,203034158802829,0), (374277960,86876966076608,0), 
  (375921000,52395222855683,1), (376282919,126185333624704,1), (376525800,175611961125308,1), (378094799,84622695457654,0), (378788400,106989806774558,1), (380741760,197833902416858,0), 
  (380829719,205806936435454,1), (380980919,211283745147829,1), (381461519,16007524883704,0), (382220759,113269493162179,1), (383891400,119364186292058,0), (383921759,115331889748429,0), 
  (384483960,111625725111608,1), (385579199,236621323864279,1), (387280199,476914738654,1), (387784800,123511894982183,0), (387885960,119875311456608,1), (388300799,96997074975154,0), 
  (389529000,85393568235683,0), (390133800,208610306505308,1), (391186800,131761481327183,0), (391186919,223658124665329,0), (392426759,125643872679679,0), (392931000,93643154580683,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 531179706366656, [
  (15905279,24930692716603,0), (16170840,1870115068781306,0), (19090199,194108102593078,0), (25612319,1633201299984928,1), (30618000,438371859985406,0), (31214279,1073659356824728,0), 
  (37324919,1271751566840428,1), (45489600,454546941783281,1), (56570519,2038874708500303,1), (74079479,151149363795103,0), (76107600,361739095402031,1), (80326199,101300256211828,1), 
  (80468640,1246446341099306,1), (92194200,1871531247770531,0), (111086640,1153638494718056,1), (112713120,1317948648650981,1), (113869919,83811133160428,1), (117806519,1946066862119053,0), 
  (122472000,159948320841656,0), (122812200,1778723401389281,1), (133115519,850934274820303,1), (135315479,58341517413853,0), (141562199,8492409830578,1), (141704640,1060830648336806,0), 
  (148084319,1447585607222428,0), (151972200,1179891821167406,0), (153430200,1685915555008031,1), (153686279,888043664062228,0), (156871199,1057221073938703,1), (173949120,1132332955888481,0), 
  (175786319,895157950191178,0), (179042519,1853259015737803,1), (196551479,2109394922439478,0), (204567120,1039525109507231,1), (209320319,1354777760841178,1), (211860479,1014262335140728,0), 
  (213208200,994276128404906,1), (214666200,1500299862245531,0), (218107199,964413227557453,1), (236341919,2042056691804803,0), (237022319,802350103809928,0), (243826200,901468282023656,1), 
  (270556319,1261969914459928,0), (275124600,1902349345330781,0), (275902200,1314684169483031,0), (276158279,702427971299728,0), (285865319,166837327161178,0), (307041840,988440528159431,1), 
  (321489000,1700558570770406,1), (336360600,1716733652568281,0), (340579199,778797534794953,0), (340721640,457579646858681,1), (371339640,364771800477431,1), (378059519,479702889295303,1), 
  (382725000,1514942878007906,0), (395568479,735838795996978,1), (397596600,1531117959805781,0), (408337319,2125082885805553,1), (412225200,391025126926781,0), (413683200,897048860767406,1), 
  (413939279,1565540942645353,1), (432575640,179156107714931,0), (439295519,386895042914053,1), (443961000,1329327185245406,1), (454604519,1435623707022178,0), (456804479,643030949615728,0), 
  (463051199,593181842032453,0), (463193640,86348261333681,0), (464820120,250658415266606,0), (469573319,2032275039424303,0), (474579000,1236519338864156,1), (474919200,711433168004906,0), 
  (496594919,575692718981053,0), (497275319,1479847382393053,1), (500531519,294087196532803,1), (505537200,618625321623656,0), (506058840,385189526681306,1), (515840519,1342815860640928,0), 
  (518040479,550223103234478,1), (524287199,500373995651203,1), (526056120,65042722504106,0), (534697200,19793741401781,1), (536155200,525817475242406,1), (536411279,1379925249882853,0), 
  (546118319,844334605744303,1), (557830919,482884872599803,1), (558511319,1387039536011803,1), (567294840,199573833918806,1), (573820319,291906948713053,0), (592045319,1846659346661803,1), 
  (594585479,1506143920961353,1), (597647279,1287117403501603,0), (612956279,191984816202853,1), (627231600,835059111946406,0), (628530840,13958141156306,1), (635056319,199099102331803,1), 
  (655821479,1413336074580103,0), (657849600,742251265565156,1), (662068199,1363486966996828,1), (663837120,1791268665195356,1), (668590319,658718912981803,0), (673596000,633268337386031,0), 
  (674192279,99176969821603,1), (680302919,297269179837303,1), (692828640,1534150664881181,0), (699548519,1064392321497178,0), (717057479,1320528228198853,0), (719085600,556635572802656,1), 
  (725073120,1605652972432856,1), (734832000,447652644623531,1), (754064640,1348534972118681,1), (755691120,1512845126051606,1), (756847919,1253189997564178,0), (757528319,13483409569303,0), 
  (764332200,1467596144949281,1), (765450000,354844798242281,0), (776093519,2020313139224053,0), (784540199,1177871274234328,1), (784682640,1255727125737431,1), (791062319,473103220219303,1), 
  (793602479,132587794518853,0), (796068000,262036951861031,1), (796929840,1647376237466306,1), (815300640,1162919279356181,0), (825568200,1281980452186781,0), (826686000,169229105479781,1), 
  (827547840,1554568391085056,1), (845776199,1085063427853078,1), (854838479,39779948137603,1), (856186200,1189172605805531,1), (857644200,1695196339646156,0), (861085199,2133792091961203,1), 
  (879319919,1067574304801678,0), (886804200,1096364759424281,0), (888262200,1602388493264906,1), (895309319,876596380914928,0), (918102600,2097245822731406,0), (940555919,974766458420428,1), 
  (948720600,2004437976350156,1), (956545319,783788534533678,0), (980372279,1778998989322228,1), (980637840,1090529159178806,0), (983557199,1948176399198703,0), (983699640,652476124259306,1), 
  (985326120,816786278192231,0), (995085000,1802647201789781,0), (995681279,683866402023478,0), (1014317640,559668277878056,1), (1025703000,1709839355408531,1), (1038546479,1905217660400728,1), 
  (1044793199,1855368552817453,1), (1046562120,631170585429731,1), (1056661200,1091945338168031,0), (1071192600,1633206590825156,0), (1077180120,538362739048481,0), (1078336919,1837879429766053,0), 
  (1082273519,1556273907317803,1), (1097582519,461141320019053,1), (1099782479,1812409814019478,1), (1106029199,1762560706436203,1), (1107798120,445554892667231,1), (1112551319,1057792652421178,0), 
  (1115091479,717277226720728,0), (1117557000,1431415816264781,0), (1117897200,906329645405531,0), (1136789640,188436892353056,1), (1138416120,352747046285981,1), (1139572919,1745071583384803,1), 
  (1140253319,505364995389928,1), (1169034120,259939199904731,1), (1176327479,624469380339478,1), (1177675200,214690218802406,0), (1179133200,720713952643031,0), (1189096319,2013713470148053,0), 
  (1208293200,121882372421156,1), (1210272840,394470311319431,1), (1216798319,1461285813116803,1), (1220054519,275525627256553,1), (1235023319,872176959658678,1), (1240625279,312635016498478,0), 
  (1240890840,301662464938181,0), (1250332319,1920905623766803,0), (1270209600,1029955589347031,1), (1298799479,438853687576978,0), (1301861279,219827170117228,0), (1305188640,1821854988663056,1), 
  (1311568319,1828097777385553,0), (1331445600,844339896584531,1), (1335806640,1729047142281806,0), (1342526519,89909934494053,1), (1360035479,346045841195728,0), (1362063600,751532050203281,1), 
  (1366282199,296196733612453,1), (1376692200,1755300468731156,1), (1384516919,1373840197859803,0), (1392681600,658724203822031,0), (1397042640,1543431449519306,1), (1398669120,1707741603452231,1), 
  (1399825919,278707610561053,0), (1403762519,2140963339519678,0), (1407310200,1662492622349906,0), (1408428000,549741275642906,1), (1408768200,24655104783656,0), (1419071519,1045830752220928,1), 
  (1427660640,1450623603138056,1), (1434040319,1642482084623053,1), (1436580479,1301966658922603,1), (1439046000,456933429261656,0), (1439642279,1082940141462853,1), (1439907840,1842272714866931,1), 
  (1458278640,1357815756756806,0), (1461061919,185899764179803,0), (1461742319,1090054427591803,0), (1470004200,1982900663428031,1), (1480307519,953022905839678,1), (1488754199,110581040849953,1), 
  (1488896640,1265007910375556,1), (1490523120,1429318064308481,0), (1497816479,1209158812541353,0), (1499164200,1384069083206156,1), (1500622200,1890092817046781,1), (1500878279,990132295081603,0), 
  (1510585319,454541650943053,0), (1522297919,93091917798553,1), (1531761840,1563849175723181,1), (1556512319,1456866391860553,0), (1561080600,148281048725156,1), (1561858200,1704477124284281,0), 
  (1565299199,1066501858576828,1), (1583533919,284071417303,1), (1599523319,1953167398937428,1), (1602779519,767407213077178,0), (1607445000,2090351525571656,0), (1620288479,1023543119778853,1), 
  (1623615840,1285425636579431,1), (1626535199,973694012195578,0), (1628304120,1011682755592856,0), (1652934600,2013718760988281,0), (1657295640,754564755278681,0), (1658922120,918874909211606,0), 
  (1660759319,1860359552556178,0), (1664015519,674599366695928,0), (1687771199,880886165814328,1), (1699895279,1760437420045978,1), (1714170600,1828103068225781,1), (1720158120,733259216449106,1), 
  (1725251519,581791520314678,1), (1728799200,688010235346781,0), (1729917000,1719120140046656,0), (1742760479,837927427016353,0), (1749149640,476141216134931,0), (1755529319,83310265418053,1), 
  (1759417200,595202388965531,0), (1760535000,1626312293665406,0), (1761131279,1667629573664728,0), (1764316199,1836806983541203,1), (1779767640,383333369753681,0), (1781394120,547643523686606,1), 
  (1782550919,770589196381678,1), (1791153000,1533504447284156,0), (1792014840,774982481482556,0), (1801796519,1537712338041553,1), (1810385640,290525523372431,0), (1812012120,454835677305356,0), 
  (1816765319,2134363670443678,0), (1819305479,1793848244743228,1), (1822111200,915610430043656,1), (1822367279,1574821727283478,1), (1832074319,1039231083144928,0), (1844467319,1581936013412428,0), 
  (1851271200,316778849821781,1), (1853250840,589366788720056,0), (1878001319,2041555824062428,0), (1883347200,729994737281156,1), (1883603279,1482013880902228,1), (1886788199,1651191290778703,0), 
  (1898912279,386881293603478,0), (1905022919,584973503619178,1), (1924268519,1352096645279053,1), (1928934000,1115869138568531,0), (1941777479,1608232551980728,1), (1948024199,1558383444397453,1), 
  (1948166640,2016751466063681,0), (1954546319,853615390382428,1), (1966258919,492165657237928,0), (1974423600,1039236373985156,0), (1978784640,1923943619682431,0), (1980411120,2088253773615356,1), 
  (1982248319,301187733351178,0), (1985504519,1259288798897803,0), (2003013479,1515424705599478,1), (2005041600,946428527603906,0), (2015782319,760807544001178,0), (2021128200,312359428565531,0), 
  (2027494919,399357810856678,0), (2041647120,1902638080852856,1), (2046740519,1166480952516553,0), (2064249479,1422616859218228,0), (2070638640,1645520080538681,1), (2072265120,1809830234471606,1), 
  (2077018319,667999697619928,0), (2080906200,1764581253369281,1), (2082024000,651829906662281,1), (2082620279,108457754459728,0), (2085805199,277635164336203,1), (2101256640,1552712234157431,1), 
  (2102883120,1717022388090356,0), (2104720319,115572040588678,1), (2107976519,1073673106135303,0), (2113503840,1944361345886306,0), (2123285519,2122401770243428,1), (2140794479,234676425538228,0), 
  (2143600200,2084989294447406,1), (2144121840,1851553499505056,0), (2147041199,184827317954953,0), (2153563319,1623920515346803,1), (2165275919,1262470782202303,1), (2165956319,22764194207428,0), 
  (2174218200,1992181448066156,0), (2174739840,1758745653123806,1), (2202030479,141868579156978,1), (2204058600,343177526125781,0), (2204836200,1899373601684906,0), (2214799319,1531112668965553,0), 
  (2226511919,1169662935821053,1), (2245757519,1936786077480928,0), (2250423000,141386751565406,1), (2263266479,49060732775728,1), (2265294600,157561833363281,0), (2266328279,1973895466722853,1), 
  (2266593840,1480322113980056,0), (2269655640,1042269079060556,0), (2276035319,1438304822584303,1), (2281041000,48578905184156,1), (2287747919,1076855089439803,1), (2300273640,949461232679306,0), 
  (2303737319,885877165553053,0), (2306993519,1843978231099678,0), (2324502479,2100114137801353,0), (2332518120,1020963540230981,1), (2341159200,975714559128656,0), (2342277000,2006824463828531,0), 
  (2342617200,1481738292969281,1), (2361509640,763845539916806,1), (2363136120,928155693849731,1), (2364292919,2032775907166678,0), (2371777200,882906712747406,0), (2372895000,1914016617447281,0), 
  (2373235200,1388930446588031,0), (2393754120,835347847468481,1), (2401047479,912173704121353,0), (2402395200,790098866366156,0), (2403513000,1821208771066031,1), (2403853200,1296122600206781,1), 
  (2407294199,862324596538078,0), (2422745640,578229847154306,0), (2429465519,1658362538337178,1), (2433013200,697291019984906,0), (2444774519,563229951038428,0), (2446974479,1914498445038853,1), 
  (2453221199,1864649337455578,0), (2459743319,1159881283440553,0), (2462283479,819365857740103,0), (2463631200,604483173603656,0), (2465345279,600339340280353,0), (2465610840,877071112501931,1), 
  (2494249200,511675327222406,0), (2495707200,1017699061063031,1), (2502754319,1656182290517428,1), (2506010519,470422104657178,1), (2520979319,1067073437059303,1), (2525547600,1512556390529531,1), 
  (2526325200,924891214681781,1), (2526846840,691455419739431,1), (2529766199,676708903775578,0), (2548000919,1754352368022928,1), (2557464840,598647573358181,0), (2586783600,1326940697767031,0), 
  (2587817279,414723647517853,1), (2591002199,583901057394328,1), (2592771120,232096845990356,0), (2602530000,1217957769587906,0), (2603126279,1463452311625978,1), (2617401600,1234132851385781,1), 
  (2621762640,2118840097083056,1), (2623389120,139288999609106,0), (2652238199,491093211013078,0), (2652380640,2026032250701806,1), (2662648200,1232172125531,1), (2663766000,1032342076825406,0), 
  (2670472919,1568736675260428,1), (2682998640,1933224404320556,1), (2685781919,473604087961678,1), (2689718519,191998565513428,0), (2694384000,939534230444156,1), (2694724200,414448059584906,1), 
  (2707227479,448134472215103,0), (2713474199,398285364631828,1), (2713616640,1840416557939306,1), (2719996319,1837378562023678,1), (2722536479,1496863136323228,1), (2725342200,321640213203656,0), 
  (2725598279,1277836618863478,0), (2728783199,1447014028739953,0), (2747017919,380796241580428,0), (2747698319,1284950904992428,1), (2755620000,753918537681656,0), (2755960200,228832366822406,1), 
  (2756481840,2139257823286931,0), (2766263519,1147919383240303,0), (2774710199,305477518250578,0), (2774852640,1654800865176806,1), (2776479120,1819111019109731,0), (2781232319,1744570715642428,0), 
  (2783772479,1404055289941978,0), (2785120200,1773862038007406,1), (2815738200,1681054191626156,1), (2817196200,43216674059906,1), (2824243319,97010471312428,1), (2827499519,1055111536859053,1), 
  (2845008479,1311247443560728,1), (2847036600,538074003526406,0), (2857777319,556630281962428,0), (2869489919,195180548817928,0), (2877654600,445266157145156,0), (2878953840,1768026437761931,0), 
  (2885479319,4202624931178,0), (2888735519,962303690477803,0), (2906244479,1218439597179478,0), (2908272600,352458310763906,1), (2909571840,1675218591380681,1), (2912633640,1237165556461181,0), 
  (2914260120,1401475710394106,0), (2919013319,463822435581178,1), (2924019000,243475382584781,1), (2930725919,102372702436678,1), (2938890600,259650464382656,1), (2943251640,1144357710079931,0), 
  (2946715319,2055256029956803,0), (2949971519,869495844096553,1), (2954637000,150667536203531,1), (2967480479,1125631750798228,0), (2973869640,1051549863698681,1), (2980249319,371014589199928,0), 
  (2984137200,1170611036529281,0), (2985255000,57859689822281,1), (3004487640,958742017317431,1), (3007951319,1962448183575553,0), (3011207519,776687997715303,0), (3014755200,1077803190148031,0), 
  (3015873000,2108913094847906,1), (3028716479,1032823904416978,1), (3034963199,982974796833703,0), (3035105640,865934170936181,1), (3044025479,2081552568525103,1), (3046491000,2016105248466656,1), 
  (3046831200,1491019077607406,1), (3065723640,773126324554931,1), (3067350120,937436478487856,1), (3069187319,1869640337194303,0), (3075991200,892187497385531,0), (3089952479,940016058035728,1), 
  (3096341640,680318478173681,1), (3102721319,185398896437428,0), (3105261479,1988744722143853,1), (3108067200,1305403384844906,0), (3108588840,1071967589902556,0), (3118030319,1234127560545553,0), 
  (3130423319,1776832490813053,0), (3138685200,1212595538463656,1), (3139206840,979159743521306,0), (3169303200,1119787692082406,0), (3169559279,1676910358302853,0), (3169824840,886351897140056,0), 
  (3190978919,779869981019803,0), (3200442840,793544050758806,0), (3206968319,588892057133053,1), (3227733479,1803129029381353,1), (3229761600,1521837175167656,0), (3233980199,1753279921798078,0), 
  (3240502319,1048511867783053,1), (3245508000,1412854246988531,1), (3246104279,488969924622853,1), (3252214919,687062134638553,0), (3260379600,1429029328786406,0), (3264740640,169875323076806,0), 
  (3266367120,334185477009731,1), (3271460519,1454185276298428,0), (3288969479,1710321183000103,0), (3290997600,1336221482405156,1), (3295358640,77067476695556,0), (3296985120,241377630628481,0), 
  (3305626200,196128649526156,1), (3307084200,702152383366781,1), (3307340279,396162078241603,0), (3327603120,148569784247231,0), (3328759919,1642982952365428,1), (3329440319,403276364370553,0), 
  (3332696519,1361377429917178,1), (3337362000,1134430707844781,0), (3350205479,1617513336618853,0), (3356594640,2035313035339931,0), (3358221120,55761937865981,1), (3362974319,862896175020553,1), 
  (3367980000,1041622861463531,0), (3368320200,516536690604281,0), (3368576279,303354231860353,0), (3387212640,1942505188958681,1), (3388839120,2106815342891606,1), (3390676319,310468517989303,0), 
  (3398598000,948815015082281,0), (3409241519,173436996237178,0), (3411441479,1524705490237603,1), (3417688199,1474856382654328,1), (3417830640,1849697342577431,1), (3426750479,429572902938853,0), 
  (3428098200,1968758515408031,1), (3429556200,330920997841781,0), (3432997199,379723795355578,1), (3451231919,1457367259602928,0), (3451912319,217660671608053,0), (3467221319,1266389335716178,0), 
  (3487986479,336765056557603,0), (3490014600,732970480927031,0), (3491313840,2055730761543806,1), (3494233199,286915948974328,0), (3520632600,640162634545781,0), (3536379000,531179706366656,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 1, [
  (160234319,340403258357663,0), (162009839,364967383793513,0), (163053119,66428603278538,0), (163733519,1922379291244913,0), (166630079,1492994214549338,1), (190852319,247595411976413,0), 
  (192627839,272159537412263,0), (193671119,2117482008304163,0), (197248079,1400186368168088,0), (222831119,1722827690121038,0), (224289119,2024674161922913,1), (227866079,1307378521786838,0), 
  (229369439,1875879122880263,1), (253863839,86543844649763,1), (255587519,1643955752101163,1), (258484079,1214570675405588,1), (259987439,1783071276499013,0), (284481839,2137597249675388,0), 
  (285525119,1839058469160413,0), (286205519,1551147905719913,1), (289102079,1121762829024338,1), (313324319,2020225277858288,1), (315099839,2044789403294138,0), (316823519,1458340059338663,0), 
  (454604519,1040704750623038,0), (459004439,1179820275020888,0), (483084119,933960995880413,1), (485222519,947896904241788,0), (512341319,1416974276380163,1), (513702119,841153149499163,0), 
  (514116839,1441538401816013,0), (515160119,1142999621301038,0), (544320119,748345303117913,0), (544734839,1348730555434763,1), (549355079,332896134783713,0), (550858439,901396735877138,0), 
  (573577319,1231358583617663,0), (574938119,655537456736663,1), (575352839,1255922709053513,0), (576396119,957383928538538,1), (577076519,669473365098038,0), (604195319,1138550737236413,0), 
  (605556119,562729610355413,1), (607014119,864576082157288,1), (610591079,147280442021213,1), (634813319,1045742890855163,1), (636174119,469921763974163,0), (637632119,771768235776038,1), 
  (641209079,54472595639963,0), (642712439,622973196733388,0), (774369839,652671707575388,1), (775413119,354132927060413,1), (776093519,66222363619913,1), (803212319,535299735758288,1), 
  (804573119,2103339860284163,1), (804987839,559863861194138,1), (811111439,112530041636513,1), (836649119,168517234297913,0), (837329519,2024467922264288,1), (866223839,374248168431638,0), 
  (872347439,2070775600280888,0), (895066319,256876196614538,1), (896841839,281440322050388,1), (897885119,2126762792942288,1), (898565519,1838852229501788,0), (901462079,1409467152806213,0), 
  (927045119,1732108474759163,1), (929183519,1746044383120538,0), (956302319,71260503852038,0), (957663119,1639300628377913,0), (962698079,1223851460043713,1), (1096902119,1523511791464163,1), 
  (1100479079,806216151328088,1), (1126062119,1128857473281038,1), (1126476839,1729242725597888,1), (1127520119,1430703945082913,1), (1128200519,1142793381642413,0), (1132600439,1281908906040263,0), 
  (1156680119,1036049626899788,0), (1158138119,1337896098701663,1), (1161715079,620600458565588,1), (1163218439,1189101059659013,0), (1187712839,1543627032835388,1), (1189436519,957177688879913,0), 
  (1192333079,527792612184338,0), (1193836439,1096293213277763,1), (1216555319,1426255061018288,1), (1217916119,850433934137288,1), (1218330839,1450819186454138,1), (1219374119,1152280405939163,0), 
  (1220054519,864369842498663,0), (1247173319,1333447214637038,1), (1248948839,1358011340072888,0), (1250672519,771561996117413,0), (1280610119,966664713176663,0), (1281290519,678754149736163,1), 
  (1285690439,817869674134013,1), (1417347839,847568184976013,1), (1418391119,549029404461038,1), (1421968079,1975595015731838,1), (1446190319,730196213158913,1), (1447551119,154375086277913,1), 
  (1447965839,754760338594763,1), (1449689519,168310994639288,1), (1479627119,363413711698538,1), (1480307519,75503148258038,1), (1483204079,1789979322969338,1), (1484707439,214618672655888,0), 
  (1507426319,544580520396413,0), (1510245119,270605865317288,1), (1513822079,1697171476588088,1), (1540863119,177798018936038,0), (1544440079,1604363630206838,0), (1545943439,29002979893388,1), 
  (1570023119,1927004952159788,0), (1570437839,383528953069763,1), (1572161519,1940940860521163,1), (1575058079,1511555783825588,1), (1576561439,2080056384919013,0), (1605676079,1418747937444338,1), 
  (1738836839,2016947049379763,1), (1767679319,1899575077562663,1), (1769454839,1924139202998513,0), (1775578439,1476805383440888,0), (1828915319,1713959384800163,1), (1830276119,1138138257919163,1), 
  (1830690839,1738523510236013,1), (1835311079,722689089584963,1), (1859533319,1621151538418913,0), (1861308839,1645715663854763,1), (1862352119,1347176883339788,1), (1863032519,1059266319899288,0), 
  (1891512119,952522565156663,0), (1891926839,1552907817473513,1), (1892970119,1254369036958538,1), (1893650519,966458473518038,1), (1898050439,1105573997915888,1), (1922130119,859714718775413,1), 
  (1922544839,1460099971092263,0), (1927165079,444265550441213,0), (1928668439,1012766151534638,0), (2061369119,743925881861663,1), (2062049519,456015318421163,1), (2064946079,26630241725588,1), 
  (2089168319,925092690559538,0), (2090529119,349271563678538,1), (2090943839,949656815995388,1), (2095564079,2077683646751213,1), (2119786319,832284844178288,1), (2122605119,558310189099163,1), 
  (2127685439,409515150056513,1), (2150404319,739476997797038,0), (2156800079,1892067953988713,1), (2158303439,316707303675263,0), (2181022319,646669151415788,0), (2182797839,671233276851638,1), 
  (2183841119,372694496336663,1), (2184521519,84783932896163,1), (2188921439,223899457294013,1), (2213001119,2121901429560413,0), (2213415839,578425430470388,1), (2215139519,2135837337921788,1), 
  (2218036079,1706452261226213,1), (2219539439,131091610912763,0), (2244033839,485617584089138,0), (2245757519,2043029491540538,0), (2248654079,1613644414844963,1), (2381814839,67982275373513,0), 
  (2383538519,1625394182824913,1), (2412432839,2119035680399138,1), (2413476119,1820496899884163,1), (2417053079,1103201259748088,1), (2442636119,1425842581701038,1), (2471893319,1908855862200788,0), 
  (2474712119,1634881207121663,0), (2478289079,917585566985588,0), (2502511319,1816048015819538,1), (2503872119,1240226888938538,0), (2504286839,1840612141255388,1), (2505330119,1542073360740413,1), 
  (2508907079,824777720604338,1), (2510410439,1393278321697763,0), (2533129319,1723240169438288,1), (2534490119,1147419042557288,1), (2534904839,1747804294874138,1), (2536628519,1161354950918663,0), 
  (2539525079,731969874223088,1), (2565108119,1054611196176038,1), (2566566119,1356457667977913,0), (2571646439,1207662628935263,0), (2703303839,1237361139777263,0), (2705027519,650911795821788,0), 
  (2732146319,1119989167960163,0), (2733921839,1144553293396013,1), (2735645519,558103949440538,1), (2762764319,1027181321578913,0), (2769160079,35911026363713,0), (2795157839,958937600633513,1), 
  (2796881519,372488256678038,0), (2799778079,2086964431389338,0), (2824000319,841565628816413,0), (2826819119,567590973737288,0), (2827499519,279680410296788,0), (2830396079,1994156585008088,0), 
  (2854618319,748757782435163,0), (2855979119,172936655554163,1), (2856393839,773321907871013,1), (2858117519,186872563915538,1), (2862517439,325988088313388,1), (2886597119,80128809172913,1), 
  (2888055119,381975280974788,0), (3025836119,2108201223666038,1), (3029413079,1390905583529963,0), (3053635319,145506780957038,0), (3054996119,1713546905482913,1), (3055410839,170070906392888,0), 
  (3057134519,1727482813844288,0), (3060031079,1298097737148713,1), (3061534439,1866598338242138,0), (3085614119,1620739059101663,0), (3086028839,77263060011638,0), (3114871319,2103752339601413,0), 
  (3116646839,2128316465037263,0), (3118370519,1541867121081788,0), (3122770439,1680982645479638,0), (3147264839,2035508618656013,0), (3148308119,1736969838141038,0), (3148988519,1449059274700538,0), 
  (3176107319,1918136646838913,0), (3177468119,1342315519957913,0), (3178926119,1644161991759788,1), (3184006439,1495366952717138,1), (3208500839,1849892925893513,0), (3209544119,1551354145378538,0), 
  (3210224519,1263443581938038,0), (3213121079,834058505242463,1), (3346281839,1432257617177888,0), (3347325119,1133718836662913,1), (3350902079,416423196526838,0), (3352405439,984923797620263,1), 
  (3376899839,1339449770796638,0), (3377943119,1040910990281663,0), (3378623519,753000426841163,1), (3383023439,892115951239013,0), (3405742319,1222077798979538,0), (3407103119,646256672098538,0), 
  (3407517839,1246641924415388,1), (3408561119,948103143900413,0), (3409241519,660192580459913,1), (3436360319,1129269952598288,0), (3437721119,553448825717288,1), (3438135839,1153834078034138,0), 
  (3439859519,567384734078663,0), (3468753839,1061026231652888,0), (3470477519,474576887697413,1), (3497596319,943654259835788,0), (3499371839,968218385271638,1), (3500415119,669679604756663,0), 
  (3501095519,381769041316163,0), (3503992079,2096245216027463,1), (3529575119,275025286573538,0), (3529989839,875410538890388,0), (3531033119,576871758375413,0), (3536113439,428076719332763,1), 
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

private def list22_0 : List ℕ := [140310, 141668, 149100, 149760, 158130, 158550, 158678, 159000, 168000, 168128, 169554, 170018, 177030, 177450, 177578, 177900, 178110, 186480, 186900, 187350, 188454, 195930, 196350, 196800, 197904, 198368, 338550, 339654, 347550, 347678, 348000, 348210, 349568, 357000, 357450, 358554, 359018, 366578, 367110, 368004]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,2),(2,0,20),(7,0,53),(18,0,191),(8,0,163),(16,0,401),(19,0,136),(13,0,83),(3,0,350),(4,0,355),(9,0,356),(10,0,349),(20,0,129),(21,0,142),(11,0,176),(12,0,171),(17,0,193),(22,0,75),(23,0,65),(24,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,23),(7,51,25),(18,122,330),(8,455,119),(16,314,193),(19,34,181),(14,0,53),(5,0,2),(6,0,5),(9,63,411),(10,268,169),(20,2,137),(21,504,122),(11,231,414),(12,159,325),(17,318,2),(22,326,415),(23,210,277),(24,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,10,14),(7,35,133),(18,247,114),(8,25,253),(16,106,3),(19,150,297),(13,177,278),(3,153,290),(4,265,32),(9,435,368),(10,184,103),(20,70,221),(21,259,403),(11,437,162),(12,45,286),(17,240,451),(22,434,21),(23,341,419),(24,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,14),(7,134,111),(18,137,25),(8,41,274),(16,495,418),(19,170,311),(13,137,245),(3,221,6),(4,297,81),(9,385,305),(10,210,129),(20,12,155),(21,6,155),(11,69,314),(12,496,233),(17,207,420),(22,256,387),(23,5,78),(24,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,22,20),(7,15,78),(18,378,344),(8,472,263),(16,115,38),(19,400,21),(13,144,274),(3,367,299),(4,37,349),(9,282,227),(10,331,272),(20,372,527),(21,204,344),(11,316,104),(12,264,53),(17,234,462),(22,120,282),(23,183,259),(24,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,31,8),(7,6,33),(18,386,355),(8,65,374),(16,92,15),(19,314,469),(13,10,147),(3,11,322),(4,194,131),(9,378,315),(10,390,333),(20,88,244),(21,266,417),(11,497,300),(12,18,337),(17,454,153),(22,160,322),(23,347,427),(24,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,24,32),(7,34,97),(18,379,351),(8,317,127),(16,387,327),(19,227,378),(14,72,136),(5,12,144),(6,33,15),(9,209,154),(10,196,135),(20,241,395),(21,200,342),(11,30,344),(12,114,432),(17,289,517),(22,156,315),(23,13,91),(24,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,14),(7,112,111),(18,282,254),(8,279,96),(16,493,442),(19,368,521),(13,187,20),(3,67,25),(4,328,288),(9,51,437),(10,163,107),(20,166,320),(21,495,132),(11,35,354),(12,72,395),(17,315,25),(22,497,135),(23,457,4),(24,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,19,2),(7,139,91),(18,119,190),(8,106,498),(16,73,30),(19,476,105),(13,146,6),(3,225,345),(4,119,232),(9,301,266),(10,145,113),(20,100,266),(21,274,435),(11,38,435),(12,1,401),(17,147,382),(22,420,86),(23,352,439),(24,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,26),(7,5,154),(18,113,185),(8,357,240),(16,373,338),(19,390,18),(14,135,70),(5,106,1),(6,8,57),(9,143,113),(10,401,372),(20,257,418),(21,205,353),(11,84,483),(12,89,489),(17,506,222),(22,417,81),(23,15,97),(24,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,16,17),(7,13,104),(18,69,144),(8,329,224),(16,95,49),(19,42,214),(15,0,45),(3,44,190),(4,126,275),(9,406,375),(10,142,111),(20,229,389),(21,316,489),(11,100,510),(12,290,185),(17,325,52),(22,121,339),(23,16,99),(24,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,5),(7,129,40),(18,148,236),(8,68,477),(16,275,238),(19,525,168),(14,62,143),(5,124,27),(6,65,128),(9,302,270),(10,436,412),(20,45,211),(21,516,167),(11,415,309),(12,83,503),(17,435,156),(22,35,252),(23,225,304),(24,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,31,8),(7,122,33),(18,263,13),(8,39,508),(16,89,66),(19,200,362),(13,113,293),(3,72,355),(4,260,174),(9,155,142),(10,296,284),(20,399,40),(21,213,370),(11,424,378),(12,216,177),(17,141,390),(22,109,358),(23,188,278),(24,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,7,29),(7,113,148),(18,268,24),(8,145,110),(16,56,42),(19,104,284),(13,275,168),(3,81,1),(4,49,332),(9,235,226),(10,358,346),(20,113,292),(21,278,453),(11,89,53),(12,497,453),(17,358,95),(22,152,394),(23,358,448),(24,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,20),(7,138,53),(18,264,20),(8,398,362),(16,364,352),(19,17,197),(14,56,146),(5,38,11),(6,133,100),(9,73,64),(10,160,150),(20,270,437),(21,208,365),(11,137,99),(12,67,28),(17,191,445),(22,147,389),(23,24,107),(24,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,2),(7,58,69),(18,160,322),(8,358,321),(16,472,463),(19,174,340),(13,156,37),(3,145,71),(4,188,113),(9,369,357),(10,130,121),(20,196,365),(21,506,161),(11,142,118),(12,24,510),(17,226,479),(22,487,207),(23,466,25),(24,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,29),(7,54,127),(18,162,326),(8,161,128),(16,462,454),(19,118,298),(13,238,125),(3,149,80),(4,78,6),(9,181,174),(10,387,379),(20,51,228),(21,22,189),(11,242,211),(12,431,397),(17,331,67),(22,505,228),(23,19,106),(24,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,19,2),(7,95,91),(18,400,248),(8,83,118),(16,68,87),(19,356,8),(13,246,159),(3,292,14),(4,192,274),(9,85,94),(10,54,68),(20,413,61),(21,217,384),(11,484,516),(12,194,235),(17,354,106),(22,373,126),(23,192,285),(24,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,28,23),(7,87,48),(18,6,260),(8,179,218),(16,41,57),(19,276,457),(13,115,25),(3,302,27),(4,345,59),(9,172,182),(10,114,126),(20,127,312),(21,283,464),(11,152,190),(12,471,518),(17,59,320),(22,407,164),(23,364,460),(24,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,29),(7,32,127),(18,299,153),(8,399,448),(16,461,474),(19,327,508),(13,283,203),(3,369,101),(4,112,213),(9,292,307),(10,340,353),(20,210,387),(21,510,172),(11,207,260),(12,7,51),(17,431,181),(22,220,506),(23,470,35),(24,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,25,5),(7,119,62),(18,350,212),(8,412,468),(16,59,84),(19,372,23),(15,67,47),(3,118,237),(4,360,97),(9,261,278),(10,110,124),(20,256,434),(21,324,514),(11,226,279),(12,255,296),(17,233,510),(22,110,406),(23,30,118),(24,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,7,29),(7,68,148),(18,136,79),(8,123,230),(16,51,104),(19,516,186),(13,79,17),(3,147,33),(4,116,3),(9,8,50),(10,263,299),(20,428,84),(21,220,400),(11,28,139),(12,175,287),(17,55,330),(22,95,430),(23,196,295),(24,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,16,17),(7,59,104),(18,143,87),(8,214,342),(16,29,74),(19,436,90),(13,248,191),(3,156,50),(4,266,161),(9,104,140),(10,322,361),(20,141,339),(21,289,478),(11,217,332),(12,446,59),(17,270,31),(22,137,468),(23,367,469),(24,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,23),(7,3,25),(18,42,388),(8,442,58),(16,450,481),(19,494,155),(13,123,59),(3,219,122),(4,31,309),(9,225,255),(10,99,132),(20,222,412),(21,513,184),(11,276,388),(12,502,112),(17,133,411),(22,478,278),(23,472,43),(24,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,13,32),(7,93,120),(18,88,47),(8,453,80),(16,43,102),(19,6,204),(15,26,11),(3,342,267),(4,286,201),(9,202,234),(10,315,359),(20,268,459),(21,329,10),(11,280,423),(12,230,349),(17,448,209),(22,374,174),(23,34,128),(24,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,20),(7,49,53),(18,173,128),(8,182,314),(16,231,282),(19,487,148),(14,118,87),(5,93,59),(6,124,94),(9,105,146),(10,170,209),(20,83,283),(21,15,199),(11,63,203),(12,14,165),(17,41,323),(22,287,91),(23,235,330),(24,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,24,32),(7,81,97),(18,140,292),(8,20,307),(16,256,181),(19,289,79),(13,46,80),(3,227,137),(4,41,324),(9,110,41),(10,74,13),(20,430,230),(21,66,371),(11,97,412),(12,172,463),(17,217,178),(22,124,12),(23,14,174),(24,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,31,8),(7,6,33),(18,196,355),(8,29,331),(16,368,303),(19,328,126),(15,9,17),(3,352,276),(4,290,217),(9,80,9),(10,294,234),(20,477,276),(21,399,210),(11,124,428),(12,400,201),(17,20,507),(22,20,451),(23,100,256),(24,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,22,20),(7,106,78),(18,390,234),(8,346,208),(16,341,298),(19,392,203),(13,11,58),(3,23,96),(4,197,271),(9,366,320),(10,58,18),(20,363,175),(21,350,177),(11,108,488),(12,96,470),(17,53,29),(22,39,503),(23,445,89),(24,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,11),(7,131,140),(18,385,229),(8,102,473),(16,120,70),(19,304,108),(14,73,100),(5,16,42),(6,36,76),(9,198,158),(10,310,273),(20,519,328),(21,287,103),(11,157,20),(12,186,42),(17,402,377),(22,33,496),(23,105,266),(24,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,26),(7,52,154),(18,286,121),(8,60,434),(16,242,192),(19,454,262),(13,190,243),(3,82,163),(4,336,50),(9,39,442),(10,280,242),(20,439,250),(21,68,387),(11,166,29),(12,150,9),(17,426,406),(22,388,312),(23,20,182),(24,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,20),(7,49,53),(18,287,128),(8,361,228),(16,230,184),(19,408,216),(13,265,26),(3,89,171),(4,225,317),(9,298,260),(10,89,49),(20,304,104),(21,101,428),(11,263,125),(12,21,416),(17,24,1),(22,402,337),(23,102,262),(24,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,23),(7,96,25),(18,16,276),(8,303,184),(16,10,477),(19,445,256),(14,142,20),(5,31,79),(6,93,141),(9,367,325),(10,356,317),(20,307,110),(21,86,410),(11,475,358),(12,184,56),(17,344,321),(22,199,136),(23,310,483),(24,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,10,14),(7,82,133),(18,126,62),(8,383,325),(16,329,308),(19,22,366),(13,148,228),(3,240,116),(4,122,2),(9,287,268),(10,266,250),(20,380,197),(21,355,187),(11,173,109),(12,71,11),(17,263,253),(22,298,276),(23,450,96),(24,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,20),(7,26,53),(18,26,360),(8,103,43),(16,228,207),(19,78,428),(13,19,103),(3,304,191),(4,261,152),(9,416,405),(10,41,23),(20,456,274),(21,75,404),(11,225,168),(12,123,65),(17,128,117),(22,114,78),(23,27,187),(24,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,7,29),(7,113,148),(18,74,24),(8,113,67),(16,344,330),(19,120,474),(15,1,23),(3,56,331),(4,134,38),(9,391,380),(10,259,247),(20,500,319),(21,411,233),(11,236,183),(12,350,315),(17,440,433),(22,5,516),(23,109,276),(24,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,17),(7,70,84),(18,155,99),(8,347,301),(16,506,488),(19,71,420),(14,64,106),(5,128,91),(6,67,28),(9,288,275),(10,112,104),(20,321,135),(21,89,423),(11,21,496),(12,161,116),(17,38,32),(22,463,442),(23,314,495),(24,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,24,32),(7,81,97),(18,267,292),(8,174,197),(16,94,105),(19,96,462),(14,57,110),(5,43,64),(6,134,157),(9,58,68),(10,278,286),(20,15,369),(21,295,133),(11,278,297),(12,143,168),(17,310,316),(22,27,34),(23,111,281),(24,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,8),(7,153,9),(18,168,198),(8,444,474),(16,199,209),(19,206,25),(13,239,42),(3,162,223),(4,86,143),(9,170,176),(10,53,63),(20,331,154),(21,113,460),(11,364,405),(12,499,10),(17,446,453),(22,391,405),(23,110,279),(24,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,28,23),(7,87,48),(18,213,260),(8,152,181),(16,332,342),(19,291,111),(15,35,63),(3,277,359),(4,58,138),(9,321,329),(10,19,28),(20,517,343),(21,416,246),(11,294,327),(12,331,363),(17,138,143),(22,270,284),(23,112,282),(24,0,85),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [368468, 375480, 375900, 376028, 376350, 376560, 384930, 385478, 386010, 395250, 395460, 396818, 536678, 545580, 546128, 548018, 564480, 564900, 565028, 566454, 573930, 574478, 574800, 575010, 583800, 583928, 584250, 584460, 585818, 593250, 593378, 594804, 595268, 735128, 735660, 744578, 744900, 746004, 753900, 762930]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,4,2),(2,15,11),(7,42,140),(18,294,339),(8,386,426),(16,489,505),(19,239,60),(14,128,34),(5,61,103),(6,31,74),(9,222,232),(10,320,334),(20,337,160),(21,94,442),(11,83,120),(12,137,181),(17,251,255),(22,187,208),(23,320,507),(24,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,10,14),(7,35,133),(18,3,114),(8,359,460),(16,325,356),(19,439,275),(13,249,76),(3,309,151),(4,196,36),(9,72,98),(10,175,202),(20,157,525),(21,301,151),(11,90,191),(12,267,351),(17,474,492),(22,255,306),(23,286,475),(24,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,19,2),(7,27,91),(18,12,127),(8,465,62),(16,302,336),(19,348,188),(13,117,247),(3,320,167),(4,357,198),(9,161,189),(10,233,261),(20,408,242),(21,364,215),(11,281,381),(12,22,136),(17,170,185),(22,289,346),(23,461,114),(24,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,26),(7,52,154),(18,5,121),(8,211,311),(16,75,117),(19,268,94),(14,123,37),(5,143,78),(6,109,40),(9,431,17),(10,35,69),(20,25,392),(21,298,146),(11,329,433),(12,117,228),(17,11,26),(22,286,343),(23,119,291),(24,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,8),(7,130,9),(18,306,31),(8,175,277),(16,197,237),(19,412,243),(13,286,124),(3,16,238),(4,117,351),(9,277,312),(10,10,37),(20,484,317),(21,82,436),(11,334,446),(12,74,187),(17,37,56),(22,100,159),(23,38,206),(24,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,2),(7,128,69),(18,308,34),(8,485,84),(16,186,226),(19,361,205),(13,66,206),(3,19,247),(4,8,243),(9,100,136),(10,260,293),(20,342,180),(21,117,474),(11,425,24),(12,479,68),(17,140,155),(22,118,173),(23,116,290),(24,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,31,8),(7,6,33),(18,141,355),(8,400,73),(16,311,369),(19,65,446),(13,82,242),(3,159,177),(4,121,137),(9,443,52),(10,385,429),(20,173,16),(21,305,166),(11,155,333),(12,246,418),(17,164,196),(22,515,71),(23,292,484),(24,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,20),(7,26,53),(18,142,360),(8,251,438),(16,58,131),(19,422,274),(14,38,120),(5,77,90),(6,77,85),(9,374,419),(10,245,300),(20,42,416),(21,303,162),(11,385,52),(12,93,279),(17,219,250),(22,16,108),(23,124,298),(24,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,29),(7,99,127),(18,46,271),(8,12,198),(16,174,239),(19,524,370),(13,207,61),(3,235,274),(4,304,343),(9,33,89),(10,20,76),(20,354,204),(21,121,488),(11,487,163),(12,450,134),(17,352,384),(22,381,477),(23,122,297),(24,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,29),(7,79,127),(18,186,92),(8,252,10),(16,170,267),(19,208,55),(13,257,149),(3,87,287),(4,340,175),(9,152,221),(10,418,52),(20,510,360),(21,91,465),(11,456,199),(12,29,298),(17,461,511),(22,85,234),(23,45,226),(24,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,23),(7,74,25),(18,187,95),(8,52,312),(16,162,252),(19,167,11),(13,38,230),(3,95,298),(4,228,65),(9,412,42),(10,227,307),(20,368,225),(21,127,500),(11,33,301),(12,433,191),(17,51,97),(22,105,247),(23,126,309),(24,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,26),(7,121,154),(18,317,245),(8,510,270),(16,459,36),(19,202,48),(14,28,127),(5,33,135),(6,96,34),(9,16,103),(10,46,127),(20,376,236),(21,107,485),(11,258,15),(12,64,341),(17,366,415),(22,441,43),(23,331,1),(24,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,23),(7,74,25),(18,389,95),(8,379,300),(16,367,346),(19,381,371),(14,75,59),(5,20,109),(6,42,132),(9,180,164),(10,425,407),(20,263,254),(21,368,359),(11,283,212),(12,261,183),(17,4,249),(22,462,154),(23,186,455),(24,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,25,5),(7,29,62),(18,123,329),(8,61,56),(16,78,76),(19,191,190),(13,277,276),(3,243,241),(4,358,353),(9,195,194),(10,326,325),(20,407,406),(21,378,377),(11,112,110),(12,369,367),(17,157,419),(22,155,419),(23,372,113),(24,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,17),(7,46,84),(18,125,335),(8,421,423),(16,355,359),(19,13,14),(14,137,138),(5,114,117),(6,10,18),(9,120,122),(10,191,194),(20,279,281),(21,373,374),(11,342,348),(12,237,242),(17,213,475),(22,185,456),(23,189,465),(24,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,29),(7,7,127),(18,161,383),(8,126,146),(16,251,260),(19,154,159),(14,65,67),(5,134,156),(6,69,91),(9,273,280),(10,230,236),(20,62,65),(21,179,183),(11,144,175),(12,234,258),(17,151,414),(22,344,79),(23,409,147),(24,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,1,26),(7,132,18),(18,9,397),(8,143,290),(16,45,109),(19,509,2),(13,250,3),(3,324,291),(4,200,179),(9,55,107),(10,292,341),(20,433,452),(21,386,408),(11,229,382),(12,326,484),(17,74,355),(22,146,488),(23,378,133),(24,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,10,14),(7,126,133),(18,18,7),(8,236,401),(16,22,83),(19,426,449),(13,118,172),(3,330,312),(4,361,334),(9,147,192),(10,352,399),(20,148,170),(21,468,486),(11,419,57),(12,99,269),(17,292,60),(22,176,526),(23,26,289),(24,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,5),(7,151,40),(18,11,2),(8,502,157),(16,331,384),(19,342,358),(14,124,148),(5,148,141),(6,111,102),(9,421,23),(10,158,203),(20,305,322),(21,382,405),(11,460,105),(12,188,344),(17,124,408),(22,170,522),(23,197,478),(24,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,7,29),(7,156,148),(18,359,364),(8,475,140),(16,37,108),(19,526,15),(15,69,8),(3,144,154),(4,366,5),(9,237,284),(10,347,398),(20,278,299),(21,515,20),(11,480,136),(12,382,35),(17,469,239),(22,416,243),(23,198,480),(24,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,22,20),(7,106,78),(18,149,234),(8,176,414),(16,34,121),(19,145,179),(13,84,163),(3,172,323),(4,123,277),(9,430,57),(10,51,122),(20,446,478),(21,392,422),(11,282,1),(12,305,23),(17,284,66),(22,401,259),(23,384,138),(24,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,24,32),(7,125,97),(18,150,242),(8,31,269),(16,316,395),(19,502,527),(14,39,81),(5,85,154),(6,79,138),(9,362,424),(10,368,431),(20,315,346),(21,389,418),(11,511,248),(12,169,410),(17,339,118),(22,439,290),(23,205,489),(24,0,130),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,14),(7,44,111),(18,49,134),(8,503,232),(16,435,504),(19,114,144),(13,127,205),(3,244,39),(4,52,216),(9,203,265),(10,338,405),(20,243,273),(21,175,201),(11,517,264),(12,128,365),(17,361,146),(22,248,106),(23,131,400),(24,0,131),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,8),(7,41,9),(18,51,139),(8,293,35),(16,424,490),(19,70,99),(13,210,284),(3,249,46),(4,313,101),(9,13,91),(10,139,212),(20,97,124),(21,207,230),(11,92,351),(12,8,265),(17,472,254),(22,266,127),(23,202,488),(24,0,132),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,19,2),(7,73,91),(18,297,73),(8,313,133),(16,508,111),(19,225,264),(13,86,195),(3,34,365),(4,210,163),(9,2,102),(10,318,411),(20,183,217),(21,476,511),(11,8,336),(12,50,375),(17,194,515),(22,166,60),(23,37,308),(24,0,133),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,26),(7,98,154),(18,290,70),(8,76,389),(16,305,406),(19,135,178),(14,109,1),(5,22,9),(6,45,23),(9,283,384),(10,123,216),(20,333,366),(21,393,437),(11,56,380),(12,147,459),(17,34,345),(22,161,54),(23,211,501),(24,0,134),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,8),(7,16,9),(18,192,370),(8,32,348),(16,420,8),(19,285,318),(13,258,60),(3,102,61),(4,350,312),(9,137,224),(10,97,190),(20,258,296),(21,182,216),(11,66,396),(12,103,430),(17,62,368),(22,507,411),(23,135,414),(24,0,135),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,2),(7,12,69),(18,193,376),(8,335,158),(16,405,507),(19,238,279),(13,40,150),(3,105,73),(4,235,206),(9,401,45),(10,348,437),(20,108,151),(21,214,244),(11,161,489),(12,505,318),(17,162,485),(22,523,432),(23,208,499),(24,0,136),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,5),(7,60,40),(18,323,111),(8,278,114),(16,194,313),(19,278,315),(14,29,88),(5,37,35),(6,105,97),(9,3,112),(10,165,262),(20,115,158),(21,193,226),(11,372,209),(12,139,477),(17,490,285),(22,317,235),(23,426,180),(24,0,137),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,7,29),(7,45,148),(18,38,310),(8,353,246),(16,491,124),(19,387,433),(13,219,45),(3,259,22),(4,127,262),(9,387,54),(10,77,198),(20,195,240),(21,482,4),(11,77,472),(12,27,434),(17,410,218),(22,428,369),(23,42,318),(24,0,138),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,20),(7,72,53),(18,32,305),(8,115,1),(16,293,426),(19,301,346),(14,22,93),(5,116,17),(6,13,70),(9,219,337),(10,332,442),(20,344,388),(21,397,454),(11,121,518),(12,120,5),(17,246,57),(22,423,364),(23,217,513),(24,0,139),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,4,11),(7,80,2),(18,382,269),(8,85,494),(16,510,144),(19,490,5),(15,19,53),(3,74,228),(4,151,303),(9,37,160),(10,70,197),(20,314,358),(21,11,58),(11,135,39),(12,316,221),(17,73,399),(22,131,72),(23,218,514),(24,0,140),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,24,32),(7,34,97),(18,60,351),(8,317,223),(16,183,327),(19,441,486),(14,103,11),(5,136,46),(6,71,135),(9,388,61),(10,378,45),(20,131,185),(21,200,241),(11,439,344),(12,114,13),(17,179,517),(22,44,2),(23,431,185),(24,0,141),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,29),(7,144,127),(18,131,209),(8,194,254),(16,86,110),(19,87,280),(14,139,102),(5,121,21),(6,16,78),(9,99,128),(10,308,327),(20,20,206),(21,475,141),(11,469,25),(12,297,358),(17,332,343),(22,62,99),(23,283,121),(24,0,168),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,5),(7,60,40),(18,36,111),(8,462,23),(16,190,215),(19,198,377),(13,108,28),(3,335,113),(4,165,319),(9,210,228),(10,85,106),(20,338,522),(21,281,467),(11,50,128),(12,151,217),(17,468,481),(22,438,470),(23,280,117),(24,0,169),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,23),(7,118,25),(18,278,45),(8,233,375),(16,65,123),(19,258,453),(14,58,27),(5,54,28),(6,136,119),(9,30,75),(10,67,109),(20,36,233),(21,480,154),(11,11,164),(12,277,422),(17,27,50),(22,332,403),(23,287,129),(24,0,170),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,5),(7,38,40),(18,177,345),(8,195,340),(16,189,245),(19,403,59),(13,160,107),(3,183,127),(4,202,154),(9,323,370),(10,34,80),(20,492,152),(21,248,445),(11,23,171),(12,247,390),(17,58,82),(22,148,222),(23,203,47),(24,0,171),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,10,14),(7,126,133),(18,228,7),(8,203,356),(16,310,362),(19,448,106),(15,37,24),(3,303,271),(4,79,44),(9,289,336),(10,256,303),(20,6,203),(21,85,265),(11,37,186),(12,468,113),(17,367,394),(22,31,117),(23,288,132),(24,0,172),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,1,26),(7,66,18),(18,23,283),(8,15,234),(16,284,354),(19,505,182),(13,119,91),(3,343,84),(4,363,96),(9,133,197),(10,21,87),(20,429,95),(21,39,228),(11,31,255),(12,174,392),(17,404,437),(22,53,177),(23,115,477),(24,0,173),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,13,32),(7,47,120),(18,156,97),(8,461,242),(16,294,388),(19,226,438),(13,87,81),(3,185,97),(4,129,40),(9,418,65),(10,172,257),(20,194,404),(21,491,181),(11,420,194),(12,372,164),(17,400,452),(22,283,449),(23,479,317),(24,0,174),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [763800, 764904, 772380, 772800, 772928, 773250, 774354, 774818, 781830, 782250, 782378, 782910, 783804, 791700, 792150, 793718, 933900, 935004, 942480, 942900, 943028, 943560, 944454, 944918, 952350, 952478, 961380, 961928, 962460, 963818, 971378, 971700, 971910, 980280, 980700, 981150, 982718, 990278, 990600, 990810]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,10,2),(2,12,26),(7,142,154),(18,55,15),(8,272,75),(16,167,273),(19,201,413),(13,131,128),(3,261,181),(4,54,354),(9,188,267),(10,3,95),(20,521,201),(21,256,471),(11,134,448),(12,197,500),(17,483,18),(22,133,288),(23,214,58),(24,0,175),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,19,2),(7,73,91),(18,98,73),(8,282,95),(16,286,385),(19,241,458),(15,28,29),(3,15,327),(4,300,242),(9,163,242),(10,224,314),(20,34,248),(21,92,296),(11,150,464),(12,428,236),(17,277,335),(22,26,193),(23,296,143),(24,0,176),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,1,26),(7,20,18),(18,295,338),(8,504,364),(16,281,399),(19,389,74),(13,220,244),(3,40,117),(4,56,140),(9,360,10),(10,382,38),(20,208,427),(21,496,190),(11,467,337),(12,347,224),(17,99,154),(22,14,216),(23,485,325),(24,0,177),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,10,14),(7,11,133),(18,302,349),(8,100,480),(16,253,380),(19,303,518),(13,88,111),(3,47,132),(4,220,301),(9,435,111),(10,432,103),(20,455,142),(21,45,253),(11,138,3),(12,126,508),(17,314,373),(22,45,250),(23,125,498),(24,0,178),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,5),(7,38,40),(18,296,345),(8,349,220),(16,24,165),(19,217,437),(14,111,121),(5,24,60),(6,48,88),(9,269,389),(10,240,357),(20,69,301),(21,494,188),(11,182,54),(12,212,77),(17,148,208),(22,42,246),(23,299,150),(24,0,179),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,20),(7,116,53),(18,197,250),(8,308,185),(16,152,289),(19,359,45),(13,261,281),(3,111,207),(4,359,80),(9,129,229),(10,213,324),(20,1,223),(21,260,487),(11,189,70),(12,178,37),(17,173,241),(22,392,51),(23,221,70),(24,0,180),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,7,29),(7,45,148),(18,249,310),(8,319,205),(16,270,398),(19,405,91),(15,61,68),(3,231,349),(4,224,342),(9,90,205),(10,426,100),(20,47,272),(21,96,306),(11,215,86),(12,407,289),(17,497,42),(22,285,490),(23,300,151),(24,0,181),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,17),(7,157,84),(18,327,392),(8,59,454),(16,444,53),(19,353,38),(14,31,48),(5,41,99),(6,108,154),(9,436,116),(10,282,400),(20,396,86),(21,282,503),(11,504,404),(12,207,88),(17,88,150),(22,206,413),(23,525,365),(24,0,182),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,22,20),(7,152,78),(18,35,175),(8,33,486),(16,266,413),(19,16,253),(13,52,104),(3,264,143),(4,362,241),(9,282,417),(10,137,272),(20,219,449),(21,501,206),(11,10,473),(12,328,276),(17,307,383),(22,277,511),(23,490,335),(24,0,183),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,31,8),(7,143,33),(18,44,184),(8,138,90),(16,240,390),(19,467,169),(13,221,268),(3,270,160),(4,142,25),(9,378,60),(10,199,333),(20,475,167),(21,50,270),(11,196,147),(12,101,46),(17,13,86),(22,308,17),(23,130,510),(24,0,184),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,24,32),(7,10,97),(18,37,180),(8,392,344),(16,12,176),(19,375,72),(14,23,52),(5,122,74),(6,19,126),(9,209,341),(10,444,135),(20,87,318),(21,498,202),(11,250,193),(12,192,141),(17,359,434),(22,303,13),(23,306,159),(24,0,185),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,8),(7,86,9),(18,337,84),(8,156,112),(16,130,290),(19,481,184),(13,183,232),(3,337,239),(4,167,69),(9,318,1),(10,225,367),(20,403,102),(21,302,16),(11,346,302),(12,31,506),(17,503,61),(22,142,382),(23,303,157),(24,0,186),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,28,23),(7,17,48),(18,387,138),(8,363,320),(16,257,411),(19,32,271),(15,20,32),(3,86,5),(4,157,64),(9,20,166),(10,195,330),(20,57,295),(21,99,315),(11,277,232),(12,388,338),(17,184,269),(22,15,262),(23,307,160),(24,0,187),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,19,2),(7,117,91),(18,183,19),(8,172,201),(16,227,402),(19,93,335),(13,53,136),(3,123,186),(4,60,124),(9,301,7),(10,404,113),(20,483,192),(21,57,285),(11,270,286),(12,76,109),(17,224,312),(22,32,318),(23,134,521),(24,0,188),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,8),(7,63,9),(18,76,316),(8,393,428),(16,126,312),(19,158,396),(13,233,13),(3,188,258),(4,204,278),(9,425,145),(10,182,339),(20,27,269),(21,275,512),(11,319,341),(12,131,163),(17,85,172),(22,383,132),(23,228,90),(24,0,189),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,5),(7,105,40),(18,205,59),(8,142,180),(16,417,91),(19,149,391),(14,12,60),(5,75,120),(6,37,82),(9,302,15),(10,252,412),(20,424,130),(21,291,14),(11,113,159),(12,166,208),(17,518,89),(22,196,484),(23,2,379),(24,0,190),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,17),(7,136,84),(18,181,220),(8,484,173),(16,439,496),(19,480,324),(13,162,27),(3,196,273),(4,212,292),(9,308,371),(10,157,215),(20,238,77),(21,334,192),(11,148,359),(12,307,515),(17,168,465),(22,28,400),(23,294,223),(24,0,212),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,1,26),(7,66,18),(18,235,283),(8,492,193),(16,31,112),(19,519,367),(15,38,3),(3,321,43),(4,88,183),(9,274,340),(10,380,433),(20,285,123),(21,174,23),(11,172,377),(12,17,253),(17,491,265),(22,460,296),(23,381,305),(24,0,213),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,16,17),(7,13,104),(18,21,144),(8,196,476),(16,26,129),(19,138,522),(13,252,145),(3,346,210),(4,221,82),(9,29,117),(10,82,161),(20,453,309),(21,60,430),(11,486,256),(12,462,240),(17,303,92),(22,450,321),(23,44,497),(24,0,214),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,25,5),(7,4,62),(18,28,158),(8,296,77),(16,2,107),(19,49,442),(13,120,12),(3,358,224),(4,368,239),(9,123,201),(10,140,222),(20,174,26),(21,130,507),(11,158,442),(12,244,2),(17,9,308),(22,479,362),(23,194,136),(24,0,215),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,29),(7,32,127),(18,22,153),(8,50,327),(16,309,400),(19,496,350),(14,125,74),(5,3,105),(6,114,60),(9,398,32),(10,395,25),(20,326,184),(21,54,427),(11,200,490),(12,322,92),(17,353,142),(22,475,356),(23,385,312),(24,0,216),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,5),(7,105,40),(18,324,59),(8,310,98),(16,414,499),(19,64,460),(13,73,269),(3,53,307),(4,20,284),(9,59,149),(10,171,254),(20,103,495),(21,372,238),(11,305,78),(12,176,452),(17,495,279),(22,302,192),(23,382,311),(24,0,217),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,22,20),(7,39,78),(18,369,109),(8,24,306),(16,18,125),(19,160,10),(15,71,46),(3,168,66),(4,10,282),(9,212,293),(10,133,219),(20,300,150),(21,178,38),(11,227,514),(12,519,299),(17,180,496),(22,184,63),(23,386,315),(24,0,218),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,8),(7,153,9),(18,50,198),(8,258,48),(16,203,307),(19,101,495),(14,49,144),(5,19,140),(6,9,130),(9,124,204),(10,430,72),(20,107,501),(21,354,221),(11,519,315),(12,319,106),(17,298,87),(22,96,519),(23,77,6),(24,0,219),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,13,32),(7,137,120),(18,170,391),(8,338,188),(16,500,118),(19,222,76),(13,253,175),(3,209,250),(4,296,337),(9,46,156),(10,350,4),(20,188,49),(21,136,517),(11,220,60),(12,219,60),(17,216,21),(22,209,129),(23,201,140),(24,0,220),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,23),(7,3,25),(18,163,388),(8,97,451),(16,300,416),(19,125,520),(14,41,151),(5,98,113),(6,81,104),(9,328,428),(10,152,258),(20,340,205),(21,62,448),(11,272,111),(12,300,157),(17,54,365),(22,205,123),(23,388,321),(24,0,221),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,25,5),(7,119,62),(18,300,212),(8,273,199),(16,1,155),(19,468,341),(13,222,167),(3,49,263),(4,61,279),(9,339,18),(10,48,178),(20,481,355),(21,69,461),(11,85,4),(12,425,340),(17,211,30),(22,436,393),(23,50,520),(24,0,222),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,17),(7,136,84),(18,301,220),(8,131,64),(16,285,431),(19,296,173),(14,112,83),(5,29,126),(6,50,140),(9,253,393),(10,365,40),(20,351,227),(21,67,459),(11,322,252),(12,281,210),(17,264,83),(22,465,429),(23,392,328),(24,0,223),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,26),(7,52,154),(18,200,121),(8,395,328),(16,389,14),(19,395,273),(13,43,288),(3,126,361),(4,254,105),(9,376,53),(10,136,265),(20,132,11),(21,381,264),(11,422,352),(12,129,58),(17,398,215),(22,292,261),(23,390,326),(24,0,224),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,29),(7,99,127),(18,331,271),(8,341,285),(16,177,334),(19,432,307),(14,32,157),(5,51,5),(6,110,56),(9,423,121),(10,402,88),(20,138,17),(21,363,247),(11,129,73),(12,275,229),(17,202,23),(22,82,52),(23,88,28),(24,0,225),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,11),(7,109,140),(18,43,54),(8,167,177),(16,269,443),(19,461,338),(14,25,3),(5,127,138),(6,20,25),(9,198,348),(10,119,273),(20,362,249),(21,71,472),(11,370,383),(12,263,272),(17,480,304),(22,195,198),(23,399,339),(24,0,226),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,26),(7,30,154),(18,340,356),(8,132,148),(16,386,39),(19,66,484),(13,98,63),(3,348,7),(4,291,316),(9,39,191),(10,92,242),(20,293,178),(21,351,242),(11,375,401),(12,225,238),(17,512,336),(22,4,9),(23,313,252),(24,0,227),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,20),(7,26,53),(18,343,360),(8,437,452),(16,374,28),(19,24,444),(13,185,154),(3,354,18),(4,181,207),(9,298,4),(10,344,49),(20,145,33),(21,388,280),(11,471,493),(12,105,119),(17,96,439),(22,24,30),(23,395,338),(24,0,228),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,1,26),(7,66,18),(18,182,283),(8,350,440),(16,480,180),(19,267,156),(13,198,188),(3,124,313),(4,294,100),(9,208,383),(10,17,192),(20,506,402),(21,79,490),(11,198,287),(12,376,455),(17,122,484),(22,421,467),(23,57,7),(24,0,229),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,10,14),(7,57,133),(18,189,291),(8,459,40),(16,465,159),(19,180,62),(13,54,48),(3,134,329),(4,74,264),(9,287,14),(10,73,250),(20,232,114),(21,150,41),(11,386,477),(12,154,245),(17,340,176),(22,461,499),(23,220,169),(24,0,230),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,20),(7,0,53),(18,81,191),(8,168,257),(16,372,52),(19,235,121),(13,235,231),(3,202,29),(4,215,42),(9,416,151),(10,298,23),(20,306,199),(21,356,254),(11,443,17),(12,200,293),(17,198,43),(22,268,310),(23,319,265),(24,0,231),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,17),(7,46,84),(18,210,335),(8,421,17),(16,149,359),(19,229,116),(14,13,14),(5,82,23),(6,43,137),(9,288,22),(10,373,104),(20,168,60),(21,373,277),(11,241,348),(12,237,334),(17,111,475),(22,70,134),(23,95,46),(24,0,232),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,24,32),(7,56,97),(18,325,115),(8,244,419),(16,243,464),(19,254,153),(14,4,19),(5,6,4),(6,115,113),(9,58,249),(10,86,286),(20,391,298),(21,80,499),(11,495,143),(12,215,385),(17,381,242),(22,181,269),(23,412,360),(24,0,233),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,14),(7,134,111),(18,221,25),(8,206,378),(16,363,69),(19,397,300),(13,62,93),(3,51,54),(4,135,141),(9,353,101),(10,55,255),(20,316,218),(21,360,271),(11,500,156),(12,180,339),(17,412,271),(22,524,77),(23,323,273),(24,0,234),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,8),(7,130,9),(18,224,31),(8,8,178),(16,350,55),(19,352,257),(13,152,179),(3,57,63),(4,23,30),(9,170,372),(10,309,63),(20,179,74),(21,396,304),(11,79,257),(12,57,243),(17,7,376),(22,8,98),(23,407,357),(24,0,235),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [991704, 1140930, 1141478, 1141800, 1142010, 1142904, 1150380, 1150928, 1151250, 1152354, 1160250, 1160700, 1161804, 1162268, 1169828, 1170360, 1171254, 1171718, 1179278, 1179600, 1179810, 1180704, 1188180, 1188728, 1189260, 1330478, 1330800, 1331010, 1339380, 1339800, 1339928, 1341818, 1349700, 1349910, 1358828, 1360718, 1367730, 1368278, 1368600, 1368810]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,11,2),(2,28,23),(7,64,48),(18,275,83),(8,213,397),(16,467,188),(19,443,343),(15,12,18),(3,174,199),(4,13,28),(9,321,77),(10,276,28),(20,359,267),(21,197,106),(11,509,180),(12,413,73),(17,210,72),(22,422,514),(23,413,361),(24,0,236),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,28,23),(7,87,48),(18,167,260),(8,11,425),(16,272,404),(19,380,429),(13,90,225),(3,213,12),(4,153,318),(9,397,71),(10,406,81),(20,216,261),(21,157,198),(11,160,61),(12,514,421),(17,116,183),(22,48,274),(23,137,156),(24,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,2),(7,103,69),(18,169,265),(8,372,281),(16,17,169),(19,211,259),(14,42,115),(5,102,18),(6,84,3),(9,316,432),(10,271,396),(20,79,128),(21,153,194),(11,389,303),(12,364,282),(17,163,238),(22,80,304),(23,486,516),(24,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,17),(7,23,84),(18,64,166),(8,333,243),(16,145,295),(19,351,404),(13,135,267),(3,281,99),(4,62,253),(9,165,279),(10,239,369),(20,10,55),(21,443,492),(11,402,312),(12,329,256),(17,192,267),(22,440,119),(23,396,423),(24,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,11),(7,19,140),(18,66,172),(8,134,47),(16,135,283),(19,310,355),(13,213,49),(3,285,107),(4,327,149),(9,422,108),(10,47,173),(20,397,444),(21,479,9),(11,491,411),(12,223,135),(17,302,372),(22,455,145),(23,482,512),(24,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,1,26),(7,110,18),(18,110,227),(8,345,265),(16,263,403),(19,398,450),(15,30,65),(3,35,233),(4,315,145),(9,134,248),(10,14,138),(20,53,101),(21,263,312),(11,417,331),(12,48,485),(17,519,69),(22,331,23),(23,487,519),(24,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,16,17),(7,59,104),(18,307,87),(8,51,36),(16,259,423),(19,12,67),(13,224,85),(3,62,31),(4,75,45),(9,327,24),(10,168,311),(20,231,289),(21,164,211),(11,222,197),(12,490,474),(17,329,413),(22,313,38),(23,139,168),(24,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,29),(7,79,127),(18,309,92),(8,416,402),(16,6,182),(19,365,427),(14,113,40),(5,36,25),(6,52,41),(9,241,395),(10,27,179),(20,92,153),(21,159,209),(11,453,438),(12,342,336),(17,379,466),(22,351,68),(23,491,523),(24,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,11),(7,155,140),(18,204,399),(8,373,367),(16,134,306),(19,512,35),(13,264,133),(3,135,121),(4,365,356),(9,92,236),(10,443,146),(20,21,75),(21,449,508),(11,458,450),(12,310,301),(17,407,498),(22,163,426),(23,402,434),(24,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,22,20),(7,85,78),(18,261,58),(8,382,385),(16,247,419),(19,27,81),(15,62,31),(3,260,266),(4,238,246),(9,66,213),(10,217,375),(20,64,121),(21,269,320),(11,465,468),(12,20,25),(17,205,299),(22,49,324),(23,492,526),(24,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,13,32),(7,24,120),(18,52,334),(8,191,260),(16,216,410),(19,84,161),(13,226,116),(3,294,75),(4,158,302),(9,346,70),(10,427,155),(20,488,24),(21,224,292),(11,461,9),(12,248,309),(17,243,341),(22,74,386),(23,302,337),(24,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,5),(7,129,40),(18,346,236),(8,417,487),(16,119,318),(19,147,220),(13,100,287),(3,363,146),(4,295,83),(9,21,196),(10,208,383),(20,39,99),(21,455,518),(11,506,72),(12,288,355),(17,105,201),(22,424,197),(23,408,444),(24,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,10,14),(7,57,133),(18,398,291),(8,424,509),(16,234,434),(19,195,265),(15,21,70),(3,110,284),(4,162,344),(9,438,169),(10,422,153),(20,76,146),(21,276,336),(11,6,87),(12,4,84),(17,418,8),(22,314,87),(23,496,3),(24,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,2),(7,12,69),(18,77,376),(8,160,238),(16,407,98),(19,141,212),(14,104,50),(5,155,70),(6,80,156),(9,347,74),(10,279,5),(20,431,498),(21,470,21),(11,320,406),(12,320,412),(17,19,114),(22,239,10),(23,176,209),(24,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,17),(7,23,84),(18,188,166),(8,496,135),(16,484,208),(19,172,242),(14,96,54),(5,67,50),(6,145,127),(9,120,303),(10,439,194),(20,118,202),(21,168,229),(11,44,195),(12,303,447),(17,293,397),(22,342,153),(23,502,10),(24,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,26),(7,98,154),(18,86,70),(8,247,403),(16,96,320),(19,272,345),(13,18,236),(3,217,182),(4,107,71),(9,220,415),(10,220,413),(20,436,516),(21,493,48),(11,141,307),(12,155,304),(17,424,22),(22,168,513),(23,500,9),(24,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,31,8),(7,31,33),(18,133,120),(8,464,120),(16,221,445),(19,354,434),(15,54,34),(3,333,318),(4,90,68),(9,379,131),(10,188,386),(20,90,176),(21,279,348),(11,75,233),(12,498,152),(17,115,231),(22,41,396),(23,503,12),(24,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,29),(7,144,127),(18,216,209),(8,194,355),(16,396,110),(19,306,383),(14,15,129),(5,88,84),(6,47,39),(9,273,27),(10,36,236),(20,441,524),(21,475,32),(11,363,25),(12,297,461),(17,227,343),(22,491,311),(23,181,222),(24,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,11),(7,155,140),(18,328,399),(8,27,248),(16,476,225),(19,326,416),(14,5,130),(5,10,57),(6,120,12),(9,43,251),(10,205,415),(20,134,224),(21,171,243),(11,101,338),(12,283,511),(17,508,110),(22,56,453),(23,508,22),(24,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,26),(7,76,154),(18,230,298),(8,497,210),(16,93,345),(19,475,28),(13,64,14),(3,65,200),(4,146,280),(9,335,109),(10,177,394),(20,59,144),(21,462,28),(11,115,347),(12,252,472),(17,16,137),(22,412,267),(23,418,464),(24,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,20),(7,72,53),(18,232,305),(8,287,13),(16,77,335),(19,431,513),(13,155,94),(3,68,208),(4,29,171),(9,159,377),(10,423,201),(20,451,9),(21,497,65),(11,205,444),(12,132,359),(17,120,248),(22,431,281),(23,505,18),(24,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,19,2),(7,1,91),(18,280,358),(8,507,231),(16,206,455),(19,515,69),(15,13,74),(3,187,338),(4,18,168),(9,306,82),(10,397,167),(20,105,198),(21,284,361),(11,131,366),(12,478,206),(17,328,458),(22,301,165),(23,509,23),(24,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,1,26),(7,110,18),(18,65,227),(8,207,2),(16,200,468),(19,134,232),(13,166,129),(3,216,133),(4,155,66),(9,55,290),(10,105,341),(20,287,377),(21,176,258),(11,452,240),(12,402,196),(17,145,282),(22,291,188),(23,154,195),(24,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,5),(7,129,40),(18,67,236),(8,68,370),(16,466,238),(19,493,53),(14,82,66),(5,104,69),(6,86,53),(9,421,215),(10,410,203),(20,147,247),(21,173,255),(11,169,474),(12,266,52),(17,195,337),(22,328,223),(23,515,33),(24,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,14),(7,44,111),(18,367,134),(8,326,136),(16,60,347),(19,58,163),(13,282,255),(3,289,230),(4,329,270),(9,88,326),(10,189,424),(20,469,31),(21,502,78),(11,274,62),(12,107,423),(17,334,473),(22,158,46),(23,511,32),(24,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,14),(7,44,111),(18,174,134),(8,154,124),(16,279,437),(19,288,514),(14,44,76),(5,108,76),(6,89,63),(9,297,440),(10,391,83),(20,356,56),(21,232,466),(11,513,494),(12,436,414),(17,283,109),(22,504,486),(23,52,163),(24,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,29),(7,123,127),(18,71,41),(8,116,87),(16,391,35),(19,430,132),(13,138,196),(3,295,236),(4,77,17),(9,152,281),(10,364,52),(20,288,518),(21,17,235),(11,2,499),(12,399,370),(17,311,136),(22,316,299),(23,494,85),(24,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,23),(7,118,25),(18,72,45),(8,418,390),(16,382,21),(19,388,83),(13,214,272),(3,300,246),(4,335,287),(9,412,114),(10,166,307),(20,139,375),(21,49,273),(11,95,81),(12,285,268),(17,417,245),(22,341,323),(23,49,158),(24,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,7,29),(7,156,148),(18,313,364),(8,334,377),(16,487,173),(19,86,330),(13,227,8),(3,76,175),(4,85,184),(9,314,28),(10,285,441),(20,502,215),(21,240,484),(11,345,391),(12,40,87),(17,443,278),(22,203,229),(23,227,346),(24,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,16,17),(7,150,104),(18,319,375),(8,439,489),(16,470,151),(19,4,249),(13,92,178),(3,88,192),(4,230,341),(9,403,126),(10,345,59),(20,220,463),(21,307,34),(11,12,65),(12,327,378),(17,144,505),(22,241,264),(23,389,522),(24,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,8),(7,16,9),(18,314,370),(8,186,235),(16,262,449),(19,452,166),(14,114,153),(5,40,89),(6,54,107),(9,231,400),(10,147,312),(20,373,81),(21,236,481),(11,59,116),(12,419,464),(17,504,333),(22,238,258),(23,53,171),(24,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,20),(7,138,53),(18,341,20),(8,398,467),(16,157,352),(19,54,302),(14,33,80),(5,58,125),(6,112,17),(9,404,130),(10,193,362),(20,161,405),(21,37,268),(11,376,454),(12,417,480),(17,432,276),(22,390,427),(23,261,383),(24,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,17),(7,70,84),(18,352,99),(8,187,316),(16,366,61),(19,228,478),(13,102,211),(3,4,286),(4,298,219),(9,5,200),(10,328,66),(20,311,32),(21,25,262),(11,130,268),(12,348,488),(17,221,71),(22,305,377),(23,506,101),(24,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,11),(7,65,140),(18,353,105),(8,499,125),(16,357,48),(19,187,435),(13,189,291),(3,13,296),(4,191,109),(9,272,11),(10,131,321),(20,169,423),(21,61,299),(11,224,356),(12,250,373),(17,326,175),(22,327,395),(23,55,178),(24,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,29),(7,123,127),(18,194,41),(8,266,481),(16,233,469),(19,245,503),(14,97,6),(5,73,111),(6,147,26),(9,99,310),(10,116,327),(20,400,122),(21,245,509),(11,178,387),(12,368,66),(17,405,268),(22,226,333),(23,62,184),(24,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,8),(7,86,9),(18,222,84),(8,483,192),(16,132,376),(19,385,109),(14,16,90),(5,96,146),(6,49,101),(9,258,31),(10,159,377),(20,190,450),(21,44,297),(11,501,214),(12,361,78),(17,346,206),(22,380,492),(23,272,403),(24,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,4,11),(7,80,2),(18,332,269),(8,456,222),(16,458,212),(19,47,319),(13,29,193),(3,8,251),(4,226,102),(9,118,342),(10,12,243),(20,14,286),(21,251,3),(11,512,290),(12,493,270),(17,49,438),(22,454,59),(23,238,376),(24,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,23),(7,96,25),(18,333,276),(8,303,91),(16,220,477),(19,411,143),(14,7,95),(5,15,123),(6,122,73),(9,30,259),(10,323,109),(20,414,149),(21,250,519),(11,237,5),(12,345,130),(17,103,499),(22,483,94),(23,68,191),(24,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,5),(7,14,40),(18,237,176),(8,267,49),(16,343,97),(19,19,294),(13,65,234),(3,78,339),(4,156,46),(9,323,115),(10,295,80),(20,341,72),(21,33,293),(11,244,22),(12,314,86),(17,132,10),(22,294,452),(23,518,120),(24,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,24,32),(7,10,97),(18,239,180),(8,70,351),(16,333,81),(19,506,250),(13,158,16),(3,83,351),(4,43,308),(9,144,381),(10,101,336),(20,200,472),(21,70,317),(11,330,119),(12,203,491),(17,235,113),(22,309,469),(23,64,190),(24,0,65),(0,0,0)]
] = true := by decide +kernel

private def list22_4 : List ℕ := [1369704, 1377600, 1378260, 1386630, 1387050, 1388604, 1528928, 1529250, 1530354, 1537830, 1538250, 1538378, 1538910, 1548150, 1548360, 1549254, 1549718, 1556730, 1557600, 1558704, 1567050, 1568154, 1568618, 1576050, 1576178, 1576710, 1577604, 1578068, 1587054, 1727700, 1727910, 1728804, 1736280, 1736700, 1736828, 1738254, 1745730, 1746600, 1748168, 1755180]
private lemma col22_ok_4 : checkRows22 orbitTable list22_4 [
  [(0,0,0),(0,0,1),(1,3,2),(2,10,14),(7,102,133),(18,284,241),(8,275,74),(16,451,210),(19,61,336),(15,14,55),(3,201,112),(4,19,306),(9,289,84),(10,65,303),(20,384,119),(21,366,129),(11,269,41),(12,26,330),(17,442,324),(22,194,349),(23,69,193),(24,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,1,26),(7,43,18),(18,78,104),(8,93,457),(16,428,204),(19,123,406),(13,31,215),(3,232,293),(4,310,367),(9,133,386),(10,277,87),(20,280,22),(21,321,88),(11,251,96),(12,251,97),(17,482,363),(22,217,404),(23,416,31),(24,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,26),(7,142,154),(18,373,15),(8,111,482),(16,317,100),(19,140,418),(13,285,180),(3,305,9),(4,338,33),(9,76,331),(10,306,117),(20,212,491),(21,76,333),(11,395,261),(12,182,32),(17,449,342),(22,36,240),(23,71,200),(24,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,13,32),(7,24,120),(18,211,334),(8,28,466),(16,436,244),(19,374,133),(13,2,209),(3,79,301),(4,87,305),(9,418,246),(10,421,257),(20,41,332),(21,261,31),(11,123,47),(12,441,379),(17,478,374),(22,444,141),(23,245,391),(24,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,22,20),(7,15,78),(18,218,344),(8,129,69),(16,409,217),(19,292,40),(13,169,71),(3,92,325),(4,231,92),(9,62,338),(10,33,316),(20,291,46),(21,328,100),(11,311,243),(12,226,160),(17,171,79),(22,474,172),(23,417,41),(24,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,19,2),(7,50,91),(18,165,303),(8,352,302),(16,429,241),(19,393,152),(15,5,59),(3,275,164),(4,250,130),(9,163,434),(10,29,314),(20,411,171),(21,376,156),(11,368,325),(12,504,443),(17,351,259),(22,179,418),(23,81,216),(24,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,20),(7,116,53),(18,318,250),(8,478,78),(16,494,202),(19,523,419),(14,116,117),(5,47,152),(6,58,6),(9,219,407),(10,267,442),(20,112,13),(21,319,223),(11,184,308),(12,483,80),(17,98,199),(22,116,447),(23,144,351),(24,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,2),(7,36,69),(18,215,146),(8,435,37),(16,113,326),(19,139,33),(13,266,270),(3,161,37),(4,7,256),(9,67,239),(10,237,414),(20,43,473),(21,111,5),(11,192,318),(12,440,41),(17,125,228),(22,466,253),(23,60,269),(24,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,4,11),(7,124,2),(18,270,208),(8,447,57),(16,229,438),(19,189,77),(15,64,66),(3,280,179),(4,255,148),(9,37,217),(10,9,197),(20,85,515),(21,458,343),(11,219,335),(12,173,294),(17,436,33),(22,360,157),(23,145,355),(24,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,19,2),(7,73,91),(18,56,73),(8,155,330),(16,224,452),(19,331,237),(13,55,89),(3,314,344),(4,15,47),(9,230,429),(10,162,370),(20,262,164),(21,330,239),(11,16,202),(12,90,280),(17,257,371),(22,348,175),(23,322,17),(24,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,28,23),(7,64,48),(18,61,83),(8,250,443),(16,195,433),(19,248,151),(13,229,254),(3,326,364),(4,164,205),(9,319,79),(10,221,419),(20,508,415),(21,402,309),(11,201,397),(12,374,49),(17,476,76),(22,385,218),(23,493,177),(24,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,14),(7,89,111),(18,57,80),(8,5,189),(16,479,214),(19,165,57),(14,26,43),(5,145,7),(6,22,44),(9,157,363),(10,24,231),(20,126,38),(21,327,237),(11,254,445),(12,457,145),(17,306,425),(22,379,215),(23,148,363),(24,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,23),(7,3,25),(18,357,388),(8,268,463),(16,88,328),(19,266,171),(13,192,216),(3,24,70),(4,195,249),(9,254,19),(10,253,8),(20,442,349),(21,152,56),(11,349,32),(12,312,507),(17,441,47),(22,214,40),(23,146,359),(24,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,23),(7,141,25),(18,93,214),(8,6,271),(16,85,351),(19,470,379),(13,240,289),(3,234,90),(4,227,84),(9,382,162),(10,204,428),(20,67,513),(21,120,35),(11,321,74),(12,403,167),(17,35,158),(22,457,330),(23,72,284),(24,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,17),(7,136,84),(18,94,220),(8,304,79),(16,67,340),(19,421,337),(13,21,72),(3,242,100),(4,120,348),(9,199,420),(10,11,238),(20,458,374),(21,158,73),(11,416,170),(12,291,44),(17,139,275),(22,472,347),(23,149,370),(24,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,13,32),(7,71,120),(18,145,279),(8,14,292),(16,198,460),(19,507,423),(15,56,72),(3,362,226),(4,98,346),(9,351,135),(10,417,207),(20,109,30),(21,463,369),(11,328,91),(12,125,406),(17,347,487),(22,350,232),(23,152,375),(24,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,20),(7,26,53),(18,231,360),(8,251,30),(16,377,131),(19,464,373),(14,17,51),(5,101,45),(6,51,1),(9,245,38),(10,275,60),(20,468,382),(21,140,52),(11,117,408),(12,435,211),(17,463,80),(22,265,151),(23,366,61),(24,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,28,23),(7,17,48),(18,336,138),(8,226,66),(16,191,473),(19,124,46),(13,32,109),(3,21,26),(4,233,247),(9,95,349),(10,128,384),(20,290,213),(21,339,267),(11,132,479),(12,43,394),(17,161,309),(22,338,249),(23,329,40),(24,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,17),(7,114,84),(18,243,48),(8,44,391),(16,64,365),(19,97,20),(13,67,157),(3,94,114),(4,159,186),(9,308,119),(10,409,215),(20,82,7),(21,125,46),(11,365,213),(12,380,227),(17,247,386),(22,182,92),(23,76,293),(24,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,1,26),(7,43,18),(18,289,104),(8,55,415),(16,185,471),(19,142,63),(15,15,36),(3,214,255),(4,24,70),(9,274,87),(10,185,433),(20,125,52),(21,469,383),(11,384,235),(12,100,456),(17,45,189),(22,67,527),(23,155,380),(24,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,11),(7,88,140),(18,377,285),(8,88,4),(16,50,375),(19,269,199),(13,208,15),(3,317,138),(4,89,283),(9,238,69),(10,174,440),(20,94,28),(21,131,63),(11,426,350),(12,352,278),(17,460,101),(22,448,398),(23,83,301),(24,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,22,20),(7,15,78),(18,30,344),(8,99,26),(16,172,478),(19,308,240),(15,48,75),(3,64,278),(4,326,170),(9,212,40),(10,393,219),(20,140,71),(21,473,398),(11,451,367),(12,75,3),(17,256,416),(22,340,295),(23,161,387),(24,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,8),(7,130,9),(18,100,31),(8,332,264),(16,353,156),(19,261,193),(14,154,63),(5,133,66),(6,144,87),(9,124,394),(10,241,72),(20,493,426),(21,149,81),(11,230,167),(12,393,323),(17,364,17),(22,251,221),(23,374,84),(24,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,13,32),(7,115,120),(18,226,219),(8,413,409),(16,143,475),(19,363,309),(13,170,1),(3,103,98),(4,244,229),(9,46,345),(10,156,4),(20,37,503),(21,421,358),(11,434,429),(12,292,284),(17,295,464),(22,361,359),(23,517,213),(24,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,23),(7,141,25),(18,217,214),(8,166,162),(16,440,274),(19,283,224),(14,147,68),(5,49,44),(6,61,55),(9,328,179),(10,408,258),(20,187,120),(21,347,294),(11,481,478),(12,371,366),(17,127,300),(22,355,353),(23,166,397),(24,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,24,32),(7,56,97),(18,112,115),(8,431,432),(16,25,378),(19,384,323),(13,126,256),(3,169,173),(4,268,273),(9,433,286),(10,186,32),(20,499,438),(21,170,110),(11,64,67),(12,231,232),(17,260,430),(22,189,190),(23,164,394),(24,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,10,14),(7,147,133),(18,171,178),(8,137,147),(16,161,492),(19,471,414),(15,6,41),(3,283,306),(4,257,269),(9,150,441),(10,151,1),(20,156,96),(21,477,415),(11,503,507),(12,55,61),(17,471,130),(22,55,61),(23,167,398),(24,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,2),(7,103,69),(18,251,265),(8,372,384),(16,339,169),(19,417,360),(14,77,141),(5,65,80),(6,118,125),(9,47,354),(10,445,305),(20,504,448),(21,153,93),(11,284,303),(12,364,387),(17,64,238),(22,510,518),(23,377,92),(24,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,31,8),(7,122,33),(18,311,13),(8,171,256),(16,147,509),(19,98,51),(15,40,4),(3,140,332),(4,185,1),(9,80,402),(10,360,234),(20,172,116),(21,483,429),(11,42,133),(12,30,124),(17,160,350),(22,325,371),(23,170,411),(24,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,8),(7,107,9),(18,361,262),(8,245,501),(16,348,90),(19,382,472),(13,106,50),(3,28,205),(4,311,118),(9,425,206),(10,115,339),(20,335,420),(21,203,286),(11,379,127),(12,494,241),(17,455,322),(22,69,210),(23,153,468),(24,0,142),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,2),(7,103,69),(18,362,265),(8,46,294),(16,337,72),(19,339,425),(13,194,140),(3,32,215),(4,199,14),(9,243,25),(10,374,143),(20,191,282),(21,231,313),(11,476,223),(12,377,122),(17,44,427),(22,89,230),(23,233,21),(24,0,143),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,16,17),(7,37,104),(18,14,320),(8,255,9),(16,457,205),(19,424,511),(15,22,10),(3,148,347),(4,187,12),(9,406,178),(10,337,111),(20,378,471),(21,30,119),(11,410,146),(12,218,476),(17,252,126),(22,501,104),(23,237,29),(24,0,144),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,31,8),(7,143,33),(18,199,184),(8,479,284),(16,453,222),(19,37,137),(13,200,174),(3,178,142),(4,321,285),(9,155,396),(10,39,284),(20,19,111),(21,431,12),(11,204,13),(12,144,460),(17,70,470),(22,489,128),(23,422,199),(24,0,145),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,7,29),(7,135,148),(18,207,195),(8,72,394),(16,432,196),(19,488,50),(13,57,35),(3,189,157),(4,94,67),(9,235,36),(10,102,346),(20,271,364),(21,505,83),(11,390,206),(12,426,249),(17,288,165),(22,525,167),(23,59,369),(24,0,146),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,20),(7,0,53),(18,201,191),(8,322,151),(16,211,482),(19,401,497),(14,99,85),(5,86,72),(6,150,142),(9,73,317),(10,354,150),(20,421,520),(21,426,8),(11,436,262),(12,509,324),(17,121,6),(22,521,162),(23,239,36),(24,0,147),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,4,11),(7,8,2),(18,152,151),(8,295,130),(16,447,218),(19,56,162),(15,58,51),(3,3,2),(4,111,108),(9,334,138),(10,96,343),(20,390,490),(21,36,135),(11,459,285),(12,195,12),(17,467,348),(22,237,409),(23,240,39),(24,0,148),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,19,2),(7,117,91),(18,342,19),(8,7,405),(16,441,235),(19,210,313),(13,33,30),(3,30,166),(4,245,9),(9,85,355),(10,248,68),(20,35,136),(21,439,24),(11,273,153),(12,118,6),(17,281,174),(22,224,433),(23,425,212),(24,0,149),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,29),(7,54,127),(18,246,326),(8,323,225),(16,323,116),(19,183,286),(13,68,69),(3,104,256),(4,160,320),(9,292,125),(10,84,353),(20,357,467),(21,212,310),(11,502,407),(12,442,343),(17,360,258),(22,58,279),(23,165,481),(24,0,150),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,26),(7,98,154),(18,371,70),(8,76,493),(16,99,406),(19,177,282),(14,89,92),(5,39,119),(6,21,103),(9,173,439),(10,154,420),(20,226,336),(21,222,323),(11,304,218),(12,482,396),(17,274,169),(22,410,93),(23,467,244),(24,0,151),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,7,29),(7,90,148),(18,82,253),(8,45,16),(16,430,248),(19,364,485),(13,171,197),(3,252,193),(4,166,106),(9,8,304),(10,7,299),(20,48,162),(21,444,40),(11,323,292),(12,94,63),(17,502,403),(22,481,201),(23,430,224),(24,0,152),(0,0,0)]
] = true := by decide +kernel

private def list22_5 : List ℕ := [1757154, 1757618, 1764630, 1765178, 1765500, 1765710, 1767068, 1774500, 1774628, 1775160, 1776054, 1776518, 1784078, 1784610, 1785504, 1925828, 1926360, 1934730, 1935278, 1935810, 1944180, 1946154, 1954178, 1954710, 1955604, 1963080, 1963950, 1964160, 1965054, 1972530, 1972950, 1973078, 1973610, 1974968, 1982400, 1982850, 2124278, 2124600, 2125704, 2126168]
private lemma col22_ok_5 : checkRows22 orbitTable list22_5 [
  [(0,0,0),(0,0,1),(1,8,2),(2,13,32),(7,115,120),(18,33,219),(8,376,366),(16,422,246),(19,386,500),(15,49,57),(3,77,52),(4,330,307),(9,202,44),(10,61,359),(20,419,5),(21,43,165),(11,55,43),(12,153,138),(17,370,287),(22,225,482),(23,246,51),(24,0,153),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,20),(7,72,53),(18,106,305),(8,115,107),(16,80,426),(19,334,456),(14,155,18),(5,139,131),(6,146,139),(9,105,399),(10,366,209),(20,239,353),(21,227,338),(11,360,353),(12,454,449),(17,489,392),(22,140,399),(23,471,255),(24,0,154),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,28,23),(7,64,48),(18,223,83),(8,89,139),(16,415,264),(19,3,122),(13,4,47),(3,109,218),(4,91,208),(9,397,252),(10,214,81),(20,58,186),(21,450,51),(11,371,430),(12,69,127),(17,187,112),(22,212,498),(23,437,230),(24,0,155),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,2),(7,83,69),(18,225,89),(8,449,505),(16,171,13),(19,357,483),(14,149,21),(5,53,110),(6,64,116),(9,316,186),(10,79,396),(20,462,54),(21,447,47),(11,88,149),(12,439,501),(17,244,159),(22,245,3),(23,251,56),(24,0,156),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,17),(7,157,84),(18,116,392),(8,407,469),(16,299,141),(19,504,95),(13,41,95),(3,180,308),(4,16,147),(9,165,26),(10,50,369),(20,386,511),(21,219,331),(11,93,165),(12,405,458),(17,272,190),(22,47,352),(23,173,504),(24,0,157),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,11),(7,155,140),(18,118,399),(8,202,262),(16,288,133),(19,463,52),(13,130,182),(3,184,319),(4,281,35),(9,422,291),(10,304,173),(20,246,371),(21,249,367),(11,185,265),(12,295,346),(17,375,301),(22,64,370),(23,249,54),(24,0,158),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,14),(7,44,111),(18,256,134),(8,154,215),(16,63,437),(19,499,88),(14,79,105),(5,71,142),(6,121,24),(9,34,358),(10,120,435),(20,252,379),(21,232,349),(11,421,494),(12,436,512),(17,177,109),(22,397,169),(23,474,268),(24,0,159),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,25,5),(7,29,62),(18,368,329),(8,221,360),(16,379,254),(19,75,213),(13,5,77),(3,336,265),(4,176,93),(9,413,300),(10,31,376),(20,327,457),(21,2,138),(11,102,245),(12,332,467),(17,104,40),(22,502,307),(23,82,406),(24,0,160),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,29),(7,54,127),(18,363,326),(8,488,117),(16,160,27),(19,517,119),(14,69,107),(5,153,118),(6,30,152),(9,241,141),(10,288,179),(20,479,73),(21,452,64),(11,151,291),(12,424,38),(17,457,387),(22,495,300),(23,257,66),(24,0,161),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,5),(7,129,40),(18,266,236),(8,239,381),(16,271,142),(19,89,230),(13,260,36),(3,36,341),(4,203,136),(9,364,244),(10,62,403),(20,260,393),(21,252,379),(11,259,398),(12,273,415),(17,75,15),(22,334,143),(23,254,63),(24,0,162),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,22,20),(7,61,78),(18,315,288),(8,458,101),(16,393,277),(19,185,316),(15,42,60),(3,152,106),(4,189,133),(9,66,408),(10,26,375),(20,445,50),(21,53,186),(11,177,326),(12,104,260),(17,280,223),(22,213,19),(23,258,67),(24,0,163),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,8),(7,16,9),(18,394,370),(8,186,339),(16,47,449),(19,128,270),(14,140,30),(5,14,157),(6,90,72),(9,414,309),(10,329,223),(20,264,401),(21,236,362),(11,470,116),(12,419,54),(17,388,333),(22,125,473),(23,476,275),(24,0,164),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,23),(7,28,25),(18,96,159),(8,19,227),(16,146,40),(19,157,299),(14,131,35),(5,87,130),(6,153,35),(9,180,93),(10,44,407),(20,487,98),(21,456,77),(11,216,427),(12,398,102),(17,149,102),(22,233,66),(23,263,79),(24,0,165),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,24,32),(7,101,97),(18,4,63),(8,280,506),(16,258,158),(19,260,399),(13,96,202),(3,262,368),(4,125,237),(9,285,207),(10,269,187),(20,275,417),(21,257,395),(11,317,14),(12,259,465),(17,286,236),(22,50,446),(23,260,75),(24,0,166),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,10,14),(7,35,133),(18,53,114),(8,500,209),(16,381,291),(19,344,489),(15,73,25),(3,10,128),(4,115,234),(9,438,365),(10,235,153),(20,460,68),(21,59,196),(11,234,462),(12,79,311),(17,501,447),(22,471,320),(23,264,80),(24,0,167),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,24,32),(7,101,97),(18,206,63),(8,109,491),(16,456,250),(19,479,231),(14,101,45),(5,92,137),(6,2,46),(9,58,322),(10,22,286),(20,165,443),(21,1,272),(11,46,447),(12,62,451),(17,237,385),(22,408,345),(23,332,207),(24,0,191),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,8),(7,16,9),(18,102,370),(8,369,249),(16,44,360),(19,44,329),(13,24,218),(3,269,17),(4,128,251),(9,170,426),(10,246,63),(20,480,235),(21,318,90),(11,145,34),(12,427,306),(17,369,12),(22,244,178),(23,327,204),(24,0,192),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,10,14),(7,57,133),(18,347,291),(8,286,237),(16,175,485),(19,287,36),(13,34,251),(3,42,311),(4,252,150),(9,72,359),(10,371,202),(20,310,66),(21,13,290),(11,393,343),(12,189,142),(17,396,46),(22,102,73),(23,524,393),(24,0,193),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,26),(7,76,154),(18,348,298),(8,149,104),(16,446,268),(19,107,402),(14,8,126),(5,26,147),(6,123,92),(9,431,271),(10,228,69),(20,182,476),(21,7,288),(11,107,68),(12,36,516),(17,450,100),(22,138,113),(23,336,219),(24,0,194),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,2),(7,149,69),(18,252,203),(8,410,371),(16,33,370),(19,215,501),(13,161,78),(3,120,38),(4,55,352),(9,100,390),(10,6,293),(20,494,255),(21,326,104),(11,210,174),(12,404,360),(17,68,232),(22,494,480),(23,334,215),(24,0,195),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,31,8),(7,31,33),(18,85,120),(8,324,354),(16,163,502),(19,451,221),(13,173,114),(3,268,334),(4,177,248),(9,443,311),(10,125,429),(20,325,89),(21,18,300),(11,455,482),(12,170,199),(17,94,273),(22,365,384),(23,527,405),(24,0,196),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,4,11),(7,55,2),(18,40,91),(8,159,200),(16,154,501),(19,466,234),(15,50,39),(3,93,195),(4,339,76),(9,187,49),(10,181,43),(20,163,466),(21,137,420),(11,181,238),(12,222,271),(17,494,152),(22,103,130),(23,340,229),(24,0,197),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,14),(7,21,111),(18,233,365),(8,216,336),(16,421,296),(19,440,218),(14,150,133),(5,56,13),(6,66,14),(9,297,190),(10,200,83),(20,209,514),(21,19,311),(11,228,340),(12,513,115),(17,356,36),(22,122,186),(23,344,234),(24,0,198),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,23),(7,96,25),(18,124,276),(8,490,105),(16,7,397),(19,7,317),(13,132,101),(3,197,91),(4,289,178),(9,412,294),(10,416,307),(20,523,303),(21,335,134),(11,324,449),(12,353,481),(17,500,166),(22,485,18),(23,342,232),(24,0,199),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,25,5),(7,29,62),(18,179,329),(8,190,315),(16,140,4),(19,92,407),(15,7,2),(3,316,220),(4,263,173),(9,127,445),(10,388,274),(20,181,486),(21,143,441),(11,249,369),(12,198,321),(17,182,378),(22,366,437),(23,345,236),(24,0,200),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,7,29),(7,135,148),(18,366,195),(8,408,94),(16,136,19),(19,244,29),(13,141,139),(3,340,20),(4,21,72),(9,314,218),(10,94,441),(20,350,133),(21,26,322),(11,45,246),(12,121,313),(17,5,204),(22,354,458),(23,8,424),(24,0,201),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,23),(7,74,25),(18,272,95),(8,217,420),(16,5,425),(19,219,1),(13,184,181),(3,45,108),(4,323,11),(9,81,427),(10,381,283),(20,143,465),(21,308,108),(11,288,492),(12,445,140),(17,84,290),(22,200,297),(23,267,162),(24,0,202),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,17),(7,70,84),(18,273,99),(8,21,212),(16,503,408),(19,176,491),(13,262,259),(3,48,115),(4,214,276),(9,343,247),(10,183,90),(20,3,323),(21,341,148),(11,373,71),(12,335,16),(17,186,391),(22,219,319),(23,348,242),(24,0,203),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,13,32),(7,158,120),(18,321,164),(8,229,441),(16,128,16),(19,263,41),(15,43,44),(3,165,245),(4,193,272),(9,48,410),(10,144,56),(20,193,509),(21,147,457),(11,310,508),(12,179,381),(17,395,90),(22,88,204),(23,350,243),(24,0,204),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,28,23),(7,108,48),(18,101,29),(8,450,204),(16,122,32),(19,410,207),(13,271,290),(3,194,41),(4,325,172),(9,240,175),(10,302,229),(20,361,159),(21,29,337),(11,106,374),(12,98,362),(17,214,429),(22,76,227),(23,11,436),(24,0,205),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,4,11),(7,100,2),(18,108,39),(8,42,309),(16,101,11),(19,320,110),(13,142,164),(3,203,59),(4,103,331),(9,332,256),(10,363,289),(20,80,410),(21,98,412),(11,295,51),(12,383,148),(17,428,134),(22,115,260),(23,172,74),(24,0,206),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,2),(7,128,69),(18,103,34),(8,297,71),(16,392,319),(19,233,26),(14,132,145),(5,94,30),(6,4,98),(9,168,97),(10,164,98),(20,237,29),(21,27,332),(11,339,98),(12,466,239),(17,266,488),(22,112,254),(23,356,250),(24,0,207),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,11),(7,42,140),(18,10,339),(8,63,337),(16,486,427),(19,333,129),(13,97,122),(3,272,139),(4,132,4),(9,272,211),(10,389,321),(20,18,347),(21,345,163),(11,440,208),(12,317,81),(17,401,107),(22,476,84),(23,353,247),(24,0,208),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,14),(7,89,111),(18,135,80),(8,5,291),(16,297,214),(19,369,175),(14,61,78),(5,112,62),(6,59,11),(9,333,263),(10,206,141),(20,23,352),(21,327,144),(11,140,445),(12,457,254),(17,203,425),(22,272,425),(23,48,473),(24,0,209),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,25,5),(7,75,62),(18,259,274),(8,86,436),(16,82,23),(19,482,290),(13,273,22),(3,55,85),(4,26,57),(9,257,216),(10,118,71),(20,93,432),(21,105,424),(11,355,187),(12,354,205),(17,131,357),(22,378,29),(23,175,87),(24,0,210),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,11),(7,19,140),(18,147,172),(8,298,153),(16,483,448),(19,9,347),(13,151,201),(3,119,155),(4,169,209),(9,392,344),(10,342,297),(20,177,505),(21,314,139),(11,413,253),(12,411,262),(17,514,225),(22,191,376),(23,274,179),(24,0,211),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,5),(7,14,40),(18,354,176),(8,429,445),(16,179,9),(19,192,130),(14,10,86),(5,32,48),(6,129,143),(9,421,276),(10,351,203),(20,454,398),(21,97,42),(11,239,266),(12,111,133),(17,48,486),(22,22,293),(23,432,401),(24,0,237),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,20),(7,94,53),(18,255,75),(8,387,406),(16,304,137),(19,332,281),(13,74,217),(3,125,170),(4,180,223),(9,262,132),(10,319,176),(20,381,324),(21,380,325),(11,247,275),(12,70,91),(17,78,516),(22,368,107),(23,343,316),(24,0,238),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,7,29),(7,22,148),(18,304,132),(8,396,427),(16,412,255),(19,376,322),(15,16,52),(3,248,315),(4,51,114),(9,237,96),(10,91,398),(20,425,370),(21,218,169),(11,271,289),(12,308,333),(17,389,313),(22,263,7),(23,433,404),(24,0,239),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,17),(7,136,84),(18,384,220),(8,131,165),(16,71,431),(19,325,277),(14,91,2),(5,52,83),(6,27,62),(9,148,444),(10,392,251),(20,245,189),(21,401,346),(11,40,82),(12,108,146),(17,513,423),(22,180,464),(23,123,93),(24,0,240),(0,0,0)]
] = true := by decide +kernel

private def list22_6 : List ℕ := [2133728, 2134050, 2134260, 2135618, 2142630, 2143050, 2143178, 2143500, 2143710, 2152080, 2152500, 2152628, 2153160, 2162078, 2162610, 2170980, 2171528, 2171850, 2172060, 2172954, 2180850, 2180978, 2181300, 2182868]
private lemma col22_ok_6 : checkRows22 orbitTable list22_6 [
  [(0,0,0),(0,0,1),(1,8,2),(2,24,32),(7,146,97),(18,90,8),(8,470,53),(16,168,20),(19,349,305),(14,84,9),(5,129,55),(6,95,29),(9,362,233),(10,108,431),(20,474,422),(21,102,55),(11,299,399),(12,85,190),(17,261,188),(22,280,57),(23,438,415),(24,0,241),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,14),(7,67,111),(18,393,312),(8,430,18),(16,292,148),(19,498,455),(13,212,75),(3,353,198),(4,95,322),(9,203,83),(10,78,405),(20,394,348),(21,385,340),(11,306,409),(12,47,156),(17,294,220),(22,90,414),(23,349,324),(24,0,242),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,8),(7,63,9),(18,395,316),(8,219,318),(16,280,138),(19,459,409),(13,292,165),(3,360,206),(4,364,218),(9,13,350),(10,335,212),(20,253,207),(21,425,375),(11,400,498),(12,444,33),(17,393,327),(22,111,435),(23,435,410),(24,0,243),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,11),(7,109,140),(18,117,54),(8,167,276),(16,54,443),(19,492,447),(14,156,94),(5,149,97),(6,148,106),(9,78,409),(10,149,30),(20,259,214),(21,407,357),(11,94,221),(12,82,204),(17,200,135),(22,445,236),(23,127,103),(24,0,244),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,10,14),(7,102,133),(18,238,241),(8,150,305),(16,394,287),(19,164,115),(13,7,199),(3,129,131),(4,104,110),(9,373,264),(10,2,355),(20,78,44),(21,112,74),(11,126,296),(12,213,386),(17,422,362),(22,509,336),(23,94,73),(24,0,245),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,19,2),(7,95,91),(18,244,248),(8,241,422),(16,371,261),(19,68,30),(13,176,56),(3,141,150),(4,259,267),(9,2,361),(10,64,411),(20,334,294),(21,180,145),(11,313,485),(12,495,162),(17,123,65),(22,11,372),(23,248,231),(24,0,246),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,26),(7,121,154),(18,240,245),(8,510,169),(16,153,36),(19,510,477),(14,152,98),(5,63,68),(6,68,75),(9,283,193),(10,313,216),(20,482,440),(21,107,72),(11,357,15),(12,64,257),(17,477,415),(22,6,367),(23,443,421),(24,0,247),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,8),(7,41,9),(18,129,139),(8,471,141),(16,278,164),(19,127,85),(13,44,241),(3,204,222),(4,22,48),(9,137,35),(10,287,190),(20,409,367),(21,391,352),(11,361,26),(12,19,209),(17,509,444),(22,357,183),(23,354,333),(24,0,248),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,2),(7,36,69),(18,130,146),(8,261,446),(16,265,150),(19,80,43),(13,134,23),(3,211,229),(4,293,314),(9,401,296),(10,93,437),(20,265,234),(21,432,390),(11,457,122),(12,429,95),(17,93,39),(22,375,202),(23,441,420),(24,0,249),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,31,8),(7,77,33),(18,372,68),(8,183,433),(16,383,301),(19,321,295),(13,143,51),(3,356,158),(4,27,211),(9,295,223),(10,211,134),(20,91,63),(21,116,87),(11,179,432),(12,193,438),(17,119,77),(22,242,101),(23,98,86),(24,0,250),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,7,29),(7,68,148),(18,380,79),(8,283,34),(16,361,276),(19,236,209),(13,9,223),(3,366,176),(4,190,369),(9,387,313),(10,270,198),(20,345,313),(21,185,160),(11,362,103),(12,469,220),(17,338,297),(22,275,144),(23,253,241),(24,0,251),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,20),(7,94,53),(18,374,75),(8,38,288),(16,139,46),(19,146,113),(14,71,24),(5,8,81),(6,32,117),(9,219,153),(10,75,442),(20,497,470),(21,114,84),(11,418,154),(12,39,302),(17,167,129),(22,271,139),(23,447,429),(24,0,252),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,29),(7,7,127),(18,277,383),(8,299,54),(16,249,166),(19,251,223),(13,263,186),(3,60,257),(4,222,39),(9,330,250),(10,301,226),(20,284,251),(21,440,406),(11,505,267),(12,408,158),(17,305,262),(22,97,500),(23,446,428),(24,0,253),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,14),(7,67,111),(18,107,312),(8,81,411),(16,127,62),(19,312,293),(14,134,108),(5,100,95),(6,7,155),(9,157,106),(10,281,231),(20,507,489),(21,118,95),(11,466,293),(12,15,356),(17,380,349),(22,1,443),(23,454,442),(24,0,254),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,23),(7,141,25),(18,17,214),(8,343,170),(16,236,178),(19,415,394),(13,99,39),(3,282,279),(4,144,139),(9,254,214),(10,57,8),(20,297,277),(21,446,419),(11,48,403),(12,389,214),(17,3,493),(22,363,273),(23,451,440),(24,0,255),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,7,29),(7,22,148),(18,257,132),(8,259,164),(16,358,324),(19,112,102),(13,110,70),(3,58,212),(4,258,34),(9,167,139),(10,180,148),(20,117,106),(21,126,115),(11,298,188),(12,149,34),(17,28,14),(22,231,171),(23,108,104),(24,0,256),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,8),(7,41,9),(18,258,139),(8,121,22),(16,114,79),(19,473,465),(14,55,36),(5,34,107),(6,131,38),(9,86,56),(10,42,16),(20,526,512),(21,123,109),(11,7,431),(12,517,420),(17,81,63),(22,257,211),(23,458,452),(24,0,257),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,23),(7,118,25),(18,154,45),(8,82,495),(16,232,201),(19,82,73),(13,153,121),(3,130,297),(4,182,347),(9,382,352),(10,15,428),(20,447,435),(21,409,394),(11,18,441),(12,475,384),(17,108,91),(22,65,25),(23,368,362),(24,0,258),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,17),(7,114,84),(18,157,48),(8,380,289),(16,223,187),(19,39,31),(13,237,204),(3,136,310),(4,63,240),(9,199,171),(10,264,238),(20,308,302),(21,451,438),(11,114,19),(12,357,274),(17,212,197),(22,83,37),(23,456,449),(24,0,259),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,13,32),(7,47,120),(18,202,97),(8,92,3),(16,349,322),(19,131,117),(15,33,27),(3,254,69),(4,53,236),(9,351,324),(10,232,207),(20,496,485),(21,234,225),(11,36,463),(12,202,110),(17,421,409),(22,493,459),(23,459,453),(24,0,260),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,4,11),(7,145,2),(18,1,381),(8,404,388),(16,321,315),(19,196,194),(13,112,105),(3,288,253),(4,333,299),(9,184,177),(10,438,434),(20,385,383),(21,195,191),(11,27,515),(12,409,391),(17,459,456),(22,520,512),(23,271,270),(24,0,261),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,2),(7,12,69),(18,396,376),(8,160,144),(16,103,98),(19,103,100),(14,122,119),(5,132,115),(6,99,83),(9,12,6),(10,249,244),(20,8,4),(21,128,124),(11,76,49),(12,492,473),(17,296,291),(22,517,508),(23,463,462),(24,0,262),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,17),(7,92,84),(18,293,281),(8,122,108),(16,219,213),(19,255,252),(13,280,279),(3,357,328),(4,99,73),(9,308,299),(10,218,215),(20,464,461),(21,414,413),(11,80,58),(12,448,437),(17,319,317),(22,335,329),(23,373,371),(24,0,263),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,14),(7,134,111),(18,27,25),(8,368,365),(16,498,497),(19,247,246),(14,47,46),(5,151,150),(6,151,149),(9,185,183),(10,291,290),(20,330,329),(21,434,433),(11,394,392),(12,487,486),(17,230,229),(22,150,149),(23,142,141),(24,0,264),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3 ++ (list22_4 ++ (list22_5 ++ (list22_6))))))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (forall_append (checkRows22_sound orbitTable_ok col22_ok_3) (forall_append (checkRows22_sound orbitTable_ok col22_ok_4) (forall_append (checkRows22_sound orbitTable_ok col22_ok_5) (checkRows22_sound orbitTable_ok col22_ok_6))))))

set_option maxRecDepth 4096 in
private def list23 : List ℕ := [139778, 149228, 159210, 168660, 179468, 187028, 187560, 338228, 340118, 356580, 357660, 366450, 366900, 385350, 386904, 394380, 394800, 396354, 537210, 538568, 555450, 565350, 566918, 575904, 576368, 583380, 593700, 735450, 744030, 745110, 746468, 753480, 754350, 754560, 755918, 763350, 764010, 782700, 793254, 933578, 934110, 935468, 943350, 952800, 953010, 953904, 961800, 962250, 970830, 981360, 1132350, 1133918, 1143368, 1152818, 1160378, 1170150, 1179150, 1181168, 1188600, 1190618, 1331904, 1349250, 1351268, 1358700, 1359150, 1360254, 1368150, 1377728, 1378050, 1379618, 1387500, 1387710, 1389068, 1530818, 1538700, 1539804, 1547828, 1557150, 1557278, 1557810, 1566180, 1567260, 1576500, 1585080, 1585500, 1585628, 1585950, 1587518, 1729268, 1737150, 1737360, 1746810, 1756050, 1765050, 1766604, 1783950, 1784400, 1935600, 1944600, 1945050, 1954050, 1963500, 1963628, 1982528, 2124810, 2133600, 2145068, 2154054, 2161950, 2163968, 2173418, 2181510, 2182404]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [140100, 141204, 148680, 149550, 150654, 151118, 160104, 160568, 167580, 168450, 179004, 188918, 196478, 197010, 338760, 347130, 349104, 357128, 366030, 377454, 377918, 385800, 387368, 394928, 537000, 538104, 546000, 546450, 546660, 547554, 555030, 555578, 555900, 556110, 557004, 557468, 565560, 574350, 585354, 592830, 593910, 736554, 737018, 744450, 754028, 755454, 763478, 765368, 773460, 784268, 791280, 791828, 792360, 951930, 954368, 963354, 971250, 972804, 973268, 980828, 982254, 989730, 990150, 992168, 1132028, 1132560, 1133454, 1141350, 1150800, 1151460, 1159830, 1160910, 1169280, 1169700, 1178730, 1189050, 1190154, 1332368, 1340250, 1340460, 1341354, 1348830, 1349378, 1350804, 1358280, 1359360, 1370168, 1377180, 1379154, 1387178, 1529460, 1540268, 1547280, 1547700, 1559168, 1566600, 1566728, 1575630, 1586160, 1727378, 1738718, 1746150, 1746278, 1747704, 1755600, 1755728, 1756260, 1774080, 1774950, 1783530, 1785968, 1926150, 1927254, 1927718, 1935150, 1936704, 1937168, 1944728, 1945260, 1946618, 1953630, 1954500, 1956068, 1965518, 1973400, 1974504, 1981980, 1983060, 1983954, 1984418, 2133180, 2135154, 2144604, 2152950, 2154518, 2161530, 2162400, 2163504, 2171400, 2180430]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([139778, 140100, 140310, 141204, 141668, 148680, 149100, 149228, 149550, 149760, 150654, 151118, 158130, 158550, 158678, 159000, 159210, 160104, 160568, 167580, 168000, 168128, 168450, 168660, 169554, 170018, 177030, 177450, 177578, 177900, 178110, 179004, 179468, 186480, 186900, 187028, 187350, 187560, 188454, 188918, 195930, 196350, 196478, 196800, 197010, 197904, 198368] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([139778, 140100, 140310, 141204, 141668, 148680, 149100, 149228, 149550, 149760, 150654, 151118, 158130, 158550, 158678, 159000, 159210, 160104, 160568, 167580, 168000, 168128, 168450, 168660, 169554, 170018, 177030, 177450, 177578, 177900, 178110, 179004, 179468, 186480, 186900, 187028, 187350, 187560, 188454, 188918, 195930, 196350, 196478, 196800, 197010, 197904, 198368] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([139778, 149228, 159210, 168660, 179468, 187028, 187560, 338228, 340118, 356580, 357660, 366450, 366900, 385350, 386904, 394380, 394800, 396354, 537210, 538568, 555450, 565350, 566918, 575904, 576368, 583380, 593700, 735450, 744030, 745110, 746468, 753480, 754350, 754560, 755918, 763350, 764010, 782700, 793254, 933578, 934110, 935468, 943350, 952800, 953010, 953904, 961800, 962250, 970830, 981360, 1132350, 1133918, 1143368, 1152818, 1160378, 1170150, 1179150, 1181168, 1188600, 1190618, 1331904, 1349250, 1351268, 1358700, 1359150, 1360254, 1368150, 1377728, 1378050, 1379618, 1387500, 1387710, 1389068, 1530818, 1538700, 1539804, 1547828, 1557150, 1557278, 1557810, 1566180, 1567260, 1576500, 1585080, 1585500, 1585628, 1585950, 1587518, 1729268, 1737150, 1737360, 1746810, 1756050, 1765050, 1766604, 1783950, 1784400, 1935600, 1944600, 1945050, 1954050, 1963500, 1963628, 1982528, 2124810, 2133600, 2145068, 2154054, 2161950, 2163968, 2173418, 2181510, 2182404] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([140100, 141204, 148680, 149550, 150654, 151118, 160104, 160568, 167580, 168450, 179004, 188918, 196478, 197010, 338760, 347130, 349104, 357128, 366030, 377454, 377918, 385800, 387368, 394928, 537000, 538104, 546000, 546450, 546660, 547554, 555030, 555578, 555900, 556110, 557004, 557468, 565560, 574350, 585354, 592830, 593910, 736554, 737018, 744450, 754028, 755454, 763478, 765368, 773460, 784268, 791280, 791828, 792360, 951930, 954368, 963354, 971250, 972804, 973268, 980828, 982254, 989730, 990150, 992168, 1132028, 1132560, 1133454, 1141350, 1150800, 1151460, 1159830, 1160910, 1169280, 1169700, 1178730, 1189050, 1190154, 1332368, 1340250, 1340460, 1341354, 1348830, 1349378, 1350804, 1358280, 1359360, 1370168, 1377180, 1379154, 1387178, 1529460, 1540268, 1547280, 1547700, 1559168, 1566600, 1566728, 1575630, 1586160, 1727378, 1738718, 1746150, 1746278, 1747704, 1755600, 1755728, 1756260, 1774080, 1774950, 1783530, 1785968, 1926150, 1927254, 1927718, 1935150, 1936704, 1937168, 1944728, 1945260, 1946618, 1953630, 1954500, 1956068, 1965518, 1973400, 1974504, 1981980, 1983060, 1983954, 1984418, 2133180, 2135154, 2144604, 2152950, 2154518, 2161530, 2162400, 2163504, 2171400, 2180430] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro h23 hrem q hq
  have hq' : q % 198450 ∈ ([139778, 140100, 140310, 141204, 141668, 148680, 149100, 149228, 149550, 149760, 150654, 151118, 158130, 158550, 158678, 159000, 159210, 160104, 160568, 167580, 168000, 168128, 168450, 168660, 169554, 170018, 177030, 177450, 177578, 177900, 178110, 179004, 179468, 186480, 186900, 187028, 187350, 187560, 188454, 188918, 195930, 196350, 196478, 196800, 197010, 197904, 198368] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
