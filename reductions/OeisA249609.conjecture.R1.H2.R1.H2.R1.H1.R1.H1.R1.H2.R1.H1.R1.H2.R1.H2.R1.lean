import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and column-23 reduction
   for OeisA249609 progression 3240*q + 209 on 56 classes mod 198450.
   Unconditionally proves 308/616 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (155 finite column-23 checks) and H2 (153 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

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
private def orb2 : Orbit := (10082827755, 7962538466, [
  (1199,9360002593,1), (7560,1546193531,0), (8759,1110416248,0), (15120,5212676351,0), (16319,2943657658,1), (22680,8879159171,1), 
  (23879,4776899068,1), (30240,2462814236,1), (31439,6610140478,0), (37800,6129297056,1), (38999,8443381888,1), (45360,9795779876,0), 
  (46559,193795543,1), (52920,3379434941,1), (54119,2027036953,0), (60480,7045917761,1), (61679,3860278363,0), (68040,629572826,0), 
  (69239,5693519773,1), (75600,4296055646,0), (76799,7526761183,0), (83160,7962538466,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 282037845706, [
  (54119,273618720953,0), (56700,82019594581,0), (85619,38414954078,1), (91919,206945970578,1), (243119,299541252203,0), (299819,19888985078,0), 
  (873119,266187595328,0), (926100,248649625456,1), (961319,110617844453,1), (1055819,123579110078,1), (1156619,305071392203,1), (1370819,286545423203,0), 
  (1377119,95790156578,1), (1398600,18975998581,0), (1524600,53539373581,0), (1660619,134673953453,1), (1682100,96743592331,1), (1776600,122666123581,0), 
  (1852200,215261405206,1), (1984500,107838435706,1), (2000819,253191766328,0), (2076419,119846265578,0), (2116800,415466206,0), (2154600,226356248581,0), 
  (2240219,190217297078,0), (2343600,278201311081,0), (2473319,317998094453,1), (2637119,29082842828,0), (2683800,155950653706,1), (2788319,121678124453,0), 
  (3418319,88324467578,1), (3424619,256855484078,0), (3657719,25349998328,1), (3666600,281830465456,1), (3708119,295739280953,1), (3742200,15139463956,1), 
  (3922319,277213311953,1), (4101300,185502339331,0), (4120200,118829588956,1), (4208400,286738464706,1), (4338119,262385624078,0), (4359600,112642744831,0), 
  (4422600,129924432331,1), (4687200,274364776456,1), (4930319,295704717578,1), (4989600,285459619831,0), (5024819,308665983203,0), (5058900,160754962831,1), 
  (5222700,61972837081,1), (5308319,347549780078,1), (5409119,169755779078,1), (5443200,122458743331,0), (5497319,14186028203,0), (5506200,139740430831,1), 
  (5591819,27147293828,0), (5777100,142194430456,0), (5953500,118725898831,1), (6196619,38242137203,1), (6253319,117876153203,1), (6312600,289088774206,1), 
  (6543119,325290966578,1), (6826619,4888480328,1), (6877019,275277762953,1), (6914819,208605012578,0), (7009319,221566278203,1), (7040819,345648794453,0), 
  (7324319,25246308203,1), (7326900,64323146581,1), (7330619,193777324703,0), (7352100,214950334831,1), (7478100,249513709831,1), (7711200,26026927081,1), 
  (7786800,118622208706,1), (8011019,71526667328,0), (8029919,217833433703,0), (8108100,63044301706,1), (8294519,110410464203,0), (8297100,114889364206,1), 
  (8426819,56698979453,0), (8477219,327088262078,1), (8580600,192656957956,1), (8590619,127070010953,0), (8637300,351924989956,1), (8741819,219665292578,0), 
  (8748119,28910025953,0), (8895600,279065395456,0), (8958600,296347082956,1), (9378119,354842652203,0), (9487800,225941488081,0), (9560819,212234166953,0), 
  (9620100,118518518581,0), (9712019,304829448578,1), (9875819,15914196953,0), (10054800,22190392456,0), (10073700,314803925206,0), (10105200,323444768956,0), 
  (10159319,54797993828,1), (10206000,207380955706,1), (10291619,1086509078,0), (10313100,308617081081,0), (10376100,325898768581,0), (10546200,85130298331,0), 
  (10565100,18457547956,0), (10640700,111052829581,1), (10827119,314057869703,1), (10943100,122147672956,1), (10978319,47366868203,0), (11176200,257947173331,0), 
  (11362619,267742947203,0), (11415600,251760329206,1), (11459700,335714767081,1), (11545319,125134461953,0), (11709119,195505493453,1), (11907000,314700235081,0), 
  (11963700,114681983956,1), (11998919,43634023703,1), (12026700,131963671456,1), (12206819,215863321328,0), (12263519,295497337328,0), (12266100,125776827331,1), 
  (12282419,82517820578,0), (12496619,63991851578,1), (12679319,280669649453,1), (12729719,191772648953,1), (12868319,306592180703,0), (12877200,5980169581,0), 
  (13410119,69521991578,1), (13567619,330648289703,0), (13589100,129405981706,0), (13664700,222001263331,1), (13699919,276936804953,1), (13740300,314596544956,1), 
  (13891500,140500825081,1), (13983419,315820601828,1), (13998600,241736950456,0), (14023800,33077855581,1), (14061600,259018637956,1), (14191319,128763616328,1), 
  (14231700,18250167706,0), (14250600,310863700456,1), (14357700,52813542706,1), (14534100,29345011081,1), (14695319,317652460703,0), (14701619,126897194078,0), 
  (14985119,165780990953,0), (15117419,112069506203,0), (15441300,62629541206,0), (15514319,310221335078,1), (15548400,163865666581,1), (15564719,221324334578,0), 
  (15615119,132427334078,1), (15665519,43530333578,0), (15995700,142851134581,0), (16027200,151491978331,0), (16112819,152785161953,0), (16266600,145305134206,1), 
  (16518600,214431884206,0), (16818419,345372287453,1), (16931819,145354036328,0), (16965900,193417352206,1), (17215319,184237833203,0), (17350200,155121132706,1), 
  (17404319,210160364453,0), (17476200,189684507706,0), (17498819,223121630078,0), (17662619,293492661578,1), (17684100,174856819831,0), (17914619,208293942203,1), 
  (17946119,332376458453,1), (17952419,141621191828,0), (17980200,327938007706,0), (18160319,313850489453,0), (18450119,161979019703,0), (18784019,111965816078,0), 
  (18786600,118000067956,1), (18821819,45293065703,0), (18830700,201954505831,0), (18916319,58254331328,0), (19017119,239746613453,1), (19231319,221220644453,0), 
  (19259100,247612724206,1), (19385100,282176099206,0), (19542600,325380317956,0), (19618200,58689316456,1), (19637100,351302849206,1), (19653419,15637689953,0), 
  (19712700,84611847706,0), (19861319,187866987578,1), (19936919,54521486828,1), (19977300,229052191831,1), (20015100,95706691081,0), (20185200,214224503956,0), 
  (20248200,231506191456,0), (20333819,252673315703,1), (20487600,225319347331,0), (20655119,224884362203,1), (20865600,329009472331,1), (21161700,122804377081,1), 
  (21278819,22999688828,1), (21285119,191530705328,0), (21467819,48922220078,1), (21518219,319311502703,1), (21527100,151180907956,1), (21782819,211888533203,1), 
  (21949200,338825470831,0), (21980700,347466314581,0), (22283100,358561157956,0), (22453200,117792687706,0), (22472100,51119937331,0), (22639619,137784657203,1), 
  (22734119,150745922828,0), (22790819,230379938828,0), (22812300,288155563081,0), (22885319,243341204453,1), (23168819,282225001328,0), (23429700,26372560831,1), 
  (23530500,269595030706,1), (23868119,306281110328,1), (23870700,147344373331,1), (23905919,239608359953,0), (24173100,158439216706,1), (24189419,278492156828,1), 
  (24472919,317375953703,1), (24586319,117357702578,0), (24636719,28460702078,1), (24687119,298849984703,0), (24775319,143280233828,1), (24901319,280324015703,1), 
  (24970619,337733781578,0), (25080300,191723746831,1), (25184819,319207812578,1), (25187400,292959872206,1), (25317119,265496327828,1), (25571700,254663652706,0), 
  (25666200,280586183956,1), (25798500,173163214456,1), (25814819,285854155703,1), (25871519,6201888578,0), (25968600,291681027331,1), (26098319,324737952578,1), 
  (26155019,45085685453,1), (26264700,85475932081,0), (26287319,350660483828,1), (26441100,62007400456,1), (26756100,148415837956,1), (26819100,165697525456,0), 
  (27024419,308043842453,0), (27232319,120986856953,1), (27348300,95291930581,1), (27455400,196528055956,0), (27522119,328401670328,1), (27556200,80464242706,0), 
  (27736319,309875701328,1), (27902700,175513523956,0), (27915300,250827118081,1), (27934200,184154367706,1), (27965700,192795211456,1), (28019819,348759498203,0), 
  (28022400,352063243456,1), (28173600,177967523581,0), (28406700,313767023956,1), (28425600,247094273581,1), (28532700,348330398956,0), (28687619,248733090953,0), 
  (28872900,226079741581,1), (29036700,127297615831,1), (29276100,121110771706,1), (29320200,205065209581,1), (29405819,59809683203,1), (29569619,130180714703,0), 
  (29821619,44981995328,1), (29859419,337595528078,1), (30067319,150538542578,0), (30142919,17193041828,1), (30426419,56076838703,1), (30539819,215344870703,1), 
  (30590219,126447870203,0), (30691019,307940152328,0), (30693600,150662457331,1), (30737700,234616895206,0), (30823319,254228667578,0), (30854819,19024900703,0), 
  (30924119,76434666578,1), (31033800,28411799956,1), (31166100,280275113581,0), (31525200,91351705831,1), (31768319,24555040703,0), (31825019,104189056703,1), 
  (31843919,250495823078,0), (31859100,111087392956,0), (31884300,261714581206,0), (32007719,320866854578,1), (32051819,63438837578,0), (32108519,143072853578,0), 
  (32111100,180214142956,1), (32155200,264168580831,0), (32218200,281450268331,0), (32291219,464368328,0), (32394600,257981736706,1), (32562119,61572415328,0), 
  (32709600,344390174206,1), (32977919,46744727453,1), (33068700,155466766456,0), (33192119,28218758453,0), (33408900,33216109081,1), (33425219,155999555828,0), 
  (33475619,67102555328,0), (33689819,48576586328,1), (33868800,87515171206,0), (34190100,31937264206,0), (34357619,307836462203,1), (34454700,176377608331,0), 
  (34641119,346720259078,1), (34697819,67067991953,1), (34719300,320817952456,1), (34792319,80029257578,0), (35176619,300405336578,0), (35210700,24471575206,0), 
  (35229600,317085107956,1), (35264819,144835585703,0), (35273700,41753262706,1), (35336700,59034950206,0), (35523119,228167882828,0), (35812919,76296413078,0), 
  (35964119,168891694703,0), (36077519,328159726703,0), (36310619,96654240953,0), (36594119,135538037828,1), (36647100,346636793581,0), (36877619,174421834703,0), 
  (37098119,324426882203,1), (37119600,116963166706,0), (37224119,102184380953,0), (37403100,194730760456,1), (37721819,122542208828,0), (37797419,348482991203,0), 
  (37812600,307061729206,1), (38045700,83574946456,0), (38108700,100856633956,1), (38171700,118138321456,0), (38244719,98451536453,1), (38348100,94669789831,0), 
  (38358119,257719568453,1), (38509319,350314850078,1), (38663100,181078227331,0), (39022200,351441102706,0), (39139319,316961193203,0), (39255300,127954319956,1), 
  (39362400,229190445331,0), (39378719,253986723953,1), (39387600,20531350456,0), (39429119,165089723453,1), (39463200,113126632081,0), (39479519,76192722953,1), 
  (39809700,208175913331,0), (39822300,283489507456,0), (40332600,279756662956,1), (40408200,13065661456,0), (40439700,21706505206,1), (40500119,72459878453,0), 
  (40632419,18748393703,0), (40745819,178016425703,1), (40779900,258742130956,0), (40824000,342696568831,0), (41218319,242822753828,1), (41227200,237727598956,1), 
  (41290200,255009286456,0), (41476619,326155050953,1), (41498100,240181598581,0), (41728619,240956331578,0), (41731200,16694815831,0), (41760119,5752564703,0), 
  (41974319,346512878828,1), (42031019,66860611703,1), (42264119,194641409078,0), (42497219,322422206453,0), (42600600,183324846706,1), (42635819,77955455078,1), 
  (42644700,267279284581,0), (42761819,214999236953,0), (42831119,272409002828,0), (42940800,61074189331,0), (43047900,162310314706,0), (43177619,200171549078,1), 
  (43356600,31418813581,1), (43451100,57341344831,1), (43675319,220529376953,1), (43750919,87183876203,1), (43766100,143749782331,0), (43791300,294376970581,1), 
  (43829100,161031469831,1), (44015519,339047189828,1), (44018100,212876532331,1), (44147819,285335705078,1), (44198219,196438704578,1), (44469119,257546751578,0), 
  (44679600,35047967956,0), (44752619,296430548453,1), (44884919,242719063703,1), (45315900,65878498456,0), (45341100,216505686706,1), (45775800,120177560581,1), 
  (45794700,53504810206,1), (45826200,62145653956,1), (45880319,283434719453,1), (45882900,221413685956,1), (45927000,305368123831,0), (46012619,229723234703,1), 
  (46267200,183117466456,1), (46361700,209039997706,1), (46548119,183408312203,0), (46626300,353480341831,1), (46664100,220134841081,0), (46699319,276003593828,0), 
  (46777500,179384621956,0), (46897200,355934341456,0), (47083619,137093389703,1), (47171819,340809921953,1), (47180700,74415652081,0), (47243700,91697339581,0), 
  (47344500,334919809456,1), (47430119,64855935953,0), (47682119,338943499703,0), (47713619,103739732828,1), (47719919,272270749328,1), (48217619,292628577203,0), 
  (48286919,350038343078,1), (48554100,20012899831,1), (48589319,175942623203,1), (48598200,103967337706,0), (48683819,188903888828,0), (48894300,257048525581,1), 
  (49001400,358284650956,0), (49152600,184188931081,0), (49288619,199998732203,0), (49385700,319988431456,1), (49685519,38864277953,0), (49719600,339724118581,1), 
  (49744800,131065023706,0), (49868219,255542075828,0), (49912319,357400341953,1), (49952700,116237335831,0), (49971600,49564585456,0), (50101319,24036590078,1), 
  (50255100,127332179206,1), (50422619,355533919703,1), (50570100,213740616706,0), (50633100,231022304206,0), (50706119,35131433453,0), (50838419,340706231828,1), 
  (50929200,24817208956,0), (51052619,322180262828,1), (51162300,160616709331,0), (51269400,261852834706,1), (51294600,53193739831,1), (51336119,1777776578,0), 
  (51370200,145789021456,0), (51550319,342538090703,0), (51716700,240838302706,0), (51729300,316151896831,1), (51748200,249479146456,1), (51779700,258119990206,0), 
  (51833819,22135604453,0), (51880500,142056176956,0), (51966119,327710402828,0), (51987600,243292302331,0), (52239600,312419052331,0), (52315200,45728050831,0), 
  (52346700,54368894581,1), (52407119,268434214703,0), (52501619,281395480328,0), (52558319,1743213203,0), (52652819,14704478828,0), (52731000,16072675081,1), 
  (52850700,192622394581,1), (52936319,53588275703,0), (53071200,253108300831,0), (53090100,186435550456,0), (53125319,79510806953,0), (53134200,270389988331,0), 
  (53197200,287671675831,0), (53219819,92472072578,0), (53298000,171607862581,1), (53383619,162843104078,0), (53405100,272843987956,0), (53581500,249375456331,0), 
  (53635619,77644384703,1), (53701200,66638892706,0), (53824619,103566915953,1), (53940600,60452048581,0), (54171119,31329462203,1), (54240419,88739228078,1), 
  (54353819,248007260078,0), (54505019,340602541703,0), (54507600,215987236081,0), (54551700,299941673956,1), (54637319,286891056953,0), (54668819,51687290078,0), 
  (54952319,90571086953,1), (54958619,259102103453,1), (54980100,345599892331,0), (55106100,20876984206,0), (55242119,297985900328,0), (55263600,64081202956,0), 
  (55339200,156676484581,0), (55358100,90003734206,1), (55374419,244274415578,1), (55414800,249271766206,0), (55639019,136851446078,0), (55657919,283158212453,0), 
  (55698300,327039359956,1), (55821719,353529243953,1), (55969200,329493359581,0), (56054819,122023758203,0), (56105219,33126757703,1), (56208600,323306515456,0), 
  (56218619,192394789703,0), (56369819,284990071328,0), (56376119,94234804703,0), (56586600,67710357331,0), (56659619,133118601578,0), (56791919,79407116828,1), 
  (56882700,220791545206,0), (57115800,356591045581,1), (57188819,277558945703,0), (57222900,98540887831,1), (57239219,188661945203,0), (57248100,249168076081,1), 
  (57670200,77526355831,0), (57682800,152839949956,1), (57789900,254076075331,0), (57834000,338030513206,1), (57919619,66411287828,1), (58171619,340498851578,0), 
  (58193100,149107105456,0), (58209419,273826101203,1), (58268700,241702387081,0), (58300200,250343230831,1), (58360619,7135099703,0), (58455119,20096365328,1), 
  (58511819,99730381328,0), (58571100,252797230456,1), (58606319,112691646953,0), (58640400,128092573456,0), (58684500,212047011331,0), (58804200,29310447706,0), 
  (58889819,151575443828,0), (59024700,89796353956,1), (59078819,177497975078,0), (59087700,107078041456,1), (59173319,190459240703,0), (59251500,8295915706,1), 
  (59589119,175631552828,0), (59591700,245331541456,1), (59654700,262613228956,1), (59778119,201554084078,0), (59891519,1535832953,0), (59894100,256426384831,0), 
  (59910419,147842599328,1), (60124619,129316630328,0), (60307319,345994428203,1), (60357719,257097427703,0), (60408119,168200427203,1), (60461100,52675289206,1), 
  (60496319,12630676328,1), (60590819,25591941953,1), (60622319,149674458203,0), (60691619,207084224078,0), (60908400,31660757206,0), (60912119,357089271578,0), 
  (60933600,182287945456,0), (61038119,134846770328,0), (61059600,216851320456,0), (61311600,285978070456,0), (61327919,342261583703,0), (61368300,85959819331,1), 
  (61519500,271150382581,1), (61535819,155204598203,1), (61611419,21859097453,0), (61626600,13100224831,0), (61689600,30381912331,1), (61775219,92230128953,1), 
  (61878600,82226974831,1), (61922700,166181412706,1), (62008319,220010926328,1), (62162100,159994568581,1), (62172119,290381957828,1), (62218800,319262600581,1), 
  (62323319,23690956328,1), (62477100,246403006081,0), (62613119,231105769703,0), (62745419,177394284953,0), (62959619,158868315953,0), (63069300,193279098706,1), 
  (63142319,16259830703,1), (63192719,286649113328,1), (63201600,85856129206,1), (63293519,108855112328,0), (63636300,348814286206,1), (63655200,282141535831,1), 
  (63686700,290782379581,0), (63743400,90764128456,0), (64125119,79199736578,1), (64127700,52467908956,0), (64253700,87031283956,0), (64446419,51410783078,1), 
  (64465319,197717549453,0), (64486800,222830784331,0), (64638000,48735064456,1), (64757700,225284783956,0), (64997100,219097939831,1), (65104200,320334065206,0), 
  (65126819,288446408828,1), (65312100,305506377331,1), (65337300,96847282456,0), (65488500,282037845706,0)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 330086409193, [
  (6300,314913087568,0), (129719,219569510084,1), (233100,127959792193,1), (249419,135304001834,0), (356519,305736003959,1), (516600,163732885318,0), 
  (648900,204379414318,0), (728219,157528251959,1), (774900,260199264943,1), (1058400,295972358068,0), (1436400,104145626818,0), (1578719,31544750084,1), 
  (1862219,229074438209,1), (1908900,44005354318,1), (2038619,256172124209,1), (2097900,307378271818,1), (2322119,94415529209,1), (2416619,160258758584,0), 
  (2419200,252111435193,0), (2429219,264847531334,1), (2605619,291945217334,1), (2662319,44022128459,1), (2996219,300620624459,1), (3250800,45664396318,1), 
  (3456119,165961715459,1), (3534300,81437489443,0), (3563219,336393717584,1), (3796319,115568314709,1), (3836700,71690617693,1), (4023119,201734808584,1), 
  (4042019,358617967709,1), (4050900,274370248693,0), (4271400,102590274943,1), (4460400,6676909318,0), (4609019,35104777709,0), (4649400,270049826818,0), 
  (4743900,42450002443,0), (4779119,9908077334,0), (4785419,62202463709,0), (4794300,280349712568,0), (4949219,343997660084,0), (5046300,32703130693,0), 
  (5103000,255429519193,0), (5295719,345898645709,0), (5329800,68476223818,0), (5405400,245682647443,1), (5468400,93949431193,1), (5862719,22385455709,0), 
  (5919419,133748649959,1), (5953500,3462515443,1), (6083219,56257563209,1), (6146219,219915143834,0), (6310019,142424057084,1), (6470100,196395274693,1), 
  (6602400,237041803693,1), (7011900,328634747443,1), (7377300,167154659443,0), (7389900,136808016193,0), (7532219,227519086334,1), (7582619,286587894209,0), 
  (7765319,6693683459,0), (7815719,65762491334,1), (7912800,314567453818,1), (7992119,92860177334,1), (8149619,322360987334,0), (8196300,350340546943,1), 
  (8275619,290389865459,1), (8372700,284773824568,0), (8382719,101535584459,1), (8653619,194476499834,1), (8949719,137308677584,0), (9126119,164406363584,0), 
  (9182819,275769557834,1), (9315119,296092822334,1), (9487800,114099878818,1), (9790200,104353007068,0), (9865800,281559430693,1), (9995519,195306020834,0), 
  (10004400,307032638068,0), (10149300,317332523818,0), (10180800,241465915693,0), (10224900,135252664318,1), (10260119,235952549834,0), (10335719,144912620084,1), 
  (10602900,302712216193,1), (10619219,342442308209,0), (10638119,140039184209,0), (10697400,75112391818,1), (10738919,258176799959,1), (10779300,237145493818,0), 
  (10808219,114842483834,1), (10965719,344343293834,0), (11091719,312372171959,0), (11358900,278345036818,1), (11421900,126611820568,1), (11589419,132193298084,0), 
  (11598300,61045098193,0), (11736900,86518305568,0), (11753219,54702211334,1), (11774700,354764658943,0), (11831400,218204764318,0), (11872919,329722986209,1), 
  (11913300,20951583193,1), (12020400,122291398693,0), (12140100,193284570943,0), (12156419,167966391209,1), (12272400,233931099943,0), (12417300,244230985693,0), 
  (12666719,92376290084,0), (12681900,325524043693,0), (13252619,285032542334,1), (13343400,169470405568,1), (13435319,5138331584,0), (13718819,202668019709,1), 
  (13815900,109330133068,0), (14023800,327183085693,1), (14181300,307136328193,1), (14569319,76684517834,0), (14609700,353209307068,1), (14903219,333283013834,0), 
  (14968800,206902540693,1), (15079619,1094416709,0), (15136319,112457610959,1), (15157800,110989175068,0), (15441300,146762268193,0), (15460200,101242303318,0), 
  (15703319,148230704084,1), (15743700,137015396443,1), (15819300,314221820068,0), (15957900,339695027443,0), (16134300,274128305068,0), (16178400,167915053693,1), 
  (16213619,72640602959,1), (16289219,340886956334,1), (16367400,72001688068,0), (16402619,204327061709,0), (16556400,335374605568,1), (16686119,42570466709,1), 
  (16701300,345674491318,1), (16732800,269807883193,1), (16856219,17373766334,0), (16919219,181031346959,1), (16953300,98027909443,1), (16959600,82854587818,0), 
  (17045219,149060225084,1), (17253119,78343559834,0), (17312400,311007426193,0), (17375400,159274209943,0), (17551800,93707487568,1), (17690400,119180694943,0), 
  (17769719,55047845084,0), (17784900,250867153693,0), (17866800,53613972568,1), (18011700,63913858318,0), (18093600,225946960318,0), (18109919,4654444334,0), 
  (18225900,266593489318,0), (18370800,276893375068,0), (18377100,261720053443,1), (18588719,26878694459,0), (18635400,358186433068,1), (18922619,283477190459,1), 
  (19145700,207006230818,0), (19388819,201112667834,0), (19643400,86172671818,0), (19672319,39356072834,0), (19769400,141992522443,0), (19819800,20605949443,0), 
  (19899119,125522566709,0), (19958400,46079156818,1), (20182619,323052254834,1), (20239319,75129165959,0), (20277119,29609201084,0), (20289719,134197973834,1), 
  (20412000,31458849193,1), (20418300,16285527568,0), (20466119,161295659834,1), (20856719,169971066959,0), (21089819,308431947209,0), (21111300,143651564443,0), 
  (21186900,320857988068,1), (21222119,328755211709,0), (21237300,199471415068,1), (21316619,35312157959,0), (21581219,75958686959,0), (21656819,344205040334,1), 
  (21697200,169677785818,1), (21772800,346884209443,1), (21911400,13071133693,0), (21959219,339331604459,0), (22087800,306790694443,0), (22131900,200577443068,0), 
  (22167119,268614939209,0), (22526219,15818414459,1), (22545119,172701573584,1), (22604400,140437170568,1), (22809719,213348102584,0), (22872719,17719400084,1), 
  (22906800,130690298818,1), (22963500,353416687318,1), (23190300,166463391943,1), (23206619,274317896084,1), (23496419,164855687459,0), (23505300,126369876943,1), 
  (23643900,151843084318,0), (23723219,251022181334,1), (23779919,3099092459,1), (23820300,86276361943,1), (23943719,284894288834,0), (23965200,96576247693,0), 
  (24006719,89265586334,1), (24047100,258609349693,0), (24063419,200628780584,0), (24324300,309555764443,1), (24462900,335028971818,1), (24872400,67335632443,0), 
  (25250400,234795184318,1), (25443119,155938336709,1), (25596900,118835061193,0), (25625819,235330409084,0), (25722900,174654911818,1), (25773300,53268338818,0), 
  (25852619,321496902959,0), (25930800,33221581318,1), (26010119,191711429834,1), (26192819,271103502209,0), (26230619,225583537334,1), (26365500,64121238568,0), 
  (26476319,109346907209,1), (26514119,63826942334,1), (26516700,59247802693,1), (26577119,227484522959,1), (26649000,99894331693,1), (26759819,306876595334,0), 
  (26810219,6659120084,1), (26875800,272227319443,1), (27064800,176313953818,0), (27175619,165443264834,0), (27367200,166567082068,1), (27377219,42432213209,1), 
  (27534719,271933023209,1), (28041300,339453083818,0), (28120619,105302992334,1), (28196219,14263062584,0), (28274400,137326466818,1), (28463400,41413101193,0), 
  (28498619,9389626709,0), (28557900,173099559943,1), (28593119,75232856084,1), (28608300,51712986943,0), (28668719,343479209459,1), (28860300,163352688193,1), 
  (28866600,148179366568,0), (28917000,26792793568,1), (28952219,181722614459,1), (29160119,111005949209,0), (29219400,17045921818,1), (29458800,159032266318,1), 
  (29613719,283338936959,1), (29635200,93465543943,1), (29880900,220278566818,0), (29897219,121582341959,0), (29960219,285239922584,0), (30000600,291271739068,1), 
  (30016919,37316833709,0), (30527219,321013015709,1), (30825900,99998021818,1), (30829619,316139579834,0), (31052700,272331009568,1), (31113119,154382984834,0), 
  (31191300,297804216943,0), (31295819,233775057209,1), (31396619,351912672959,1), (31550400,151497450568,0), (31579319,72018462209,0), (31629719,131087270084,0), 
  (31676400,207317301193,0), (31726800,85930728193,0), (31806119,158184956084,1), (31865400,111403935568,1), (31963619,28399482959,1), (32010300,121703821318,1), 
  (32089619,355714644209,1), (32146319,107791555334,1), (32184119,62271590459,1), (32186700,56137098943,0), (32196719,166860363209,1), (32319000,96783627943,1), 
  (32373119,193958049209,1), (32467619,259801278584,1), (32530619,64172576084,0), (32713319,143564648459,1), (32829300,304889708818,0), (32940119,229731142334,1), 
  (32996819,341094336584,0), (33093900,26896483693,1), (33144300,264796193818,1), (33301800,244749436318,1), (33320700,199229471443,0), (33330719,238406549459,0), 
  (33488219,108621076334,0), (33563819,17581146584,0), (33604200,235002564568,0), (33686100,37749383443,0), (33736500,275649093568,1), (33790619,103747640459,1), 
  (33818400,78395912443,0), (33866219,12707710709,0), (33963300,88695798193,0), (34038900,265902221818,1), (34074119,301277328584,1), (34093019,98874204584,1), 
  (34227900,169988856193,0), (34263119,73677504209,1), (34552919,323501578709,0), (34561800,84375376318,0), (34593300,8508768193,0), (34622219,180167262584,1), 
  (34820100,180841755943,0), (34905719,18410667584,1), (35063219,247911477584,1), (35172900,49708311193,0), (35227019,170420390834,0), (35403419,197518076834,0), 
  (35588700,126127933318,0), (35630219,283684570709,1), (35645400,348854321818,1), (35686919,35761481834,0), (35721000,166774462318,0), (35727300,151601140693,1), 
  (35834400,252940956193,1), (35850719,317556678209,1), (35970419,233291169959,1), (36231300,15594260068,1), (36237600,420938443,1), (36369900,41067467443,1), 
  (36449219,255515420084,1), (36480719,157701068834,0), (36495900,96887318068,1), (36779400,132660411193,1), (37006200,304993398943,0), (37066619,350357321084,1), 
  (37144800,330466606318,0), (37249319,70463110334,0), (37350119,188600726084,1), (37532819,267992798459,1), (37629900,239979690568,1), (37680300,118593117568,1), 
  (37759619,354159292334,0), (37917119,224373819209,1), (37995300,78499602568,0), (38043119,192402697334,0), (38137619,258245926709,1), (38150219,3548416334,0), 
  (38278800,114272695693,0), (38326619,30646102334,0), (38421119,96489331709,1), (38484119,260146912334,0), (38717219,39321509459,0), (38782800,337552098193,0), 
  (38950319,177782389709,1), (38971800,241638732568,0), (39047400,59558873068,1), (39255300,277411825693,0), (39274200,231891860818,1), (39284219,75094602584,1), 
  (39441719,304595412584,0), (39557700,267664953943,1), (39633300,85585094443,0), (39639600,70411772818,0), (39690000,308311482943,0), (39744119,299721976709,0), 
  (39763019,97318852709,0), (39992400,298564611193,0), (40027619,137965381709,1), (40046519,294848540834,0), (40103219,46925451959,0), (40181400,202651245568,0), 
  (40216619,269651840459,1), (40330019,133091945834,0), (40370400,106737879943,0), (40464900,238424338693,1), (40515300,117037765693,0), (40546800,41171157568,0), 
  (40670219,82698545084,0), (40767300,228677466943,1), (40773600,213504145318,1), (40859219,214385003834,0), (41126400,82370700568,0), (41180519,7108443959,1), 
  (41365800,224357045068,1), (41504400,249830252443,1), (41542200,158790322693,0), (41583719,120372623834,1), (41680800,184263530068,1), (41787900,285603345568,0), 
  (41804219,154244731334,1), (41867219,317902311959,1), (41923919,69979223084,1), (42039900,37956763693,1), (42323400,73729856818,0), (42402719,92203473209,0), 
  (42449400,129549707443,1), (42736619,348801969209,1), (42959700,337655788318,1), (43020119,187045374209,0), (43098300,3842712568,1), (43253219,325506254459,1), 
  (43457400,216822229318,1), (43486319,104680851584,0), (43536719,163749659459,1), (43583400,272642079943,1), (43772400,176728714318,0), (43917300,187028600068,0), 
  (44093700,121461877693,1), (44103719,199522752584,0), (44232300,146935085068,1), (44280119,226620438584,0), (44336819,337983632834,1), (44374619,292463667959,0), 
  (44437619,96834965459,1), (44509500,197881499818,0), (44620319,176227037834,0), (44670719,235295845709,1), (44847119,262393531709,0), (44925300,274301121943,0), 
  (45000900,92221262443,1), (45051300,330120972568,1), (45130619,100636936709,0), (45187319,212000130959,0), (45227700,264554250193,0), (45395219,141283465709,0), 
  (45470819,50243535959,0), (45511200,300327343318,1), (45593100,103074162193,1), (45643500,340973872318,1), (45773219,45370100084,0), (45870300,154020576943,0), 
  (45901800,78153968818,1), (46170119,106339893584,1), (46283519,329066282084,0), (46323900,139400269318,1), (46359119,238026352334,1), (46418400,271086728068,1), 
  (46812719,51073056959,1), (46970219,280573866959,1), (47020619,339642674834,0), (47134019,203082780209,0), (47310419,230180466209,1), (47474219,152689379459,0), 
  (47495700,191452712068,0), (47552400,54892817443,1), (47634300,216925919443,0), (47757719,350219067584,0), (47820719,154590365084,1), (47984519,77099278334,1), 
  (47993400,70619153068,0), (48276900,106392246193,1), (48356219,288177809459,0), (48387719,190363458209,0), (48686400,197985189943,1), (48690119,185490022334,1), 
  (48973619,23733427334,0), (49064400,6158458693,1), (49206719,162194307584,1), (49257119,221263115459,1), (49439819,300655187834,0), (49490219,437712584,1), 
  (49536900,305304469318,1), (49587300,183917896318,1), (49725900,209391103693,0), (49824119,257036208584,0), (49902300,143824381318,0), (50044619,290908316084,0), 
  (50185800,179597474443,1), (50233619,63308491709,0), (50328119,129151721084,0), (50330700,189897360193,1), (50391119,292809301709,0), (50573819,12915090959,1), 
  (50857319,210444779084,0), (50878800,306963511318,0), (51004800,3497078818,0), (51162300,342736604443,0), (51181200,297216639568,0), (51191219,107756991959,0), 
  (51424319,246217872209,1), (51464700,332989732693,0), (51546600,135736551568,0), (51651119,332384366084,1), (51823800,186682966318,0), (51934619,170627771084,0), 
  (51953519,327510930209,1), (52123619,302314229834,0), (52237019,165754335209,0), (52277400,172062658693,0), (52293719,277117529459,1), (52312619,74714405459,1), 
  (52315200,81022728943,1), (52413419,192852021209,0), (52453800,106495936318,1), (52674300,294002245693,1), (52766219,247047393209,1), (52957800,329775338818,0), 
  (53087519,39770833334,1), (53096400,355248546193,0), (53427719,348663715709,1), (53449200,224115101443,1), (53505900,87555206818,1), (53547419,264398207459,1), 
  (53732700,259888194568,1), (53774219,350564701334,0), (53814600,62635013443,0), (53946900,103281542443,0), (54309719,124865862584,1), (54639900,230647579318,0), 
  (55364400,282147008068,1), (55393319,137343240959,1), (55490400,337966858693,1), (55540800,216580285693,1), (55620119,223509734834,1), (55698300,196533528193,1), 
  (55855800,176486770693,1), (55903619,61753139834,1), (56133000,227433185443,0), (56139300,212259863818,1), (56187119,259282827959,1), (56281619,325126057334,1), 
  (56284200,222559749568,0), (56416500,263206278568,1), (56754119,295055921084,0), (56832300,339625900693,1), (56907900,157546041193,0), (57037619,133299326084,0), 
  (57134700,329879028943,1), (57302219,173945855084,1), (57377819,82905925334,0), (57418200,6365838943,0), (57500100,168398940943,1), (57604619,169072419209,1), 
  (57777300,219345355693,1), (57852900,37265496193,1), (57888119,7315824209,1), (57963719,275562177584,0), (58077119,139002282959,1), (58247219,113805582584,0), 
  (58375800,215024933818,1), (58530719,311335270709,1), (58627800,326664635068,0), (58634100,311491313443,1), (58684500,190104740443,0), (58719719,83735446334,0), 
  (58877219,313236256334,0), (58927619,13018781084,1), (58986900,180357868693,0), (59041019,235745169584,1), (59049900,28624652443,0), (59226300,322344213193,0), 
  (59402700,256777490818,0), (59459400,120217596193,1), (59535000,297424019818,1), (59727719,187252754459,0), (59768100,95297402818,1), (59891519,109761667709,0), 
  (59900400,135943931818,0), (60045300,146243817568,0), (60051600,131070495943,1), (60263219,320840198834,0), (60294719,223025847584,0), (60593400,263309968693,0), 
  (60597119,218152411709,1), (60880619,56395816709,1), (60971400,71483237443,1), (61494300,249242675068,0), (61632900,274715882443,1), (61731119,289698597959,0), 
  (61777800,285015768193,0), (61809300,209149160068,0), (61857119,257727476084,1), (61951619,323570705459,1), (62086500,260095574818,1), (62140619,95970881084,0), 
  (62235119,161814110459,0), (62298119,325471691084,0), (62370000,295868667943,1), (62531219,104646288209,0), (62764319,243107168459,1), (62896619,263430432959,1), 
  (62911800,68821857568,0), (62991119,329273662334,0), (63069300,48775100068,1), (63098219,140419381334,0), (63255719,10633908209,1), (63447300,216234651943,0), 
  (63504000,79674757318,0), (63577019,162643631459,1), (63585900,241707859318,0), (63633719,274006825709,0), (63762300,176141136943,1), (63841619,203290160459,1), 
  (63860519,887036459,0), (64030619,334976619209,1), (64219619,107376794834,1), (64278900,9787613068,1), (64314119,173220024209,0), (64320419,225514410584,1), 
  (64329300,247687323193,0), (64547219,311680904459,0), (64830719,149924309459,0), (64864800,35813834443,1), (64881119,208993117334,0), (64940400,213020258068,1), 
  (65170919,99530908709,0), (65334719,22039821959,0), (65412900,152879985568,1), (65488500,330086409193,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1058696914275, 138542459399, [
  (22680,482275223774,1), (38999,73821788212,1), (45360,826007988149,0), (68040,111043838249,0), (90720,454776602624,1), (113400,798509366999,1), 
  (136080,83545217099,1), (158760,427277981474,1), (181440,771010745849,1), (197759,747538006387,1), (204120,56046595949,1), (226800,399779360324,1), 
  (249480,743512124699,1), (272160,28547974799,0), (294840,372280739174,0), (317520,716013503549,1), (340200,1049353649,1), (356519,362557310287,1), 
  (362880,344782118024,0), (385560,688514882399,0), (430920,317283496874,0), (453600,661016261249,1), (476280,1004749025624,1), (498960,289784875724,1), 
  (515279,1036273528462,0), (521640,633517640099,0), (544320,977250404474,0), (567000,262286254574,0), (589680,606019018949,0), (612360,949751783324,1), 
  (635040,234787633424,0), (657720,578520397799,1), (674039,651292832362,1), (680400,922253162174,1), (703080,207289012274,1), (725760,551021776649,0), 
  (748440,894754541024,0), (771120,179790391124,0), (793800,523523155499,0), (816480,867255919874,1), (832799,266312136262,1), (839160,152291769974,0), 
  (861840,496024534349,0), (884520,839757298724,1), (907200,124793148824,0), (929880,468525913199,1), (952560,812258677574,0), (975240,97294527674,1), 
  (991559,940028354437,0), (997920,441027292049,0), (1020600,784760056424,1), (1043280,69795906524,1), (1065960,413528670899,0), (1088640,757261435274,0), 
  (1111320,42297285374,0), (1134000,386030049749,0), (1150319,555047658337,1), (1156680,729762814124,0), (1179360,14798664224,1), (1202040,358531428599,1), 
  (1224720,702264192974,1), (1247400,1045996957349,1), (1270080,331032807449,1), (1292760,674765571824,0), (1309079,170066962237,0), (1315440,1018498336199,0), 
  (1338120,303534186299,0), (1360800,647266950674,0), (1383480,990999715049,1), (1406160,276035565149,0), (1428840,619768329524,0), (1451520,963501093899,0), 
  (1467839,843783180412,0), (1474200,248536943999,1), (1496880,592269708374,1), (1519560,936002472749,0), (1542240,221038322849,1), (1564920,564771087224,1), 
  (1587600,908503851599,0), (1610280,193539701699,0), (1626599,458802484312,1), (1632960,537272466074,0), (1655640,881005230449,1), (1678320,166041080549,1), 
  (1701000,509773844924,0), (1723680,853506609299,1), (1746360,138542459399,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 657351917524, [
  (866819,1011422452037,0), (1701000,732008807524,1), (1887419,1033819519037,1), (2551500,769337252524,1), (3928619,754803662,0), (4252500,843994142524,0), 
  (4438919,11953337162,1), (4949219,23151870662,0), (5103000,881322587524,1), (6804000,955979477524,0), (6990419,67946004662,0), (7654500,993307922524,0), 
  (9355500,1067964812524,1), (9541919,123938672162,0), (10052219,135137205662,0), (10206000,27434408149,0), (11907000,102091298149,1), (12093419,179931339662,0), 
  (12757500,139419743149,1), (13114019,202328406662,0), (14134619,224725473662,1), (14458500,214076633149,0), (14644919,235924007162,0), (15155219,247122540662,0), 
  (15309000,251405078149,1), (16159500,288733523149,1), (17010000,326061968149,1), (17196419,291916674662,1), (17706719,303115208162,0), (17860500,363390413149,1), 
  (18217019,314313741662,1), (18711000,400718858149,1), (19237619,336710808662,1), (19561500,438047303149,1), (19747919,347909342162,1), (20412000,475375748149,1), 
  (21278819,381504942662,1), (21789119,392703476162,1), (22113000,550032638149,1), (22299419,403902009662,1), (22809719,415100543162,0), (22963500,587361083149,1), 
  (23814000,624689528149,0), (23830319,437497610162,0), (24850919,459894677162,0), (25361219,471093210662,1), (25515000,699346418149,1), (27216000,774003308149,1), 
  (27402419,515887344662,1), (27912719,527085878162,1), (28066500,811331753149,0), (28423019,538284411662,0), (28917000,848660198149,0), (29767500,885988643149,1), 
  (29953919,571880012162,1), (30464219,583078545662,1), (30618000,923317088149,0), (31484819,605475612662,0), (31995119,616674146162,0), (32319000,997973978149,0), 
  (33169500,1035302423149,1), (34020000,1072630868149,1), (34870500,32100463774,0), (35056919,683865347162,0), (35567219,695063880662,1), (35721000,69428908774,0), 
  (36077519,706262414162,0), (36571500,106757353774,0), (38118719,751056548162,1), (38272500,181414243774,1), (39139319,773453615162,0), (39649619,784652148662,1), 
  (40159919,795850682162,0), (40670219,807049215662,0), (40824000,293399578774,0), (41690819,829446282662,1), (42201119,840644816162,1), (42525000,368056468774,1), 
  (43375500,405384913774,1), (44226000,442713358774,1), (45076500,480041803774,0), (45262919,907836017162,1), (45773219,919034550662,0), (45927000,517370248774,0), 
  (46283519,930233084162,1), (46777500,554698693774,1), (47814419,963828684662,0), (48478500,629355583774,0), (49345319,997424285162,0), (50179500,704012473774,0), 
  (50365919,1019821352162,0), (50876219,1031019885662,0), (51030000,741340918774,0), (51880500,778669363774,1), (52917419,1075814019662,0), (53427719,9153703787,1), 
  (53581500,853326253774,0), (53938019,20352237287,0), (55282500,927983143774,0), (55468919,53947837787,0), (55979219,65146371287,1), (56999819,87543438287,0), 
  (57510119,98741971787,0), (57834000,1039968478774,0), (58020419,109940505287,1), (58530719,121139038787,0), (58684500,1077296923774,0), (59535000,36766519399,0), 
  (59551319,143536105787,1), (60061619,154734639287,1), (60385500,74094964399,1), (61082219,177131706287,1), (61236000,111423409399,1), (61592519,188330239787,0), 
  (62086500,148751854399,0), (62937000,186080299399,1), (63123419,221925840287,0), (63633719,233124373787,0), (63787500,223408744399,0), (64638000,260737189399,1), 
  (65674919,277918507787,1), (66339000,335394079399,0), (66695519,300315574787,1), (67205819,311514108287,1), (67716119,322712641787,1), (68040000,410050969399,1), 
  (68226419,333911175287,0), (68890500,447379414399,0), (69741000,484707859399,1), (70267619,378705309287,0), (70591500,522036304399,1), (71288219,401102376287,0), 
  (71442000,559364749399,0), (72308819,423499443287,1), (72819119,434697976787,1), (73143000,634021639399,0), (73329419,445896510287,0), (73839719,457095043787,1), 
  (74860319,479492110787,0), (75370619,490690644287,1), (75694500,746006974399,0), (75880919,501889177787,1), (76391219,513087711287,1), (76545000,783335419399,0), 
  (77395500,820663864399,0), (77922119,546683311787,1), (78942719,569080378787,0), (79096500,895320754399,1), (79947000,932649199399,0), (80473619,602675979287,1), 
  (80983919,613874512787,1), (81494219,625073046287,1), (81648000,1007306089399,0), (82498500,1044634534399,1), (83535419,669867180287,0), (84045719,681065713787,0), 
  (84199500,41432575024,1), (86751000,153417910024,1), (89148719,793051048787,0), (89302500,265403245024,0), (89659019,804249582287,1), (90153000,302731690024,1), 
  (91003500,340060135024,1), (91189919,837845182787,1), (91700219,849043716287,0), (91854000,377388580024,0), (93231119,882639316787,0), (93555000,452045470024,1), 
  (93741419,893837850287,1), (94251719,905036383787,1), (94405500,489373915024,1), (95256000,526702360024,0), (96106500,564030805024,0), (96803219,961029051287,0), 
  (96957000,601359250024,0), (97807500,638687695024,1), (98844419,1005823185287,1), (99354719,1017021718787,1), (99508500,713344585024,1), (99865019,1028220252287,1), 
  (100359000,750673030024,0), (101209500,788001475024,1), (101395919,1061815852787,1), (101906219,1073014386287,1), (102060000,825329920024,0), (103437119,28751137412,0), 
  (103761000,899986810024,1), (104457719,51148204412,0), (104611500,937315255024,1), (105462000,974643700024,0), (105988619,84743804912,1), (106312500,1011972145024,1), 
  (107009219,107140871912,0), (107163000,1049300590024,1), (108013500,8770185649,1), (108864000,46098630649,0), (109050419,151935005912,0), (109560719,163133539412,0), 
  (109714500,83427075649,1), (111091619,196729139912,1), (111415500,158083965649,0), (112112219,219126206912,1), (112266000,195412410649,1), (113643119,252721807412,0), 
  (113967000,270069300649,0), (114153419,263920340912,0), (114663719,275118874412,0), (115174019,286317407912,1), (115668000,344726190649,0), (117215219,331111541912,0), 
  (117369000,419383080649,1), (118219500,456711525649,1), (119070000,494039970649,0), (119256419,375905675912,0), (119766719,387104209412,0), (119920500,531368415649,0), 
  (120277019,398302742912,0), (121621500,606025305649,0), (121807919,431898343412,0), (122472000,643353750649,0), (123322500,680682195649,1), (123849119,476692477412,1), 
  (124359419,487891010912,1), (124869719,499089544412,0), (125023500,755339085649,0), (125380019,510288077912,1), (125890319,521486611412,1), (126400619,532685144912,0), 
  (126910919,543883678412,1), (127421219,555082211912,0), (127575000,867324420649,0), (128441819,577479278912,1), (128952119,588677812412,1), (129276000,941981310649,1), 
  (129462419,599876345912,0), (129972719,611074879412,1), (130126500,979309755649,1), (130993319,633471946412,1), (131503619,644670479912,0), (131827500,1053966645649,0), 
  (132524219,667067546912,1), (132678000,13436241274,1), (133034519,678266080412,1), (133528500,50764686274,1), (134379000,88093131274,0), (134565419,711861680912,1), 
  (135075719,723060214412,1), (136930500,200078466274,1), (137116919,767854348412,0), (137627219,779052881912,0), (137781000,237406911274,1), (139482000,312063801274,0), 
  (140178719,835045549412,1), (140332500,349392246274,0), (142033500,424049136274,1), (142219919,879839683412,0), (142730219,891038216912,1), (142884000,461377581274,1), 
  (143240519,902236750412,1), (144585000,536034471274,0), (144771419,935832350912,0), (145281719,947030884412,1), (145435500,573362916274,0), (146812619,980626484912,1), 
  (147136500,648019806274,0), (147322919,991825018412,0), (147833219,1003023551912,1), (147987000,685348251274,0), (148853819,1025420618912,1), (149364119,1036619152412,0), 
  (149688000,760005141274,1), (150384719,1059016219412,0), (150538500,797333586274,0), (151915619,14752970537,0), (152239500,871990476274,1), (152425919,25951504037,0), 
  (152936219,37150037537,0), (153090000,909318921274,0), (153446519,48348571037,0), (153940500,946647366274,0), (154791000,983975811274,1), (154977419,81944171537,1), 
  (155641500,1021304256274,0), (155998019,104341238537,1), (156508319,115539772037,1), (157342500,18102296899,0), (157528919,137936839037,0), (159570119,182730973037,1), 
  (159894000,130087631899,1), (160080419,193929506537,1), (160590719,205128040037,0), (160744500,167416076899,1), (161101019,216326573537,0), (161611319,227525107037,1), 
  (162631919,249922174037,0), (163142219,261120707537,1), (163296000,279401411899,0), (164162819,283517774537,0), (164997000,354058301899,1), (165183419,305914841537,1), 
  (165847500,391386746899,1), (166698000,428715191899,1), (167224619,350708975537,1), (167548500,466043636899,1), (167734919,361907509037,0), (168245219,373106042537,0), 
  (168399000,503372081899,0), (168755519,384304576037,0), (169776119,406701643037,0), (170100000,578028971899,1), (170286419,417900176537,1), (170796719,429098710037,0), 
  (170950500,615357416899,1), (171801000,652685861899,1), (172651500,690014306899,0), (172837919,473892844037,0), (173502000,727342751899,1), (173858519,496289911037,1), 
  (174879119,518686978037,0), (175203000,801999641899,1), (175389419,529885511537,1), (175899719,541084045037,1), (176053500,839328086899,1), (176904000,876656531899,0), 
  (177940919,585878179037,1), (178451219,597076712537,1), (178605000,951313421899,1), (178961519,608275246037,0), (179455500,988641866899,1), (179471819,619473779537,0), 
  (181002719,653069380037,1), (181156500,1063298756899,1), (182023319,675466447037,0), (182533619,686664980537,0), (182857500,60096797524,0), (183043919,697863514037,0), 
  (183708000,97425242524,0), (184558500,134753687524,0), (185409000,172082132524,0), (186105719,765054715037,1), (186259500,209410577524,0), (187110000,246739022524,0), 
  (187636619,798650315537,0), (187960500,284067467524,1), (188146919,809848849037,0), (188657219,821047382537,0), (188811000,321395912524,1), (190512000,396052802524,0), 
  (190698419,865841516537,1), (191208719,877040050037,1), (191362500,433381247524,1), (192229319,899437117037,1), (193063500,508038137524,0), (193249919,921834184037,0), 
  (193760219,933032717537,1), (193914000,545366582524,1), (194764500,582695027524,1), (195615000,620023472524,1), (195801419,977826851537,1), (196311719,989025385037,0), 
  (196465500,657351917524,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (3233576548125, 1520216667901, [
  (356519,1595638951988,1), (396900,642687140026,0), (1190700,2121204632401,0), (1433819,1867514459738,1), (2511119,2139389967488,1), (4365900,1568121505651,1), 
  (7144200,1892567906776,0), (7614119,193644771863,1), (8691419,465520279613,1), (9201719,594303414863,0), (13114019,1581640785113,1), (13624319,1710423920363,0), 
  (14288400,2264919145651,0), (15479100,2865907110151,1), (17309819,2640524341613,0), (17860500,834306491026,0), (18217019,2869472137613,1), (18257400,3190353511276,0), 
  (18654300,2312823983401,1), (18727319,2998255272863,1), (18897419,3041182984613,1), (19051200,1435294455526,0), (19407719,3169966119863,0), (21035700,281223364276,1), 
  (21732419,523068298988,0), (22129319,623232959738,1), (22299419,666160671488,1), (22412819,694779145988,1), (24000419,1095437788988,1), (25004700,1206657729901,1), 
  (30958200,978021004276,1), (32148900,1579008968776,1), (34206419,437523945863,1), (35721000,148396314151,1), (36117900,2504443334401,0), (36514800,1626913806526,0), 
  (36911700,749384278651,1), (38102400,1350372243151,1), (38896200,2828889735526,1), (39139319,1682427586613,1), (39309419,1725355298363,1), (40086900,196301151901,1), 
  (42711419,2583909533363,1), (44809319,3113351311613,0), (46113419,208887220238,1), (47247419,495071965238,1), (47814419,638164337738,0), (50009400,893098791901,0), 
  (50195819,1239152302238,1), (51200100,1494086756401,0), (52066919,1711357131488,1), (53581500,2696062685401,1), (53938019,2183561960738,1), (55015319,2455437468488,1), 
  (55962900,664462066276,0), (56092619,2727312976238,0), (56756700,2142979558651,1), (56999819,2956260772238,1), (57680219,3127971619238,0), (57947400,2743967523151,1), 
  (58020419,3213827042738,1), (60725700,3068413924276,1), (62102819,1010515576613,0), (63973919,1482720405863,1), (65221319,1797523625363,0), (66298619,2069399133113,0), 
  (67772819,2441439301613,1), (67869900,207188615026,0), (70210919,3056736503363,1), (70607819,3156901164113,0), (71838900,1132622980651,1), (72235800,255093452776,0), 
  (72308819,352601733488,0), (72478919,395529445238,1), (72632700,2611140473026,1), (73823400,3212128437526,0), (74617200,1457069381776,1), (75710819,1211155968488,1), 
  (78586200,2382503747401,1), (84539700,2153867021776,1), (85730400,2754854986276,0), (86921100,122266402651,1), (87617819,982519242863,0), (89699400,446712803776,1), 
  (90096300,2802759824026,1), (90493200,1925230296151,1), (90622919,1740908817113,0), (90849719,1798145766113,0), (91683900,2526218260651,0), (92477700,771159204901,0), 
  (92720819,2270350595363,1), (92890919,2313278307113,0), (93668400,1372147169401,0), (94365119,2685318475613,0), (96292919,3171832542113,0), (99694919,796810228988,1), 
  (102400200,1467956844901,1), (107163000,638332154776,1), (107559900,2994379175026,0), (107956800,2116849647151,0), (108353700,1239320119276,1), (108596819,3043360477238,1), 
  (109163819,3186452849738,0), (109544400,1840308083776,1), (110751419,353534944613,1), (111601919,568173503363,1), (112452419,782812062113,1), (114266819,1240707654113,1), 
  (114307200,1010683393651,0), (115684319,1598438585363,1), (115854419,1641366297113,1), (116364719,1770149432363,0), (117555419,2070643414613,1), (118802819,2385446634113,1), 
  (119880119,2657322141863,1), (120260700,782046668026,1), (121451400,1383034632526,0), (122642100,1984022597026,0), (123792419,411082963988,0), (124189319,511247624738,1), 
  (124472819,582793810988,1), (125420400,2308468998151,0), (125817300,1430939470276,1), (126060419,983452453988,0), (126214200,553409942401,0), (128198700,2632915399276,1), 
  (128895419,1698914316488,1), (129292319,1799078977238,1), (129462419,1842006688988,1), (129575819,1870625163488,1), (130483019,2099572959488,1), (139311900,697124455651,1), 
  (140502600,1298112420151,0), (142884000,2500088349151,0), (143280900,1622558821276,0), (143677800,745029293401,0), (144074700,3101076313651,1), (144204419,2328831825863,1), 
  (144431219,2386068774863,0), (145265400,468487730026,1), (145792019,2729490468863,1), (146302319,2858273604113,0), (147249900,2547993186901,1), (147946619,39664936238,1), 
  (149874419,526179002738,0), (151972319,1055620780988,0), (154410419,1670917982738,0), (154637219,1728154931738,0), (154977419,1814010355238,1), (155981700,2643802862401,0), 
  (157172400,11214278776,1), (157358819,2414998319738,1), (158363100,612202243276,0), (159229919,2887203148988,1), (161141400,936648644401,0), (161935200,2415166136776,0), 
  (162178319,397706937863,0), (163125900,3016154101276,0), (163919700,1261095045526,0), (164332919,941457953363,1), (165183419,1156096512113,1), (166033919,1370735070863,1), 
  (167848319,1828630662863,0), (169265819,2186361594113,0), (169435919,2229289305863,1), (169946219,2358072441113,1), (172384319,2973369642863,1), (173461619,11668602488,1), 
  (175032900,2558880650026,1), (176223600,3159868614526,1), (177373919,999005972738,0), (178054319,1170716819738,0), (178605000,1128267995401,0), (178961519,1399664615738,0), 
  (179001900,250738467526,0), (179471819,1528447750988,1), (180152219,1700158597988,1), (180986400,2330243924401,1), (181780200,575184868651,0), (182873819,2387001985988,1), 
  (184744919,2859206815238,1), (187579919,341092129613,1), (191702700,1271982508651,1), (192893400,1872970473151,1), (193363319,1800634329113,1), (194084100,2473958437651,1), 
  (194780819,2158365260363,1), (196465500,442357818526,0), (197656200,1043345783026,0), (197785919,2916754834613,0), (198012719,2973991783613,1), (198846900,1644333747526,1), 
  (199640700,3122851239901,0), (201528119,627587944988,1), (203455919,1114102011488,1), (205553819,1643543789738,1), (209563200,586072331776,0), (210753900,1187060296276,1), 
  (211944600,1788048260776,0), (212811419,241549609613,1), (213321719,370332744863,0), (214326000,2990024189776,0), (214722900,2112494661901,1), (215516700,357435606151,1), 
  (215759819,985629946613,0), (217501200,2436941063026,1), (217914419,1529380962113,0), (218691900,3037929027526,0), (219615419,1958658079613,1), (221470200,128798880526,1), 
  (223527719,2945995449863,1), (224718419,12912883988,1), (227043119,599591611238,1), (227423700,3133738703026,0), (227440019,699756271988,0), (227950319,828539407238,0), 
  (228517319,971631779738,1), (228614400,501150119401,0), (229805100,1102138083901,1), (232543019,1987587624488,1), (232583400,1426584485026,1), (232980300,549054957151,0), 
  (233377200,2905101977401,1), (233733719,2288081606738,0), (235361700,1751030886151,1), (236455319,2974924994738,0), (236738819,3046471180988,0), (238326419,213553275863,1), 
  (241161419,929015138363,0), (246474900,3048816490651,0), (247665600,416227907026,1), (248362319,2746288269113,1), (248532419,2789215980863,0), (250443900,740674308151,1), 
  (250840800,3096721328401,0), (251237700,2219191800526,1), (251367419,271101295238,1), (251594219,328338244238,0), (253635419,843470785238,0), (254412900,1666108673776,0), 
  (257191200,1990555074901,0), (259135319,2231466798488,0), (263144700,1761918349276,0), (265526100,2963894278276,0), (266392919,829472618363,1), (267907500,932293659151,1), 
  (269098200,1533281623651,0), (269908319,1716645327863,0), (270288900,2134269588151,1), (270418619,1845428463113,0), (271082700,379210532401,0), (271325819,2074376259113,1), 
  (272273400,980198496901,0), (272346419,2331942529613,0), (275051700,1304644898026,1), (275521619,3133259815613,1), (276598919,171558775238,0), (277109219,300341910488,0), 
  (279547319,915639112238,1), (281005200,1076008172401,1), (281021519,1287679280738,0), (282195900,1676996136901,1), (282212219,1588173262988,0), (283386600,2277984101401,1), 
  (285217319,2346562837238,1), (286164900,2602430502526,1), (286561800,1724900974651,1), (286634819,2704293768488,0), (286958700,847371446776,1), (287315219,2876004615488,1), 
  (289639919,229106794613,1), (290320319,400817641613,0), (291227519,629765437613,1), (291907919,801476284613,0), (294742919,1516938147113,0), (300056400,991085960026,0), 
  (300072719,2862006448613,1), (300526319,2976480346613,0), (301247100,1592073924526,0), (301943819,100634729738,1), (302510819,243727102238,1), (304025400,1916520325651,1), 
  (304422300,1038990797776,1), (304819200,161461269901,0), (305175719,916261252988,0), (306536519,1259682946988,0), (306803700,2240966726776,0), (307046819,1388466082238,0), 
  (307216919,1431393793988,0), (307994400,2841954691276,0), (310618919,2289948028988,0), (310772700,3166401092401,0), (315154919,201110460863,0), (315721919,344202833363,1), 
  (316726200,2937764366776,1), (318103319,945190797863,1), (319107600,906163747651,1), (321489000,2108139676651,0), (321845519,1889600456363,1), (321885900,1230610148776,1), 
  (322282800,353080620901,0), (322679700,2709127641151,0), (322922819,2161475964113,0), (323870400,76539057526,1), (324000119,2433351471863,1), (324664200,1555056549901,1), 
  (324907319,2662299267863,0), (325077419,2705226979613,1), (325854900,2156044514401,1), (326778419,3134504097113,1), (328592819,358823140988,1), (328633200,2480490915526,1), 
  (330180419,759481783988,1), (331881419,1188758901488,0), (334586700,2251854189901,1), (335680319,2147477797238,1), (336968100,220253570776,1), (338118419,2762774998988,0), 
  (339746400,544699971901,1), (340143300,2900746992151,0), (340386419,101567940863,1), (342524700,869146373026,0), (343901819,988740650363,0), (344809019,1217688446363,0), 
  (345489419,1389399293363,0), (348324419,2104861155863,1), (350989319,2777395306613,0), (353637900,2166931977526,1), (354828600,2767919942026,1), (355695419,731485450238,1), 
  (356092319,831650110988,1), (357606900,3092366343151,0), (358003800,2214836815276,0), (358757219,1504184261738,1), (359591400,1938295251901,0), (360798419,2019316802738,1), 
  (361575900,784224160651,1), (364354200,1108670561776,1), (367602419,502848724613,0), (368736419,789033469613,0), (369303419,932125842113,1), (371498400,1481021800651,0), 
  (371684819,1533113806613,0), (372689100,2082009765151,1), (373555919,2005318635863,1), (375070500,50409146026,1), (375467400,2406456166276,1), (377071319,2892491345363,1), 
  (377451900,1252385075026,0), (377581619,3021274480613,0), (378245700,2730902567401,0), (378488819,16645728488,0), (378658919,59573440238,1), (379169219,188356575488,0), 
  (380359919,488850557738,0), (382214700,422760384901,1), (382684619,1075529284988,1), (383761919,1347404792738,0), (385462919,1776681910238,0), (387787619,2363360637488,0), 
  (388168200,194123659276,0), (389261819,2735400805988,0), (389358900,795111623776,0), (390549600,1396099588276,1), (392380319,288832306613,0), (393327900,1720545989401,1), 
  (394121700,3199063481776,1), (394478219,818274084863,0), (396106200,2044992390526,1), (396802919,1404952812113,1), (397199819,1505117472863,0), (397369919,1548045184613,1), 
  (397483319,1576663659113,0), (400075200,2970426756151,0), (404570819,131741767238,1), (406028700,2741790030526,1), (407219400,109201446901,0), (407235719,804275917988,0), 
  (407689319,918749815988,1), (408410100,710189411401,0), (411585300,157106284651,0), (411982200,2513153304901,0), (412111919,2034870321488,1), (412338719,2092107270488,0), 
  (413172900,3114141269401,1), (413699519,2435528964488,1), (414379919,2607239811488,1), (415157400,1960070178151,0), (415854119,2979279979988,1), (419879819,761659276613,0), 
  (421183919,1090771733363,1), (422544719,1434193427363,1), (423889200,2055879853651,1), (426270600,24279234526,0), (427647719,2722024779863,1), (428652000,1226255163526,0), 
  (429048900,348725635651,0), (429445800,2704772655901,1), (429842700,1827243128026,1), (430652819,246837805988,0), (431033400,2428231092526,0), (431827200,673172036776,1), 
  (432240419,647496448988,1), (433017900,1274160001276,0), (433941419,1076773566488,0), (435755819,1534669158488,0), (435796200,1598606402401,0), (437173319,1892400089738,0), 
  (437343419,1935327801488,0), (439044419,2364604918988,0), (440291819,2679408138488,1), (441766019,3051448306988,1), (442276319,3180231442238,1), (442843319,89747266613,0), 
  (445281419,705044468363,1), (447306300,2018862479026,0), (447703200,1141332951151,0), (448893900,1742320915651,1), (449687700,3220838408026,1), (450951419,2135968193363,1), 
  (451064819,2164586667863,1), (451972019,2393534463863,1), (460800900,1285047464401,1), (460817219,1392198926738,0), (461270819,1506672824738,0), (461991600,1886035428901,0), 
  (462858419,1907331467738,1), (463255319,2007496128488,1), (464373000,3088011357901,0), (464769900,2210481830026,0), (465563700,455422774276,1), (465693419,2622793330238,0), 
  (467281019,3023451973238,0), (467791319,3152235108488,0), (467961419,3195162820238,1), (468738900,3135916195651,0), (471363419,820140507113,0), (473461319,1349582285363,1), 
  (474765419,1678694742113,0), (475899419,1964879487113,0), (477470700,3231725871151,0), (478847819,2708959824113,0), (479852100,1200125252026,1), (480718919,3181164653363,0), 
  (481229219,76371240488,1), (482590019,419792934488,1), (482630400,1524571653151,1), (483027300,647042125276,0), (483424200,3003089145526,1), (483667319,691668442238,0), 
  (485408700,1849018054276,0), (486332219,1364202592988,0), (486599400,2450006018776,1), (486672419,1450058016488,0), (489337319,2122592167238,1), (489377700,2774452419901,0), 
  (489847619,2251375302488,1), (490924919,2523250810238,0), (491435219,2652033945488,0), (492625919,2952527927738,0), (493873319,33754599113,1), (494950619,305630106863,0), 
  (495331200,2545815694276,0), (495857819,534577902863,0), (496424819,677670275363,1), (496521900,3146803658776,1), (500094000,1716191004151,1), (500450519,1693626120113,1), 
  (500490900,838661476276,0), (500887800,3194708496526,1), (501641219,1994120102363,1), (503269200,1163107877401,0), (503965919,2580798829613,1), (504362819,2680963490363,0), 
  (509068919,635053633988,0), (511733819,1307587784738,1), (513191700,1859905517401,1), (514382400,2460893481901,1), (514852319,2094595833488,0), (515573100,3061881446401,1), 
  (516439919,2495254476488,1), (516836819,2595419137238,0), (519145200,1631268791776,1), (519501719,34376739863,1), (520335900,2232256756276,1), (521372819,506581569113,0), 
  (521542919,549509280863,0), (522320400,1078185665026,1), (525098700,1402632066151,1), (531052200,1173995340526,0), (532429319,63306284738,0), (533433600,2375971269526,1), 
  (534810719,664294249238,1), (535815000,344370650401,0), (536211900,2700417670651,1), (536608800,1822888142776,0), (537005700,945358614901,1), (537248819,1279591450988,0), 
  (538196400,1546346579401,0), (538990200,3024864071776,0), (539403419,1823342466488,0), (539913719,1952125601738,1), (540180900,392275488151,0), (540253919,2037981025238,1), 
  (541104419,2252619583988,0), (542959200,716721889276,1), (543429119,2839298311238,1), (544336319,3068246107238,0), (545016719,6380406113,0), (546207419,306874388363,1), 
  (548532119,893553115613,1), (548912700,488085163651,1), (550006319,1265593284113,1), (550103400,1089073128151,1), (551294100,1690061092651,1), (552841319,1981055146613,0), 
  (553675500,2892037021651,1), (554072400,2014507493776,1), (554469300,1136977965901,1), (554542319,2410332264113,0), (554712419,2453259975863,1), (555222719,2582043111113,1), 
  (556850700,2338953894901,1), (557547419,3168721838363,1), (557944319,35309950988,1), (560819700,30811712401,0), (565315319,1895510793488,1), (566773200,3035751534901,1), 
  (567963900,403162951276,0), (567980219,2568044944238,0), (569154600,1004150915776,0), (569851319,3040249773488,1), (570418319,3183342145988,0), (571932900,1328597316901,1), 
  (572726700,2807114809276,1), (573083219,622299748613,1), (574444019,965721442613,0), (574711200,1653043718026,1), (574954319,1094504577863,0), (575124419,1137432289613,0), 
  (575901900,2254031682526,0), (576598619,1509472458113,1), (578526419,1995986524613,0), (581928419,2854540759613,1), (583062419,3140725504613,1), (583289219,3197962453613,1), 
  (586010819,651229293488,0), (587015100,318240738901,0), (587881919,1123434122738,0), (589396500,1520216667901,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 1977318608974, [
  (56700,2082460395724,1), (356519,2880925898012,0), (753419,2171063302262,1), (2737919,1855326871637,0), (5159700,1844491558849,0), (6974100,1975452186724,0), 
  (7103819,513991414637,1), (10602900,2237373442474,0), (11072819,3116095101512,0), (11396700,475781908849,0), (12077100,1737483349849,0), (13454219,2090496075137,1), 
  (13851119,1380633479387,0), (14644919,3194484836012,0), (15309000,1263412098349,0), (16499700,237813071974,0), (17180100,1499514512974,0), (17350200,1814939873224,1), 
  (18613919,2563011974762,0), (20598419,2247275544137,0), (20808900,1761435768724,0), (21092400,2287144702474,0), (23303700,3154097837599,0), (24494400,2128498811224,0), 
  (24964319,905940087137,1), (26551919,1300066252262,0), (27386100,1023576839224,1), (29030400,839112106849,1), (29597400,1890529974349,1), (29994300,2626522481599,1), 
  (31314719,2482444747637,0), (31581900,2336915962474,0), (32659200,1101033362599,1), (34700400,1652561137474,1), (36061200,942387471349,0), (36077519,431246694887,0), 
  (36117900,1047529258099,1), (36474419,2954960647262,1), (38855819,1929361620887,1), (41164200,704418634474,1), (41787900,1860978288724,0), (42824819,1297888759637,0), 
  (45246600,1807474184224,1), (46607400,1097300518099,0), (46793819,666415898387,1), (49175219,2874393420137,0), (49572119,2164530824387,1), (51370200,228480960724,1), 
  (51993900,1385040614974,0), (53638200,1200575882599,0), (53938019,823195367387,1), (54334919,113332771637,1), (56473200,3224088671974,1), (56716319,2321310293387,1), 
  (57663900,2198489645599,1), (58700819,2005573862762,0), (62199900,909102941224,1), (62272919,2083963597262,1), (64184400,1355488929349,0), (64654319,1058364570887,1), 
  (64978200,2827473943849,1), (66679200,2748150998224,1), (67035719,32765544512,1), (67302900,671134104349,0), (67432619,2556479496887,1), (68226419,1136754305387,0), 
  (70931700,933055360099,1), (71782200,2510182161349,1), (71798519,1215144039887,1), (72195419,505281444137,0), (73369800,2220575642224,1), (74179919,189545013512,0), 
  (76561319,2397522535262,0), (76885200,2272213324474,0), (78075900,1246614298099,1), (78472800,1982606805349,0), (78545819,2081786104637,0), (80133419,2475912269762,1), 
  (80967600,141692326099,1), (81704700,1508535553849,1), (82514819,1450313243387,1), (82611900,3190804141849,1), (82838700,377794740724,0), (83178900,1008645461224,0), 
  (83575800,1744637968474,0), (84896219,424714217012,0), (85163400,1455031449349,1), (85293119,2948428169387,0), (89642700,60502958224,0), (89659019,1607092712387,1), 
  (90055919,897230116637,0), (92040419,581493686012,1), (92437319,3105207638387,0), (93384900,532707787474,1), (94421819,2789471207762,1), (94802400,3161252456224,1), 
  (98828100,925589671099,0), (98884800,1030731457849,1), (100188900,215416004974,1), (100375319,1842261915887,0), (103153619,106800293762,1), (104951700,2580172995724,0), 
  (105575400,503156101849,1), (106652700,2500850050099,0), (107219700,318691369474,0), (107519519,1999041384887,1), (107916419,1289178789137,0), (109034100,449651997349,0), 
  (109900919,973442358512,1), (110297819,263579762762,0), (112282319,3181419880262,1), (112322700,80722532599,0), (114266819,2865683449637,0), (115781400,27218428099,0), 
  (116348400,1078636295599,1), (118235819,2234210588387,0), (120260700,1866266485099,0), (120617219,1208611562012,0), (121014119,498748966262,0), (121807919,2312600322887,1), 
  (122472000,2733219620224,0), (123662700,1707620593849,1), (124343100,2969322034849,1), (125363700,1628297648224,0), (125380019,2390990057387,0), (125776919,1681127461637,0), 
  (126951300,1338691129099,1), (127971900,3231243290599,0), (128255400,523375676224,0), (130466700,1390328811349,0), (132127319,24055574012,0), (133074900,2993274453724,1), 
  (134549100,2493384361099,1), (136420200,2729486775724,1), (136760400,126760948099,1), (137781000,2019313109599,0), (138477719,1600560234512,1), (138744900,573146936224,0), 
  (139652100,2255415524224,1), (139668419,2704548995387,1), (139822200,2570840884474,0), (142884000,1781344272724,0), (143224200,2412194993224,1), (143240519,2782938729887,1), 
  (143637419,2073076134137,0), (145492200,150713366974,1), (145621919,1757339703512,1), (146018819,1047477107762,0), (148003319,731740677137,1), (148327200,2174226156349,0), 
  (148950900,97209262474,1), (149987819,416004246512,0), (151575419,810130411637,1), (152409600,43705157974,0), (155698200,2908352241349,1), (156338219,1992508907012,0), 
  (161101019,3174887402387,1), (161497919,2465024806637,1), (162615600,2801344032349,0), (163482419,2149288376012,1), (163879319,1439425780262,0), (165863819,1123689349637,1), 
  (167718600,2563375195474,0), (169435919,1202079084137,0), (171817319,176480057762,1), (172141200,1063704917599,1), (173842200,984381971974,1), (174198719,2384457579512,0), 
  (174595619,1674594983762,0), (177244200,825736080724,0), (178094700,2402862881974,0), (179358419,2856973479137,0), (181342919,2541237048512,0), (181553400,2349358777474,0), 
  (181836900,2875067711224,0), (185238900,2716421819974,0), (185635800,218837779099,1), (185708819,1199901591512,1), (186656400,2111389940599,0), (188130600,1611499847974,0), 
  (188300700,1926925208224,0), (188867700,2978343075724,0), (189677819,568428730262,0), (189774900,1427035115599,0), (192059219,2776406252012,0), (192326400,2924838971224,1), 
  (192456119,2066543656262,0), (193403700,1688956371349,0), (195444900,2240484146224,0), (196805700,1530310480099,1), (196862400,1635452266849,1), (199073700,2502405401974,1), 
  (199203419,2933185721012,0), (199600319,2223323125262,0), (201584819,1907586694637,0), (202532400,2448901297474,1), (203569319,1591850264012,0), (205991100,2395397192974,1), 
  (206047800,2500538979724,1), (209279700,2026467728224,0), (209919719,3168354924512,0), (210316619,2458492328762,0), (211110419,1038767137262,0), (214326000,1683357104599,1), 
  (214382700,1788498891349,1), (215079419,407294276012,0), (216197100,1919459519224,1), (217217700,578435132599,1), (217460819,2615271797762,0), (218408400,2786412654349,0), 
  (219445319,2299535367137,0), (221429819,1983798936512,1), (223017419,2377925101637,0), (223511400,2548443817474,1), (224928900,1943411938099,0), (225398819,1352326075262,1), 
  (226403100,1443521845474,0), (227780219,326727048887,0), (228177119,2850441001262,0), (228970919,1430715809762,1), (229635000,969450593974,1), (231676200,1520978368849,1), 
  (232939919,799242948512,1), (234114300,2808498650974,1), (234924419,483506517887,0), (235418400,1993183198099,0), (239217300,2570529814099,1), (239290319,2375747609012,0), 
  (240237900,1229505427474,0), (240877919,2769873774137,1), (241712100,729615334849,1), (243259319,1744274747762,0), (243583200,965717749474,0), (244320300,2332560977224,0), 
  (244944000,255544083349,1), (245640719,718675721387,1), (246037619,8813125637,0), (246815100,491646497974,1), (246985200,807071858224,0), (250443900,753567753724,1), 
  (250800419,1191191621012,0), (252784919,875455190387,1), (253181819,165592594637,1), (254129400,1120630796224,1), (255166319,3083432712137,1), (257150819,2767696281512,1), 
  (258738419,3161822446637,0), (259572600,1513512679849,0), (259629300,1618654466599,0), (260933400,803339013724,0), (261119819,2136223420262,0), (263501219,1110624393887,0), 
  (263898119,400761798137,0), (264675600,1275543842974,0), (265696200,3168096004474,0), (268264019,2293002889262,1), (268660919,1583140293512,0), (270645419,1267403862887,0), 
  (270799200,2930127167599,0), (271042319,557541267137,0), (274881600,799606169224,0), (275011319,3159644954012,1), (276598919,320194571012,0), (277092900,1666559304349,1), 
  (278980319,2528172092762,1), (279304200,2533512439474,1), (279984600,561637332349,0), (281005200,2454189493849,0), (281361719,1502573066387,1), (281758619,792710470637,1), 
  (282552419,2606561827262,0), (286521419,1975088966012,0), (287695800,1926614137849,1), (288505919,1659352535387,1), (288999900,1111298684974,1), (290887319,633753509012,0), 
  (294102900,873329848099,1), (294459419,712143243512,1), (295293600,3081307369849,1), (296030700,1214574049474,0), (296840819,2920120765262,1), (296937900,2896842637474,1), 
  (297164700,83833236349,1), (297504900,714683956849,0), (297901800,1450676464099,0), (299222219,1894521738887,1), (299619119,1184659143137,0), (302607900,476715119974,1), 
  (303968700,3000118001974,1), (303985019,3076900234262,0), (304025400,3105259788724,0), (306236700,738636375724,0), (306366419,2051301207887,1), (308731500,2131298444599,0), 
  (309128400,2867290951849,1), (309695400,685132271224,1), (312319919,1104091916012,0), (313210800,736769953474,0), (316442700,262698701974,0), (317082719,2286470411387,1), 
  (317479619,1576607815637,0), (319901400,209194597474,1), (320978700,2206888545724,0), (321545700,24729865099,1), (321845519,235272358637,0), (322242419,2758986311012,1), 
  (323360100,155690492974,0), (324226919,2443249880387,1), (324380700,2048242654474,1), (324623819,1733387284637,1), (325571400,1022643628099,1), (326648700,3020337576349,1), 
  (328592819,1101914423387,1), (330180419,1496040588512,0), (332091900,179642911849,0), (332561819,470441562137,1), (332885700,1651627926349,1), (336133919,548831296637,0), 
  (336798000,2439258115849,0), (339689700,1334336143849,1), (340102919,3150934983512,0), (341277300,1044729624724,1), (342087419,2835198552887,0), (342297900,2937281786224,1), 
  (342581400,229414171849,0), (344792700,1096367306974,1), (345983400,70768280599,1), (346453319,1493863095887,0), (348040919,1887989261012,0), (348875100,2199422856724,1), 
  (349612200,332689536349,1), (350422319,862390234637,1), (350519400,2014958124349,1), (352107000,1725351605224,0), (352803719,3070367756387,0), (353070900,279185431849,1), 
  (354148200,2276879380099,1), (356189400,2828407154974,1), (357210000,1487382768349,0), (357550200,2118233488849,0), (357963419,309307107887,1), (359818200,3090328410724,1), 
  (359947919,3227147225387,0), (362313000,1249413931474,0), (362329319,2201548199012,0), (362653200,1880264651974,1), (364313819,1885811768387,1), (365901419,2279937933512,1), 
  (368096400,2273146535599,0), (370664219,228739880762,1), (371061119,2752453833137,1), (371854919,1332728641637,1), (375070500,2271280113349,1), (375127200,2376421900099,0), 
  (375427019,1411118376137,0), (375823919,701255780387,0), (376941600,2507382527974,0), (378205319,2909233302137,0), (379152900,140759114974,0), (380189819,2593496871512,0), 
  (380230200,2138453063224,1), (382174319,2277760440887,1), (383688900,2084948958724,1), (385673400,2531334946849,1), (386143319,1646287579637,0), (386467200,769743413224,1), 
  (388168200,690420467599,1), (388524719,620688553262,0), (388791900,1846980121849,0), (388921619,3144402505637,0), (389715419,1724677314137,1), (391570200,531774576349,1), 
  (393271200,452451630724,0), (393287519,1803067048637,1), (393684419,1093204452887,0), (395668919,777468022262,1), (395879400,2055397273099,0), (398050319,2985445544012,0), 
  (398374200,214482793849,1), (399564900,2422460315599,1), (400034819,2669709113387,1), (401622419,3063835278512,0), (402456600,1317538343599,1), (402626700,1632963703849,0), 
  (403193700,2684381571349,0), (404003819,2038236252137,1), (404100900,1133073611224,1), (405688500,843467092099,1), (406385219,1012637225762,0), (407559600,1079569506724,1), 
  (411188400,1341490762474,1), (413399700,2208443897599,0), (413529419,1169416694762,1), (413926319,459554099012,0), (415894500,367529418349,0), (416234700,998380138849,1), 
  (416858400,2154939793099,1), (417895319,3061657785887,1), (419482919,222207402887,0), (420317100,2101435688599,1), (423605700,1732506223849,0), (424245719,1404585898262,0), 
  (425436419,2508574659137,1), (426440700,522442465099,0), (429008519,2586964393637,1), (429405419,1877101797887,1), (431786819,851502771512,0), (432734400,2492451149974,1), 
  (433771319,535766340887,0), (437343419,614156075387,1), (439724819,2822133597137,0), (440729100,1149560341099,0), (441749700,3042112502599,1), (442106219,1796534570762,0), 
  (442503119,1086671975012,0), (443296919,2900523331637,1), (443961000,675489089599,1), (445151700,2883466611349,1), (446852700,2804143665724,1), (448440300,2514537146599,0), 
  (449460900,1173512759974,0), (449744400,1699221693724,0), (451955700,2566174828849,0), (453543300,2276568309724,0), (453616319,611978582762,1), (454563900,935543923099,0), 
  (454847400,1461252856849,0), (455203919,1006104747887,1), (457585319,3214082269637,1), (458646300,2038599472849,1), (460363619,1478620647512,1), (461157419,58895456012,1), 
  (461311200,513110353849,0), (464373000,2957190290224,0), (464713200,354464462599,1), (467110919,2345262712262,1), (467507819,1635400116512,1), (468455400,826669291849,0), 
  (469492319,1319663685887,0), (469816200,116495625724,0), (469872900,221637412474,0), (470439900,1273055279974,0), (471476819,1003927255262,1), (473898600,1219551175474,0), 
  (475259400,509377509349,1), (479017919,450844128512,0), (480645900,797117606224,1), (482233500,507511087099,0), (482986919,3052947815387,0), (484104600,743613501724,1), 
  (484971419,2737211384762,1), (485125200,2636165663224,0), (485368319,2027348789012,1), (486315900,1610566636849,0), (489207600,505644664849,0), (489337319,1395875927762,0), 
  (490851900,321179932474,1), (490924919,1790002092887,0), (491418900,1372597799974,0), (493306319,764403066512,1), (493630200,2239550935099,1), (495331200,2160227989474,1), 
  (495687719,2972380588262,1), (495954900,83211095599,1), (496084619,2262517992512,1), (496878419,842792801012,0), (498733200,2001582098224,0), (499413600,29706991099,1), 
  (499583700,345132351349,1), (500434200,1922259152599,0), (500847419,211319939762,0), (502831919,3129160057262,0), (503042400,291628246849,1), (505537200,1684290315724,1), 
  (507124800,1394683796599,1), (507197819,1787824600262,0), (509619600,2787345865474,0), (509789700,3102771225724,0), (511166819,1156351739012,1), (511263900,2602881133099,1), 
  (511490700,3023448280099,1), (513548219,130752712637,1), (514722600,2549377028599,1), (514738919,1234741473512,1), (514892700,2864802388849,1), (517954500,2075305777099,0), 
  (518294700,2706156497599,1), (520692419,287532181637,0), (521089319,2811246134012,1), (522036900,3178361326849,0), (523057500,1837336940224,1), (523073819,2495509703387,0), 
  (524021400,391170766849,1), (525058319,2179773272762,0), (526645919,2573899437887,0), (527536800,442808449099,0), (528840900,2861069544349,1), (529027319,1548300411512,0), 
  (533603700,1992249986974,0), (534227400,3148809641224,1), (535304700,1912927041349,0), (536171519,1705079880512,0), (537686100,3095305536724,1), (538552919,679480854137,1), 
  (538949819,3203194806512,0), (539897400,728682123724,1), (540934319,2887458375887,0), (540974700,2726376071974,1), (542918819,2571721945262,0), (544433400,2672871967474,0), 
  (545000400,490713286849,0), (546887819,1940249084012,1), (547211700,1357666421974,0), (548912700,1278343476349,0), (549269219,914650057637,1), (549536400,2434903130599,1), 
  (550459919,2018638818512,1), (552314700,1119697585099,0), (553165200,2696824386349,0), (554015700,1040374639474,0), (554032019,2097028553012,1), (555603300,750768120349,0), 
  (556413419,1071429526637,0), (556907400,3169029215599,1), (560779319,2963670617762,1), (561726900,2405351444974,0), (562010400,2931060378724,0), (562366919,124220234762,1), 
  (563371200,2220886712599,0), (563938200,38728031974,1), (564748319,2332197756512,0), (565072200,2141563766974,1), (567129719,1306598730137,1), (567396900,3218800475599,1), 
  (568320419,2410587491012,0), (570515400,2534445650599,1), (571876200,1824271984474,0), (574144200,2796366906349,0), (574273919,1463378199137,1), (576655319,437779172762,0), 
  (577035900,1691444934349,1), (577602900,2742862801849,1), (578639819,122042742137,0), (582422400,1979185031224,0), (584350200,2320429232599,1), (584990219,1698547402637,1), 
  (585387119,988684806887,1), (587808900,2266925128099,0), (588886200,1031042528224,1), (589396500,1977318608974,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (14012165041875, 2375895249124, [
  (640019,10368495651212,1), (1301519,12255655926212,0), (1490519,2786155260587,0), (1965600,9053746679374,1), (2057519,2401983347462,1), (3002519,11103140186837,0), 
  (3080700,2871948807124,1), (3666600,6748715200624,1), (4609019,7679292259337,1), (5216400,9319297089499,1), (6404519,8798108708087,0), (6747300,7244768758624,0), 
  (6877019,6142604606837,0), (8011019,5374260780587,1), (8294519,12188257344962,0), (8618400,4709234131999,1), (8864100,9047006821249,1), (9050519,2334584766212,0), 
  (9242100,3864055923124,0), (9617519,1950412853087,0), (9771300,7817656699249,1), (10279019,3837573128087,1), (10319400,2404202653249,1), (10468019,8380237504337,1), 
  (11129519,10267397779337,0), (11602019,7611893678087,1), (11850300,329674322374,1), (11907000,252839939749,1), (12547019,2300885475587,1), (12644100,13266158007499,0), 
  (13019519,13657546416212,0), (13116600,3284428124374,0), (13303019,6459377938712,1), (13397519,8730710126837,0), (13681019,1532541649337,0), (13964519,8346538213712,0), 
  (13967100,2131912384999,1), (14248019,1148369736212,1), (14531519,7962366300587,0), (14628600,10576954615624,0), (14720519,12505030676837,1), (15252300,9731776406749,1), 
  (15760019,9465354662462,0), (15854519,11736686850587,0), (16516019,13623847125587,1), (16688700,12456027060874,1), (16799519,6425678648087,0), (16953300,7426744927999,0), 
  (17236800,7042573014874,0), (18219600,10381498729999,1), (18824400,4891210301374,1), (19351019,11702987559962,0), (19826100,12875246236249,1), (19918019,11318815646837,0), 
  (20071800,3200853883624,0), (20090700,7845964103374,1), (20485019,10934643733712,1), (20676600,11722730496874,0), (20768519,3736475256212,1), (20863019,6007807444337,0), 
  (21205800,1664166231124,0), (21489300,1279994317999,1), (21527100,10570214757499,0), (22226400,281147343874,0), (22469519,2583959516837,0), (22564019,4855291704962,0), 
  (23190300,12987127881124,0), (23322600,3466404293749,0), (23379300,3389569911124,0), (23984100,11911446524374,1), (24265019,3702775965587,1), (24359519,5974108153712,0), 
  (24607800,11066268315499,0), (24737519,1047271864337,1), (24834600,10758930784999,1), (25193700,930869667124,0), (25304519,663099951212,1), (25515000,9836918193499,0), 
  (26155019,7092924602462,1), (26478900,8530733688874,1), (26722019,6708752689337,0), (27329400,7378217949499,1), (27761519,3669076674962,0), (28423019,5556236949962,0), 
  (28706519,12370233514337,0), (28860300,5303689618624,1), (28990019,5172065036837,1), (29087100,4996352088124,1), (30032100,13057222405624,0), (30407519,11217717774962,0), 
  (30618000,2921823757249,1), (30882600,11904706666249,1), (30977100,7105927681249,0), (31163519,1364045196212,0), (31258019,3635377384337,0), (31541519,10449373948712,1), 
  (31825019,3251205471212,0), (31827600,5953411941874,1), (31884300,5876577559249,0), (32014019,7793869847462,0), (32108519,10065202035587,1), (32734800,4724061819874,1), 
  (33112800,13553275963624,1), (33620519,4370021919962,0), (34549200,2265361575874,1), (34660019,1330345905587,0), (34813800,11248244484874,1), (35097300,10864072571749,0), 
  (35721000,10018894362874,0), (36172019,9647330831837,1), (36361019,177830166212,0), (36741600,8635875475624,1), (37022519,2064990441212,0), (37686600,2684580751249,1), 
  (38537100,1532065011874,1), (38629019,12653307555587,0), (38723519,912474701837,0), (39066300,5485665787999,1), (39349800,5101493874874,1), (40086900,4102646900749,1), 
  (40424519,13772124004337,1), (42468300,875602830499,1), (42598019,9964104163712,1), (42695100,568265299999,1), (43035300,107259004249,0), (43165019,9579932250587,1), 
  (43732019,9195760337462,0), (44015519,1997591859962,0), (44585100,2677840893124,1), (44963100,11507055036874,0), (45716519,845076120587,0), (46040400,10047201766999,0), 
  (46097100,9970367384374,1), (46720800,9125189175499,1), (46850519,76732294337,1), (47039519,4619396670587,1), (47323019,11433393234962,1), (47984519,13320553509962,0), 
  (48268019,6122385032462,0), (48478500,6743323314124,0), (48740519,3466880931212,1), (48835019,5738213119337,1), (49118519,12552209683712,1), (49685519,12168037770587,1), 
  (49874519,2698537104962,1), (49969019,4969869293087,0), (50252519,11783865857462,1), (50349600,4207788687499,1), (50973300,3362610478624,0), (51386519,11015522031212,0), 
  (51481019,13286854219337,1), (51575519,1546021365587,1), (51670019,3817353553712,0), (51823800,2210094739249,0), (52237019,3433181640587,0), (52409700,6086861132749,1), 
  (52674300,1057578999874,0), (52957800,673407086749,1), (54032519,4551998089337,0), (54545400,12534209415124,0), (54883019,10981822740587,1), (55072019,1512322074962,1), 
  (56206019,743978248712,1), (56662200,324282435874,1), (57248100,4201048829374,1), (57947400,7924146457624,1), (58911300,6617961952999,0), (59043600,11109403407499,0), 
  (59100300,11032569024874,0), (59986019,7524275522462,1), (60080519,9795607710587,1), (60328800,4697102387374,1), (60895800,3928758561124,0), (60914700,8573868780874,0), 
  (61876019,10914424159337,0), (62632019,1060751580587,0), (62823600,1316389551874,1), (63293519,2947911855587,1), (63352800,5269990327999,1), (63577019,9761908419962,1), 
  (63957600,13791866941249,0), (64049519,7106404318712,1), (64333019,13920400883087,0), (64427519,2179568029337,0), (64581300,12946688732374,1), (64711019,8993564593712,1), 
  (64994519,1795396116212,1), (65278019,8609392680587,0), (65753100,6688056477499,0), (65845019,8225220767462,1), (66339000,10564822870999,0), (66603600,5535540738124,1), 
  (66695519,642880376837,1), (66698100,736761753124,0), (67076100,9565975896874,0), (67548600,13596411055624,1), (67605300,13519576672999,0), (67735019,11615369404337,1), 
  (68210100,8029288244374,1), (68455800,12367060933624,0), (68833800,7184110035499,1), (69247019,5920189288712,1), (69341519,8191521476837,0), (69530519,12734185853087,1), 
  (69741000,5954759913499,1), (70270200,9908360689624,1), (70534800,4879078556749,0), (70818300,4494906643624,1), (72462600,2266709547499,0), (72932519,10429154374337,1), 
  (73499519,10044982461212,0), (73653300,653187512374,1), (74350019,2462642070587,0), (74787300,13128664901749,0), (75070800,12744492988624,1), (75108600,8022548386249,1), 
  (75807900,11745646014499,0), (76051019,1310126331212,1), (76771800,10439461509874,1), (76960800,841903539874,1), (77565600,9363780153124,0), (77811300,13701552842374,1), 
  (77941019,4700274968087,1), (78189300,8518601944249,1), (78319019,13785603720587,0), (78886019,13401431807462,0), (79096500,7289251822249,0), (79736519,5819091416837,1), 
  (80303519,5434919503712,1), (80306100,10320840006874,0), (80910900,4830551578249,1), (81059519,9593411966837,1), (81154019,11864744154962,0), (81343019,2395243489337,1), 
  (81437519,4666575677462,1), (81761400,3678035838874,0), (82004519,4282403764337,0), (82441800,2756023247374,0), (82571519,3898231851212,0), (82668600,2448685716874,1), 
  (83044019,1242727749962,0), (83138519,3514059938087,0), (83292300,1603507507999,1), (83613600,10509556034374,0), (83989019,9943884589337,0), (84086100,527826151249,0), 
  (84199500,374157385999,1), (84464100,9357040294999,1), (84556019,9559712676212,0), (84839519,2361544198712,0), (84936600,13387475453749,0), (85123019,9175540763087,0), 
  (85409100,3405745570624,1), (85595519,6520036661837,0), (85690019,8791368849962,0), (87107519,824856546212,0), (87202019,3096188734337,1), (87296519,5367520922462,0), 
  (87544800,9853093852999,0), (87958019,7254681197462,1), (88130700,13729860246499,0), (88241519,56512719962,0), (88395300,8700578113624,1), (89659019,6102165458087,1), 
  (90266400,6165043486999,1), (90663300,5627202808624,1), (90793019,5333821631837,0), (91268100,136914379999,0), (91513800,4474687069249,0), (91532700,9119797288999,0), 
  (91927019,4565477805587,0), (92118600,12996563682499,1), (92647800,2937999416749,1), (92969100,11844047943124,1), (93668400,1554980529499,1), (93911519,10226958630587,1), 
  (94006019,12498290818712,1), (94764600,4740237479374,0), (94821300,4663403096749,1), (95426100,13185279709999,1), (95707019,11345775079337,0), (95801519,13617107267462,0), 
  (96179519,8690270978087,1), (96276600,12032763970624,1), (96371100,7233984985624,0), (96616800,11571757674874,0), (96635700,2204702852749,0), (96746519,8306099064962,1), 
  (96957000,11110751379124,0), (97313519,7921927151837,1), (97597019,723758674337,0), (98353019,4882251137462,0), (99073800,12912989441749,0), (99203519,11312075788712,0), 
  (99621900,7499535395749,1), (100054019,3729735398087,1), (100621019,3345563484962,1), (100904519,10159560049337,0), (101566019,12046720324337,1), (101849519,4848551846837,0), 
  (101946600,4349325708124,1), (102060000,4195656942874,0), (102322019,2193047745587,0), (102324600,13178539851874,1), (102416519,4464379933712,0), (102983519,4080208020587,0), 
  (103267019,10894204584962,1), (103834019,10510032671837,1), (104023019,1040532006212,1), (104176800,5997895005499,1), (104554800,814944107374,0), (104968019,9741688845587,1), 
  (105062519,12013021033712,0), (105121800,46600281124,0), (105818519,2159348454962,1), (105991200,3539194761499,0), (107522100,1464666430624,1), (107614019,3278164903712,0), 
  (108126900,9986543043874,0), (108183600,9909708661249,0), (108464519,9707989554962,0), (108523800,9448702365499,1), (108653519,238488889337,1), (109374300,8296186626124,0), 
  (109393200,12941296845874,1), (109787519,13482310104962,1), (109979100,2805898197499,1), (110071019,6284141627462,1), (110165519,8555473815587,0), (110243700,11788781106499,1), 
  (110791800,6375327060499,0), (110829600,1653382458124,1), (111528900,5376480086374,1), (111772019,5131625888087,1), (111866519,7402958076212,1), (112625100,8561737036249,1), 
  (113532300,7332386914249,1), (113567519,6250442336837,0), (113910300,2149436016124,0), (114137100,1842098485624,1), (114231600,11055484542499,1), (114817500,920085894124,1), 
  (115457519,9640590973712,0), (116405100,12780888222499,0), (116631900,12473550691999,0), (116780519,13414911523712,1), (116934300,2722323956749,1), (117482400,11321034952624,1), 
  (117631019,5832571133087,0), (117725519,8103903321212,1), (117914519,12646567697462,0), (118009019,905734843712,1), (118389600,10091684830624,1), (118481519,12262395784337,0), 
  (118765019,5064227306837,0), (118859519,7335559494962,1), (119070000,9169672239124,0), (119710019,13765384146212,0), (120182519,11109880044962,1), (120466019,3911711567462,0), 
  (120560519,6183043755587,0), (120844019,12997040319962,1), (121127519,5798871842462,1), (121316519,10341536218712,1), (121411019,12612868406837,1), (121694519,5414699929337,1), 
  (121791600,5481621873124,0), (121883519,9957364305587,1), (122037300,9819394562374,1), (122415300,4636443664249,0), (122828519,4646356103087,0), (123112019,11460352667462,0), 
  (123265800,3483927924874,1), (124116300,2331412185499,0), (124399800,1947240272374,1), (125380019,9923665014962,1), (125382600,5286165987499,1), (125474519,12194997203087,1), 
  (125663519,2725496537462,0), (126325019,4612656812462,1), (126514019,9155321188712,1), (127081019,8771149275587,1), (127234800,12117686182999,0), (127253700,2750631360874,1), 
  (128026019,3460141073087,1), (128652300,10196826617374,1), (128690100,5474882014999,0), (129389400,9197979643249,1), (129727019,2307625333712,1), (130239900,8045463903874,1), 
  (130353300,7891795138624,0), (131147100,6816113781874,0), (131392800,11153886471124,0), (131997600,5663598042499,0), (133318019,4545258231212,0), (133885019,4161086318087,1), 
  (134074019,8703750694337,0), (134265600,2590222737499,1), (134735519,10590910969337,1), (134794800,6543823513624,1), (134924519,1121410303712,0), (135302519,10206739056212,1), 
  (135491519,737238390587,0), (135775019,7551234954962,0), (136023300,208356876124,0), (136153019,2624398665587,0), (136342019,7167063041837,1), (136436519,9438395229962,0), 
  (136720019,2240226752462,0), (136873800,13068006178624,1), (137287019,1856054839337,0), (137570519,8670051403712,0), (137667600,11992324821874,0), (138043019,6014547302462,1), 
  (138137519,8285879490587,1), (138421019,1087711013087,0), (138518100,10839809082499,0), (138704519,7901707577462,0), (138744900,10532471551999,0), (138990600,858079199374,0), 
  (139047300,781244816749,0), (139271519,7517535664337,1), (139555019,319367186837,1), (139744019,4862031563087,1), (139897800,13640894119249,1), (140842800,7689599394874,0), 
  (140878019,4093687736837,1), (141712200,11182193875249,0), (141976800,6152911742374,1), (143240519,4828332272462,1), (143524019,11642328836837,0), (143847900,3617377115749,0), 
  (144244800,3079536437374,0), (144374519,4059988446212,0), (144849600,11601413050624,0), (144941519,3675816533087,0), (145095300,1927020697999,1), (145700100,10448897311249,0), 
  (145964700,5419615178374,0), (146512800,6161132374,1), (146550600,9296381571874,1), (147249900,13019479200124,0), (147587519,11224457633087,0), (148100400,11866963460749,0), 
  (148213800,11713294695499,0), (148402800,2115736725499,1), (149253300,963220986124,1), (149858100,9485097599374,1), (150198300,9024091303624,0), (150217200,13669201523374,1), 
  (151178519,13462090530587,0), (151502400,7256900503249,0), (151745519,13077918617462,0), (152126100,6411722294374,0), (152352900,6104384763874,0), (152501519,3224246038712,1), 
  (152655300,10365323070499,0), (153203400,4951869024499,1), (153260100,4875034641874,0), (153352019,9654070689962,0), (153446519,11925402878087,0), (153635519,2455902212462,1), 
  (153883800,4029856432999,1), (154013519,11541230964962,0), (154110600,3722518902499,1), (154297019,4343062487462,0), (154734300,2877340693624,0), (154791000,2800506310999,0), 
  (155055600,11783389219999,1), (155528100,1801659336874,1), (155998019,3190546748087,0), (156187019,7733211124337,1), (156605400,341806066999,0), (157132019,2422202921837,1), 
  (157415519,9236199486212,0), (157604519,13778863862462,1), (158136300,12279442777999,1), (158644019,10739187848087,0), (158833019,1269687182462,0), (159043500,11050092655999,0), 
  (159683519,7699511833712,1), (159837300,9974411299249,0), (160120800,9590239386124,1), (160744500,8745061177249,0), (161101019,13745164571837,1), (161103600,12929165101249,0), 
  (161708400,7438876672624,0), (162710100,1410747565624,1), (162802019,12592648832462,1), (162955800,5748520254874,0), (162974700,10393630474624,1), (163369019,12208476919337,0), 
  (163747019,7281640629962,1), (164373300,3827660689249,1), (165110400,2828813715124,0), (165353519,3857792702462,1), (165448019,6129124890587,0), (166206600,6014070664999,1), 
  (166868100,446947853749,0), (167113800,4784720542999,0), (167243519,7247941339337,0), (167491800,13613934686749,0), (167621519,2321105049962,1), (167718600,13306597156249,0), 
  (167813100,8507818171249,0), (168058800,12845590860499,1), (168755519,1552761223712,1), (169362900,11078400060124,0), (169608600,1404007707499,0), (169795019,12525250251212,1), 
  (169986600,10233221851249,1), (170362019,12141078338087,1), (170456519,400245484337,0), (170645519,4942909860587,1), (171212519,4558737947462,0), (171307019,6830070135587,0), 
  (171496019,11372734511837,0), (171971100,7544018459374,0), (172063019,10988562598712,0), (172157519,13259894786837,0), (172594800,6698840250499,1), (172916100,1592723734999,0), 
  (173291519,12491550960587,1), (173388600,5623158893749,1), (173764019,9836046859337,1), (173766600,440207995624,1), (174047519,2637878381837,0), (174425519,11723207134337,1), 
  (174465900,4163305623874,0), (174709019,4525038656837,1), (174711600,8501078313124,1), (174768300,8424243930499,0), (174898019,9067703033087,1), (174992519,11339035221212,1), 
  (175276019,4140866743712,0), (175373100,2933955501874,0), (175465019,8683531119962,0), (176563800,1320433466749,1), (176847300,936261553624,0), (176904000,859427170999,1), 
  (177981300,13411738942999,1), (178605000,12566560734124,0), (178964100,2738499616249,1), (179245019,1451663351837,0), (179568900,11260376229499,0), (179625600,11183541846874,0), 
  (179965800,10722535551124,1), (180095519,7881488003087,0), (180570600,5232247122499,1), (180662519,7497316089962,0), (181229519,7113144176837,1), (181685700,13062614292124,1), 
  (181950300,8033332159249,0), (183308519,1033792148087,0), (183821400,5497797532624,0), (183934800,5344128767374,1), (184974300,8606220099874,1), (185009519,13893441450587,0), 
  (185352300,3423269201749,1), (185482019,11237937349337,0), (185673600,12329317728124,1), (185919300,2654925375499,0), (185938200,7300035595249,1), (187466519,2887253132462,0), 
  (187469100,5225507264374,1), (187847100,42556366249,1), (188884019,8932905870587,1), (188924400,12594868138249,0), (188981100,12518033755624,1), (189356519,6277401769337,0), 
  (189451019,8548733957462,1), (189604800,11672855546749,1), (189734519,1350565479962,0), (190512000,10443505424749,0), (190776600,5414223291874,1), (191152019,7396218218087,0), 
  (191249100,9444658450624,0), (191627100,4261707552499,0), (191719019,7012046304962,1), (191721600,13475093609374,0), (192002519,13826042869337,1), (192569519,13441870956212,0), 
  (192572100,12322577869999,1), (192628800,12245743487374,1), (192758519,3972370290587,0), (192853019,6243702478712,1), (193136519,13057699043087,0), (193176900,6832289441374,1), 
  (193479300,11093227747999,0), (194424300,5141933023624,1), (194459519,2819854551212,1), (194554019,5091186739337,0), (194707800,4757761110499,1), (194764500,4680926727874,1), 
  (195404519,11521011390587,1), (195558300,3605245371124,0), (195841800,3221073457999,0), (196465500,2375895249124,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (14012165041875, 12805219094153, [
  (186419,11073173682814,0), (413219,10765836152314,1), (567000,11268531441653,1), (2454419,7999798377814,0), (2756819,12260736684439,0), (3153719,11722896006064,1), 
  (3402000,3585093179153,0), (3531719,6539945107939,1), (3588419,6463110725314,0), (4212119,5617932516439,0), (4438919,5310594985939,0), (4819500,13755539089778,1), 
  (5383919,13371465303439,1), (5386500,12218851437278,0), (5856419,3389735420314,0), (5859000,10938278393528,1), (6142500,10169934567278,0), (6555719,7112833048564,1), 
  (6804000,8377132306028,0), (6993000,7864903088528,0), (7087500,7608788479778,1), (7654500,6072100827278,0), (7938000,5303757001028,1), (8011019,470028880564,1), 
  (8694000,3254840131028,1), (11056500,10864139954153,1), (11340000,10095796127903,0), (11431919,505076142814,0), (11658719,197738612314,0), (12036719,9026952756064,1), 
  (12717119,8104940164564,1), (12852000,5997962387903,1), (12887219,7874437016689,1), (13038419,2998823649064,1), (13041000,5485733170403,0), (13114019,7567099486189,1), 
  (13513500,4205160126653,1), (13608000,3949045517903,1), (13702500,3692930909153,0), (13737719,6721921277314,1), (13891500,3180701691653,1), (14021219,6337749364189,0), 
  (14742000,875670212903,1), (15403500,13095032993528,1), (15592500,12582803776028,1), (16119119,3494877207064,1), (16534919,7602146748439,0), (16726500,9509428471028,0), 
  (16856219,2496030232939,0), (17010000,8741084644778,1), (17196419,2035023937189,1), (17293500,7972740818528,0), (17820119,1189845728314,1), (18046919,882508197814,1), 
  (18049500,5923823948528,0), (18141419,10095894254689,0), (18273719,575170667314,1), (18427500,4899365513528,1), (18711000,4131021687278,1), (19936919,2992083790939,1), 
  (19974719,12282304230439,0), (20314919,11821297934689,0), (20412000,13533123771653,0), (20617319,2070071199439,0), (20695500,12764779945403,1), (21014219,1532230521064,0), 
  (22299419,9132094542814,0), (22680000,7386373161653,1), (23244419,3180799818439,1), (23247000,5849685509153,1), (23716919,7211234977189,1), (23719500,4569112465403,0), 
  (24003000,3800768639153,1), (24094919,2028284079064,1), (24416219,10934332605439,1), (24853500,1495737160403,1), (24869819,10319657544439,0), (25039919,10089154396564,0), 
  (25644719,4598865967939,0), (25701419,4522031585314,1), (25798500,12946756114778,1), (25871519,4291528437439,1), (26082000,12178412288528,1), (26325119,3676853376439,0), 
  (26495219,3446350228564,0), (26554500,10897839244778,0), (27783000,7568349331028,0), (28066500,6800005504778,0), (28668719,5171753908564,1), (28917000,4494974026028,1), 
  (29122319,4557078847564,0), (29200500,3726630199778,0), (29292419,4326575699689,1), (29519219,4019238169189,0), (29727119,13078955460814,0), (29767500,2189942547278,0), 
  (29953919,12771617930314,0), (30464219,12080108486689,0), (30523500,141025677278,1), (30618000,13897076110403,1), (30898919,6820323205939,1), (30901500,13128732284153,0), 
  (30974519,11388599043064,1), (31374000,11848159240403,0), (31563000,11335930022903,1), (31598219,10543420834189,1), (31752000,10823700805403,0), (32413500,9030898544153,1), 
  (32602500,8518669326653,0), (33075000,7238096282903,1), (33264000,6725867065403,0), (33866219,7470045529189,0), (33979619,7316376763939,1), (34209000,4164720977903,0), 
  (34716719,6317529789814,1), (34830119,6163861024564,1), (34870500,2371918716653,1), (34965000,2115804107903,1), (35154000,1603574890403,0), (35910000,13566823062278,1), 
  (36001919,13917393811564,0), (36134219,4396670224189,1), (36288000,12542364627278,1), (36571500,11774020801028,1), (37611000,8956760104778,0), (37797419,6813583347814,0), 
  (37835219,2091638745439,0), (38024219,6506245817314,1), (38175419,1630632449689,0), (38272500,7163957843528,0), (38477819,5891570756314,0), (38874719,5353730077939,1), 
  (39309419,93944797189,1), (39406500,4090582538528,1), (39819719,13414600395439,0), (40540500,1017207233528,0), (41104919,7002299375314,1), (41577419,11032734534064,0), 
  (41580000,12212111579153,0), (41863500,11443767752903,0), (41955419,5849783635939,0), (42049919,1051004650939,0), (42276719,743667120439,0), (42714000,9138736274153,0), 
  (42900419,13910653953439,0), (43505219,8420365524814,1), (43732019,8113027994314,0), (44355719,7267849785439,0), (46777500,12137973139778,0), (47061000,11369629313528,1), 
  (47344500,10601285487278,1), (47587619,2888289975814,1), (47628000,9832941661028,0), (47757719,2657786827939,1), (47984519,2350449297439,1), (48384000,7784024791028,1), 
  (48573000,7271795573528,1), (48759419,10641822762814,1), (49234500,5478993312278,1), (49329000,5222878703528,0), (49423500,4966764094778,1), (49458719,352755349189,0), 
  (49612500,4454534877278,1), (49742219,13980748477939,1), (50274000,2661732616028,0), (50460419,8336791284064,0), (50463000,2149503398528,1), (52069500,11807720091653,0), 
  (52447500,10783261656653,1), (52577219,10139029346689,0), (52731000,10014917830403,0), (52825500,9758803221653,0), (53541119,8832844842064,1), (53770500,7197657134153,0), 
  (53994719,8218169781064,0), (54148500,6173198699153,1), (55471500,2587594176653,1), (55657919,10635082904689,0), (56035919,5452132006564,1), (56338319,9713070313189,1), 
  (56735219,9175229634814,1), (57113219,3992278736689,1), (57680219,3223934910439,1), (57834000,10196893999778,1), (58968000,7123518694778,1), (59437919,842069049064,0), 
  (59740319,5103007355689,0), (59910419,4872504207814,0), (60669000,2513455737278,1), (60760919,3719988468439,1), (61236000,976768084778,0), (61422419,12165030699064,1), 
  (61519500,208424258528,1), (61803000,13452245474153,0), (62046119,11319852490189,0), (62216219,11089349342314,1), (62275500,12171672430403,1), (63126000,9866640951653,0), 
  (63787500,8073838690403,0), (64389719,12814753022314,1), (64843319,12200077961314,0), (65013419,11969574813439,0), (65448119,6709789532689,1), (66185219,5710942558564,0), 
  (66339000,1158744254153,0), (66433500,902629645403,1), (66468719,5326770645439,0), (66619919,451157277814,1), (67095000,13121992426028,1), (67284000,12609763208528,1), 
  (67470419,13310806580314,0), (67473000,12097533991028,1), (67602719,3790082992939,0), (67945500,10816960947278,1), (68320919,12158290840939,1), (68323500,9792502512278,1), 
  (68796000,8511929468528,0), (69587219,1100879601064,1), (70116419,5054480377189,1), (70308000,4414095728528,1), (70591500,3645751902278,0), (70686000,3389637293528,1), 
  (70777919,13499522607814,0), (70780500,3133522684778,1), (70875000,2877408076028,0), (71571719,12423841251064,1), (71628419,12347006868439,1), (72009000,13816197812903,1), 
  (73332000,10230593290403,0), (73556219,9734637859189,0), (73993500,8437791029153,1), (74198819,13534569870064,0), (74595719,12996729191689,1), (74844000,6132759550403,0), 
  (74973719,7813778293564,0), (75540719,7045434467314,0), (75880919,6584428171564,1), (76261500,2291040419153,0), (76545000,1522696592903,1), (76825919,633133447189,0), 
  (76828500,754352766653,0), (77301000,13485944764778,1), (77584500,12717600938528,0), (77600819,8924506912564,1), (77676419,13492782749689,0), (77770919,8694003764689,0), 
  (78246000,10924798677278,0), (78435000,10412569459778,0), (78451319,7771991173189,1), (78621419,7541488025314,1), (79226219,2051199596689,1), (79380000,7851423372278,0), 
  (79663500,7083079546028,0), (80136000,5802506502278,0), (80986500,3497475023528,1), (81648000,1704672762278,0), (82250219,2624087537314,1), (83065500,11875118672903,1), 
  (83100719,1471571797939,0), (83308619,10531289089564,1), (83535419,10223951559064,0), (83705519,9993448411189,0), (84045719,9532442115439,1), (84199500,8801743367903,1), 
  (84294000,8545628759153,1), (84329219,9148270202314,1), (84480419,4272656834689,0), (85050000,6496711889153,0), (85144500,6240597280403,0), (85179719,7995754462939,1), 
  (85330919,3120141095314,1), (85463219,7611582549814,0), (86184000,3423336584153,0), (87790500,13081553277278,1), (87958019,4230869714314,0), (88168500,12057094842278,0), 
  (88411619,3616194653314,0), (88452000,11288751016028,1), (88546500,11032636407278,1), (88641000,10776521798528,0), (89262119,2463678913939,0), (89302500,8983719537278,0), 
  (89488919,2156341383439,1), (89491500,8471490319778,1), (89659019,1925838235564,1), (91378919,4265916976564,0), (91756919,13095131120314,1), (91854000,2068625101028,0), 
  (92137500,1300281274778,0), (92834219,11635277850439,0), (92890919,11558443467814,1), (93555000,11470727185403,0), (94122000,9934039532903,0), (94405500,9165695706653,0), 
  (94689000,8397351880403,1), (95461319,12746006469439,0), (95539500,6092320401653,1), (95858219,12208165791064,1), (96957000,2250601270403,0), (97143419,5795864770939,1), 
  (97240500,1482257444153,1), (97524000,713913617903,1), (97767119,4950686562064,0), (97937219,4720183414189,1), (98847000,11140474137278,0), (100359000,7042640397278,0), 
  (100642500,6274296571028,0), (100926000,5505952744778,0), (101169119,340623604564,0), (101209500,4737608918528,0), (101339219,110120456689,0), (101965500,2688692048528,1), 
  (102060000,2432577439778,1), (102343500,1664233613528,1), (103040219,11817254019814,0), (103194000,13371367176653,1), (103323719,11433082106689,0), (103855500,11578564915403,0), 
  (104041919,5789124912814,0), (104044500,11066335697903,0), (104895000,8761304219153,1), (105818519,8052369271189,1), (105837419,12697479490939,0), (106029000,5687928914153,0), 
  (106158719,7591362975439,1), (106407000,4663470479153,0), (107122619,6285178470814,0), (107163000,2614553609153,0), (107292719,6054675322939,0), (107519519,5747337792439,0), 
  (107576219,5670503409814,0), (107730000,1077865956653,0), (109053000,11504426476028,1), (109277219,3365471931064,0), (109466219,7780079002939,1), (109617419,2904465635314,1), 
  (109714500,9711624214778,0), (109919819,7165403941939,1), (110694719,1444612365439,1), (110751419,1367777982814,0), (111415500,5101561257278,0), (111982500,3564873604778,1), 
  (112266000,2796529778528,0), (112546919,8276132560939,0), (113022000,747612908528,1), (113305500,13991434124153,0), (113397419,7123616821564,1), (113491919,2324837836564,0), 
  (113869919,11154051980314,0), (113967000,12198631862903,0), (114061500,11942517254153,1), (114156000,11686402645403,1), (114172319,1402825245064,0), (114250500,11430288036653,0), 
  (114342419,1172322097189,1), (114947219,9694198710439,0), (115003919,9617364327814,1), (115101000,9125256557903,1), (115627619,8772186118939,1), (115857000,7076339687903,1), 
  (117369000,2978505947903,0), (117971219,10267086651064,0), (118424819,9652411590064,0), (118503000,13917295684778,1), (118786500,13148951858528,1), (118821719,9114570911689,1), 
  (119029619,4162123161439,1), (119199719,3931620013564,0), (119256419,3854785630939,1), (119426519,3624282483064,1), (120900719,1626588534814,1), (121054500,7002201248528,1), 
  (121184219,1242416621689,1), (121527000,5721628204778,0), (121716000,5209398987278,1), (121902419,9610624469689,0), (122377500,3416596726028,0), (122755500,2392138291028,1), 
  (123679019,11873868828064,0), (123889500,13330928027903,1), (124132619,11259193767064,0), (124173000,12562584201653,1), (124359419,10951856236564,1), (124362000,12050354984153,1), 
  (124983119,10106678027689,0), (125153219,9876174879814,1), (125212500,9745323505403,1), (125380019,9568837349314,0), (125436719,9492002966689,0), (125874000,7952521244153,0), 
  (127099919,11908916090314,1), (127858500,2574114460403,1), (128425500,1037426807903,0), (128555219,5266111922314,0), (128709000,269082981653,0), (129122219,4497768096064,1), 
  (129462419,4036761800314,1), (130407419,12097632117814,0), (130879919,2115902234689,0), (131182319,6376840541314,1), (131257919,10945116378439,1), (131260500,7366153587278,1), 
  (131730419,963386495314,1), (131827500,5829465934778,1), (131922000,5573351326028,0), (132202919,4993821654064,1), (132807719,13515698267314,0), (132961500,2756090629778,0), 
  (133245000,1987746803528,1), (136363500,7548129756653,1), (136647000,6779785930403,0), (136890119,7983622718314,0), (136930500,6011442104153,1), (137060219,7753119570439,1), 
  (137287019,7445782039939,0), (137686500,3962525234153,1), (137740619,6831106978939,1), (137875500,3450296016653,1), (137910719,6600603831064,1), (138061919,1724990463439,1), 
  (138537000,1657493755403,1), (138726000,1145264537903,1), (138761219,5448088091689,0), (138912419,572474724064,1), (138915000,633035320403,0), (139044719,5063916178564,0), 
  (139387500,13364627318528,1), (139576500,12852398101028,1), (139762919,13432124026564,1), (139765500,12340168883528,1), (140238000,11059595839778,0), (140427000,10547366622278,1), 
  (140616000,10035137404778,0), (141558419,6328313562814,0), (142128000,5937303664778,0), (142219919,761190751564,0), (142884000,3888386794778,1), (143070419,13620840054064,0), 
  (143164919,8822061069064,1), (144998219,11008471044814,0), (145187219,1410913074814,1), (145435500,10985457400403,1), (145719000,10217113574153,1), (146245619,9318114627064,1), 
  (146415719,9087611479189,1), (146569500,7912082095403,1), (146982719,8319267652939,0), (148270500,3302019137903,0), (148740419,5937401791564,0), (149118419,754450893439,0), 
  (149121000,996987659153,1), (149439719,9660499419814,0), (149688000,13472465048528,0), (149893319,9045824358814,0), (150668219,3325032782314,1), (150822000,10399089743528,0), 
  (150895019,3017695251814,1), (151105500,9630745917278,0), (151348619,2403020190814,1), (153692219,3897920722939,1), (153940500,1947307654778,1), (154145819,3283245661939,0), 
  (154224000,1178963828528,0), (154315919,3052742514064,0), (154542719,2745404983564,0), (154750619,11805122275189,1), (154920719,11574619127314,0), (154977419,11497784744689,1), 
  (155547000,11605524347903,0), (155601119,10652606535814,0), (155736000,11093295130403,1), (155998019,10114765857439,1), (156397500,9300492869153,1), (156621719,9269587648564,1), 
  (156772919,4393974280939,0), (156775500,8276034434153,1), (156905219,8885415735439,1), (157248000,6995461390403,1), (157623419,3241458541564,1), (157626000,5971002955403,1), 
  (158098500,4690429911653,0), (158287500,4178200694153,1), (159003119,6042543578314,0), (159232500,1617054606653,0), (159418919,10149813119689,0), (159610500,592596171653,1), 
  (159740219,5043696604189,0), (159853619,4890027838939,0), (160704119,3737512099564,0), (160874219,3507008951689,0), (160930919,3430174569064,0), (161025419,12643560625939,1), 
  (161101019,3199671421189,1), (161157719,3122837038564,1), (161311500,9994698256028,0), (161595000,9226354429778,0), (162634500,6409093733528,0), (162858719,817805559814,1), 
  (163047719,5232412631689,1), (163198919,356799264064,0), (163898219,4079896892314,1), (164106119,13139614183939,1), (164276219,12909111036064,0), (164430000,1542916167278,1), 
  (165183419,11679760914064,0), (166603500,9664445207903,1), (167643000,6847184511653,0), (167737500,6591069902903,0), (167753819,12867323915689,0), (168528719,7146532339189,1), 
  (168585419,7069697956564,1), (168682500,4029923815403,1), (168966000,3261579989153,1), (169209119,6224519747689,1), (169379219,5994016599814,1), (169438500,1981006945403,1), 
  (170289000,13688140508528,0), (170667000,12663682073528,0), (170950500,11895338247278,0), (171801000,9590306768528,0), (172084500,8821962942278,1), (172176419,6874242070939,1), 
  (172368000,8053619116028,0), (172611119,1614456790189,0), (173631719,231437902939,0), (173785500,4211899984778,0), (173858519,13936265414314,0), (174352500,2675212332278,1), 
  (174447000,2419097723528,0), (174482219,13091087205439,1), (175108500,626295462278,0), (175297500,114066244778,0), (175483919,7062958098439,0), (175486500,13614002069153,0), 
  (176148000,11821199807903,1), (176750219,10017711900439,1), (176863619,9864043135189,1), (177600719,8865196161064,0), (177754500,7467251459153,0), (177940919,8404189865314,1), 
  (177943500,6955022241653,1), (178038000,6698907632903,1), (178734719,7328508508564,0), (178791419,7251674125939,0), (179172000,3625532327903,0), (180908219,9053912188564,1), 
  (181059419,4178298820939,1), (181156500,12259290586028,0), (181361819,8439237127564,0), (181440000,11490946759778,0), (181966619,2948948698939,0), (182007000,9954259107278,1), 
  (182290500,9185915281028,1), (182703719,1950101724814,0), (182857500,7649227628528,1), (183708000,5344196149778,1), (183991500,4575852323528,1), (184461419,13580400905314,1), 
  (184763819,3829174170064,1), (184842000,2270820844778,1), (185160719,3291333491689,0), (185311919,12427885165939,0), (185409000,734133192278,0), (185503500,478018583528,1), 
  (185598000,221903974778,1), (185784419,2446155282814,1), (186259500,12441266755403,0), (187069619,10046019304564,1), (187299000,9624006059153,0), (188149500,7318974580403,0), 
  (188527500,6294516145403,0), (189661500,3221140840403,0), (189866819,10926244775689,1), (189945000,2452797014153,1), (190228500,1684453187903,0), (190263719,10388404097314,0), 
  (190641719,5205453199189,1), (191208719,4437109372939,0), (191268000,12879357533528,0), (191322119,4283440607689,0), (191362500,12623242924778,0), (191643419,13189489134064,1), 
  (191646000,11854899098528,0), (191719019,3745599929314,1), (192213000,10318211446028,0), (192307500,10062096837278,0), (192493919,12036973394689,0), (192496500,9549867619778,0), 
  (193344419,10884457655314,0), (194610719,13839211457314,1), (194953500,2890887792278,0), (195121019,13147702013689,1), (195331500,1866429357278,0), (195461219,12686695717939,1), 
  (195709500,841970922278,0), (195804000,585856313528,0), (196425119,11380511213314,1), (196465500,12805219094153,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (25221897075375, 24553685611687, [
  (1769040,14389709964862,1), (2669879,23944939358456,1), (2771939,9343171527806,0), (4184460,12637886041012,0), (4745099,4483194631031,0), (5833739,62386889681,1), 
  (6361740,11769253125862,0), (7602779,24405945654206,0), (7806899,20424307068281,0), (7892640,2488468487737,0), (8011019,16442668482356,1), (8215139,12461029896431,0), 
  (8793479,5383370082206,0), (8879220,6035790616087,0), (10001880,12681560321662,0), (11072819,7161883844231,0), (11276939,3180245258306,0), (11668860,6499223260762,0), 
  (13182059,8054780248631,1), (13930499,1862737792031,0), (14594580,10061103482662,0), (14730660,13159551059887,0), (14917079,12043697881331,1), (15853320,19805320765462,0), 
  (16023420,4761957430462,1), (16193520,14940491170837,1), (16941960,19371004307887,1), (17656380,16721431281787,1), (17792460,19819878859012,0), (18064620,794876938087,0), 
  (19255320,21600818969962,0), (19339679,9847852104206,1), (20446020,17184863926462,1), (20514060,6123139177387,0), (20718180,23381759080912,1), (21976920,7904079288337,1), 
  (22147020,18082613028712,0), (23677920,8801828390587,0), (24086160,18097171122262,0), (25038720,14564407087462,1), (25429259,21375435846881,1), (26483879,21821884049081,1), 
  (27147960,24757498921387,0), (27436439,11648203006556,1), (27556200,8830944577687,1), (27606539,12533820364181,0), (27658260,4849305991762,0), (28116839,15190672437056,0), 
  (28525079,7227395265206,1), (28695179,8113012622831,1), (32505419,17862082603481,1), (33560039,18308530805681,0), (33832199,4592380332656,0), (33917940,21268409167237,0), 
  (34802460,3575472806137,1), (35090939,1057189948931,0), (36333360,19516585243387,1), (37982639,16112685028556,1), (38731079,9920642571956,1), (39241379,12577494644831,0), 
  (39751679,15234346717706,1), (39853739,632578887056,0), (40619880,3619147086787,0), (41572440,86383051987,0), (42150780,19560259524037,0), (42559020,3633705180337,0), 
  (42813479,5953562079581,0), (43221719,23212181983106,0), (44106239,22773012827681,0), (45280620,15158862574087,1), (45348660,4097137825012,0), (46079399,17913035930906,1), 
  (46879560,20038250262262,1), (47559960,10308591073012,1), (48002220,1462122892462,1), (48172320,11640656632837,0), (48682620,16954360778587,0), (49601160,6341510580637,0), 
  (51404220,3257621096962,1), (52509179,5989957313456,1), (52594920,24063563128837,1), (53003160,8137008785137,1), (53291639,20152555988681,0), (53581500,2388988181812,0), 
  (53631839,21923790703931,1), (53733899,7322022873281,1), (54125820,14782778490712,0), (54295920,24961312231087,1), (54516359,21484621548506,0), (54550379,16617365604956,0), 
  (55468919,11310940505981,0), (55826820,15680527592962,1), (56235060,24975870324637,1), (56795699,23263135310531,0), (57187620,21443106289837,0), (57578159,12203836910381,1), 
  (59296860,6414301048387,1), (59585339,2476604070056,1), (59755439,3362221427681,1), (60265739,6019073500556,0), (60639959,2923052272256,0), (60673979,23277693404081,0), 
  (62358660,13074628847512,1), (62817239,19303333864931,1), (63889560,3793844209387,0), (65708939,9136931869181,1), (66066840,2925211294237,1), (66951360,10454172008512,0), 
  (67818179,10029828273581,1), (68482260,1173387370387,0), (70131539,6941086092056,0), (70879979,749043635456,1), (71305920,8716906178212,0), (71390279,3405895708331,0), 
  (71646120,3852076583587,1), (72104699,2081109195281,0), (72308819,23321367684731,0), (72512939,19339729098806,1), (72768780,10497846289162,1), (73721340,6965082254362,1), 
  (74095560,9180338822887,0), (74299680,1217061651037,0), (74962379,22003860218456,0), (75064439,7402092387806,1), (75574739,10058944460681,1), (75898620,6096449339212,0), 
  (76255139,13601413891181,0), (77361480,7877389450162,1), (77497560,10975837027387,0), (78432419,4759798408481,1), (78534479,15379927653206,1), (78892380,23818501887412,0), 
  (79316939,4320629253056,1), (79487039,5206246610681,1), (80219160,22500994421137,0), (80321220,18519355835212,0), (80491320,3475992500212,0), (81596279,6099143015081,1), 
  (81682020,24281934532087,1), (82090260,8355380188387,1), (83637479,16726551306581,0), (84199500,18548472022312,1), (84658079,22040255452331,0), (84811860,19880537582137,0), 
  (85610639,11866574409806,1), (85730400,9267687384187,0), (86614920,16796648098462,1), (86699279,7445766668456,0), (87975720,22559226795337,1), (88842539,3471407129306,0), 
  (88944599,14091536374031,0), (89336520,3099908416837,1), (89914860,22573784888887,1), (91445760,13293000250762,1), (91904339,19412519566556,0), (92822879,14106094467581,0), 
  (93843479,19419798613331,0), (94507560,19953328049887,0), (94966139,10131734928431,1), (96394979,7482161902331,0), (96446700,19967886143437,1), (96803219,24740781805856,0), 
  (97857839,25187230008056,0), (99116579,21652039624331,0), (99388739,7935889151306,0), (102808440,7183453657612,1), (103028879,16799341774331,1), (103454820,15595605380587,1), 
  (104253599,18131407334156,0), (104457719,14149768748231,1), (105240179,3090470348081,1), (105325920,1449991147837,1), (106448580,8095760853412,0), (106856820,17391103585087,1), 
  (107111279,12832261281956,1), (107519519,4868984110106,0), (108047520,12975148541587,1), (108404039,4429814954681,0), (108574139,5315432312306,0), (109578420,3694363903462,0), 
  (109646460,17854536229762,0), (110581319,20810096547356,1), (110683379,6208328716706,0), (111041280,5475304014412,1), (111177360,8573751591637,0), (111363779,9750798147206,1), 
  (111465839,20370927391931,1), (111635939,21256544749556,0), (111857760,24065989477762,0), (112368060,4157796548137,1), (112572180,21416416451662,1), (113388660,14785204839637,1), 
  (113745179,22149441153956,0), (114103080,12135631813537,1), (114511320,21430974545212,0), (115702020,17015019501712,0), (115786379,7554952370081,0), (116806979,12868656515831,1), 
  (116892720,12599064458212,1), (117164880,18795959612662,1), (117759539,2694975473306,1), (118423620,3318279820087,0), (119410200,6865601948437,0), (119766719,18189639708356,0), 
  (120532860,13511371654012,0), (120991439,19521705268181,0), (121093499,4919937437531,1), (122063760,4230587015887,0), (122930579,19528984314956,0), (123883139,9355303272431,1), 
  (124002900,4245145109437,0), (124104960,263506523512,0), (124563539,12897772702931,0), (124937759,9801751474631,0), (125141879,5820112888706,1), (125992379,10248199676831,1), 
  (128187360,17551242614137,0), (128203679,21761225325956,0), (128543879,23532460041206,1), (130006739,16015631071556,0), (130278899,2299480598531,0), (130364640,16682609698987,1), 
  (131249160,24211570413262,1), (131367539,23100569932556,1), (131537639,23986187290181,0), (132115979,16908527475956,1), (132780060,14930785775137,0), (133340699,18240593035781,0), 
  (135177779,7627742837831,0), (136300439,23561576228306,1), (136606619,4978169811731,0), (137389079,19140768486956,0), (137474820,8328690350212,0), (139362239,14280791590181,0), 
  (139464299,24900920834906,1), (139872539,16937643663056,1), (140536620,14989018149337,0), (141777659,21812178653381,0), (141795360,24733235432137,1), (142526099,15620136196781,1), 
  (142832279,22258626855581,1), (143512679,579199210706,0), (144448920,22098220499587,0), (144516960,11036495750512,0), (144619020,7054857164587,0), (144721080,3073218578662,0), 
  (144789120,17233390904962,1), (145129320,12368561310337,1), (145537560,21663904042012,1), (145979820,12817435861462,1), (146660220,3087776672212,0), (147850920,23893718704087,0), 
  (148497300,7083973351687,1), (149041620,19477763660587,1), (149109660,8416038911512,0), (149449860,3551209316887,1), (149738339,17859656254556,0), (149908439,18745273612181,1), 
  (150028200,23025085788937,1), (150078539,19630890969806,1), (150180599,5029123139156,1), (150572520,10196979022462,0), (150912720,5332149427837,1), (150963059,19191721814381,0), 
  (150997079,14324465870831,1), (152273520,11094728124712,0), (153242399,20970235576406,1), (154212660,11109286218262,1), (155743560,1828501580137,1), (156032039,183704335931,1), 
  (157086659,630152538131,0), (157290779,21870411027581,1), (158805360,8488829379262,1), (160336260,24429941816512,1), (160352579,12589626389456,1), (162155639,6844032135056,1), 
  (162427799,18349778737406,1), (163398060,5868372540262,1), (163414379,3308841751331,1), (164928960,21809484977512,1), (166578239,4648186357931,0), (167326679,23678040976706,0), 
  (168092820,24488174190712,0), (168347279,3769848047081,1), (168449339,14389977291806,0), (168551399,25010106536531,0), (168637140,11660067424237,1), (168959639,17046829364681,0), 
  (169537979,9969169550456,1), (169623720,15207389552587,0), (170168040,2379282786112,0), (170746380,21853159258162,1), (171409079,19710960484331,1), (171511139,5109192653681,0), 
  (172021439,7766044726556,0), (172413360,15670822197262,0), (172685520,21867717351712,1), (172871939,12194131514681,0), (173808180,3291589981912,0), (173926559,12640579716881,0), 
  (173944260,6390037559137,0), (174674999,6448537260281,1), (174879119,2466898674356,0), (175661579,16629497349581,1), (175763639,2027729518931,1), (175933739,2913346876556,1), 
  (176665860,17915194952887,0), (176767920,13933556366962,1), (176938020,24112090107337,1), (177278220,19247260512712,1), (178042979,3806243280956,0), (178400880,671133142912,1), 
  (178536960,3769580720137,0), (178809120,9966475874587,1), (179999820,5550520831087,1), (180084179,14433651572456,1), (181104779,19747355718206,1), (181462680,7331460942037,1), 
  (181598760,10429908519262,0), (181887239,8688057318056,0), (182057339,9573674675681,1), (182227439,10459292033306,0), (182721420,17075678224837,0), (183061620,12210848630212,1), 
  (183111959,10020122877881,1), (183708000,20623000353187,0), (184064519,25068338910731,1), (184422420,17973427327087,1), (185391299,11798636639906,0), (186173759,739338239756,0), 
  (186361560,17987985420637,0), (187892460,8707200782512,0), (188180939,16234002474806,0), (188402760,14020904928262,0), (188861339,19776471905306,0), (189235559,16680450677006,0), 
  (190290179,17126898879206,1), (192841679,5189262168206,1), (193249919,22447882071731,0), (195546960,12747071742637,0), (195665339,4757372059556,1), (195835439,5642989417181,1), 
  (197077860,3466287104512,1), (197638499,25119292238156,1), (199255140,2597654189362,0), (199475579,14506442040206,1), (199901520,11009805912337,0), (199985879,17163294113081,1), 
  (200496179,19820146185956,0), (200700299,15838507600031,0), (201772620,22086088754962,0), (202316940,9257981988487,0), (202895280,3509961385162,0), (203660039,21159490792556,0), 
  (204170339,23816342865431,1), (204834420,3524519478712,0), (204850739,2136915220556,0), (205020839,3022532578181,0), (206075459,3468980780381,0), (206823899,22498835399156,0), 
  (207130079,3915428982581,1), (207624060,3987952123387,1), (208082639,18963645015431,0), (208304460,19480190009512,0), (208814760,24793894155262,1), (208916820,20812255569337,0), 
  (209086920,5768892234337,1), (209427120,904062639712,1), (209835360,10199405371387,0), (210191879,19856541419831,1), (210277620,1352937190837,1), (210345660,15513109517137,0), 
  (210549780,7549832345287,0), (210685860,10648279922512,1), (212080680,23490944782537,1), (212795100,20841371756437,0), (213253679,10575756781706,1), (213611580,14210160144412,1), 
  (214206239,402075739181,1), (214478399,11907822341531,0), (214870320,23954377427212,0), (215210520,19089547832587,1), (215856900,2279802480187,0), (216571320,24852126529462,0), 
  (217540199,2627037703406,0), (218322659,16789636378631,1), (218510460,24866684623012,1), (219377279,17236084580831,0), (220329839,7062403538306,0), (220449600,24881242716562,0), 
  (223103160,22246227784012,0), (223561739,23889133333181,0), (223663799,9287365502531,1), (224650379,19468325591831,0), (224990579,21239560307081,1), (225042300,22260785877562,1), 
  (226811340,12096810230737,1), (227712179,10187540953706,0), (228562679,14615627741831,0), (229226760,10344986306887,1), (231624479,5334843103706,0), (232050420,17888505114712,0), 
  (232390620,13023675520087,1), (232849199,6666908663531,1), (233835779,16847868752831,1), (234465840,16136681190862,0), (234840060,18351937759387,1), (235044180,10388660587537,1), 
  (235706879,1367762611331,0), (235808939,11987891856056,0), (236115119,18626382514856,0), (236319239,14644743928931,1), (236643120,15268048275712,1), (236711160,4206323526637,0), 
  (236983320,10403218681087,0), (238174020,5987263637587,0), (238972799,13327236462656,1), (239176919,9345597876731,1), (239278979,19965727121456,0), (239772960,10866651325762,1), 
  (239959379,23508196551956,0), (240061439,8906428721306,0), (240453360,1136992136512,0), (240895620,17512421031337,1), (241167780,23709316185787,1), (241576020,7782761842087,0), 
  (241984260,17078104573762,1), (242340779,10684942483331,1), (242426520,8231636393212,0), (243106920,23723874279337,0), (244381979,21312350774831,1), (245402579,1404157845206,1), 
  (245760480,21088859346787,0), (245896560,24187306924012,0), (247019220,5611179554212,0), (247189320,15789713294587,1), (248362319,6725141037731,1), (248720220,6508928656462,1), 
  (249128460,15804271388137,1), (249587039,8057206597556,1), (249689099,18677335842281,1), (250081020,12271507353337,0), (252478739,23112701677181,1), (252598500,6538044843562,0), 
  (253533359,23559149879381,1), (253567379,18691893935831,1), (254587979,24005598081581,1), (255252060,3903029911012,0), (255710639,14717534396681,0), (257191200,3917588004562,0), 
  (259861079,1015942017206,0), (259963139,11636071261931,1), (260133239,12521688619556,0), (260711579,5444028805331,0), (261375660,17223685509262,1), (263552940,16355052594112,1), 
  (264199320,24767204317087,1), (264539520,19902374722462,1), (264793979,1476948312956,0), (265083840,7074267955987,1), (265662180,1326247352662,0), (265984679,7676269816331,1), 
  (267855779,17418060750206,0), (267957839,2816292919556,1), (268468139,5473144992431,0), (268860060,11085022729012,1), (269148539,9015614422931,0), (269318639,9901231780556,0), 
  (270322920,12865962839962,1), (270373259,10347679982756,1), (271121699,4155637526156,1), (271427879,10794128184956,0), (271785780,14646902950912,1), (272210339,24956726860181,1), 
  (272380439,620447142431,1), (272602260,8015691338887,0), (273316680,5366118312787,0), (273384720,19526290639087,1), (274133160,23956803776137,1), (274489679,1513343546831,0), 
  (274847580,21307230750037,1), (274983660,24405678327262,0), (276446520,964721362837,1), (276530879,12140751838331,0), (277551479,17454455984081,1), (277705260,10708938645637,0), 
  (277909380,2745661473787,0), (278045460,5844109051012,1), (279508320,7625049161962,0), (279558659,7727223143756,0), (279592679,2859967200206,0), (280869120,13387627858837,1), 
  (281277360,22682970590512,1), (281735939,24107504736431,1), (281837999,9505736905781,0), (282620459,23668335581006,1), (282808260,13402185952387,1), (284339160,4121401314262,0), 
  (284797739,14826720098306,0), (284849460,9435105460012,1), (285308039,17483572171181,0), (285682259,14387550942881,1), (285716279,9520294999331,0), (285886379,10405912356956,0), 
  (287961599,16166064704906,0), (288931860,1500944475262,0), (288948179,1125127718831,0), (289288379,2896362434081,1), (290751239,20601430539806,0), (291023399,6885280066781,1), 
  (292282139,3350089683056,1), (292860479,21494326944206,1), (294085199,22826392504031,1), (295173839,18405584762681,0), (295701840,23233751796487,1), (295922279,12213542306081,1), 
  (296348220,6424006444087,0), (296942879,17527246451831,0), (297044939,2925478621181,0), (297232740,13952967158362,0), (297811080,8204946555037,0), (298763640,4672182520237,1), 
  (299137860,6887439088762,1), (299341980,24146058992287,0), (299750220,8219504648587,1), (300004679,8246461813706,0), (300940920,3803549605087,0), (302403780,5584489716037,0), 
  (302471820,19744662042337,1), (302539860,8682937293262,1), (303576779,1622529248456,0), (304257179,5164998678956,1), (304359239,15785127923681,0), (304751160,14894390541262,0), 
  (305261460,20208094687012,0), (305363520,16226456101087,1), (306282060,5613605903137,1), (306638579,17563641685706,0), (306792360,10927310048887,1), (306996480,2964032877037,1), 
  (307404720,12259375608712,1), (308595420,7843420565212,0), (308679779,2969152901831,1), (309854160,17587637848012,1), (310058280,9624360676162,0), (310194360,12722808253387,1), 
  (310482839,22445455722806,1), (310652939,23331073080431,1), (310772700,6974787650062,1), (310823039,24216690438056,0), (311707559,23777521282631,1), (312660119,13603840240106,0), 
  (313426260,4339772717512,0), (315823979,14943184846706,1), (316488060,11000100516637,1), (316776539,4769503804181,1), (316998360,16313804662387,0), (317456939,8311973234681,1), 
  (321080760,8379643677637,1), (321097079,17175425857706,1), (321437279,18946660572956,1), (321845519,10983383401106,0), (324431039,19400387821931,1), (325673460,5759186838637,0), 
  (328071179,3041943369581,0), (328497120,13302705646462,0), (328581479,5698795442456,0), (329091779,8355647515331,1), (329193839,18975776760056,1), (329295899,4374008929406,1), 
  (329381640,20831666360737,1), (330912540,11550881722612,0), (331286760,13766138291137,0), (331490880,5802861119287,0), (331899120,15098203850962,0), (332153579,24296759952581,0), 
  (332255639,9694992121931,1), (332765939,12351844194806,0), (333157860,24842421133762,0), (333430020,5817419212837,1), (336508139,6613528987181,1), (336900060,21773089743637,1), 
  (337410360,1864896814012,1), (338430960,12492305105512,1), (338873220,3645836924962,0), (338941260,17806009251262,1), (339145380,9842732079412,0), (339281460,12941179656637,0), 
  (339553620,19138074811087,0), (340744320,14722119767587,1), (341390700,23134271490562,1), (341849279,24333155186456,0), (341935020,10306164724087,0), (342003060,24466337050387,0), 
  (342631739,13273856786306,1), (343073999,443323670906,0), (343806120,21382447566712,0), (344452500,4572702214312,1), (345575160,11218471919887,1), (346033739,5764306863431,0), 
  (346135799,16384436108156,1), (346527720,7685707885087,1), (347106060,1937687281762,0), (347972879,5771585910206,0), (348636960,17878799719012,1), (349045200,1952245375312,1), 
  (349147260,23192503864762,1), (349605839,24362271373556,0), (349980059,21266250145256,1), (350014079,16398994201706,1), (350184179,17284611559331,1), (351034679,21712698347456,1), 
  (352157339,12424634662556,0), (352259399,23044763907281,1), (353245979,8003826921206,1), (353637900,24553685611687,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (42036495125625, 12291969118808, [
  (170100,730416491183,1), (356519,21821573163079,1), (5459519,16544264251204,1), (6293700,4879473152933,1), (6974100,669757768058,1), (8011019,34923857358079,0), 
  (10562519,11266955339329,0), (13114019,29646548446204,1), (13267800,35293756927808,0), (14628600,26874326158058,0), (15479100,11103058145558,1), (15665519,5989646427454,1), 
  (15819300,30016448015933,0), (17520300,40510407116558,0), (18217019,24369239534329,1), (18881100,32090976346808,0), (20768519,712337515579,0), (20922300,19461830192183,0), 
  (21602700,15252114807308,0), (22283100,11042399422433,1), (23320019,19091930622454,0), (25174800,24678480380933,1), (28423019,13814621710579,0), (28576800,3629903456558,1), 
  (30974519,32194214817454,1), (33679800,35111780758433,0), (36077519,26916905905579,0), (38629019,3260003886829,1), (41180519,21639596993704,0), (41334300,19279854022808,0), 
  (44566200,9792829726058,0), (45246600,5583114341183,0), (46283519,16362288081829,1), (49499100,10799764529933,1), (50009400,18151601772683,0), (51386519,11084979169954,0), 
  (51540300,40207113500933,0), (52050600,5522455618058,0), (52220700,35997398116058,1), (52901100,31787682731183,1), (53581500,27577967346308,0), (53938019,29464572276829,1), 
  (55792800,3387268564058,0), (56489519,5807670258079,1), (56643300,29652495677183,0), (57663900,2319675037058,1), (59041019,24187263364954,1), (60555600,15955755995558,0), 
  (61406100,184487983058,1), (61592519,530361346204,0), (64144019,18909954453079,0), (66695519,37289547559954,1), (66849300,8543260029683,1), (68210100,123829259933,1), 
  (68890500,37950609000683,0), (69247019,13632645541204,1), (69400800,3265951117808,1), (71798519,32012238648079,0), (72462600,5340479448683,1), (74350019,8355336629329,1), 
  (74503800,34747828419683,1), (75184200,30538113034808,0), (75864600,26328397649933,1), (76901519,26734929736204,0), (78756300,39964478608433,1), (82004519,21457620824329,1), 
  (82158300,18915901684058,0), (82668600,26267738926808,0), (84556019,39837213931204,0), (87261300,8361283860308,1), (88281900,23064958345808,0), (89659019,34559905019329,0), 
  (90323100,10435812191183,1), (91854000,32491323919433,1), (92210519,10903003000579,0), (94762019,29282596107454,0), (94915800,34565852250308,1), (95936400,7233031610183,1), 
  (99865019,24005287195579,0), (101719800,34505193527183,1), (102416519,348385176829,0), (103080600,26085762757433,1), (103590900,33437600000183,1), (104968019,18727978283704,0), 
  (105121800,13456616602808,0), (105632100,20808453845558,1), (105802200,9246901217933,1), (106482600,5037185833058,1), (107519519,37107571390579,0), (107673300,8179307690933,0), 
  (110071019,13450669371829,1), (110224800,2901998779058,0), (110735100,10253836021808,0), (111245400,17605673264558,0), (114137100,31241754223058,0), (114817500,27032038838183,0), 
  (114987600,15470486210558,0), (115174019,8173360459954,0), (117725519,26552953566829,1), (120277019,2896051548079,0), (120430800,23829258257183,1), (121791600,15409827487433,1), 
  (122828519,21275644654954,1), (122982300,18551949345308,0), (126044100,20626477676183,0), (126554400,27978314918933,0), (127931519,15998335743079,1), (129446100,41614395877433,1), 
  (130483019,34377928849954,0), (135586019,29100619938079,1), (135739800,34201899911558,0), (138137519,5443717919329,0), (140842800,23647282087808,1), (141863400,38350956573308,0), 
  (143904600,25721810418683,1), (145792019,18546002114329,0), (147646800,23586623364683,0), (148343519,36925595221204,0), (148497300,7815355352183,0), (149517900,22519029837683,1), 
  (150895019,13268693202454,1), (151559100,9889883683058,0), (151729200,40364826181058,1), (153260100,20383842783683,0), (153446519,31648286309329,1), (155301300,7754696629058,1), 
  (158703300,28742614830308,1), (159213600,36094452073058,0), (159383700,24532899445433,1), (160744500,16113468675683,0), (160914600,4551916048058,0), (161101019,2714075378704,1), 
  (161254800,23465305918433,1), (166204019,39473261592454,0), (167718600,4491257324933,1), (168399000,281541940058,1), (168569100,30756484438058,0), (168755519,15816359573704,0), 
  (171307019,34195952680579,0), (173858519,10539050661829,1), (174012300,39115256484683,0), (176223600,14924557702433,1), (176410019,28918643768704,0), (176563800,33837947572808,0), 
  (178264800,2295411547808,0), (178961519,5261741749954,1), (181513019,23641334856829,0), (182347200,19073614364183,0), (183027600,14863898979308,0), (184064519,42020927963704,1), 
  (185919300,28499979937808,0), (187790400,27432386410808,0), (189167519,36743619051829,1), (189321300,7451403013433,0), (191719019,13086717033079,1), (196822019,7809408121204,1), 
  (197486100,41007808646183,0), (202078800,23101353579683,1), (204476519,20911692316204,0), (205310700,13614329282933,0), (205991100,9404613898058,1), (206841600,35669841011183,0), 
  (207028019,39291285423079,1), (209579519,15634383404329,0), (210753900,21973101329558,1), (212131019,34013976511204,1), (212284800,1992117932183,0), (212795100,9343955174933,0), 
  (214682519,10357074492454,0), (214836300,38751304145933,0), (216537300,7208768120933,1), (217387800,33473995234058,0), (219785519,5079765580579,1), (219939300,28196686322183,1), 
  (221300100,19777255552433,0), (222150600,4005987539933,0), (222337019,23459358687454,0), (224888519,41838951794329,1), (227440019,18182049775579,0), (227593800,12364759586558,1), 
  (228104100,19716596829308,0), (229991519,36561642882454,0), (230145300,7087450674683,1), (231846300,17581409775308,1), (233207100,9161979005558,0), (233717400,16513816248308,1), 
  (235094519,31284333970579,1), (235928700,34359612591683,0), (236609100,30149897206808,1), (237646019,7627431951829,1), (239500800,1749483039683,0), (242749019,2350123039954,1), 
  (242902800,22737401240933,1), (245300519,20729716146829,1), (248005800,12182783417183,1), (250403519,15452407234954,0), (251067600,14257311748058,1), (252598500,36312823476308,1), 
  (252768600,24751270848683,0), (252955019,33832000341829,1), (254809800,12122124694058,0), (255506519,10175098323079,1), (258058019,28554691429954,1), (260423100,8919344113058,1), 
  (262464300,38326693084058,0), (263825100,29907262314308,1), (264335400,37259099557058,1), (265712519,41656975624954,1), (265866300,17278116159683,0), (266546700,13068400774808,1), 
  (267227100,8858685389933,0), (268264019,18000073606204,0), (268417800,12000807247808,1), (270118800,22494766348433,1), (270815519,36379666713079,1), (273367019,12722764694329,0), 
  (273520800,1446189424058,1), (274201200,39272969164808,0), (275732100,19291985767433,0), (275918519,31102357801204,0), (281175300,27650757814058,1), (282536100,19231327044308,1), 
  (283216500,15021611659433,0), (283726800,22373448902183,0), (286124519,20547739977454,1), (286788600,24447977233058,1), (287298900,31799814475808,1), (288676019,38927333084329,1), 
  (288829800,11818831078433,1), (291227519,15270431065579,0), (293082300,17035481267183,1), (296484300,38023399468433,0), (298882019,28372715260579,0), (301587300,27468781644683,0), 
  (306536519,41474999455579,1), (308391300,27408122921558,1), (309088019,17818097436829,1), (311639519,36197690543704,1), (312473700,2149830612308,1), (313154100,39976610353058,1), 
  (314191019,12540788524954,1), (317916900,10508602658933,0), (319294019,7263479613079,0), (319958100,39915951629933,1), (320808600,24144683617433,0), (321489000,19934968232558,1), 
  (321659100,8373415604933,1), (321845519,25643072719954,0), (321999300,27286805475308,1), (323700300,37780764575933,1), (324397019,1986170701204,0), (325061100,29361333806183,1), 
  (326948519,20365763808079,1), (329143500,4103041496933,0), (329500019,38745356914954,0), (334756800,900260915933,0), (336968100,18746057259308,0), (337154519,9811145984329,0), 
  (340370100,39733975460558,1), (342411300,27104829305933,1), (343091700,22895113921058,1), (343772100,18685398536183,0), (344809019,22913430179329,1), (349912019,17636121267454,1), 
  (352463519,36015714374329,0), (355168800,718284746558,1), (357566519,30738405462454,0), (359761500,24848324805683,0), (360118019,7081503443704,0), (362669519,25461096550579,1), 
  (362823300,26922853136558,1), (365221019,1804194531829,0), (367586100,39491340568058,0), (367772519,20183787638704,1), (369627300,26862194413433,0), (370324019,38563380745579,0), 
  (370988100,18442763643683,0), (371498400,25794600886433,1), (373029300,5813617489058,1), (373539600,13165454731808,0), (374390100,39430681844933,0), (375070500,35220966460058,1), 
  (375427019,33286071833704,0), (377281800,11030267677808,0), (377978519,9629169814954,1), (378642600,2610836908058,1), (380683800,32018185879058,0), (382044600,23598755109308,1), 
  (382725000,19389039724433,1), (383081519,4351860903079,0), (385633019,22731454009954,1), (388184519,41111047116829,1), (388338300,16186259143433,1), (388848600,23538096386183,1), 
  (389699100,7766828373683,0), (390379500,3557112988808,1), (390736019,17454145098079,1), (390889800,10908950231558,0), (393951600,12983478562433,0), (394461900,20335315805183,1), 
  (395839019,12176836186204,0), (396673200,38181112148558,0), (397353600,33971396763683,1), (398390519,30556429293079,0), (402116400,4503389069558,1), (403493519,25279120381204,1), 
  (403647300,26558900797808,1), (404157600,33910738040558,0), (406045019,1622218362454,1), (408750300,16004282974058,0), (411148019,38381404576204,1), (413513100,28572770405558,0), 
  (413699519,14724502557454,0), (415554300,15943624250933,1), (416251019,33104095664329,1), (416404800,172356238433,0), (417425400,14876030723933,0), (419466600,2246884569308,0), 
  (420317100,28512111682433,1), (421167600,12740843669933,0), (421354019,27826786752454,1), (423208800,111697515308,0), (423905519,4169884733704,1), (424569600,33728761871183,1), 
  (425079900,41080599113933,1), (426457019,22549477840579,1), (426610800,21099615716558,0), (427121100,28451452959308,0), (427291200,16889900331683,1), (427971600,12680184946808,1), 
  (428652000,8470469561933,1), (429008519,40929070947454,1), (429162300,15822306804683,0), (430863300,26316265905308,0), (431560019,17272168928704,1), (432734400,25248672378308,0), 
  (434945700,1057973596058,1), (435626100,38884753336808,0), (439214519,30374453123704,0), (441766019,6717551104954,0), (441919800,31472257370933,0), (442430100,38824094613683,0), 
  (443961000,18843111216308,1), (444131100,7281558588683,1), (444317519,25097144211829,1), (444471300,26194948459058,0), (446172300,36688907559683,1), (446869019,1440242193079,1), 
  (447533100,28269476789933,1), (448043400,35621314032683,1), (449420519,19819835299954,1), (450935100,7220899865558,0), (451972019,38199428406829,0), (453826800,20856980824058,1), 
  (457075019,32922119494954,0), (457228800,41844899025308,1), (457739100,7160241142433,1), (459626519,9265217476204,0), (462331800,31290281201558,0), (463352400,3957460561433,0), 
  (464729519,3987908564329,1), (466924500,13383826135058,1), (467094600,1822273507433,1), (467281019,22367501671204,1), (469135800,31229622478433,1), (469832519,40747094778079,0), 
  (472384019,17090192759329,1), (473048100,17532882796808,1), (473218200,5971330169183,0), (473898600,1761614784308,0), (474935519,35469785866204,1), (477487019,11812883847454,1), 
  (478151100,6978264973058,1), (478661400,14330102215808,0), (480038519,30192476954329,0), (480192300,36385613944058,1), (481553100,27966183174308,1), (482233500,23756467789433,0), 
  (482590019,6535574935579,1), (485141519,24915168042454,1), (485295300,25830996120308,1), (486315900,40534670605808,1), (487693019,1258266023704,1), (487846800,20553687208433,0), 
  (488527200,16343971823558,0), (490058100,38399483551808,0), (490244519,19637859130579,1), (492796019,38017452237454,1), (495347519,14360550218704,1), (495501300,4721760472808,0), 
  (496011600,12073597715558,1), (497899019,32740143325579,1), (498052800,41480946686558,1), (499753800,9938410661558,1), (501624900,8870817134558,0), (503002019,27462834413704,1), 
  (503155800,30926328862808,1), (505553519,3805932394954,1), (510656519,40565118608704,1), (513208019,16908216589954,1), (516933900,19243458788933,1), (518975100,6614312634308,1), 
  (520676100,17108271734933,0), (520862519,30010500784954,1), (525965519,24733191873079,1), (526629600,32818881024308,0), (527480100,17047613011808,1), (528517019,1076289854329,0), 
  (530371800,30683693970308,0), (532242900,29616100443308,1), (534284100,16986954288683,1), (535815000,39042466016933,1), (535985100,27480913389308,1), (536171519,14178574049329,1), 
  (536325300,4357808134058,1), (541428300,35839685435933,0), (542108700,31629970051058,0), (543469500,23210539281308,1), (543639600,11648986653683,1), (543826019,27280858244329,0), 
  (548929019,22003549332454,1), (549593100,27359595943058,1), (551294100,37853555043683,1), (551480519,40383142439329,1), (551634300,14730449788433,1), (554032019,16726240420579,0), 
  (555206400,24156815362058,0), (556583519,35105833527454,0), (557417700,42002611705433,1), (559135019,11448931508704,1), (562860900,8324888626433,0), (564238019,6171622596829,1), 
  (564902100,37732237597433,1), (566789519,24551215703704,0), (569494800,19825782530933,1), (570515400,34529457016433,0), (571892519,19273906791829,0), (574257600,32394269962433,0), 
  (577149300,3993855795308,0), (578169900,18697530280808,0), (580211100,6068384126183,0), (582098519,8719288968079,1), (585314100,37550261428058,0), (585824400,2865603545183,1), 
  (587201519,3441980056204,0), (587355300,24921115273433,1), (588716100,16501684503683,0), (589396500,12291969118808,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (54970801318125, 46143173496016, [
  (923519,4413435066608,1), (4762800,13271744829016,0), (4989600,30030039141391,1), (5459519,43731175114733,1), (6593519,39817909797233,1), (9865800,33023158289641,0), 
  (15309000,50426612559766,1), (19731600,19903143083266,0), (20185200,53419731708016,1), (21772800,5815387940266,0), (21902519,41959629329108,0), (27005519,24349935400358,0), 
  (30391200,37951757311141,1), (30974519,10653506789108,0), (31298400,50014133242516,1), (34376519,53884512154733,1), (36401400,14794745385016,0), (39576600,29527660485766,1), 
  (41180519,30404920249733,0), (42881519,24535022273483,0), (45019800,46931114755891,0), (46283519,12795226320983,1), (46607400,54297572306266,0), (47417519,8881961003483,1), 
  (47984519,6925328344733,0), (49782600,14059686088891,0), (50689800,26122062020266,1), (50916600,42880356332641,0), (52520519,46243068392858,1), (54788519,38416537757858,0), 
  (55922519,34503272440358,1), (59194800,22393883575891,1), (60328800,51214553819641,1), (60555600,13002046813891,1), (60895800,10654087623391,0), (61236000,8306128432891,0), 
  (67829519,48384787924733,1), (71215200,31050661041766,0), (71442000,47808955354141,0), (76318200,50802074502391,1), (76334519,19035298043483,1), (78602519,11208767408483,1), 
  (80303519,5338869432233,1), (82571519,52483140115358,1), (83705519,48569874797858,1), (85406519,42699976821608,1), (86637600,16227846602641,1), (88808519,30960180869108,1), 
  (96616800,38972379211516,0), (96746519,3567323646608,1), (97637400,31928501640016,0), (103080600,49331955910141,0), (105121800,35244200767141,1), (107163000,21156445624141,0), 
  (108086519,19405471789733,0), (108653519,17448839130983,0), (110224800,24812909641,1), (111358800,28845483153391,0), (111925800,43255818275266,1), (113756519,54809946520358,1), 
  (117028800,8036430417766,1), (117725519,41113517909108,0), (123395519,21547191321608,0), (124529519,17633926004108,1), (127348200,28433003836141,0), (129065519,1980864734108,0), 
  (133358400,5275991910016,0), (134168519,39341972123483,0), (141539519,13905747559733,0), (141636600,39760320471391,0), (143904600,42430859640766,1), (144941519,2165951607233,1), 
  (146739600,4540932613891,1), (148343519,45396956972858,0), (149347800,4863512592766,0), (150044519,39527058996608,1), (152182800,21944386884016,0), (153446519,27787263044108,0), 
  (153770400,29310844434391,1), (154580519,23873997726608,0), (155147519,21917365067858,0), (156945600,44043759535141,0), (157285800,41695800344641,1), (159213600,46714298704516,1), 
  (161951519,53408574480983,0), (162388800,6476412487141,1), (164219519,45582043845983,0), (167718600,42986120260141,1), (168058800,40638161069641,0), (168399000,38290201879141,0), 
  (169322519,27972349917233,1), (170456519,24059084599733,1), (178378200,6063933169891,1), (178394519,51637028695358,0), (187466519,20330906155358,0), (194934600,20061788974516,0), 
  (195971519,45952217592233,1), (197672519,40082319615983,1), (198903600,10992532191391,1), (199373519,34212421639733,1), (200377800,37465243244641,0), (203779800,13985651339641,1), 
  (204006600,30743945652016,0), (204476519,16602727710983,1), (204800400,6941773768141,1), (205043519,14646095052233,0), (206177519,10732829734733,0), (207975600,21674688868891,0), 
  (209109600,50495359112641,0), (209579519,53963835100358,1), (214326000,51140519070391,1), (214682519,36354141171608,0), (219088800,18269090403391,1), (219785519,18744447242858,1), 
  (220919519,14831181925358,1), (223851600,40368463054516,0), (224191800,38020503864016,1), (230558519,36539228044733,0), (234057600,24900488657641,1), (234738000,20204570276641,0), 
  (236098800,10812733514641,0), (240521400,35260065356266,1), (241331519,54334008846608,0), (245624400,40677498766,1), (248702519,28897784282858,0), (250727400,19792090959391,1), 
  (252104519,17157988330358,1), (256510800,34847586039016,0), (257207519,54519095719733,0), (259345800,51928460330266,1), (259912800,11367994134016,1), (261743519,38866034449733,0), 
  (262310519,36909401790983,0), (264448800,16709072472766,0), (265712519,25169605838483,1), (271382519,5603279250983,1), (274217519,50790917275358,0), (274654800,1241098075891,0), 
  (274881600,17999392388266,0), (275562000,13303474007266,0), (277052519,41007753981608,1), (285541200,36048006616141,0), (285557519,11658264100358,1), (286124519,9701631441608,1), 
  (290644200,828618758641,0), (290660519,49019371489733,1), (292928519,41192840854733,0), (296654400,32642408150641,0), (296897519,27496412243483,0), (300963600,21225192177016,1), 
  (301757400,52393821611266,0), (302097600,50045862420766,0), (304835519,103555020983,0), (306066600,40976605637641,1), (306536519,49204458362858,1), (311963400,36925847214391,1), 
  (312206519,29638131775358,0), (312303600,34577888023891,1), (313340519,25724866457858,0), (316272600,25508631240766,0), (317406600,54329301484516,1), (319447800,40241546341516,1), 
  (321148800,28501750389016,1), (321845519,51346177894733,1), (322979519,47432912577233,1), (326251800,48253163849641,0), (326478600,10040656843891,1), (328082519,29823218648483,0), 
  (331014600,15381735182641,0), (331354800,13033775992141,1), (337721519,51531264767858,1), (338855519,47617999450358,1), (341220600,54884562103891,1), (341674200,33430349410516,0), 
  (341901000,50188643722891,0), (343391519,31964938180358,0), (343958519,30008305521608,1), (347684400,10273337484391,0), (349061519,12398611592858,1), (351880200,17962375013641,0), 
  (352463519,658815640358,0), (352787400,30024750945016,0), (359267519,32150025053483,1), (361065600,9538278188266,0), (364370519,14540331124733,1), (367075800,41352067580266,0), 
  (368436600,31960230818266,1), (369473519,51901438514108,0), (371611800,46693145919016,1), (372178800,6132679722766,1), (372405600,22890974035141,0), (372875519,40161642561608,0), 
  (373539600,51711644278891,0), (374009519,36248377244108,1), (378545519,20595315974108,1), (380683800,2404501278391,1), (382044600,47983465834516,0), (382725000,43287547453516,1), 
  (383081519,4942254704108,1), (383648519,2985622045358,0), (384215519,1028989386608,1), (390889800,41907328199641,1), (392704200,11061278744266,1), (393287519,24693668164733,0), 
  (398390519,7083974235983,1), (401792519,50314979601608,1), (404060519,42488448966608,0), (405194519,38575183649108,1), (406895519,32705285672858,1), (408126600,51209265623266,1), 
  (408920400,27407093739391,0), (409260600,25059134548891,1), (411998519,15095591744108,1), (413699519,9225693767858,0), (418105800,18982996914016,1), (418332600,35741291226391,1), 
  (419369519,44630168498483,0), (420503519,40716903180983,1), (422301600,26672034443266,1), (426610800,15254818469641,0), (428311800,3515022517141,1), (429008519,11367413299733,1), 
  (429575519,9410780640983,0), (430142519,7454147982233,0), (432847800,8856100855891,1), (433414800,23266435977766,1), (433641600,40024730290141,0), (434111519,48728520689108,0), 
  (435245519,44815255371608,1), (439214519,31118826760358,0), (444884519,11552500172858,1), (446018519,7639234855358,0), (449064000,25201915851016,0), (450424800,15810079089016,0), 
  (450554519,46956974903483,0), (455657519,29347280974733,0), (456224519,27390648315983,0), (459059519,17607485022233,1), (463028519,3911056410983,0), (463125600,19770938173891,1), 
  (465053400,24789436533766,0), (465393600,22441477343266,1), (469832519,35402265824108,1), (473671800,1955004586516,0), (475599600,6973502946391,1), (476069519,13879306577858,0), 
  (476636519,11922673919108,1), (479568600,52875047481391,1), (483440519,43413883332233,1), (483877800,41457831507766,0), (487846800,32388574724641,0), (488543519,25804189403483,1), 
  (489207600,22996737962641,0), (489547800,20648778772141,0), (489888000,18300819581641,0), (491378519,16021026109733,0), (491945519,14064393450983,1), (499867200,41045352190516,1), 
  (500450519,39685704887858,0), (504970200,5825964333016,0), (505553519,22076010959108,1), (512357519,53567220372233,1), (514058519,47697322395983,0), (516423600,72406677016,0), 
  (519161519,30087628467233,0), (521186400,22171779328141,0), (521866800,17475860947141,1), (524361600,36904694428891,1), (525268800,48967070360266,0), (525495600,10754563354516,0), 
  (526532519,4651403903483,0), (526629600,39575233598266,0), (527666519,738138585983,0), (531068519,43969143951608,1), (536738519,24402817364108,1), (540577800,53250509424016,1), 
  (540804600,15038002418266,0), (541274519,8749756094108,0), (546377519,46110863483483,1), (553181519,22631271578483,1), (556000200,38427694984891,1), (557587800,45794152535266,1), 
  (557717519,6978210308483,0), (558284519,5021577649733,1), (562010400,15270683058766,1), (566206200,22959720588016,0), (567113400,35022096519391,1), (570288600,49755011620141,1), 
  (573593519,7163297181608,1), (576995519,50394302547233,1), (577999800,14858203741516,0), (578696519,44524404570983,0), (581401800,46349413154641,1), (582098519,32784608618483,1), 
  (583232519,28871343300983,0), (585937800,51690491493391,1), (587201519,15174914689733,0), (587865600,1738188535141,0), (588335519,11261649372233,1), (590603519,3435118737233,1), 
  (591040800,16471103635891,1), (592871519,50579389420358,1), (595009800,7401846852766,0), (596370600,52980811408891,0), (596710800,50632852218391,1), (599108519,29056430174108,1), 
  (602510519,17316634221608,0), (603644519,13403368904108,0), (605215800,46904673774016,1), (607046519,1663572951608,0), (612149519,39024680340983,1), (612716519,37068047682233,1), 
  (616118519,25328251729733,0), (618386519,17501721094733,1), (619520519,13588455777233,0), (621221519,7718557800983,1), (623246400,32404439313766,0), (623586600,30056480123266,0), 
  (627555600,20987223340141,1), (628025519,39209767214108,0), (628349400,52155852774391,1), (629029800,47459934393391,0), (632431800,23980342488391,1), (632561519,23556705944108,1), 
  (632658600,40738636800766,1), (633128519,21600073285358,0), (633452400,16936464916891,1), (634829519,15730175309108,0), (636627600,31669380017641,0), (638231519,3990379356608,0), 
  (638895600,34339919187016,1), (643901519,39394854087233,1), (645035519,35481588769733,1), (647967600,45022075864516,1), (652843800,48015195012766,1), (658287000,10447847964766,0), 
  (673369200,52943794034266,0), (673385519,47591558468483,0), (682554600,44519697208891,0), (684158519,10415537952233,1), (685162800,44842277187766,0), (685859519,4545639975983,1), 
  (688564800,21362685282766,1), (689261519,47776645341608,0), (690395519,43863380024108,0), (690962519,41906747365358,0), (695498519,26253686095358,1), (697766519,18427155460358,0), 
  (698203800,46455177082141,1), (698900519,14513890142858,0), (700034519,10600624825358,0), (702172800,37385920299016,1), (703306800,11235789224641,0), (703873800,25646124346516,1), 
  (704570519,49918364873483,0), (705137519,47961732214733,0), (705704519,46005099555983,1), (709673519,32308670944733,1), (710807519,28395405627233,0), (714209519,16655609674733,1), 
  (714420000,7830190759141,1), (719296200,10823309907391,0), (719312519,54016717064108,1), (721580519,46190186429108,0), (723281519,40320288452858,1), (726683519,28580492500358,1), 
  (728384519,22710594524108,0), (730409400,7417711441891,1), (731786519,10970798571608,0), (733487519,5100900595358,0), (734718600,50971296786391,0), (735188519,54201803937233,1), 
  (735512400,27169124902516,0), (736192800,22473206521516,1), (738687600,41902040003266,0), (740615400,46920538363141,0), (740858519,34635477349733,1), (740955600,44572579172641,1), 
  (741992519,30722212032233,1), (743790600,6682652145766,1), (744924600,35503322389516,1), (748099800,50236237490266,1), (749800800,38496441537766,0), (751631519,52430258151608,0), 
  (752198519,50473625492858,1), (753202800,15016849632766,1), (754336800,43837519876516,0), (755130600,20035347992641,0), (755600519,38733829540358,0), (760703519,21124135611608,1), 
  (765450000,40431921411016,1), (766373519,1557809024108,1), (767507519,52615345024733,0), (769872600,9908451934516,1), (772043519,36962283754733,1), (776336400,20268028633141,1), 
  (780532200,27957066162391,0), (780548519,7612793873483,0), (781115519,5656161214733,0), (781439400,40019442093766,0), (784517519,48887166580358,0), (784614600,54752357194516,1), 
  (786542400,4800054236266,1), (786882600,2452095045766,1), (787919519,37147370627858,0), (789717600,19532969337016,0), (792325800,19855549315891,0), (796424519,7797880746608,0), 
  (797088600,41954921967016,0), (798125519,1927982770358,1), (800263800,1717035749641,0), (800830800,16127370871516,1), (802661519,41245722818483,0), (806063519,29505926865983,1), 
  (807197519,25592661548483,1), (809335800,12399192427141,1), (811036800,659396474641,1), (811733519,9939600278483,1), (813434519,4069702302233,0), (816836519,47300707667858,0), 
  (817970519,43387442350358,1), (819541800,51902019348391,0), (821372519,31647646397858,1), (821583000,37814264205391,0), (827042519,12081319810358,1), (828743519,6211421834108,1), 
  (830444519,341523857858,1), (832712519,47485794540983,0), (833846519,43572529223483,1), (836778600,6233155453891,0), (841881600,25984568914516,0), (843355800,52457279967766,1), 
  (845850600,16915312131391,0), (846757800,28977688062766,1), (846887519,53540779390358,0), (847778400,21933810491266,0), (848118600,19585851300766,0), (849155519,45714248755358,1), 
  (850953600,36666725592016,0), (852557519,33974452802858,1), (855262800,25249509618391,0), (857660519,16364758874108,1), (858227519,14408126215358,0), (858794519,12451493556608,0), 
  (859361519,10494860897858,0), (860365800,45000923079016,1), (861499800,18850792004641,0), (862066800,33261127126516,0), (862293600,50019421438891,0), (867169800,53012540587141,1), 
  (872613000,15445193539141,1), (877035600,39892525380766,1), (877489200,18438312687391,1), (879076800,25804770237766,1), (883499400,50252102079391,1), (884309519,34344626549108,0), 
  (884876519,32387993890358,1), (887711519,22604830596608,0), (891680519,8908401985358,0), (894045600,32436168492016,1), (898484519,40399611398483,1), (899488800,49839622762141,1), 
  (900185519,34529713422233,0), (902890800,26360030857141,0), (903911400,19316153285641,0), (905288519,16920019493483,0), (907086600,34049068386391,0), (908690519,5180223540983,0), 
  (909354600,36719607555766,1), (912092519,48411228906608,1), (912529800,51452522656516,0), (913226519,44497963589108,0), (914360519,40584698271608,0), (916498800,42383265873391,0), 
  (917195519,30801534977858,0), (917632800,16233134799016,1), (917859600,32991429111391,1), (918896519,24931637001608,0), (919463519,22975004342858,1), (920597519,19061739025358,0), 
  (925133519,3408677755358,0), (926704800,26915291476516,0), (928519200,51040043339266,1), (928535519,46639683120983,0), (933622200,15820655481766,1), (937607519,15333560580983,0), 
  (941009519,3593764628483,0), (942710519,52694667970358,0), (943941600,36217228900141,0), (945075600,10067097825766,1), (949044600,997841042641,0), (949514519,29215076065358,1), 
  (950518800,27470552095891,1), (953920800,3990960190891,1), (954617519,11605382136608,0), (954941400,51917883937516,1), (956318519,5735484160358,1), (959250600,40500667963891,1), 
  (959720519,48966489525983,1), (960384600,14350536889516,0), (962425800,262781746516,1), (964126800,43493787112141,1), (964467000,41145827921641,0), (968662800,48834865450891,1), 
  (969926519,13747101668483,1), (974332800,28025812715266,0), (984198600,14905797508891,1), (984879000,10209879127891,0), (986239800,818042365891,0), (986936519,10018923224108,0), 
  (994874519,37596867319733,0), (995441519,35640234660983,0), (995765400,45016787668141,1), (998940600,4778901450766,0), (1004043600,24530314911391,1), (1007348519,49521750145358,1), 
  (1009486800,41933769181516,0), (1011074400,49300226731891,1), (1011414600,46952267541391,0), (1012451519,31912056216608,1), (1014589800,6714381324016,1), (1015156800,21124716445891,1), 
  (1019255519,8432464311608,1), (1025022600,8004701239516,0), (1025362800,5656742049016,1), (1027760519,34053775748483,0), (1035909000,42811609779766,0), (1040801519,44022025915358,0), 
  (1048172519,18585801351608,1), (1051104600,11230501028266,0), (1052238600,40051171272016,1), (1056207600,30981914488891,0), (1056677519,44207112788483,1), (1057681800,2483824224016,0), 
  (1060176600,21912657705766,1), (1061083800,33975033637141,0), (1061213519,28554051518483,0), (1061310600,50733327949516,1), (1061780519,26597418859733,1), (1062104400,26931156065641,1), 
  (1062347519,24640786200983,1), (1066413600,15513940092016,1), (1067547600,44334610335766,1), (1072553519,44392199661608,1), (1073687519,40478934344108,1), (1074691800,49998268653391,0), 
  (1075825800,23848137579016,1), (1076392800,38258472700891,0), (1077089519,28739138391608,1), (1081155600,5387044033891,1), (1087862519,46533919193483,0), (1091361600,44889870955141,1), 
  (1093532519,26967592605983,0), (1094099519,25010959947233,0), (1097825400,278646335641,1), (1099202519,7401266018483,0), (1102037519,52588904042858,0), (1102604519,50632271384108,0), 
  (1102928400,20030059796266,0), (1106006519,38892475431608,0), (1108371600,37433514066391,1), (1111206600,54514388357641,1), (1112810519,15412883526608,1), (1113814800,54836968336516,1), 
  (1114511519,9542985550358,1), (1116649800,16947041309641,1), (1119047519,48860725598483,0), (1121412600,39046413960766,1), (1122319800,51108789892141,0), (1122546600,12896282886391,0), 
  (1126418519,23424501034733,0), (1127552519,19511235717233,1), (1128686519,15597970399733,1), (1131958800,21230480373391,1), (1134356519,51002445130358,1), (1134923519,49045812471608,1), 
  (1138325519,37306016519108,0), (1142845200,1066587595516,1), (1143428519,19696322590358,0), (1147964519,4043261320358,1), (1150232519,51187532003483,0), (1151933519,45317634027233,0), 
  (1155335519,33577838074733,1), (1157036519,27707940098483,0), (1162139519,10098246169733,1), (1163370600,5995186617016,1), (1164844800,32467897670266,1), (1167339600,51896731152016,1), 
  (1168246800,8988305765266,0), (1168376519,43546088241608,1), (1168473600,25746600077641,1), (1168943519,41589455582858,0), (1169267400,1944428193766,1), (1169607600,54567270321391,0), 
  (1170644519,35719557606608,1), (1174046519,23979761654108,1), (1178452800,48491132686516,0), (1178793000,46143173496016,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (79402268570625, 60706293000979, [
  (356519,61372083161702,1), (1020600,62356210269979,1), (1360800,9971336979229,1), (1701000,36988732259104,1), (2057519,9812168505452,1), (2381400,11621254248229,0), 
  (3061800,65656044807979,1), (3758519,37654522419827,0), (4762800,41938484066104,0), (5443200,16571006055229,0), (5459519,65496876334202,1), (6123600,70605796614979,0), 
  (6804000,45238318604104,1), (7160519,13936961677952,1), (7484400,19870840593229,1), (8164800,73905631152979,0), (8861519,41779315592327,1), (9525600,23170675131229,1), 
  (9865800,50188070411104,0), (10562519,69621669506702,1), (10886400,51837987680104,0), (11226600,78855382959979,1), (11566800,26470509669229,1), (12263519,18061754850452,1), 
  (12927600,55137822218104,0), (13267800,2752948927354,1), (13964519,45904108764827,0), (14288400,4402866196354,1), (14628600,31420261476229,1), (14968800,58437656756104,0), 
  (15649200,33070178745229,0), (15665519,73746462679202,0), (16329600,7702700734354,1), (16669800,34720096014229,1), (17350200,9352618003354,0), (17366519,22186548022952,0), 
  (18030600,63387408563104,0), (18370800,11002535272354,1), (18711000,38019930552229,0), (19067519,50028901937327,1), (20071800,66687243101104,1), (20768519,77871255851702,0), 
  (21092400,68337160370104,0), (21432600,15952287079354,1), (22469519,26311341195452,1), (23133600,71636994908104,1), (23473800,19252121617354,0), (23814000,46269516897229,1), 
  (24170519,54153695109827,1), (24494400,20902038886354,0), (24834600,47919434166229,0), (25174800,74936829446104,1), (25855200,49569351435229,1), (25871519,2593780453577,0), 
  (26535600,24201873424354,1), (26875800,51219268704229,0), (27556200,25851790693354,1), (27572519,30436134367952,0), (28236600,484312682479,1), (28576800,27501707962354,0), 
  (29257200,2134229951479,1), (29273519,58278488282327,1), (29937600,56169020511229,0), (30277800,3784147220479,0), (30618000,30801542500354,1), (30974519,6718573626077,1), 
  (31298400,5434064489479,1), (32659200,34101377038354,1), (32675519,34560927540452,0), (32999400,61118772318229,0), (33339600,8733899027479,1), (33679800,35751294307354,1), 
  (34020000,62768689587229,0), (34376519,62403281454827,0), (34700400,37401211576354,0), (35040600,64418606856229,0), (35380800,12033733565479,1), (35721000,39051128845354,0), 
  (36077519,10843366798577,1), (36401400,13683650834479,1), (36741600,40701046114354,1), (37081800,67718441394229,1), (37778519,38685720712952,1), (38102400,69368358663229,0), 
  (38442600,16983485372479,0), (38782800,44000880652354,1), (39479519,66528074627327,0), (40143600,72668193201229,0), (40483800,20283319910479,0), (41164200,74318110470229,1), 
  (41180519,14968159971077,1), (42184800,75968027739229,1), (42881519,42810513885452,0), (43545600,25233071717479,0), (43885800,52250466997354,1), (45246600,1515510975604,0), 
  (46283519,19092953143577,0), (46947600,57200218804354,1), (47984519,46935307057952,0), (48648600,33482658062479,0), (48988800,60500053342354,0), (49669200,35132575331479,1), 
  (49685519,74777660972327,0), (50009400,62149970611354,0), (50349600,9765097320604,1), (50689800,36782492600479,0), (51386519,23217746316077,1), (52050600,65449805149354,0), 
  (53071200,67099722418354,0), (53087519,51060100230452,1), (53411400,14714849127604,0), (53751600,41732244407479,0), (54091800,68749639687354,0), (54788519,78902454144827,1), 
  (55452600,18014683665604,0), (55792800,45032078945479,1), (56489519,27342539488577,1), (58190519,55184893402952,0), (58514400,22964435472604,1), (58854600,49981830752479,0), 
  (59194800,76999226032354,0), (59535000,24614352741604,1), (59891519,3624978746702,0), (60215400,78649143301354,0), (60555600,26264270010604,0), (60895800,53281665290479,1), 
  (61592519,31467332661077,1), (61916400,54931582559479,0), (62256600,2546709268729,0), (62596800,29564104548604,0), (63277200,4196626537729,1), (63293519,59309686575452,1), 
  (63957600,58231417097479,1), (64297800,5846543806729,0), (64978200,59881334366479,0), (64994519,7749771919202,1), (65318400,7496461075729,0), (65658600,34513856355604,1), 
  (66695519,35592125833577,1), (67359600,10796295613729,1), (67699800,37813690893604,1), (68396519,63434479747952,1), (69060600,66481003442479,0), (70097519,11874565091702,1), 
  (70421400,15746047420729,1), (70761600,42763442700604,1), (71101800,69780837980479,1), (71798519,39716919006077,0), (72122400,71430755249479,1), (72462600,19045881958729,0), 
  (72802800,46063277238604,1), (73143000,73080672518479,0), (73483200,20695799227729,1), (73499519,67559272920452,0), (73823400,47713194507604,1), (74163600,74730589787479,0), 
  (74503800,22345716496729,1), (75200519,15999358264202,0), (75864600,51013029045604,1), (76204800,78030424325479,1), (76901519,43841712178577,0), (77225400,278073023854,0), 
  (77565600,27295468303729,1), (78602519,71684066092952,0), (78926400,55962780852604,1), (80287200,5227824830854,1), (80303519,20124151436702,1), (80967600,59262615390604,0), 
  (81307800,6877742099854,1), (82004519,47966505351077,1), (82668600,35545054648729,1), (83008800,62562449928604,1), (83349000,10177576637854,1), (83705519,75808859265452,0), 
  (84369600,11827493906854,0), (84709800,38844889186729,1), (85406519,24248944609202,1), (85730400,40494806455729,1), (86070600,67512201735604,1), (86410800,15127328444854,0), 
  (87107519,52091298523577,1), (87771600,43794640993729,0), (88792200,45444558262729,0), (88808519,531383867327,1), (89812800,47094475531729,0), (90509519,28373737781702,0), 
  (91173600,75761788080604,0), (91513800,23376914789854,0), (92194200,77411705349604,1), (92210519,56216091696077,1), (93555000,26676749327854,0), (93911519,4656177039827,0), 
  (94235400,1309271316979,0), (94575600,28326666596854,1), (94915800,55344061876729,0), (95256000,2959188585979,1), (95612519,32498530954202,1), (95936400,56993979145729,1), 
  (96276600,4609105854979,1), (96616800,31626501134854,0), (97297200,6259023123979,1), (97313519,60340884868577,1), (97637400,33276418403854,0), (97977600,60293813683729,1), 
  (98317800,7908940392979,1), (98998200,61943730952729,1), (99014519,8780970212327,0), (99678600,36576252941854,1), (100018800,63593648221729,0), (100715519,36623324126702,1), 
  (101379600,12858692199979,0), (102416519,64465678041077,1), (103420800,16158526737979,1), (104101200,70193317297729,0), (104117519,12905763384827,0), (105121800,71843234566729,1), 
  (105462000,19458361275979,0), (105818519,40748117299202,1), (106142400,73493151835729,1), (106482600,21108278544979,1), (106822800,48125673824854,1), (107163000,75143069104729,1), 
  (107519519,68590471213577,0), (108183600,76792986373729,1), (108523800,24408113082979,0), (108864000,51425508362854,0), (109220519,17030556557327,0), (109544400,26058030351979,0), 
  (109884600,53075425631854,0), (110224800,690552341104,0), (110921519,44872910471702,0), (111585600,29357864889979,1), (111925800,56375260169854,1), (112622519,72715264386077,1), 
  (113286600,5640304148104,1), (113967000,59675094707854,0), (114323519,21155349729827,0), (114647400,34307616696979,1), (115327800,8940138686104,0), (116024519,48997703644202,1), 
  (116348400,10590055955104,1), (117028800,64624846514854,0), (117369000,12239973224104,0), (117725519,76840057558577,1), (118049400,66274763783854,0), (118389600,13889890493104,1), 
  (118729800,40907285772979,1), (119070000,67924681052854,0), (119426519,25280142902327,1), (120090600,69574598321854,0), (120430800,17189725031104,1), (120771000,44207120310979,1), 
  (121111200,71224515590854,0), (121127519,53122496816702,1), (121451400,18839642300104,0), (122131800,72874432859854,0), (122812200,47506954848979,1), (122828519,1562582160452,1), 
  (123492600,22139476838104,0), (123832800,49156872117979,0), (124529519,29404936074827,1), (125533800,25439311376104,0), (125874000,52456706655979,0), (126230519,57247289989202,0), 
  (127234800,1721750634229,0), (127915200,55756541193979,1), (127931519,5687375332952,0), (128255400,3371667903229,1), (128595600,30389063183104,1), (128935800,57406458462979,1), 
  (129632519,33529729247327,1), (130977000,60706293000979,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (126109485376875, 70370465299252, [
  (866819,123709695251201,1), (3418319,9792613222451,1), (3928619,113118682193576,1), (4592700,38597426126377,1), (6123600,28006413068752,1), (9031619,11394003512951,0), 
  (13267800,20618180592127,1), (17196419,25187797151576,0), (21602700,33016823598877,1), (34036319,29991968023076,0), (40159919,8809941907826,1), (41504400,21443139226627,0), 
  (46947600,39834864078127,0), (49345319,103146388111826,0), (51370200,23250769175752,0), (54958619,104747778402326,0), (59024700,96405189264502,0), (63633719,95758155635201,0), 
  (72462600,31463960286877,0), (74163600,5684002958752,1), (81137700,13484714752627,1), (87617819,33813467579951,1), (89642700,10694413488877,1), (90323100,76048121783752,0), 
  (92210519,80981690681951,0), (92874600,100432928480002,1), (97127100,99037777848127,1), (100885619,71992067914826,0), (105988619,96376874611076,0), (109204200,29498617657627,1), 
  (112436100,119237132648752,0), (112776300,88859244107752,1), (115174019,64603835438201,0), (115684319,41820419032451,1), (118235819,54012822380576,0), (121111200,101257887114502,1), 
  (121297619,43421809322951,0), (123849119,55614212671076,0), (124513200,49697972458252,1), (131147100,87876572793127,0), (133698600,112261379489377,0), (135569700,71292477890752,1), 
  (135739800,56103533620252,0), (138647819,25442563788701,0), (141012900,89684202742252,1), (141199319,37634967136826,0), (142373700,94282133955127,1), (143904600,83691120897502,1), 
  (144261119,27043954079201,0), (151048800,76302888420877,1), (151915619,63621164123576,0), (155487719,30246734660201,1), (161101019,31848124950701,0), (161611319,9064708544951,1), 
  (165337200,61526423467627,1), (166868100,50935410410002,1), (168399000,40344397352377,0), (173842200,58736122203877,1), (174879119,47243308879826,0), (187636619,108205325620451,1), 
  (194780819,41456466693701,0), (196635600,41169355986877,1), (196805700,25980411716377,1), (202248900,44372136567877,1), (205310700,23190110452627,0), (206671500,27788041665502,0), 
  (207538319,102418483434326,0), (207692100,62763861419377,0), (210089819,114610886782451,0), (210600119,91827470376701,1), (212114700,46179766517002,1), (212284800,30990822246502,1), 
  (215346600,9808796131252,0), (215703119,116212277072951,1), (219769200,119334186605752,1), (224378219,107222654305826,0), (233207100,54392957628127,1), (234908100,28613000300002,1), 
  (236115119,87642018481076,0), (241882200,36413712093877,0), (246831419,113628215467826,1), (253619100,123361925821252,1), (256527119,59071759889201,0), (257871600,121966775189377,0), 
  (261630119,83456566585451,1), (266733119,107841373281701,0), (267907500,108585460868002,1), (268928100,17451795245002,1), (269948700,52427614998877,1), (273180600,16056644613127,0), 
  (275918519,76068334108826,0), (276428819,53284917703076,1), (281855700,124186884455752,0), (286448400,92413845282877,1), (286634819,102054531095576,0), (294443100,9080891453752,0), 
  (296314200,94221475232002,0), (296484300,79032530961502,0), (299392319,36907062459326,0), (301757400,112613200083502,0), (301943819,49099465807451,1), (304649100,106620118238752,1), 
  (304819200,91431173968252,1), (307557119,50700856097951,0), (311793300,99231885762127,1), (312660119,75085662794201,0), (314855100,78049859646877,1), (319107600,76654709015002,1), 
  (321845519,43312623621326,1), (322355819,20529207215576,1), (326081700,84455420808877,1), (327612600,73864407751252,1), (334586700,81665119545127,0), (343091700,78874818281377,1), 
  (344452500,83472749494252,0), (346493700,27314903625127,0), (350065800,86675530075252,0), (355525319,52920965364326,1), (361648919,31738939249076,1), (362159219,8955522843326,1), 
  (363179819,89498175408701,1), (368282819,113882982104951,1), (370834319,126075385453076,1), (371344619,103291969047326,1), (373029300,53919819587752,1), (376447619,1567290366701,1), 
  (387317700,39143354634502,1), (390736019,120288543266951,1), (393951600,77321954969377,1), (404514119,9574241819201,0), (407575919,125092714138451,0), (408086219,102309297732701,0), 
  (409106819,56742464921201,0), (411131700,56552408171377,1), (413699519,103910688023201,1), (414363600,20181437785627,1), (416761319,93319674965576,1), (417271619,70536258559826,0), 
  (422374619,94921065256076,0), (424229400,21989067734752,1), (427477619,119305871952326,0), (428652000,5404972832377,1), (429672600,40380792586252,1), (430539419,108714858894701,0), 
  (432070319,40364609677451,1), (433925100,38985641954377,0), (436663019,87532832779451,1), (437173319,64749416373701,1), (445338119,78543210012326,1), (447379319,113519029766201,1), 
  (447533100,84964954083127,1), (448553700,119940773837002,1), (455187600,32009888795002,0), (457058700,117150472573252,0), (463198619,37780548072326,0), (465563700,114360171309502,1), 
  (465750119,49972951420451,1), (468301619,62165354768576,1), (473404619,86550161464826,1), (475599600,100978856988127,1), (479852100,99583706356252,1), (480872700,8450040733252,0), 
  (482233500,13047971946127,1), (482590019,54777122291951,0), (483100319,31993705886201,1), (488357100,96793405092502,0), (489888000,86202392034877,0), (495331200,104594116886377,1), 
  (499429919,59581293163451,0), (503836200,101803815622627,1), (505197000,106401746835502,1), (506063819,15615850642451,0), (507238200,50243900966377,0), (509125619,5024837584826,0), 
  (509789700,74628707662627,0), (516269819,64385464034951,0), (519331619,53794450977326,1), (522903719,20420021513951,1), (523924319,100962674079326,0), (529027319,125347480775576,0), 
  (529181100,108621856101877,1), (531578819,11430398746826,1), (532089119,114756467717951,1), (533603700,92037761199502,1), (548062200,62072351975752,0), (552144600,75866145614377,0), 
  (554696100,100250952310627,0), (556397100,74470994982502,0), (568320419,10447727432201,0), (568830719,113773796403326,0), (569851319,68206963591826,0), (572046300,64292461242127,0), 
  (572556600,18725628430627,0), (574444019,115375186693826,0), (575108100,43110435126877,0), (578016119,82000757230451,1), (583119119,106385563926701,0), (590417100,63309789927502,0), 
  (595009800,31536750754627,1), (600469319,88406318392451,1), (603344700,43935393761377,1), (603531119,77815305334826,0), (606082619,90007708682951,0), (606746700,118484964482002,1), 
  (608277600,107893951424377,1), (614247419,103801502321576,0), (617973300,124890525644002,0), (623246400,32361709389127,0), (623432819,72028463148701,0), (623943119,49245046742951,0), 
  (624607200,36959640602002,0), (626138100,26368627544377,1), (629046119,73629853439201,1), (633282300,18980395067752,0), (636344100,123907854329377,1), (641617200,31379038074502,1), 
  (643334519,66241620962576,0), (652009619,57251998195451,1), (656245800,112334169957127,0), (660174419,71045791834076,0), (666808319,27080349313076,0), (669870119,16489336255451,1), 
  (671554800,6424039380877,0), (677014319,75849962705576,1), (678869100,109956348010627,1), (683648219,31884520184576,1), (684668819,112427172749951,0), (689925600,5441368066252,1), 
  (692323319,22894897417451,0), (694348200,114966758540752,0), (697936619,24496287707951,1), (702002700,62011693252627,1), (706101419,38290081346576,1), (712225019,17108055231326,0), 
  (712889100,98795142955627,0), (715440600,123179949651877,0), (724115700,105200704117627,1), (726003119,32503239160451,1), (729064919,21912226102826,1), (729575219,125238295073951,1), 
  (730595819,79671462262451,1), (738250319,116248672306826,0), (748610100,61853980572502,0), (748966619,16125383916701,0), (750141000,51262967514877,1), (752028419,5534370859076,0), 
  (752182200,121214607022627,0), (761213819,99870817063076,0), (764089200,66864391102627,0), (764275619,89279804005451,1), (766827119,101472207353576,0), (767491200,15304476446377,0), 
  (769022100,4713463388752,1), (776676600,77867883477502,1), (778717800,21710037608377,0), (783990900,55290706730377,0), (784177319,83492961819326,0), (785351700,59888637943252,1), 
  (787239119,72901948761701,1), (789790619,85094352109826,1), (794026800,41909392409002,1), (794893619,109479158806076,1), (797088600,20727366293752,1), (798465719,76104729342701,1), 
  (801341100,19332215661877,1), (802361700,54308035415752,0), (804079019,77706119633201,0), (804589319,54922703227451,1), (807140819,67115106575576,1), (807651119,44331690169826,1), 
  (808315200,27132927455752,1), (811377000,5950901340502,0), (816820200,24342626192002,0), (817857119,93101303562326,1), (827552819,38544847983701,0), (830614619,27953834926076,1), 
  (832299300,29353036722127,1), (837758819,87314461376201,1), (839613600,6775859975002,1), (839783700,117696401081377,1), (839953800,102507456810877,0), (840820619,76723448318576,1), 
  (848288700,114906099817627,0), (849649500,119504031030502,1), (850670100,28370365407502,1), (853067819,34359396088076,0), (855092700,11786270505127,0), (858324600,101524785496252,1), 
  (862747200,84940690593877,0), (867356219,26971163611451,1), (869551200,107930346658252,0), (876185100,19999461616252,0), (884860200,2020216082002,1), (886747619,43967737831076,0), 
  (889809419,33376724773451,0), (890319719,10593308367701,0), (891340319,91135960933076,1), (893365200,125339400195127,1), (896597100,88968429809377,0), (898994819,1603685600576,1), 
  (900849600,87573279177502,0), (904608119,3205075891076,1), (906462900,90776059758502,0), (912772919,16998869529701,1), (916158600,107772633978127,1), (916498800,77394745437127,1), 
  (919406819,99142912385576,1), (921958319,111335315733701,0), (924833700,89793388443877,0), (927571619,112936706024201,1), (928235700,38233473787627,0), (929426400,58020349271002,0), 
  (929612819,21803040401201,1), (929766600,27642460730002,0), (930787200,62618280483877,0), (934869600,76412074122502,0), (935736419,621014285951,0), (939292200,59827979220127,0), 
  (939462300,44639034949627,1), (942370319,82765057141826,1), (944921819,94957460489951,0), (946096200,82817635284502,0), (947627100,72226622226877,0), (947797200,57037677956377,0), 
  (947983619,84366447432326,0), (954771300,64838389750252,0), (957833100,43656363635002,1), (962085600,42261213003127,1), (963106200,77237032757002,1), (964823519,89170618303826,0), 
  (970590600,39470911739377,0), (973498619,80180995536701,0), (981663419,93974789175326,0), (987430500,49079253482377,0), (992023200,17306214309502,1), (993043800,52282034063377,1), 
  (998503319,98778960046826,0), (1000528200,14515913045752,0), (1000698300,125436454152127,0), (1001565119,88187946989201,0), (1004626919,77596933931576,1), (1005137219,54813517525826,0), 
  (1005971400,32907637897252,1), (1006157819,9246684714326,1), (1009033200,11725611782002,1), (1011414600,51299362748752,1), (1013812319,45823894758701,0), (1014322619,23040478352951,0), 
  (1019069100,124453782837502,0), (1019425619,47425285049201,1), (1023491700,107869687935127,0), (1028100719,38435662282076,1), (1038630600,17148501629377,1), (1039837619,18855026457326,1), 
  (1045604700,24949213423252,0), (1050553919,44841223444076,1), (1051064219,22057807038326,0), (1052084819,102600459603701,1), (1057341600,111897427150627,0), (1059739319,13068184271201,0), 
  (1065352619,14669574561701,1), (1070455619,39054381257951,0), (1073517419,28463368200326,0), (1073671200,40963116328252,0), (1077243300,100323742778377,0), (1079641019,7281342085076,0), 
  (1080151319,110607411056201,1), (1085578200,112722385785127,0), (1085764619,112208801346701,0), (1090170900,80949346612252,1), (1091531700,85547277825127,1), (1095614100,99341071463752,1), 
  (1096480919,12085512956576,0), (1098165600,123725878160002,0), (1103114819,94229555812451,1), (1105666319,106421959160576,0), (1106176619,83638542754826,0), (1106840700,105746632625752,0), 
  (1108728119,95830946102951,0), (1111279619,108023349451076,0), (1115515800,87767387091502,1), (1119954719,99033726683951,1), (1125211500,104763961311127,1), (1128629819,90044103916826,1), 
  (1131335100,62399909080627,0), (1138479300,55011676604002,1), (1139346119,116030300903576,1), (1148175000,72008250823627,0), (1149041819,61473845324951,1), (1153788300,75211031404627,0), 
  (1159247819,110243458717451,1), (1162309619,99652445659826,0), (1165371419,89061432602201,1), (1171138500,39252540336127,0), (1172159100,74228360090002,1), (1174556819,57288393429326,0), 
  (1179813600,21273294801877,0), (1180170119,58889783719826,0), (1184236200,4689199899502,1), (1188845219,49900160952701,1), (1191040200,27678855963877,1), (1194458519,51501551243201,1), 
  (1195122600,41472649602502,0), (1199375100,40077498970627,0), (1211298419,56305722114701,1), (1212829319,114064958274326,0), (1214854200,45087909500752,1), (1226097119,26134073232326,1), 
  (1227951900,10524569064127,1), (1230843600,4531487219377,1), (1231200119,50518879928576,0), (1234261919,39927866870951,1), (1234415700,63892113669502,1), (1240385519,18745840755701,0), 
  (1243447319,8154827698076,0), (1246322700,9541897749502,1), (1249060619,9756217988576,1), (1249724700,84091468470127,0), (1250915400,103878343953502,0), (1251101819,44732037742451,1), 
  (1252276200,108476275166377,1), (1257225419,23550011627201,1), (1260781200,105685973902627,1), (1260951300,90497029632127,1), (1263859319,105694054483076,0), (1266224400,124077698754127,0), 
  (1266410819,117886457831201,1), (1266921119,95103041425451,0), (1279322100,89514358317502,1), (1280699219,110498225354576,0), (1285956000,1583473275502,0), (1286312519,112099615645076,0), 
  (1289884619,78725186181701,1), (1294987619,103109992877951,0), (1299053700,93129618215752,0), (1300090619,1385314197326,0), (1312848119,62347330937951,1), (1313512200,63164208992002,0), 
  (1314532800,98140028745877,0), (1319992319,121707957388076,1), (1327646819,32175682055576,1), (1331883000,62181537677377,0), (1335301319,68752892099951,0), (1335811619,45969475694201,0), 
  (1337326200,80573262528877,1), (1337496300,65384318258377,0), (1340558100,44202292143127,1), (1340914619,70354282390451,1), (1344980700,27618197240752,1), (1355203019,62966049913826,0), 
  (1358418600,88786453640002,0), (1367093700,70807208105752,0), (1368981119,78361233842951,0), (1372042919,67770220785326,0), (1373573819,125529456944951,1), (1375598700,68016906842002,1), 
  (1376279100,7261129760002,1), (1378166519,46588194670076,0), (1381228319,35997181612451,1), (1381738619,13213765206701,1), (1383083100,30250785824377,1), (1388696400,33453566405377,0), 
  (1391588100,27460484560627,0), (1395006419,51392365541576,1), (1395160200,86821111010752,1), (1396537319,109151601701201,0), (1398392100,50450140625002,1), (1404191819,19619326368701,0), 
  (1407253619,9028313311076,0), (1409805119,21220716659201,0), (1410469200,107020465811377,0), (1411846319,56196536413076,1), (1412000100,96429452753752,0), (1413020700,5295787130752,0), 
  (1417103100,19089580769377,0), (1421695800,113426026973377,0), (1424603819,117158553153701,0), (1426968900,20897210718502,1), (1430030700,125824669980127,1), (1430217119,118759943444201,1), 
  (1437871619,29227668111701,0), (1441443719,121962724025201,0), (1447057019,123564114315701,0), (1450118819,112973101258076,1), (1450629119,90189684852326,0), (1454355000,97666890705502,1), 
  (1455732119,114574491548576,1), (1460835119,12849812867951,1), (1468303200,113268314293252,0), (1470530819,84402842666201,0), (1471705200,61708399637002,0), (1474256700,86093206333252,1), 
  (1480736819,7062970681826,0), (1482591600,98491849340002,1), (1482931800,68113960799002,1), (1487370719,89207013537701,0), (1488204900,101694629921002,1), (1488391319,43640180726201,0), 
  (1491266700,80512603805752,0), (1493494319,68024987422451,1), (1493648100,120086354772502,1), (1496045819,80217390770576,0), (1496556119,57433974364826,0), (1498070700,103502259870127,0), 
  (1498240800,88313315599627,1), (1501302600,67131289484377,0), (1509823919,95612574699701,1), (1510334219,72829158293951,0), (1516611600,87330644285002,1), (1519163100,111715450981252,1), 
  (1520864100,85935493653127,1), (1532787419,79234719455951,0), (1534318319,10884470238701,0), (1536343200,90945904183252,1), (1539575100,54574933797502,0), (1543827600,53179783165627,1), 
  (1547586119,49063070573576,0), (1552689119,73447877269826,0), (1553863500,39798468844252,1), (1554884100,74774288598127,0), (1555750919,62856864212201,1), (1557281819,120616100371826,0), 
  (1559136600,73379137966252,0), (1562384819,18891421691201,1), (1564936319,31083825039326,1), (1567998119,20492811981701,1), (1570549619,32685215329826,1), (1571213700,3839977775752,1), 
  (1572404400,23626853259127,1), (1572590819,67661035083701,1), (1580399100,66403384806877,1), (1582440300,10245538937752,1), (1587713400,43826208059752,1), (1587899819,14705969795576,1), 
  (1588410119,118032038766701,1), (1590605100,37833126215002,1), (1590961619,4114956737951,1), (1593513119,16307360086076,0), (1597749300,30444893738377,1), (1600811100,9262867623127,1), 
  (1608311819,112245196580576,0), (1610863319,124437599928701,1), (1611373619,101654183522951,1), (1612037700,15668428785127,0), (1613568600,5077415727502,1), (1620542700,12878127521377,1), 
  (1624641419,13723298480951,0), (1629047700,10087826257627,1), (1630408500,14685757470502,0), (1636021800,17888538051502,0), (1643336100,121420846681252,1), (1643506200,106231902410752,0), 
  (1643676300,91042958140252,0), (1644543119,7936456294826,0), (1648949400,124623627262252,0), (1649135819,55104679396826,0), (1654238819,79489486093076,0), (1654392600,16905866736877,1), 
  (1657300619,68898473035451,1), (1658815200,321771834502,1), (1662047100,90060286825627,1), (1670568419,107077073370326,1), (1671078719,84293656964576,1), (1677356100,110259641626252,0), 
  (1682815619,64713021139826,0), (1688582700,116665202788252,1), (1693531919,90699218126576,1), (1697768100,53119124442502,1), (1700319600,77503931138752,1), (1704572100,76108780506877,0), 
  (1710185400,79311561087877,0), (1713077100,73318479243127,0), (1713433619,84912375940451,1), (1715628600,97703285939377,1), (1716649200,6569620316377,0), (1718026319,5971113665576,0), 
  (1725680819,42548323709951,1), (1728742619,31957310652326,1), (1731958200,26768975117002,1), (1733335319,79125533754326,0), (1733489100,16177962059377,1), (1738592100,64947575451877,0), 
  (1741143600,89332382148127,0), (1743184800,33174536279002,0), (1748644319,26170468466201,1), (1751349600,60762123556252,1), (1751519700,45573179285752,0), (1751706119,15579455408576,1), 
  (1765808100,30796714332502,0), (1766828700,65772534086377,1), (1768189500,70370465299252,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (126109485376875, 46050332589739, [
  (16319,49507850735582,1), (4082400,95657036361364,1), (6990419,126034895830082,1), (12247200,68760958527739,0), (13624319,48112700103707,0), (18727319,94880575633082,1), 
  (19577819,39620478866207,1), (19901700,82955099738989,0), (21432600,85793927981239,1), (26381819,101977646238707,0), (27232319,46717549471832,0), (27556200,97149240950239,1), 
  (30634319,77896133158082,1), (31128300,61736678389864,1), (35210700,111343382161489,0), (37608419,28313692875707,1), (38288819,84993203763707,0), (40159919,114752373328832,1), 
  (41690819,116171787449957,0), (42711419,75081568405082,0), (44396100,2266866238114,1), (48324719,38249591723582,0), (50009400,54712398251989,1), (51216419,26918542243832,0), 
  (53938019,1417615042082,1), (54091800,104319102023614,0), (60912119,77944660136582,0), (63633719,52443732934832,1), (69247019,15611756253332,1), (78942719,66637874146082,1), 
  (81137700,70398744052114,0), (90323100,87431713505614,1), (90833400,46341494460739,0), (93384900,93109369990114,0), (96292919,124761062644457,0), (101039400,107303511201364,1), 
  (106498919,92187328326332,1), (110581319,53935937523707,1), (113132819,14265132599957,1), (113286600,3904651762489,1), (114153419,99284398931957,0), (118899900,56350183776364,1), 
  (124359419,66710664613832,0), (125890319,68130078734957,0), (132524219,116317368385457,0), (134719200,43648247153989,0), (137781000,49325903638489,1), (138137519,79485391703957,0), 
  (139311900,52164731880739,0), (140178719,123414438991082,1), (145111619,29902951421582,0), (145945800,22429825804864,1), (150028200,72036529576489,0), (150724919,119180460116957,0), 
  (160744500,91908327272239,0), (160760819,72436848076832,0), (162275400,94747155514489,1), (164826900,15405545666989,0), (165337200,100424811998989,0), (172991700,114618953210239,1), 
  (175389419,29951478400082,1), (179471819,117809572974332,1), (180322319,62549476207457,0), (180646200,2703609044614,0), (182177100,5542437286864,0), (183724319,93728059893707,1), 
  (187126319,124906643579957,1), (187976819,69646546813082,1), (188300700,16897750255864,0), (189677819,85235838656207,1), (191378819,100825130499332,1), (195955200,31091891467114,0), 
  (198352919,51242690216957,0), (199033319,107922201104957,0), (200904419,11571885293207,0), (202435319,12991299414332,0), (216367200,26906439571489,1), (221656619,100873657477832,1), 
  (228614400,49617065509489,1), (229311119,107970728083457,0), (239687219,89566871487332,0), (241882200,116256738734614,0), (249212819,313626281207,1), (254129400,12857879295739,1), 
  (256867319,7410696886832,1), (263671319,69767864259332,1), (271325819,76864934864957,1), (273877319,37194129941207,1), (274541400,8672427400114,0), (279644400,102208178458864,1), 
  (290547119,38637807551582,0), (291227519,95317318439582,1), (295463700,89506241836489,0), (302607900,18681116715739,0), (306690300,68287820487364,1), (307710900,112216867774489,0), 
  (308221200,71126648729614,0), (308577719,27331021561082,1), (320468400,93837274667614,0), (321489000,11656836577864,0), (321505319,95365845418082,0), (321845519,123705600862082,0), 
  (323019900,14495664820114,0), (325571400,61263540349489,0), (326081700,20173321304614,0), (328479419,45783405135707,0), (333582419,92551280665082,1), (336133919,52880475741332,1), 
  (336814319,109559986629332,1), (340216319,14629084938707,1), (341066819,85478473548707,1), (341390700,48561603727114,0), (342921600,51400431969364,0), (343788419,59977546346957,0), 
  (344468819,116657057234957,1), (346339919,20306741423207,1), (348534900,103845963983239,0), (349045200,62755744938364,1), (352123319,123754127840582,0), (359097419,74171687558207,1), 
  (361648919,34500882634457,1), (363179819,35920296755582,1), (367416000,96821683845364,0), (369813719,84107586406082,1), (372705419,72776536926332,1), (376601400,113854653298864,0), 
  (379663200,119532309783364,1), (382401119,123802654819082,1), (389358900,95475060191989,1), (390055619,4790240047832,0), (392777219,105398798222957,0), (398544300,112508029645489,1), 
  (400075200,115346857887739,0), (409957319,23242623622457,1), (412322400,11947998448864,1), (412678919,123851181797582,1), (414873900,58715873978239,1), (417781919,44509571950082,1), 
  (422528400,72910015189489,0), (432070319,99793932206207,1), (434621819,60123127282457,0), (434775600,95620641127489,1), (435285900,54530422082614,0), (435642419,19032908237582,0), 
  (436306500,98459469369739,1), (440388900,21956687764489,1), (446002200,74402219778364,0), (449250419,17637757605707,0), (451291619,61566804892832,1), (451972019,118246315780832,0), 
  (454013219,36065877691082,1), (456208200,9254751142114,1), (456904919,24734828211332,0), (459626519,125343386386457,0), (463352400,64539111398239,1), (464559419,31831898816957,0), 
  (466600619,75760946104082,1), (468455400,31965377080114,0), (468965700,116984643412114,0), (481212900,13585783973239,0), (482233500,57514831260364,0), (483764400,60353659502614,0), 
  (486315900,107121535031989,0), (486502319,94213329678707,1), (489223919,68712402476957,0), (494326919,115480278006332,1), (494480700,80225457198364,0), (495857819,116899692127457,1), 
  (497558819,6379498593707,1), (501811319,108407470889957,0), (502135200,94419598409614,0), (503666100,97258426651864,1), (507084419,43235738764457,1), (508615319,44655152885582,0), 
  (509279400,23594473288864,0), (509789700,108613739620864,1), (511166819,4984347961832,0), (512867819,20573639804957,1), (513361800,73201177060489,0), (514892700,76040005302739,1), 
  (517444200,122807880832114,1), (520522319,27670710410582,0), (522393419,57429879975707,1), (532242900,66176896922614,0), (536325300,115783600694239,1), (537856200,118622428936489,0), 
  (540407700,39280819088989,0), (551480519,84398748277082,1), (553521719,2218310187332,0), (560819700,35095367193364,0), (563371200,81863242722739,0), (573066900,57805993131364,1), 
  (573423419,20670693761957,1), (578356319,53268691569332,0), (583272900,118768009871989,1), (585160319,115625858941832,0), (595366319,83052124623707,0), (595520100,15369150433114,1), 
  (597051000,18207978675364,0), (601133400,67814682446989,1), (606236400,35240948128864,0), (606592919,9388171260707,0), (608123819,10807585381832,0), (612036119,84495802234082,1), 
  (614247419,16485241866332,0), (614757719,58994875032332,1), (616952700,55112745824614,0), (620014500,60790402309114,1), (624096900,110397106080739,0), (625303919,54760896158207,1), 
  (627345119,98689943445332,0), (628179300,33894324475489,0), (629199900,77823371762614,1), (630066719,73189016243582,0), (632261700,83501028247114,0), (632958419,61857966763832,0), 
  (641957400,59443778655739,1), (642978000,103372825942864,0), (642994319,15114354723707,1), (647060400,26870044337614,1), (655071419,12299789970707,1), (656602319,13719204091832,0), 
  (657622919,98738470423832,0), (664410600,17006935957489,0), (670023900,69452467971364,1), (670534200,28362248926489,1), (671911319,27913345303082,0), (673612319,43502637146207,1), 
  (675637200,121897999985239,0), (678188700,42556390137739,1), (688905000,62428187833489,0), (694194419,118634531608832,0), (698600700,38370938242114,1), (706611719,18050236922957,0), 
  (710847900,61081564180114,1), (711544619,50648234730332,0), (714266219,25147307528582,1), (720033300,78114533633614,1), (721920719,32244378134207,1), (724115700,1611752028364,0), 
  (733301100,18644721481864,1), (734167919,43599691103207,0), (734848319,100279201991207,0), (739270919,90367566632582,0), (744017400,38516519177614,0), (753559319,19542441511832,0), 
  (756110819,105981121964957,0), (762388200,72582458084614,0), (767337419,32317168601957,0), (768868319,33736582723082,0), (770739419,63495752288207,0), (774991919,39414239207582,0), 
  (775502219,81923872373582,0), (777697200,100970740507114,0), (779738400,62719349704489,1), (780759000,106648396991614,1), (786048419,77689893499457,1), (788089619,121618940786582,1), 
  (788923800,79752319157989,1), (789944400,123681366445114,0), (790811219,96118013584832,1), (793006200,3249537552739,0), (793702919,84786964105082,1), (802701900,105301773338239,1), 
  (803722500,23121335248489,0), (804079019,66383107508957,1), (805253400,25960163490739,0), (808315200,31637819975239,1), (810712919,114570397159457,0), (812907900,40154304701989,1), 
  (818367419,121667467765082,1), (819047819,52237493276207,0), (826702319,59334563881832,1), (834356819,66431634487457,1), (836381700,41646509290864,0), (838933200,88414384820239,1), 
  (841330919,16849194205082,1), (843882419,103287874658207,0), (846433919,63617069734457,1), (848118600,105447354273739,0), (853731900,31783400910739,1), (854938919,15454043573207,0), 
  (857660519,116062601748332,0), (857814300,81390104682364,0), (861896700,4887323077114,1), (867356219,40979234264207,1), (871082100,21920292530614,0), (872289119,73577232071582,0), 
  (880777800,123972528316114,1), (882308700,701871181489,0), (882665219,55173375475457,0), (884860200,47469746710864,1), (892190819,92029615646207,1), (895592819,123208199332457,0), 
  (897107400,70180372648864,1), (900015419,113296563973832,1), (904761900,84374513860114,0), (906649319,35374368247457,0), (910221419,80722829655707,1), (917009100,107085139798114,0), 
  (918540000,109923968040364,1), (928235700,85866718448989,1), (929612819,56665580064332,0), (934205519,60923822427707,0), (936246719,104852869714832,0), (938441700,20719249812739,0), 
  (940482900,108577344386989,1), (943901219,111949940320457,0), (946792919,100618890840707,0), (962936100,66140501688739,1), (965997900,71818158173239,1), (968735819,36890836325582,0), 
  (969059700,77495814657739,1), (971457419,11389909123832,1), (976560419,58157784653207,1), (976714200,91689955868989,0), (978091319,59577198774332,0), (979111919,18486979729457,1), 
  (979792319,75166490617457,1), (984044819,51084977536832,1), (984368700,105884097080239,1), (985899600,108722925322489,0), (986766419,25584050335082,0), (989317919,112022730788207,0), 
  (991512900,35058971959489,0), (991699319,58182048142457,0), (992023200,120078238291489,0), (997126200,87504503973364,1), (999677700,8162894125864,1), (1002075419,39778191546332,0), 
  (1002755819,96457702434332,1), (1007178419,86546067075707,0), (1008863100,25195863579364,0), (1010394000,28034691821614,1), (1014476400,77641395593239,1), (1015683419,38383040914457,1), 
  (1018558800,1138613987989,1), (1020089700,3977442230239,1), (1025379119,89409158807207,0), (1028100719,63908231605457,1), (1031826600,67778287213114,1), (1032336900,26688068168239,1), 
  (1033033619,96506229412832,1), (1033714019,27076254923957,1), (1035755219,71005302211082,0), (1043053200,46559865863989,1), (1043409719,78102372816707,0), (1055656919,89457685785707,0), 
  (1057851900,116038367331364,0), (1060759919,10116075938207,0), (1067393819,58303365588707,0), (1075048319,65400436194332,1), (1078263900,111852915435739,1), (1078620419,110748897602582,1), 
  (1083366900,79279181117614,0), (1083877200,38188962072739,1), (1088469900,46705446799489,0), (1088980200,5615227754614,1), (1090357319,79594577405582,1), (1096480919,85272233890082,0), 
  (1096991219,1672381679207,0), (1099186200,66577244495239,0), (1103778900,75093729221989,1), (1110412800,45358823146114,0), (1111943700,48197651388364,1), (1112300219,15866522890457,1), 
  (1114495200,94965526917739,1), (1115191919,4535473410707,0), (1123680600,111998496371239,1), (1125227819,83901346747457,0), (1125568019,112241102191457,0), (1126742400,117676152855739,0), 
  (1129293900,38334543008239,1), (1129804200,123353809340239,0), (1132201919,34318906465082,0), (1134396900,5760808690114,0), (1137304919,81086781994457,1), (1137458700,11438465174614,1), 
  (1138835819,82506196115582,0), (1139856419,41415977070707,1), (1140536819,98095487958707,1), (1143938819,3164586268082,0), (1146644100,28471434628114,0), (1147510919,48513047676332,1), 
  (1148191319,105192558564332,1), (1151593319,10261656873707,0), (1152257400,80916966641989,0), (1152767700,39826747597114,1), (1155845819,112289629169957,1), (1157870700,7253013278989,0), 
  (1160422200,54020888808364,1), (1162819919,62707188887582,0), (1163500319,119386699775582,1), (1166902319,24455798084957,0), (1167922919,109475064416957,0), (1175220900,123499390275739,1), 
  (1179149519,35811111053957,0), (1179303300,46996608670489,0), (1180323900,90925655957614,0), (1183385700,96603312442114,0), (1186123619,112338156148457,0), (1193778119,119435226754082,0), 
  (1196499719,93934299552332,0), (1202266800,89579032304239,1), (1206349200,13076250698989,1), (1213679819,11778124951832,1), (1216044900,115128486484489,1), (1216401419,112386683126957,1), 
  (1217081819,42956708638082,1), (1218596400,35786876636989,0), (1221334319,18875195557457,1), (1221504419,33045073279457,0), (1226250900,49981017848239,1), (1228138319,81232362929957,0), 
  (1238344319,48658628611832,1), (1244111400,125137175800114,1), (1244621700,84046956755239,1), (1249214400,92563441481989,0), (1249724700,51473222437114,1), (1251101819,102523574746832,1), 
  (1255014119,50102306222207,1), (1257225419,108201231231332,1), (1257735719,24601379020457,0), (1259930700,112435239177739,0), (1260627419,13270329540707,1), (1261971900,74183848375114,0), 
  (1262992500,118112895662239,0), (1263349019,113878887715832,1), (1264523400,120951723904489,1), (1267074900,41610114056989,0), (1271157300,91216817828614,0), (1272177900,9036379738864,0), 
  (1272688200,94055646070864,0), (1275239700,14714036223364,0), (1280699219,45892590837332,1), (1284935400,116766272008864,0), (1285956000,34585833919114,1), (1286312519,9060614155832,1), 
  (1290038400,84192537690739,1), (1290224819,82748831008082,1), (1290548700,43102318645864,0), (1298049419,104015779335707,0), (1299580319,105435193456832,1), (1300600919,64344974411957,1), 
  (1305533819,96942972219332,0), (1305857700,71490601068364,1), (1307388600,74329429310614,0), (1308255419,71442045017582,1), (1308935819,2012070528707,1), (1310806919,31771240093832,1), 
  (1313001900,665475947614,0), (1313188319,104040042824957,0), (1313512200,85684742279614,1), (1317084300,50272179719239,1), (1321166700,99878883490864,1), (1323564419,85636186228832,0), 
  (1326115919,45965381305082,0), (1330352100,116911852944364,0), (1334280719,95572085076707,0), (1337172419,84241035596957,0), (1341068400,10674165263239,1), (1341578700,95693431595239,0), 
  (1344130200,16351821747739,1), (1353315600,33384791201239,1), (1355203019,72934249606457,0), (1357244219,116863296893582,0), (1364542200,12166369852114,0), (1364898719,123960367499207,0), 
  (1367093700,58934245381489,1), (1374424319,34707122293082,1), (1376279100,75967214834989,1), (1376789400,34876995790114,0), (1377145919,9206195091332,1), (1377826319,65885705979332,0), 
  (1379340900,81644871319489,0), (1382248919,55974070620707,0), (1392454919,23400336302582,0), (1399242600,118549638468739,0), (1400109419,30497406908207,1), (1404855900,44885685105739,0), 
  (1409958900,12311950787614,1), (1411846319,125452572088082,1), (1413717419,29102256276332,0), (1416439019,3601329074582,0), (1417969919,5020743195707,1), (1418480219,47530376361707,1), 
  (1420675200,32183748483364,1), (1421371919,36199326881957,0), (1422716400,120041843057614,0), (1423737000,37861404967864,0), (1426134719,54627446967332,0), (1429026419,43296397487582,0), 
  (1431901800,10965327134239,0), (1435984200,60572030905864,1), (1436680919,50393468093207,0), (1446716819,3649856053082,0), (1448231400,83282656843864,1), (1450969319,105677828349332,1), 
  (1451293200,88960313328364,1), (1453690919,80176901147582,1), (1455885900,97476798055114,1), (1460324819,2254705421207,1), (1468133100,120187423993114,1), (1468999919,94371042358832,0), 
  (1469680319,24941067869957,1), (1473746400,46523470630114,1), (1474256700,5433251585239,1), (1477828800,96130174401739,1), (1481911200,19627392796489,0), (1484308919,108565183570082,0), 
  (1488391319,70313792767457,1), (1489411919,29223573722582,1), (1492627500,39499190492239,1), (1496709900,89105894263864,1), (1501812900,56532159945739,0), (1502323200,15441940900864,0), 
  (1514060100,79242785883739,0), (1514570400,38152566838864,0), (1515947519,95863246947707,0), (1517988719,13682808857957,1), (1527838200,104792240063989,1), (1537533900,80734990472614,1), 
  (1540085400,1393380625114,0), (1542823319,64733190239957,1), (1547739900,15587521836364,0), (1553199419,46329333643832,0), (1559833319,94516623294332,0), (1559987100,38298147774364,0), 
  (1560497400,123317414106364,0), (1561518000,41136976016614,0), (1570703400,58169945470114,1), (1571059919,20852669931332,0), (1571213700,17079726425239,1), (1574461919,52031253617582,1), 
  (1582116419,59128324223207,0), (1583460900,39790352363239,1), (1588563900,7216618045114,1), (1589770919,66225394828832,0), (1591812119,110154442115957,1), (1596728700,106430025588364,1), 
  (1597425419,73322465434457,1), (1605914100,123462995041864,0), (1607445000,192337907239,0), (1607461319,26578853394332,1), (1616630400,17225307360739,0), (1619538419,23764288641332,1), 
  (1622089919,110202969094457,1), (1627022819,16691481524957,1), (1627346700,37097105056489,0), (1628877600,39935933298739,0), (1634490900,92381465312614,1), (1634677319,23788552130582,1), 
  (1638079319,54967135816832,0), (1638573300,15878683707364,0), (1640104200,18717511949614,1), (1642655700,65485387478989,0), (1645053419,5384695534457,1), (1645733819,62064206422457,0), 
  (1647604919,91823375987582,1), (1650156419,52152571063832,1), (1655769719,15320594382332,0), (1661383019,104598103077707,1), (1662557400,102390154628239,0), (1674804600,125100780566239,1), 
  (1676011619,62112733400957,1), (1684500300,101043530974864,0), (1686387719,43708876804832,1), (1688582700,24540749369614,1), (1698278400,483499778239,0), (1698634919,55064189773832,0), 
  (1703567819,87662187581207,0), (1703737919,101832065303207,1), (1708484400,61445516518864,1), (1713943919,69258330985082,0), (1720577819,117445620635582,1), (1720731600,84156142456864,0), 
  (1721598419,76355401590707,1), (1726344900,10492189093864,0), (1726855200,95511455425864,1), (1731958200,62937721107739,1), (1735206419,74960250958832,1), (1737247619,118889298245957,1), 
  (1739458919,50878737878207,1), (1739969219,93388371044207,1), (1742164200,123899737848364,0), (1742860919,82057321564457,1), (1745582519,56556394362707,0), (1754921700,105520144741489,1), 
  (1757473200,26178534893989,0), (1766658600,43211504347489,1), (1768189500,46050332589739,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (126109485376875, 116226565971317, [
  (1887419,7260201969421,0), (4949219,38159755529296,1), (6990419,58759457902546,0), (7654500,18505363016942,1), (9541919,21454343180671,1), (12757500,121503874883192,1), 
  (21789119,18943072043296,1), (22113000,58115509217567,0), (22963500,75281927861942,1), (23814000,92448346506317,1), (27912719,80742179163046,0), (33169500,29059980840692,1), 
  (35567219,94936320374296,1), (39139319,67931056839046,1), (40670219,20326090930546,1), (45927000,34337289752567,0), (46283519,13920529768546,1), (52917419,17814819793171,1), 
  (55282500,97058409463817,1), (55468919,106619190448171,0), (66339000,68002881086942,0), (67716119,104107919310796,1), (68040000,102335718375692,0), (69741000,10559070287567,1), 
  (71442000,44891907576317,0), (76545000,21780934065692,1), (81494219,53991682264921,1), (84199500,50169216488192,1), (86751000,101668472421317,1), (91854000,78557498910692,0), 
  (93741419,51480411127546,0), (94405500,3947269466942,0), (101395919,65674552338796,0), (107163000,9224578378817,0), (113643119,63163281201421,0), (115174019,15558315292921,0), 
  (115668000,54779279445692,1), (121807919,19452605317546,1), (122472000,66001143223817,0), (123322500,83167561868192,0), (124359419,108256975972546,0), (125023500,117500399156942,0), 
  (130126500,94389425646317,1), (130993319,112151265997171,1), (131827500,2612777558192,1), (132524219,64546300088671,0), (134565419,85146002461921,1), (140332500,48167478625067,0), 
  (144771419,62035028951296,0), (150384719,55629467789296,0), (150538500,1945531603817,1), (152239500,36278368892567,1), (153090000,53444787536942,1), (153940500,70611206181317,0), 
  (155641500,104944043470067,0), (157528919,1618940718796,0), (159570119,22218643092046,0), (160744500,81833069959442,0), (161101019,100723162560421,0), (167734919,104617452585046,0), 
  (170286419,67312337863171,0), (178451219,23601661979296,0), (181002719,112406032634296,0), (182533619,64801066725796,1), (182857500,23722013205692,0), (183708000,40888431850067,0), 
  (184558500,58054850494442,0), (185409000,75221269138817,0), (188811000,17777458339442,1), (193914000,120775970205692,0), (196311719,14684829679921,0), (201414719,66184085613046,0), 
  (206671500,126053279117567,1), (209223000,51443049673817,1), (213475500,11165657518817,0), (213661919,63672814475671,0), (215176500,45498494807567,0), (216027000,62664913451942,1), 
  (216213419,26367699753796,0), (226419419,3256726243171,0), (227083500,33609385075067,0), (228460619,23856428616421,1), (228784500,67942222363817,1), (232186500,10498411564442,0), 
  (234738000,61997667497567,1), (239841000,38886693986942,1), (242238719,99849676947421,1), (245810819,72844413412171,1), (247341719,25239447503671,0), (250047000,118774232342567,1), 
  (262140419,111532547021296,0), (267907500,100940567743817,1), (268774319,115426837045921,0), (270305219,67821871137421,0), (272346419,88421573510671,0), (274387619,109021275883921,1), 
  (276412500,20385783433817,0), (280511219,44710897626796,1), (285768000,83106903145067,0), (290871000,59995929634442,0), (293268719,110404294771171,0), (295309919,4894511767546,0), 
  (295820219,73099180049296,0), (298525500,88384212056942,0), (301077000,13773982613192,0), (305515919,107893023633796,1), (311129219,101487462471796,1), (314685000,36217710169442,0), 
  (316386000,70550547458192,0), (318273419,47476935401296,0), (320314619,68076637774546,1), (321845519,20471671866046,1), (329143500,75827856370067,0), (334092719,17960400728671,0), 
  (341747219,32154541939921,1), (343278119,110659061408296,1), (343602000,115438002570692,0), (346153500,40827773126942,1), (349401719,46348683151171,1), (349555500,109493447704442,0), 
  (353808000,69216055549442,1), (357056219,60542824362421,0), (360628319,33537560827171,1), (362313000,114770756616317,0), (366241619,27131999665171,0), (374406419,109530809158171,1), 
  (375921000,11104998795692,0), (387163919,49114720925671,0), (387828000,125325374440067,1), (389529000,33548726351942,0), (391230000,67881563640692,1), (392080500,85047982285067,1), 
  (395482500,27604171485692,0), (398034000,79103427418817,1), (400585500,4493197975067,0), (402983219,19598186253046,1), (408086219,71097442186171,0), (408240000,32881480397567,1), 
  (410127419,91697144559421,0), (412168619,112296846932671,0), (415230419,17086915115671,0), (415894500,61269762820067,0), (422698500,72491626598192,0), (422884919,31281056326921,1), 
  (431049719,113679865819921,0), (433090919,8170082816296,0), (435132119,28769785189546,0), (437157000,112101772798817,1), (438007500,3158706066317,0), (443296919,111168594682546,0), 
  (446512500,48713407133192,0), (452482319,77757769985296,1), (453316500,59935270911317,1), (456054419,50752506450046,1), (456564719,118957174731796,1), (459626519,23747242914796,1), 
  (461157419,102251762383171,0), (461821500,105489971978192,1), (471873719,21235971777421,0), (475429500,1824214157567,0), (482590019,66329666548546,0), (484120919,18724700640046,0), 
  (487182719,49624254199921,1), (492439500,92933616291317,0), (494837219,63818395411171,0), (494991000,18323386847567,0), (502491719,78012536622421,1), (504022619,30407570713921,0), 
  (504346500,81044506558817,1), (505197000,98210925203192,1), (506898000,6434277115067,0), (510146219,92206677833671,0), (512187419,112806380206921,1), (515403000,51988978181942,1), 
  (517800719,106400819044921,1), (521372819,79395555509671,0), (534964500,68488150871942,0), (535150919,29279318463796,0), (537516000,119987406805067,1), (547908419,94972715608171,1), 
  (548572500,90931878428192,0), (552825000,50654486273192,1), (553675500,67820904917567,1), (556227000,119320160850692,0), (561330000,96209187340067,1), (563727719,65456180935546,0), 
  (565582500,55931795185067,0), (566433000,73098213829442,1), (568830719,116955436868671,1), (574087500,101486496251942,0), (575974919,62944909798171,0), (583443000,38098130586317,0), 
  (590263319,81033341034046,1), (597051000,60541858142567,1), (598752000,94874695431317,1), (605556000,106096559209442,1), (607257000,14319911121317,1), (612360000,117318422987567,0), 
  (613226819,123615764667796,0), (614757719,76010798759296,1), (616798919,96610501132546,0), (617309219,38705684037421,1), (629556419,36194412900046,1), (632772000,24874528945067,1), 
  (636174000,93540203522567,1), (637875000,1763555434442,1), (639762419,13083439389421,0), (643334519,112187661231046,0), (644865419,64582695322546,0), (647927219,95482248882421,0), 
  (653184000,58540120279442,1), (655735500,110039376212567,1), (660684719,35066160649921,0), (663236219,123870531304921,0), (664767119,76265565396421,1), (665091000,46651010546942,0), 
  (666792000,80983847835692,0), (670890719,11955187139296,1), (671044500,40706455680692,1), (672931919,32554889512546,0), (673596000,92205711613817,1), (689261519,71243023121671,1), 
  (697410000,68427492148817,0), (698260500,85593910793192,1), (698446919,37832198424421,1), (701508719,68731751984296,1), (711018000,90871219705067,1), (714420000,33427408905692,1), 
  (719523000,10316435395067,1), (726327000,21538299173192,0), (727177500,38704717817567,1), (729575219,36703946174296,1), (731616419,57303648547546,1), (734832000,67093000240067,0), 
  (736719419,108802904480671,1), (744187500,3704634574442,0), (744373919,122997045691921,0), (751007819,781850339671,1), (752538719,79286369808046,0), (756621119,120485774554546,0), 
  (758152019,72880808646046,0), (759496500,60481199419442,1), (764785919,76775098670671,1), (768001500,106035900486317,1), (775502219,121868793441796,1), (777543419,16359010438171,0), 
  (778053719,84563678719921,0), (783310500,36702979954442,0), (790114500,47924843732567,1), (790300919,82052407582546,1), (793516500,116590518310067,1), (795217500,24813870221942,0), 
  (798619500,93479544799442,0), (803722500,70368571288817,1), (804079019,31936170536671,0), (805609919,110440690005046,1), (810712919,35830460561296,0), (816326219,29424899399296,1), 
  (816480000,75645880200692,1), (821429219,80924155332421,0), (823980719,43619040610546,0), (825511619,122123560078921,0), (828387000,63756770468192,1), (831635219,57813181821796,0), 
  (831789000,6312959668817,1), (834340500,57812215601942,0), (836041500,92145052890692,1), (836892000,109311471535067,0), (839289719,72007323033046,1), (842861819,45002059497796,1), 
  (844392719,123506578966171,0), (849649500,114588780446942,0), (852201000,39978551003192,1), (856453500,125810644225067,1), (859005000,51200414781317,0), (862253219,114589746666796,1), 
  (869397419,60579219596296,1), (870061500,22144886404442,0), (875164500,125143398270692,0), (877716000,50533168826942,0), (880267500,102032424760067,1), (882819000,27422195316317,1), 
  (885216719,31062684923671,1), (887071500,113254288538192,1), (890319719,82561940856796,1), (893025000,107309733671942,1), (895576500,32699504228192,1), (904932000,95420623939442,1), 
  (905118419,42745554997546,1), (911752319,46639845022171,1), (915324419,19634581486921,1), (917365619,40234283860171,0), (918896519,118738803328546,1), (919390500,8921284763192,0), 
  (920241000,26087703407567,1), (926194500,20143148541317,1), (928081919,85327978631296,1), (928746000,71642404474442,0), (933849000,48531430963817,1), (934715819,89222268655921,1), 
  (938798219,4312188025546,1), (941503500,76919713386317,1), (941860019,35211741585421,1), (948493919,39106031610046,1), (950859000,13531347720692,1), (951045419,1800916888171,1), 
  (954107219,32700470448046,0), (954261000,82197022298192,1), (955962000,116529859586942,1), (956812500,7586792854442,0), (957663000,24753211498817,0), (961251419,104799428754421,1), 
  (964823519,77794165219171,0), (972121500,64363357699442,1), (982173719,672664638046,0), (986256119,41872069384546,1), (989982000,46529693100692,0), (992379719,103671176504296,0), 
  (992533500,98028949033817,0), (994420919,124270878877546,1), (995085000,23418719590067,1), (997636500,74917975523192,1), (1000034219,117865317715546,0), (1003606319,90860054180296,1), 
  (1005137219,43255088271796,1), (1010394000,80195284435067,1), (1010750519,36849527109796,0), (1012945500,5585054991317,0), (1017198000,91417148213192,1), (1017384419,40743817134421,1), 
  (1018899000,125749985501942,0), (1030141919,106437214278796,0), (1034208000,56417064970067,0), (1035909000,90749902258817,1), (1041012000,67638928748192,1), (1045961219,76920679606171,0), 
  (1048666500,96027211170692,1), (1049533319,49915416070921,1), (1051218000,21416981726942,1), (1055146619,43509854908921,1), (1065862919,88603549680046,1), (1074027719,44892873796171,0), 
  (1076068919,65492576169421,1), (1079284500,83470855483817,1), (1080135000,100637274128192,0), (1084233719,21781900285546,1), (1086939000,111859137906317,1), (1087789500,2916071173817,1), 
  (1089490500,37248908462567,0), (1094593500,14137934951942,0), (1096294500,48470772240692,0), (1096991219,87475297429921,1), (1099542719,50170182708046,0), (1102604519,81069736267921,1), 
  (1109238419,84964026292546,1), (1111603500,105247337085692,0), (1111789919,47658911570671,0), (1114851719,78558465130546,0), (1115005500,47803526286317,0), (1120108500,24692552775692,1), 
  (1125568019,123652159901671,0), (1127098919,76047193993171,1), (1130160719,106946747553046,1), (1134753419,90241335204421,0), (1137969000,6858888176942,0), (1149025500,103912845176942,0), 
  (1150726500,12136197088817,0), (1153278000,63635453021942,1), (1155165419,44019388183171,1), (1157530500,23358060866942,1), (1158381000,40524479511317,0), (1160778719,37613827021171,1), 
  (1164350819,10608563485921,1), (1166035500,68912761933817,0), (1169964119,4203002323921,1), (1177942500,57023652201317,0), (1180494000,108522908134442,0), (1183742219,80196250654921,0), 
  (1190886419,26185723584421,1), (1192927619,46785425957671,1), (1193251500,113800217046317,0), (1195803000,39189987602567,0), (1199205000,107855662180067,1), (1204308000,84744688669442,1), 
  (1206705719,122778674288671,0), (1208560500,44467296514442,1), (1209411000,61633715158817,0), (1210277819,95773410753421,0), (1211962500,113132971091942,1), (1213849919,68768147218171,0), 
  (1217065500,90021997581317,0), (1218952919,120267403151296,1), (1219617000,15411768137567,1), (1226607419,8352058985671,1), (1232374500,20689077049442,1), (1234772219,90750868478671,0), 
  (1236813419,111350570851921,1), (1238854619,5840787848296,1), (1240029000,49077359471942,1), (1240385519,84345307316671,1), (1240879500,66243778116317,0), (1241730000,83410196760692,1), 
  (1247019419,88239597341296,1), (1248534000,94632060538817,0), (1250235000,2855412450692,1), (1255338000,105853924316942,0), (1259776919,27823509108796,0), (1260287219,96028177390546,1), 
  (1262992500,8132721362567,1), (1265544000,59631977295692,1), (1269982919,4712535598171,1), (1272348000,70853841073817,0), (1279152000,82075704851942,0), (1280853000,116408542140692,0), 
  (1284781619,91005635115796,0), (1287843419,121905188675671,0), (1290905219,26695256858671,0), (1292946419,47294959231921,1), (1296162000,47075621608817,1), (1298559719,40889398069921,1), 
  (1298713500,98574877541942,1), (1303662719,92388654003046,1), (1306214219,55083539281171,1), (1307745119,7478573372671,0), (1311471000,103852186453817,1), (1313868719,69277680492421,0), 
  (1315909919,89877382865671,1), (1318275000,115074050231942,1), (1319125500,6130983499442,1), (1321523219,83471821703671,0), (1326780000,34519265921942,1), (1330708619,50060997006421,0), 
  (1332239519,2456031097921,1), (1351630919,72043718266921,1), (1353672119,92643420640171,1), (1353996000,79406721034442,0), (1355697000,113739558323192,1), (1357398000,21962910235067,0), 
  (1359949500,73462166168192,0), (1362501000,124961422101317,0), (1369305000,10073800502567,1), (1371022319,15521920059046,1), (1372553219,94026439527421,1), (1374594419,114626141900671,1), 
  (1377810000,55628501569442,0), (1379697419,40015912456921,0), (1387165500,118349621280692,0), (1397557919,31099080157546,1), (1400773500,14683863460067,0), (1402474500,49016700748817,1), 
  (1405722719,113497889650546,1), (1408428000,43072145882567,1), (1409278500,60238564526942,0), (1410315419,96792477301921,1), (1410979500,94571401815692,1), (1416949319,100686767326546,1), 
  (1420521419,73681503791296,0), (1421031719,15776686696171,1), (1423737000,99848710727567,1), (1425624419,125180759724421,0), (1426288500,25238481283817,1), (1430727419,50570530280671,0), 
  (1433092500,36460345061942,0), (1436340719,44164969118671,0), (1436494500,105126019639442,0), (1438195500,13349371551317,1), (1439046000,30515790195692,0), (1439896500,47682208840067,1), 
  (1441597500,82015046128817,1), (1443484919,116263927425046,0), (1445526119,10754144421421,1), (1448587919,41653697981296,0), (1451649719,72553251541171,0), (1454355000,87292355040692,0), 
  (1456242419,55847839192546,0), (1459304219,86747392752421,1), (1459458000,64181381530067,1), (1464407219,12137163308671,0), (1468489619,53336568055171,1), (1468813500,793015864442,1), 
  (1470514500,35125853153192,0), (1471365000,52292271797567,0), (1474613219,115135675174921,1), (1474767000,120957946375067,0), (1477318500,46347716931317,1), (1479019500,80680554220067,0), 
  (1479870000,97846972864442,0), (1482267719,3220331009296,0), (1487370719,54719586942421,0), (1495179000,28514052332567,0), (1502169419,14903201083171,0), (1505231219,45802754643046,0), 
  (1512375419,117901712949421,1), (1513039500,10680387733817,1), (1517292000,96512480955692,0), (1518142500,113678899600067,0), (1520694000,39068670156317,0), (1528194719,88385178276796,0), 
  (1530900000,118956208511942,1), (1531766819,61379914741546,1), (1535338919,34374651206296,1), (1540441919,85873907139421,1), (1541106000,72734261490692,1), (1548096419,100068048350671,1), 
  (1554730319,103962338375296,0), (1558302419,76957074840046,0), (1562368500,123566271469442,1), (1563219000,14623204736942,1), (1566467219,33246398956171,0), (1570023000,25845068515067,1), 
  (1571059919,16540986607546,1), (1578528000,71399769581942,1), (1581265919,119539498473796,1), (1581776219,61634681378671,0), (1584481500,65455214715692,0), (1584838019,92534234938546,0), 
  (1586368919,44929269030046,0), (1591471919,96428524963171,0), (1594023419,59123410241296,0), (1597085219,90022963801171,0), (1598940000,105065360916317,1), (1599790500,122231779560692,1), 
  (1600641000,13288712828192,1), (1602342000,47621550116942,1), (1607445000,24510576606317,1), (1607801519,9007173195421,1), (1612394219,118411246223671,0), (1615099500,52898859028817,1), 
  (1617651000,104398114961942,1), (1620202500,29787885518192,1), (1627703219,20690043269296,1), (1629234119,99194562737671,0), (1630408500,109675423873817,0), (1631259000,732357141317,1), 
  (1632960000,35065194430067,1), (1635357719,34884184480546,1), (1640614500,63453476852567,0), (1643012219,49078325691796,1), (1646584319,22073062156546,1), (1652197619,15667500994546,1), 
  (1653372000,68730785764442,1), (1655923500,120230041697567,0), (1661877000,114285486831317,1), (1662727500,5342420098817,1), (1662913919,60761195765671,1), (1665975719,91660749325546,1), 
  (1675161119,58249924628296,1), (1678036500,62118984943817,1), (1678887000,79285403588192,0), (1681438500,4675174144442,1), (1683990000,56174430077567,0), (1688939219,8133687582421,1), 
  (1696747500,61451738989442,1), (1698124619,100832348262046,0), (1699299000,112950994922567,0), (1701186419,5622416445046,1), (1701850500,38340765478817,0), (1714608000,43618074390692,1), 
  (1717005719,102215367149296,0), (1721088119,17305286518921,1), (1729252919,99704096011921,1), (1731804419,62398981290046,0), (1737571500,2673436281317,0), (1739272500,37006273570067,1), 
  (1742520719,107492676061171,0), (1745582519,12282744244171,0), (1747777500,82560974636942,0), (1757829719,9771473106796,0), (1757983500,36339027615692,1), (1759684500,70671864904442,1), 
  (1763086500,13228054105067,1), (1764973919,81870431413171,1), (1768189500,116226565971317,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (238206805711875, 143397108205058, [
  (1377119,25077705002704,0), (1528319,30554513715079,0), (1701000,147521901377558,0), (2284319,57938557276954,1), (2419200,159850449859808,1), (3267119,212641216763329,1), 
  (3288600,24328078625558,0), (3304919,154458717513454,1), (3418319,218118025475704,0), (3742200,57188930899808,0), (4968119,214703613349579,1), (5005919,156521114099704,1), 
  (5686319,62063350449454,0), (5913119,189381966373954,1), (6253319,142153084548829,1), (6706919,158583510685954,1), (6858119,164060319398329,0), (7878719,22373673922954,0), 
  (8958600,196881926341808,1), (9979200,151715441102933,0), (10206000,168145867240058,0), (10222319,226367611820704,0), (12133800,188701086549683,1), (12738600,73711019107433,0), 
  (13381200,159965027447933,1), (13494600,49076837660558,0), (13510919,166833097030954,0), (14191319,72375333380704,0), (15665519,185325919754329,0), (16896600,57326424005558,1), 
  (17236800,201075466067183,1), (17350200,90187276279808,1), (18538319,51178479577579,1), (18576119,231202786039579,1), (20277119,233265182625829,0), (20638800,209325052412183,0), 
  (20865600,225755478549308,0), (20995319,80624919725704,1), (21243600,94334984969933,0), (21999600,69700803523058,1), (22129319,2597582212579,0), (22339800,213449845584683,1), 
  (22453200,102561655797308,0), (22566600,229880271721808,1), (22642200,155954811863558,1), (23814000,201144212620058,0), (25569119,186746681847079,1), (25871519,197700299271829,0), 
  (26989200,192963372827933,0), (27043319,61490462508829,0), (27556200,114936035314808,0), (28593119,58076050382704,0), (29748600,114958950832433,0), (29937600,168352106898683,0), 
  (30520919,187457062893454,1), (31201319,92999299243204,0), (32221919,189519459479704,1), (32373119,194996268192079,0), (32675519,205949885616829,1), (33129119,222380311753954,1), 
  (33393719,53309622716704,0), (35094719,55372019302954,1), (35397119,66325636727704,1), (35548319,71802445440079,0), (36061200,135560001177308,1), (36077519,210074678789329,1), 
  (37098119,68388033313954,1), (37422000,234142558000058,1), (38140200,8264300770433,0), (39025919,197769045824704,0), (39139319,23221548075079,1), (39349800,16490971597808,1), 
  (39652200,197202743588558,1), (39933119,230629898098954,0), (40689119,19807135948954,0), (40824000,4185338633183,1), (41407319,105373678760704,0), (41634119,232692294685204,0), 
  (41974319,185463412860079,1), (42579119,207370647709579,1), (43243200,20638680287933,1), (43902119,76637619658954,0), (44452800,28865351115308,1), (45927000,16559718150683,1), 
  (47644319,33533531006329,0), (48648600,213724831796183,1), (49102200,8378878358558,0), (49912319,115685661691954,0), (50387400,180886895039558,1), (50932919,212205821928454,1), 
  (52407119,86949602590204,0), (52617600,143947080628058,1), (53071200,176807932902308,1), (53260200,230201088968558,0), (54259319,94488807888829,0), (55960319,96551204475079,1), 
  (55998119,38368705225204,0), (56359800,57738903322808,1), (56662200,243869601683,0), (56716319,123935248036954,1), (56964600,180955641592433,1), (57699119,40431101811454,0), 
  (57720600,156321460145558,0), (58287600,78294122632433,1), (59437919,222517804859704,1), (60253200,61886612012933,1), (61462800,70113282840308,1), (62067600,193330021109933,0), 
  (62613119,99323982107704,1), (62764319,104800790820079,0), (63995400,213885240419558,0), (64314119,101386378693954,1), (65221319,134247230968204,1), (65469600,201579607454933,1), 
  (65658600,16765957809308,1), (66241919,230767391204704,0), (66922319,136309627554454,0), (68758200,82510577875433,1), (68850119,27483834353329,0), (69114719,96619951027954,0), 
  (70815719,98682347614204,1), (71118119,109635965038954,1), (71269319,115112773751329,1), (71442000,78431615738183,1), (71782200,222180657799808,0), (72819119,111698361625204,0), 
  (73726319,144559213899454,0), (73861200,94884957392933,1), (74709119,61055067673954,0), (74730600,197569391870558,1), (75184200,230430244144808,1), (75373200,45616594499183,1), 
  (75427319,146621610485704,1), (75654119,35733420698329,1), (76431600,201694185043058,0), (77128319,148684007071954,0), (77603400,8676780087683,0), (77695319,228773741171329,0), 
  (78300119,12474170308954,0), (79623119,119947947970204,0), (79833600,209943771388058,1), (80400600,131916433874933,1), (81421200,86749948636058,1), (83365319,76843859317579,1), 
  (83878200,66240560361683,1), (84180600,8745526640558,1), (84936600,222318150905558,0), (85390200,16972197467933,1), (86200319,878918390704,0), (86805119,22786153240204,1), 
  (87771600,70388269051808,0), (88128119,130259930901454,1), (88678800,136109973600308,0), (91719119,81679033536454,1), (92080800,144359559945308,0), (92307600,160789986082433,1), 
  (92383200,86864526224183,0), (92437319,167245576348204,0), (93441600,4735311056183,0), (93571319,89218238835079,1), (93781800,148484353117808,1), (93895200,37596163330433,0), 
  (94084200,90989319396683,1), (95158919,27621327459079,1), (95612519,44051753596204,1), (95974200,148507268635433,1), (96276600,91012234914308,1), (97313519,46114150182454,1), 
  (98031719,131680692994204,0), (98431200,127997880361058,0), (98485319,148111119131329,0), (98544600,17109690573683,0), (99716400,62299091330183,1), (100035119,144696707005204,0), 
  (100888200,107488492086683,1), (101077200,160881648152933,1), (101190600,49993458365558,1), (101379600,103386614431808,1), (101962919,35870913804079,0), (103815119,43410119102704,0), 
  (104571119,70794162664579,0), (104835719,139930279339204,0), (106536719,141992675925454,1), (107503200,70594508710433,0), (107519519,58488529699954,1), (109447319,187869542210704,0), 
  (110430119,104365395985204,1), (110451600,45983242781183,0), (110467919,46182896735329,0), (111148319,189931938796954,0), (111396600,74742217400558,0), (112152600,50108035953683,0), 
  (112266000,177426651878183,1), (112849319,191994335383204,1), (113416319,33877263770704,1), (113869919,50307689907829,0), (114021119,55784498620204,0), (114685200,193879993532933,0), 
  (115344119,163258276281454,0), (115894800,202106664360308,0), (116121600,218537090497433,1), (117369000,189801031395683,0), (118427400,107671816227683,1), (119086319,120154187628829,0), 
  (119296800,210356250705308,0), (119599200,152861216984183,0), (119901600,95366183263058,1), (120090600,148759339329308,0), (120544200,181620191603558,1), (120657600,70732001816183,0), 
  (120673919,58557276252829,0), (121111200,103592854090433,1), (121354319,202306318314454,1), (121829400,115921402572683,0), (121921319,44189246701954,1), (123849119,173570259212704,0), 
  (124513200,111842440435433,0), (124702200,165235596501683,1), (125323319,48314039874454,0), (125739119,122926965261454,0), (128028600,9203836993058,0), (128158319,210555904659454,0), 
  (128406600,115990149125558,1), (129292319,132528567146329,0), (129616200,124216819952933,0), (130879919,70931655770329,1), (131333519,87362081907454,0), (131997600,177632891536808,0), 
  (132904800,5147790373433,0), (133509600,128364528643058,0), (134265600,103730347196183,1), (134719200,136591199470433,1), (136609200,194109148709183,1), (137683919,79181242115329,0), 
  (139536119,86720447413954,0), (139838519,97674064838704,0), (140292119,114104490975829,0), (142560119,196256621661454,0), (142884000,13466123271308,0), (143240519,101798858011204,1), 
  (144412319,203795826960079,1), (145168319,231179870521954,0), (146151119,147675724296454,1), (146512800,38146135753433,1), (146815200,218857907744183,1), (146869319,233242267108204,1), 
  (147096119,122354077320829,1), (147852119,149738120882704,0), (147873600,136728692576183,1), (147889919,91555621632829,0), (148041119,97032430345204,1), (148570319,235304663694454,1), 
  (149590919,93618018219079,0), (150762719,195614987167954,1), (151615800,50520515270933,0), (151842600,66950941408058,1), (152863200,21784456169183,0), (154148400,194292472850183,0), 
  (154807319,163464515940079,1), (155017800,58770101615933,1), (155320200,1275067894808,0), (155811600,235379995951808,1), (156378600,157352658438683,0), (157642319,87499575013204,0), 
  (158247119,109406809862704,1), (160423200,13649447412308,1), (161044319,91624368185704,1), (161422319,224419792822579,1), (163123319,226482189408829,1), (163825200,21899033757308,0), 
  (163879319,15659427258829,0), (164127600,202610805748058,0), (164862119,170362086745204,1), (165013319,175838895457579,1), (165526200,26023826929808,0), (166698000,71213227686308,1), 
  (167416200,83541776168558,1), (169230600,214985185265558,1), (169473719,218301349616704,0), (169927319,234731775753829,1), (170440200,223211856092933,1), (172330200,42522999619808,1), 
  (172384319,25971410190079,1), (172632600,223234771610558,1), (172821600,38421121964933,0), (175921200,104165742031058,1), (176013119,157414819287079,0), (178432319,6836952973204,1), 
  (180133319,8899349559454,0), (181024200,116540121548558,1), (181893600,219224556026183,1), (182347200,13878602588558,1), (182536200,67271758654808,0), (182590319,38345789707579,0), 
  (182817119,165664405632079,0), (182838600,9776724933683,0), (183573119,193048449193954,0), (183610919,134865949944079,1), (183708000,112461159411308,1), (184291319,40408186293829,0), 
  (184766400,30331944243308,1), (184858319,120497920393204,0), (185311919,136928346530329,1), (186127200,128914501066058,0), (186483719,718509767329,1), (186996600,231598935543683,1), 
  (187336800,137141171893433,0), (188811000,124835538928808,0), (188827319,204712447665079,0), (189869400,42706323760808,0), (190528319,206774844251329,0), (191041200,87895724517308,0), 
  (191986200,116654699136683,1), (193271400,50955910105808,0), (193968119,152717138173954,1), (194270519,163670755598704,1), (195501600,14016095694308,0), (196765319,134934696496954,1), 
  (197181119,209547621883954,1), (198844319,31585712008204,1), (199243800,166014724100933,0), (199546200,108519690379808,1), (200583119,213672415056454,0), (200604600,26390475211808,0), 
  (200944800,170139517273433,1), (201171600,186569943410558,1), (201247200,112644483552308,0), (202321919,157552312392829,0), (203439600,112667399069933,0), (204174119,165091517691454,0), 
  (204476519,176045135116204,1), (204951600,63399036176183,0), (205194719,23404872216079,1), (205594200,149653044516683,1), (205707600,38764854729308,0), (207198119,36420886227079,1), 
  (207387119,221922001401454,1), (208051200,129143656242308,0), (208105319,69281738501329,1), (209125919,165801898737829,0), (211642200,190786398653558,1), (211734119,200725147598329,1), 
  (215854319,52209677870704,0), (216610319,79593721432579,1), (217614600,67638406936808,0), (217744319,1566383919454,0), (218538119,208974733943329,1), (218559600,96397381556183,1), 
  (219294119,236358777505204,1), (219315600,71763200109308,1), (219331919,178176278255329,0), (220012319,83718514605079,0), (220487400,116952600865808,1), (220579319,163808248704454,0), 
  (221184119,185715483553954,0), (222204719,44028838078579,1), (222717600,80012786454308,0), (223057800,223761828515933,1), (223284600,1985448941183,1), (224548319,9815970264454,0), 
  (226459800,232011414860933,0), (226762200,174516381139808,0), (227064600,117021347418683,1), (227707200,203275355759183,0), (227820600,92387165971808,1), (227836919,188488261186579,0), 
  (228992400,137576566728308,1), (229084319,174120231635704,1), (230655600,178664089829933,0), (231676200,133497604591058,1), (231865200,186890760657308,1), (232902119,14651144483329,0), 
  (234964800,14428575011558,0), (235267200,195140347002308,1), (235321319,102280083881329,0), (236304119,18775937655829,1), (236455319,24252746368204,0), (236892600,34983794321183,1), 
  (236968200,199265140174808,1), (238042919,200862640704079,1), (238858200,18576283701683,1), (239160600,199288055692433,1), (241218119,77668817952079,1), (241428600,125385511351808,0), 
  (242600400,170574912108308,0), (243108119,27025524000829,1), (243772200,215764312864808,1), (243826319,112592066812579,0), (243961200,30950663219183,1), (244074600,158269279143683,1), 
  (244263600,211662435209933,1), (244846919,209112227049079,0), (245527319,114654463398829,1), (246547919,211174623635329,1), (247001519,227605049772454,0), (247455119,5828670197704,0), 
  (247719719,74964786872329,1), (249874319,93457609595704,1), (250047000,35121287426933,0), (251424119,90043197469579,1), (251575319,95520006181954,1), (252466200,51574629081683,1), 
  (253314119,39399903518329,1), (253335600,154259063559308,1), (253675800,59801299909058,1), (253789200,187119915833558,1), (253978200,2306266187933,1), (254259119,14078256542704,0), 
  (255036600,158383856731808,1), (255150000,47495666944433,1), (255204119,226963415278954,0), (255733319,127028842916329,0), (256753919,223549003152829,1), (258778800,72175679426558,0), 
  (260026200,43439620324808,0), (261311400,215947637005808,1), (261970319,55188695161954,1), (262180800,80425265771558,1), (263428200,51689206669808,0), (263541600,179007822594308,1), 
  (263995200,211868674868558,0), (264238319,137340825847579,1), (264713400,224197223350808,1), (264805319,217430559946954,1), (265410119,1130989084579,0), (266376600,27077940740558,1), 
  (266943600,187257408939308,1), (267397200,220118261213558,1), (268207319,221555353119454,0), (268623119,57961472794579,0), (270286319,118206368630704,0), (270912600,117479657771183,1), 
  (270988200,43554197912933,1), (271290600,224265969903683,0), (272025119,62086265967079,0), (272386800,105174024806558,0), (272500200,232492640731058,0), (273763919,5966163303454,1), 
  (274579200,105196940324183,1), (274881600,47701906603058,1), (275616119,13505368602079,0), (275788800,113423611151558,1), (276636719,110025528838579,0), (276939119,120979146263329,0), 
  (277090319,126455954975704,0), (277149600,212006167974308,0), (278321400,18988763018933,1), (279984600,60076286120558,1), (282420119,21754954947079,1), (285141719,120337511769829,1), 
  (285444119,131291129194579,1), (287469000,125866737221933,0), (288052319,166214378055079,0), (289035119,82710231829579,1), (289056600,2672914469933,1), (289186319,88187040541954,1), 
  (289396800,146421956531558,0), (289510200,35533766744183,1), (290736119,84772628415829,0), (290757600,6797707642433,1), (291454319,170339171227579,0), (292021319,12222099615079,1), 
  (292626119,34129334464579,1), (293290200,150569665221683,0), (293949119,141603112125829,1), (294159600,15047293987433,0), (294499800,158796336049058,0), (294726600,175226762186183,1), 
  (295747200,130060276947308,1), (298695600,105449011018058,0), (299149200,138309863292308,0), (299262600,27421673504933,1), (299716200,60282525779183,0), (300526319,22534082546329,1), 
  (301433519,55394934820579,1), (302454119,151915095057079,0), (303928319,26658875718829,0), (304344119,101271801105829,1), (306045119,103334197692079,0), (306633600,204100314393683,0), 
  (306709200,130174854535433,0), (306763319,188900740503829,1), (307746119,105396594278329,1), (307767600,48045639367433,1), (308221200,80906491641683,1), (308334600,208225107566183,1), 
  (308410200,134299647707933,0), (309484919,49276491614704,0), (309582000,179489048464433,0), (309938519,65706917751829,0), (310300200,191817596946683,0), (310602600,134322563225558,1), 
  (311639519,67769314338079,1), (312357719,153335857149829,0), (312660119,164289474574579,1), (312870600,60420018884933,1), (313324200,93280871159183,0), (314361119,166351871160829,0), 
  (314550119,113646180623329,0), (315268319,199212723435079,0), (315403200,204191976464183,0), (315516600,93303786676808,1), (316288919,57526077959704,1), (317989919,59588474545954,1), 
  (318141119,65065283258329,1), (320014800,220668233636558,0), (321829200,113904837021683,0), (321845519,80143693855579,1), (322866119,176663854092079,0), (324777600,89293571092433,1), 
  (324793919,67838060890954,0), (325231200,122154423366683,1), (325474319,211587102952579,1), (325701119,100698913165204,0), (325722600,118052545711808,0), (326478600,93418364264933,1), 
  (326592000,220736980189433,0), (326646119,75377266189579,0), (327402119,102761309751454,0), (327650400,138607765021433,0), (328195919,71962854063454,1), (330220800,7210186959683,1), 
  (330447600,23640613096808,0), (331468200,216680933569808,0), (331711319,139746955198204,1), (333622800,15459773304683,0), (333925200,196171545295433,0), (334227600,138676511574308,0), 
  (334870200,224930519914808,0), (334983600,114042330127433,1), (335680319,223961482470079,1), (336155400,159231730883933,0), (336852119,87751645707079,0), (337154519,98705263131829,0), 
  (337818600,200319253985558,0), (338725800,27834152822183,0), (339649319,69969204030079,0), (340027319,202764628666954,0), (340065119,144582129417079,1), (341728319,204827025253204,0), 
  (341766119,146644526003329,1), (342127800,36083739167183,1), (342484319,232211068815079,0), (343467119,148706922589579,0), (344055600,56638958476808,0), (345303000,27902899375058,1), 
  (346021200,40231447857308,1), (347058119,100126025224579,1), (347230800,48458118684683,0), (347835600,171674856954308,0), (348078719,196646185461079,1), (348532319,213076611598204,0), 
  (348591600,147040675507433,0), (349763400,192230076263933,0), (350082119,209662199472079,1), (350271119,156956508934579,1), (350989319,4316246034454,1), (351124200,52605827374808,0), 
  (351426600,233317599365558,0), (352009919,100836406270954,0), (352690319,6378642620704,0), (353710919,102898802857204,1), (354526200,60855413719808,1), (354618119,135759655131454,1), 
  (354882719,204895771806079,0), (356583719,206958168392329,0), (358738319,225450991115704,0), (358911000,60901244755058,0), (359494319,14628228965704,0), (360498600,175914227714933,1), 
  (360952200,208775079989183,1), (361443600,204673202334308,0), (362367119,118687594500829,1), (363371400,225228421643933,1), (363463319,98842756237579,1), (363916919,115273182374704,1), 
  (364068119,120749991087079,1), (365088719,217270151323579,1), (365391119,228223768748329,1), (365601600,188288607232433,1), (365941800,93830843582183,1), (366168600,110261269719308,0), 
  (367189200,65094784480433,1), (368474400,237602801161433,0), (369133319,185119680095704,1), (369343800,102080429927183,0), (371158200,233523839024183,1), (371876400,7645581794558,0), 
  (371968319,109154739168829,1), (374106600,208912573094933,1), (375748319,7868151266329,1), (377449319,9930547852579,1), (377848800,122704395789683,0), (378075600,139134821926808,1), 
  (378151200,65209362068558,1), (378453600,7714328347433,0), (379188119,192017250900829,1), (379339319,197494059613204,0), (379776600,143259615099308,1), (379852200,69334155241058,0), 
  (381380519,152327574374329,1), (382779119,143436353535829,0), (383081519,154389970960579,1), (383556600,20088707864933,0), (383799719,1749708060454,1), (384102119,12703325485204,0), 
  (385803119,14765722071454,1), (386656200,85833327931058,1), (386710319,47626574345704,1), (386845200,139226483997308,0), (387730919,144146734582204,0), (388411319,49688970931954,0), 
  (389885519,162639557305579,1), (390247200,147476070342308,1), (392758319,28492117128829,1), (392931000,143397108205058,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (2143861251406875, 1273888000819781, [
  (356519,482010809284678,1), (18370800,789431042709656,1), (25174800,1007013882559031,1), (28933319,2010865398671803,0), (39803400,2010782301086906,0), (43902119,463655479667053,1), 
  (44906400,566073492418781,0), (46283519,1484335550202178,1), (47304119,696706293913303,1), (48988800,696623196328406,0), (59211119,1512384143775178,0), (79606800,603815349947156,1), 
  (90849719,678350964295678,1), (91854000,995464461676031,1), (93231119,1699031034830803,1), (93895200,2132669939334281,1), (105121800,1955716312234031,0), (107519519,1391527703820928,0), 
  (108540119,603898447532053,1), (117028800,728590343415281,1), (132337800,682186420224656,1), (134055119,207918302972053,1), (135739800,1862908465852781,0), (136096319,776521041801178,1), 
  (139141800,899769260074031,0), (141863400,986802396013781,0), (143580719,2916082298803,0), (149023919,804569635374178,0), (154467119,1606223188449553,0), (155471400,1421968075712531,1), 
  (157512600,415312301963906,1), (184064519,203587270140928,0), (185749200,1854246400190531,0), (186089400,1329160229331281,1), (197332319,683713195419928,1), (210259919,711761788992928,0), 
  (214326000,624233076151031,0), (215703119,1513415342068303,1), (216367200,1761438553809281,1), (216707400,1236352382950031,0), (218408400,754782780060656,0), (226929719,1424938528518178,0), 
  (228614400,9226414131281,1), (228630719,1541463935641303,0), (230995800,621345720930281,0), (242238719,329805941219428,0), (244944000,531425229769781,1), (254129400,1361127376418156,1), 
  (254809800,310955034699656,0), (258211800,1491677080327781,0), (259232400,2060279819156906,1), (261613800,528537874549031,0), (266052719,1961161640943178,1), (266733119,721455052948303,1), 
  (273877319,1639634013146803,1), (287145119,2119759938425803,0), (289850400,1967471972775656,1), (292248119,325474908388303,1), (304155119,1141152758250178,1), (321489000,299405613816656,0), 
  (321845519,1066700241486553,0), (325911600,2048730398273906,1), (339859800,1958809907113406,1), (349401719,1239322835755678,1), (350422319,451693579466803,0), (356529600,1955922551892656,1), 
  (366395400,1735452356822531,0), (367772519,2069024982404053,0), (368793119,1281395726115178,0), (370477800,1866002060732156,0), (380700119,2097073575977053,1), (388524719,1775545948180678,0), 
  (393967919,433338249849178,1), (394308119,885415581555178,1), (397013400,1642644510441281,1), (399394800,110902565833406,1), (401095800,1773194214350906,1), (413343000,20982074672906,1), 
  (415384200,1158187552331156,1), (430029119,1188587879733928,0), (431049719,400958623445053,0), (431713800,1680386367969656,1), (438517800,1897969207819031,0), (446002200,1065379705949906,0), 
  (446358719,1449687287553178,1), (453146400,757876374940031,0), (453826800,1851565284628406,1), (455544119,792607735173928,0), (457585319,1361210474003053,1), (460630800,2069148124477781,0), 
  (463352400,12320009010656,1), (465069719,587605514500678,0), (465750119,1491760177912678,1), (472894319,266077886704303,0), (475956119,47051369244553,0), (488867400,1364220971297531,1), 
  (490244519,1883409289641553,1), (503172119,1911457883214553,1), (505553519,788276702342803,0), (507578400,354677842328156,0), (507594719,1356879441171928,0), (515062800,1665949591865906,1), 
  (518821319,1268402627621803,0), (535815000,1793611940554781,0), (537856200,786956166806156,1), (538196400,261869995946906,0), (538876800,1355558905635281,0), (539897400,1924161644464406,1), 
  (552484800,1790724585334031,1), (552501119,1002972186971428,1), (572913119,257415821042053,1), (575618400,386644989415031,0), (579700800,517194693324656,0), (587541719,401989821738178,0), 
  (588222119,1306144485150178,1), (625644119,1725842190452053,0), (647400600,1074248011270781,0), (649458119,1213336638768928,0), (668152800,1201910359959656,0), (675637200,369320858090531,1), 
  (675977400,1988095938638156,1), (682781400,61817527080656,1), (686880119,1633034344070803,0), (687884400,760969969819406,1), (690282119,1866085158317053,0), (706255200,276513011709281,0), 
  (710013719,216374128975678,1), (715456919,1018027682051053,1), (718502400,668162123438156,1), (722584800,798711827347781,0), (730765919,2066756346159178,1), (736873200,183705165328031,0), 
  (737213400,1802480245875656,1), (744017400,2020063085725031,0), (748099800,6751538227781,1), (749136719,752597241400678,1), (750497519,417045316817803,0), (752538719,985648055646928,1), 
  (753202800,705903980966531,1), (754223400,1274506719795656,0), (755940719,1218698869893178,0), (767491200,90897318946781,1), (767847719,2034376719755053,0), (774635400,1927255239343781,1), 
  (775315800,877082897625281,0), (777033119,1377297167375803,1), (779074319,1945899906204928,0), (786558719,1172294946702553,0), (787239119,2076449610114553,1), (808671719,543263987896303,1), 
  (810356400,389738584294406,0), (811733519,324237470436553,0), (827042519,1372966134544678,0), (828727200,2049142877591156,1), (829083719,1941568873373803,1), (832485719,30758436213178,0), 
  (836551800,691467204862781,1), (853237919,1881140653396678,0), (860365800,381076518632156,0), (861386400,949679257461281,1), (871608719,566981548638178,0), (890983800,288268672250906,0), 
  (894402119,842105253243928,1), (897787800,505851512100281,1), (902210400,111315045150656,0), (909030719,986679253940053,1), (916855319,665151626143678,1), (930123119,1145277551422678,0), 
  (931143719,357648295133803,0), (935226119,1494853772792053,1), (935890200,1724315415256781,1), (946452719,1406376959241928,1), (947133119,166670371247053,0), (964823519,92217854483428,0), 
  (968889600,99765624267656,1), (978091319,572343779762428,0), (993400319,1621072443870553,1), (997126200,1538699722494281,0), (997466400,1013613551635031,1), (1004270400,1231196391484406,0), 
  (1008369119,73862524865803,1), (1009373400,1930348834223156,1), (1011771119,306913339112053,1), (1013455800,2060898538132781,1), (1030125600,2058011182912031,1), (1031502719,801063561177553,1), 
  (1036945919,1602717114252928,0), (1037286119,2054794445958928,0), (1052254919,507584526954178,0), (1057698119,1309238080029553,1), (1065506400,1045580698721906,1), (1069588800,1176130402631531,0), 
  (1069605119,2124915929891428,0), (1073007119,214105492730803,1), (1074027719,1570337487848803,0), (1074691800,1875282845370281,1), (1075712400,300024332792531,1), (1081495800,2092865685219656,0), 
  (1096124400,952772852340656,0), (1096804800,2046461762029031,0), (1103608800,120183350471531,0), (1106330400,207216486411281,0), (1108728119,517277790909553,1), (1113490919,414776680572928,0), 
  (1115872319,1435456751108053,1), (1118934119,1216430233648303,0), (1121979600,1779587643768281,0), (1130160719,1127953420098178,0), (1131845400,1559117448698156,0), (1133222519,908926902638428,1), 
  (1134226800,27375504090281,0), (1146150119,936975496211428,0), (1148531519,1957655566746553,1), (1150216200,1074660490588031,0), (1153974719,615447868415053,1), (1158040800,1860846069266531,1), 
  (1161799319,293920240618678,0), (1180170119,1123622387267053,1), (1193081400,1373501755935656,1), (1193097719,1151670980840053,1), (1206705719,2083874237825053,1), (1219276800,1675230376504031,0), 
  (1222678800,712091170725281,1), (1223699400,1280693909554406,0), (1254317400,1187886063173156,0), (1254333719,1058863134458803,1), (1280512800,1489614683741531,0), (1290378600,1269144488671406,0), 
  (1299580319,1157033211964303,1), (1304326800,1179223997510906,1), (1318615200,564217335491156,0), (1318955400,39131164631906,1), (1329858119,658551957067678,1), (1330862400,955866447220031,0), 
  (1333260119,891602771313928,1), (1349233200,471409489109906,0), (1351614600,1083528795908906,0), (1358775119,495622626753928,0), (1361480400,863058600838781,0), (1365562800,993608304748406,0), 
  (1373743919,1092273959156053,1), (1379187119,1893927512231428,0), (1379851200,378601642728656,0), (1380191400,1997376723276281,0), (1386995400,71098311718781,0), (1391077800,201648015628406,0), 
  (1392114719,1921976105804428,1), (1393475519,1586424181221553,1), (1394496119,798794924932678,1), (1395516719,11165668643803,1), (1397201400,1469403197196281,0), (1422716400,677442908076281,0), 
  (1427819400,1376595350815031,0), (1437361319,2020146183309928,1), (1469664000,1106833877333531,1), (1471705200,100178103584906,0), (1472045400,1718953184132531,0), (1483288319,878609672820553,1), 
  (1496215919,906658266393553,1), (1498597319,1927338336928678,0), (1501659119,1708311819468928,0), (1503343800,575972996032781,1), (1504364400,1144575734861906,0), (1514570400,399019368932531,1), 
  (1516951800,1011138675731531,1), (1516968119,613179232170178,1), (1528194719,524702418620053,0), (1537380119,2011484117647678,0), (1540085400,1750920331219406,1), (1540765800,700747989500906,1), 
  (1545188400,306211522551281,0), (1547569800,918330829350281,1), (1559833319,1834530490547428,1), (1573101119,170795164419553,0), (1575806400,213403676170031,1), (1575822719,1643552566660678,1), 
  (1607445000,689198568617906,1), (1609486200,1826404046276156,0), (1613925119,823543683967678,0), (1621069319,1741722644166178,1), (1632619800,422324450357156,0), (1635357719,1434219313156303,1), 
  (1636378319,646590056867428,0), (1640104200,1733596199894906,1), (1640444400,1208510029035656,0), (1642485600,201854255287031,1), (1647248400,1426092868885031,1), (1651347119,1243241389269553,1), 
  (1654749119,1476292203515803,0), (1673103600,109046408905781,1), (1674480719,1970442425581303,1), (1679923919,628234727249803,0), (1680264119,1080312058955803,0), (1685350800,500695520634656,0), 
  (1695232919,1676963391357928,0), (1698294719,1457936873898178,0), (1699299000,410775029474156,0), (1700676119,334755693026428,0), (1701680400,1022894336273156,1), (1712566800,1371026880032156,0), 
  (1712583119,1150433542888303,0), (1714964519,27252362016553,0), (1717005719,595855100845678,1), (1717669800,2070179322770906,1), (1720407719,828905915091928,1), (1724473800,143900911213406,0), 
  (1732314719,1644583764953803,1), (1739782800,97496988022781,0), (1741500119,987504212574553,1), (1743184800,1278219033650906,1), (1743541319,1556106951403678,1), (1744205400,1846821772480031,1), 
  (1749308400,402112963811906,1), (1759530719,1365129027516928,1), (1761912119,241947846645178,1), (1762916400,837278643510656,0), (1764957600,1974484121168906,1), (1773138719,153471033095053,1), 
  (1774823400,1754013926098781,0), (1777204800,222271981490906,1), (1789128119,2106354360615178,0), (1791153000,132351490330406,0), (1793194200,1269556967988656,1), (1793534400,744470797129406,0), 
  (1793550719,1551775918572553,1), (1801018800,2055742546667156,0), (1820086319,368166517723678,0), (1823148119,149140000263928,1), (1823812200,1176749121607406,0), (1834374719,60663186713803,1), 
  (1836059400,1568398233336281,1), (1838457119,1197868664372053,0), (1852389000,2090597048974781,1), (1855450800,1652544014055281,0), (1858188719,1692018886437553,1), (1862254800,1870126853904656,1), 
  (1865656800,906987648125906,0), (1866677400,1475590386955031,1), (1873497719,596886299138803,1), (1894590119,755484596621428,0), (1895610719,2111716591739428,0), (1899693119,1105060817990803,1), 
  (1900357200,944729505654281,0), (1910919719,1016584004440678,0), (1911600119,1920738667852678,0), (1923490800,1684511161142156,0), (1933356600,1464040966072031,0), (1935414119,1408233116169553,0), 
  (1957867319,1231279489069303,1), (1961593200,759113812891781,1), (1973840400,1150762924620656,0), (1988145119,732798234172678,0), (1994592600,1278425273309531,0), (2001753119,1665001491157678,0), 
  (2016721919,117791572152928,0), (2019783719,2042626306100053,0), (2020788000,1580153893877906,1), (2022165119,919445125228303,0), (2023169400,48411949270031,1), (2034072119,1735122975090178,0), 
  (2035092719,947493718801303,0), (2040179400,1664299674596906,1), (2041896719,1413595347293803,0), (2045962800,1313279775617156,1), (2053803719,85411945748803,1), (2060591400,173186942738156,0), 
  (2062989119,1572193644776428,0), (2065030319,2140796383605553,1), (2065694400,872339385476906,0), (2068075800,1484458692275906,1), (2070797400,1571491828215656,0), (2072514719,1367191424103178,1), 
  (2073195119,127484836108303,1), (2077957919,24983725771678,1), (2080339319,1045663796306803,1), (2081019719,1949818459718803,1), (2083401119,826637278847053,1), (2086446600,1000001734165781,1), 
  (2098693800,1391650845894656,1), (2110617119,547182541410178,0), (2114683200,295074580985531,1), (2115023400,1913849661533156,0), (2118441719,225654913613803,0), (2122507800,1081260159664031,1), 
  (2144637119,733829432465803,1), (2146321800,770869473433406,1), (2157548400,593915846333156,1), (2157564719,761878026038803,1), (2159946119,1782558096573928,0), (2173878000,1116114661971656,1), 
  (2176939800,678061627052156,1), (2179677719,132847067232553,0), (2180358119,1037001730644553,0), (2187145800,2076366512529656,0), (2194986719,1181575731340678,0), (2218784400,408300153570656,1), 
  (2218800719,669070179657553,0), (2221182119,1689750250192678,1), (2221846200,2114108370058031,0), (2244979800,710028774139031,0), (2254845600,489558579068906,1), (2256903119,1992922548371428,0), 
  (2275597800,617220927757781,0), (2279356319,1815968921271178,1), (2283082200,1928492677295531,1), (2290226400,1620989346285656,1), (2296706519,1289439072801553,0), (2297727119,501809816512678,1), 
  (2316081600,303942886306406,0), (2317458719,995960038578178,0), (2323242119,105829671952678,1), (2338210919,702481004354803,0), (2341272719,483454486895053,0), (2343654119,1504134557430178,1), 
  (2344658400,1217790813673781,1), (2355544800,1565923357432781,0), (2356581719,1532183151003178,0), (2361668400,689817287593781,0), (2363385719,1998284779495678,1), (2367451800,338797388614031,1), 
  (2374936200,1650069138151781,0), (2375292719,670101377950678,1), (2382080400,1342565807141906,1), (2386162800,1473115511051531,0), (2386519319,581624564400553,0), (2389564800,509976305272781,1), 
  (2394003719,1951880856305053,0), (2394684119,712174268310178,0), (2401828319,1630353228508678,0), (2402508719,390646640513803,1), (2404890119,1411326711048928,1), (2405894400,1032175120911281,0), 
  (2407935600,25519347162656,0), (2416116719,1322849897498803,0), (2419178519,1103823380039053,0), (2432106119,1131871973612053,0), (2439930719,810344345815678,1), (2443996800,106777772660906,1), 
  (2460682919,516865311592303,1), (2463064319,1537545382127428,1), (2464749000,234440121349781,1), (2466790200,1371645599008031,1), (2467130400,846559428148781,1), (2467810800,1940248337837156,0), 
  (2477352719,1230042051117553,1), (2479037400,1763294710736906,1), (2492661719,134909463818803,1), (2498428800,1847440491455906,1), (2509655400,1670486864355656,1), (2517156119,526558575547678,1), 
  (2538588719,1137234204736303,0), (2540273400,1577679017974406,0), (2540289719,1253759611859428,0), (2543335200,1139625983054906,1), (2553897719,42101617437553,0), (2576334600,1658937443472656,0), 
  (2578392119,433750729166428,1), (2590282800,1569016952312156,1), (2599824719,1044426358355053,1), (2606952600,1566129597091406,1), (2615814119,853448434468303,0), (2616818400,1345659402021281,1), 
  (2619216119,1086499248714553,1), (2620900800,1476209105930906,0), (2631123119,1902177098576428,0), (2635189200,861202443911156,1), (2638947719,1580649470780053,0), (2644390919,238441772448553,0), 
  (2644731119,690519104154553,0), (2647436400,1252851555640031,1), (2649817800,1864970862439031,0), (2651518800,1383401259549656,1), (2665143119,2088823989632053,1), (2666147400,243308426670656,1), 
  (2677033800,591440970429656,1), (2677050119,760640588087053,1), (2683157400,1859196151997531,1), (2684874719,439112960290678,1), (2696781719,1254790810152553,0), (2703569400,368083420138781,0), 
  (2704249800,1461772329827156,0), (2705967119,597711257773303,0), (2708008319,1166313996602428,1), (2708672400,1067235862877531,1), (2711053800,1679355169676531,1), (2713775400,1766388305616281,1), 
  (2720935919,1194362590175428,1), (2723317319,71181409303678,1), (2726379119,1996016143250803,1), (2755620000,1496626832134781,0), (2757661200,489971058386156,1), (2758001400,2108746138933781,1), 
  (2765485800,1276156637064656,1), (2784553319,2122234814329303,1), (2787615119,1903208296869553,1), (2788619400,2015938292552531,1), (2789299800,965765950834031,0), (2790320400,1534368689663156,0), 
  (2800542719,1931256890442553,0), (2802924119,808075709570803,1), (2814150719,719598896020678,1), (2816856000,1311011139372281,0), (2826721800,1090540944302156,0), (2837964719,207093344337553,0), 
  (2845789319,2029426967948053,0), (2859057119,365691641820178,1), (2864824200,165143596051781,0), (2887957800,904925251539656,0), (2899881119,1018440161368303,0), (2922334319,841486534268053,1), 
  (2926060200,2123389154696156,1), (2926400400,1598302983836906,1), (2928441600,591647210088281,0), (2938307400,371177015018156,0), (2940705119,1671188680916428,0), (2952612119,343005279371428,0), 
  (2956678200,2030581308314906,0), (2966220119,1275208536356428,0), (2968925400,278369168636906,0), (2971306800,890488475435906,1), (2981188919,1871859868758553,0), (2984250719,1652833351298803,0), 
  (2986632119,529652170427053,1), (2998522800,1760819834833406,0), (3001941119,1578380834535178,1), (3002961719,790751578246303,0), (3004646400,884713764994406,1), (3006363719,1023802392492553,0), 
  (3018270719,1839480242354428,0), (3029497319,1751003428804303,1), (3036981719,977398469301928,1), (3037662119,1881553132713928,1), (3045486719,1560025504917553,0), (3048872400,1227071598311906,1), 
  (3063160800,612064936292156,1), (3079150200,1659349922789906,0), (3082908719,1979723210219428,0), (3103660919,1686244175996053,0), (3109104119,344036477664553,1), (3110108400,1041455905549406,0), 
  (3122015400,1958191188137531,1), (3122031719,372085071237553,1), (3124396800,426449243529656,0), (3135639719,1304288328222553,1), (3141406800,2042336968856531,0), (3144144719,1886915363838178,0), 
  (3151612800,1296780602927156,1), (3155014800,333641397148406,0), (3159453719,791782776539428,0), (3160134119,1695937439951428,0), (3180546119,950381074022053,0), (3181566719,162751817733178,0), 
  (3183251400,1772575495375031,0), (3183267719,279277224856303,0), (3185649119,1299957295391428,0), (3186313200,1334522460455531,0), (3196875719,1211480481841303,1), (3197556119,2115635145253303,0), 
  (3214890000,104509136416031,0), (3215246519,2041182628489678,1), (3221370119,1603129593570178,0), (3233260800,1763913429712781,0), (3242802719,69943971351928,1), (3247889400,623820596833781,1), 
  (3249930600,1761026074492031,0), (3254693400,841403436683156,1), (3259796400,1540555879421906,1), (3261173519,899646118000303,1), (3274101119,927694711573303,0), (3292795800,2059867339839656,0), 
  (3305059319,1333368120088678,1), (3306744000,1969946848679156,0), (3315929400,655787743920656,0), (3320028119,1930019452490803,0), (3321048719,1142390196201928,1), (3324450719,1375441010448178,1), 
  (3326135400,2054092629398156,0), (3327852719,1608491824694428,1), (3331918800,1703072730418406,1), (3339759719,280308423149428,0), (3346547400,562979897539406,1), (3348945119,1767090122177053,1), 
  (3350986319,191831609599303,1), (3351650400,1262132340278156,0), (3354031800,1874251647077156,0), (3363913919,219880203172303,0), (3366295319,1240560273707428,0), (3370361400,252589211308781,0), 
  (3380583719,933056942697553,1), (3382268400,1169324493896906,1), (3384649800,1781443800695906,0), (3396573119,742079018810803,0), (3398598000,1691523309535406,1), (3398954519,1762759089345928,0), 
  (3400639200,684867535786781,1), (3408463800,1471053114465281,0), (3429216000,1598715463154156,1), (3432277800,1160662428234656,1), (3433298400,1729265167063781,0), (3441819719,840249096316303,0), 
  (3443504400,983708801134406,1), (3443520719,956774503439428,0), (3445885800,1595828107933406,1), (3457128719,1888977760424428,1), (3465633719,327743544633178,1), (3469019400,191748512014406,1), 
  (3473101800,322298215924031,1), (3474122400,890900954753156,0), (3476503800,1503020261552156,1), (3480942719,1376472208741303,1), (3503055719,747441249935053,1), (3504740400,798093108371906,0), 
  (3507802200,360040073452406,1), (3518364719,1796169914043178,1), (3530935800,1099821728940281,0), (3536379000,1273888000819781,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (2143861251406875, 1, [
  (356519,1941186383924288,0), (2397719,1077454693602788,0), (19747919,167319080090663,1), (26211719,1719891230219663,1), (33015719,984646847221538,0), (55468919,59043259312538,1), 
  (57510119,1339172820397913,1), (68736719,876371026443413,0), (89488919,670543847135663,0), (92210519,1662762844780538,1), (94251719,799031154459038,1), (113983319,1025069820312038,1), 
  (120106919,577736000754413,0), (133714919,1251108486165038,1), (148683719,1348659844694663,1), (172837919,1847141099591288,1), (179982119,967941434872913,1), (184064519,1384339305636788,1), 
  (186105719,520607615315288,1), (196311719,489671666521538,0), (209919719,1163044151932163,0), (214682519,1291531459255538,0), (216723719,427799768934038,1), (225568919,972684947021288,1), 
  (247341719,334991922552788,1), (271836119,689517895729163,0), (302454119,596710049347913,0), (313680719,133908255393413,0), (317422919,694261407877538,1), (321845519,966703996921163,0), 
  (332731919,647857484686913,1), (346339919,1321229970097538,1), (347700719,745408843216538,0), (376957919,1228422123716288,0), (390225719,2045749890847163,1), (393967919,462241791924413,1), 
  (413699519,688280457777413,0), (415740719,1968410018862788,1), (446358719,1875602172481538,1), (455203919,276626099161913,1), (470172719,374177457691538,0), (494326919,872658712588163,1), 
  (501471119,2137320299276663,1), (502831919,1561499172395663,1), (507594719,1689986479719038,1), (516439919,91010406399413,0), (532089119,2044512452895413,1), (533449919,1468691326014413,1), 
  (536171519,317049072252413,0), (538212719,1597178633337788,0), (557944319,1823217299190788,0), (566789519,224241225871163,0), (604551719,1396094966178413,1), (623943119,1766088913751663,0), 
  (638911919,1863640272281288,1), (643334519,2136082861324913,0), (645375719,1272351171003413,0), (662725919,362215557491288,0), (667828919,346747583094413,1), (671230919,1051056017298788,0), 
  (693343919,269407711110038,0), (698446919,253939736713163,0), (711714719,1071267503844038,0), (715456919,1631620656328163,1), (726343319,1312774144093913,1), (735188519,1857659322181163,0), 
  (737229719,993927631859663,1), (747435719,962991683065913,1), (756961319,1219966297712663,1), (761724119,1348453605036038,0), (763084919,772632478155038,0), (790300919,2119377448976288,1), 
  (791661719,1543556322095288,0), (792342119,1255645758654788,1), (808671719,777375990303413,0), (815815919,2042037576991913,0), (820918919,2026569602595038,1), (822279719,1450748475714038,1), 
  (822960119,1162837912273538,0), (829083719,715504092715913,1), (837928919,1260389270803163,1), (839289719,684568143922163,1), (851536919,1933761756213788,0), (852897719,1357940629332788,0), 
  (853578119,1070030065892288,0), (857660519,1486427936656163,1), (868546919,1167581424421913,1), (890319719,529888399953413,1), (914814119,884414373129788,0), (926040719,421612579175288,1), 
  (956658719,328804732794038,0), (960400919,889157885278163,1), (961761719,313336758397163,0), (989317919,1516126447498163,0), (1021977119,559586910795413,0), (1036945919,657138269325038,0), 
  (1047832319,338291757090788,0), (1053955919,2034819188940038,0), (1068924719,2132370547469663,1), (1083213119,373971218032913,0), (1084573919,1942011342558788,0), (1137304919,1067555189988788,1), 
  (1143768719,476266088710913,1), (1150572719,1884882957119663,1), (1174386719,383458242329663,0), (1181190719,1792075110738413,1), (1211808719,1699267264357163,0), (1236303119,2053793237533538,1), 
  (1247529719,1590991443579038,1), (1278147719,1498183597197788,0), (1283250719,1482715622800913,1), (1288353719,1467247648404038,0), (1297198919,2012132826491288,1), (1305703919,557112034891913,0), 
  (1312167719,2109684185020913,0), (1318971719,1374439802022788,0), (1341424919,448836214113788,0), (1354692719,1266163981244663,1), (1358434919,1826517133728788,0), (1369321319,1507670621494538,1), 
  (1373403719,1924068492258413,1), (1375444919,1060336801936913,1), (1380207719,1188824109260288,1), (1404702119,1543350082436663,1), (1419670919,1640901440966288,1), (1430557319,1322054928732038,0), 
  (1433278919,170412674970038,0), (1435320119,1450542236055413,1), (1465938119,1357734389674163,1), (1480906919,1455285748203788,0), (1482267719,879464621322788,1), (1522411319,1043631389588288,0), 
  (1557792119,1079310850530413,0), (1599636719,523701210194663,1), (1604739719,508233235797788,0), (1609842719,492765261400913,1), (1627192919,1726490899295663,0), (1632295919,1711022924898788,0), 
  (1633656719,1135201798017788,1), (1635697919,271470107696288,0), (1640460719,399957415019663,1), (1690810319,533188234491413,0), (1695573119,661675541814788,0), (1696933919,85854414933788,1), 
  (1711902719,183405773463413,1), (1726191119,568867695433538,0), (1752046319,347572541728913,0), (1754767919,1339791539373788,0), (1773138719,2141651332107788,0), (1780282919,1262451667389413,1), 
  (1785385919,1246983692992538,1), (1791509519,799649873434913,1), (1793550719,2079779434520288,0), (1803756719,2048843485726538,1), (1816003919,1154175846611288,0), (1854786719,1894163741757788,0), 
  (1879281119,104828463527288,0), (1890507719,1785887920979663,0), (1909899119,12020617146038,0), (1921125719,1693080074598413,1), (1924867919,109571975675663,0), (1929290519,382014564719288,0), 
  (1931331719,1662144125804663,1), (1948681919,752008512292538,0), (1955145719,160719411014663,0), (1957186919,1440848972100038,1), (1986444119,1923862252599788,1), (2001412919,2021413611129413,1), 
  (2016381719,2118964969659038,1), (2021144519,103591025575538,0), (2023185719,1383720586660913,1), (2033391719,1352784637867163,1), (2042917319,1609759252513913,1), (2047680119,1738246559837288,0), 
  (2049040919,1162425432956288,1), (2053803719,1290912740279663,1), (2073535319,1516951406132663,1), (2076256919,365309152370663,0), (2094627719,1167168945104663,1), (2106874919,272501305989413,0), 
  (2108235719,1840541430515288,0), (2110276919,976809740193788,0), (2112998519,1969028737838663,1), (2115039719,1105297047517163,0), (2123884919,1650182225604413,0), (2125245719,1074361098723413,1), 
  (2137492919,179693459608163,0), (2140894919,884001893812538,1), (2145657719,1012489201135913,0), (2154502919,1557374379223163,1), (2165389319,1238527866988913,0), (2168110919,86885613226913,0), 
  (2174234519,1783413045076163,1), (2176275719,919681354754663,1), (2200770119,1274207327931038,1), (2211996719,811405533976538,1), (2246356919,1278950840079413,0), (2252820719,687661738801538,1), 
  (2261665919,1232546916888788,0), (2270170919,1921387376696288,0), (2275273919,1905919402299413,0), (2276634719,1330098275418413,0), (2278675919,466366585096913,1), (2300788919,1828579530315038,1), 
  (2307933119,949379865596663,1), (2333788319,728084711892038,0), (2337870719,1144482582655913,1), (2339911919,280750892334413,0), (2342633519,1272969889979288,0), (2369169119,763764172834163,0), 
  (2370529919,187943045953163,1), (2384137919,861315531363788,1), (2395024319,542469019129538,1), (2399106719,958866889893413,0), (2416116719,192686558101538,1), (2423260919,1457348144790038,1), 
  (2429724719,866059043512163,1), (2431765919,2327353190663,0), (2436528719,130814660514038,1), (2458981919,1349072324011913,0), (2461023119,485340633690413,0), (2462383919,2053380758216288,1), 
  (2467146719,38006814132788,1), (2486878319,264045479985788,0), (2489599919,1256264477630663,0), (2495723519,808930658073038,0), (2497764719,2089060219158413,0), (2533485719,1980784398380288,0), 
  (2552877119,206917094546663,1), (2564103719,1887976551999038,0), (2567845919,304468453076288,0), (2569206719,1872508577602163,1), (2574309719,1857040603205288,0), (2583154919,258064529885663,0), 
  (2596762919,931437015296288,1), (2604927719,1764232756824038,0), (2627380919,838629168915038,1), (2629422119,2118758730000413,0), (2640648719,1655956936045913,1), (2644390919,72448837123163,1), 
  (2655277319,1897463576295788,0), (2659359719,170000195652788,0), (2661400919,1450129756738163,1), (2676369719,1547681115267788,0), (2696781719,1485809217680288,1), (2716513319,1711847883533288,1), 
  (2721276119,1840335190856663,0), (2744749919,482865757786913,0), (2749852919,467397783390038,0), (2751213719,2035437907915913,0), (2753254919,1171706217594413,0), (2783872919,1078898371213163,0), 
  (2786594519,2071117368858038,0), (2797480919,1752270856623788,1), (2808367319,1433424344389538,0), (2811088919,281782090627538,0), (2843748119,1469103805331663,0), (2854974719,1006302011377163,1), 
  (2895798719,882558216202163,0), (2904643919,1427443394289413,0), (2913148919,2116283854096913,1), (2921653919,661263062497538,0), (2926416719,789750369820913,1), (2943766919,2023476007715663,1), 
  (2950911119,1144276342997288,0), (2965879919,1241827701526913,1), (2976766319,922981189292663,1), (2980848719,1339379060056538,0), (2982889919,475647369735038,1), (3007384319,830173342911413,0), 
  (3012147119,958660650234788,0), (3018270719,511326830677163,1), (3027115919,1056212008764413,1), (3040723919,1729584494175038,1), (3042084719,1153763367294038,0), (3042765119,865852803853538,0), 
  (3074743919,197223830591288,1), (3077465519,1189442828236163,0), (3089712719,294775189120913,0), (3101959919,1543968801412538,0), (3103320719,968147674531538,1), (3110124719,232903291533413,1), 
  (3138701519,1003827135473663,0), (3165237119,494621418328538,0), (3176463719,31819624374038,1), (3210823919,499364930476913,0), (3217287719,2051937080605913,1), (3226132919,452961007286288,1), 
  (3234637919,1141801467093788,0), (3239740919,1126333492696913,0), (3272400119,169793955994163,1), (3283626719,1850853413446538,0), (3287368919,267345314523788,1), (3302337719,364896673053413,0), 
  (3319347719,1742577592668413,1), (3328873319,1999552207315163,1), (3339759719,1680705695080913,0), (3348604919,81729621761288,0), (3394191719,86473133909663,0), (3400995719,1495090002318413,1), 
  (3409840919,2039975180405663,0), (3411201719,1464154053524663,0), (3424809719,2137526538935288,0), (3431613719,1402282155937163,0), (3454066919,476678568028163,1), (3462231719,1309474309555913,0), 
  (3486726119,1664000282732288,1), (3528570719,1108390642396538,1), (3536379000,1,1)
])

private def orbList_0 : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11]
private lemma orbList_0_ok : ∀ o ∈ orbList_0, OrbitValid o :=
  checkOrbitsW_sound (by decide +kernel)

private def orbList_1 : List Orbit := [orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19, orb20]
private lemma orbList_1_ok : ∀ o ∈ orbList_1, OrbitValid o :=
  checkOrbitsW_sound (by decide +kernel)

private def orbitTable : List Orbit := orbList_0 ++ (orbList_1)

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok (orbList_1_ok)

private def list22_0 : List ℕ := [99335, 102695, 106895, 107315, 116345, 120440, 121595, 127685, 128315, 137765, 140495, 145115, 152570, 154775, 155195, 156665, 159395, 164225, 164645, 165485, 166115, 172205, 174935, 186590, 192575, 197195, 305345, 315425, 320045, 323405, 325295, 329915, 334325, 334745, 351020, 353015, 355115, 362465, 364565, 374015]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,0,25),(14,0,123),(6,0,226),(12,0,248),(15,0,109),(11,0,562),(3,0,557),(4,0,564),(7,0,299),(8,0,305),(16,0,102),(17,0,112),(9,0,376),(10,0,388),(13,0,164),(18,0,508),(19,0,61),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,51,10),(14,33,181),(6,221,117),(12,281,99),(15,407,517),(11,263,220),(3,529,593),(4,599,27),(7,300,65),(8,32,347),(16,451,558),(17,40,154),(9,526,338),(10,265,74),(13,210,377),(18,338,248),(19,308,372),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,6,33),(14,81,254),(6,237,155),(12,86,353),(15,21,141),(11,589,577),(3,286,446),(4,252,454),(7,262,40),(8,210,531),(16,245,359),(17,229,341),(9,284,144),(10,572,438),(13,318,505),(18,131,52),(19,386,447),(20,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,1,10),(14,86,261),(6,310,224),(12,65,326),(15,523,44),(11,319,304),(3,502,93),(4,107,291),(7,369,147),(8,280,52),(16,533,54),(17,309,422),(9,500,368),(10,312,181),(13,566,143),(18,177,96),(19,564,11),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,78,65),(14,171,139),(6,263,235),(12,73,364),(15,211,340),(11,248,285),(3,52,500),(4,129,614),(7,184,532),(8,459,265),(16,260,394),(17,234,357),(9,353,305),(10,548,505),(13,561,155),(18,428,400),(19,391,455),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,34,73),(14,82,74),(6,351,346),(12,104,400),(15,151,278),(11,500,561),(3,504,472),(4,11,603),(7,528,339),(8,481,297),(16,152,279),(17,129,247),(9,67,57),(10,342,334),(13,10,213),(18,221,219),(19,108,168),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,21,73),(14,224,227),(6,280,282),(12,262,118),(15,184,310),(11,196,270),(3,54,61),(4,348,359),(7,135,498),(8,542,362),(16,480,13),(17,54,180),(9,63,66),(10,210,215),(13,99,302),(18,322,323),(19,326,395),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,43,33),(14,13,58),(6,84,123),(12,418,274),(15,549,91),(11,211,327),(3,474,74),(4,228,448),(7,298,141),(8,221,51),(16,47,188),(17,16,156),(9,191,256),(10,519,584),(13,140,344),(18,299,331),(19,14,99),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,36,41),(14,19,69),(6,12,56),(12,397,255),(15,403,542),(11,105,216),(3,506,123),(4,313,534),(7,189,29),(8,48,436),(16,167,299),(17,135,258),(9,521,595),(10,134,196),(13,522,127),(18,357,393),(19,312,389),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,21,73),(14,116,227),(6,42,143),(12,384,263),(15,582,137),(11,391,554),(3,267,161),(4,181,72),(7,101,521),(8,309,173),(16,187,323),(17,142,276),(9,593,153),(10,102,266),(13,163,393),(18,40,133),(19,319,398),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,79,49),(14,143,1),(6,338,91),(12,240,146),(15,546,104),(11,137,321),(3,177,151),(4,97,69),(7,518,390),(8,500,381),(16,514,66),(17,67,207),(9,189,385),(10,165,344),(13,591,231),(18,312,403),(19,336,410),(20,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,29,49),(14,188,83),(6,63,202),(12,14,383),(15,62,221),(11,185,398),(3,156,258),(4,219,345),(7,39,475),(8,200,91),(16,588,153),(17,329,489),(9,169,407),(10,214,441),(13,349,590),(18,146,268),(19,588,59),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,36,41),(14,129,69),(6,12,197),(12,324,255),(15,413,578),(11,76,335),(3,537,264),(4,75,432),(7,140,49),(8,250,162),(16,311,502),(17,251,416),(9,413,123),(10,258,558),(13,8,263),(18,257,408),(19,607,81),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,13,25),(14,15,240),(6,307,150),(12,440,387),(15,199,373),(11,21,277),(3,315,121),(4,341,118),(7,279,201),(8,217,137),(16,458,28),(17,367,540),(9,345,85),(10,45,381),(13,126,385),(18,457,12),(19,79,167),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,8,2),(14,18,249),(6,17,219),(12,423,361),(15,103,270),(11,371,6),(3,538,333),(4,176,609),(7,388,311),(8,291,209),(16,129,293),(17,447,38),(9,565,298),(10,384,126),(13,380,37),(18,501,58),(19,265,356),(20,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,79,49),(14,34,1),(6,97,306),(12,356,283),(15,359,525),(11,332,592),(3,377,243),(4,570,418),(7,483,409),(8,268,193),(16,215,380),(17,151,307),(9,122,474),(10,41,394),(13,59,315),(18,26,222),(19,331,414),(20,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,50,25),(14,63,45),(6,32,256),(12,222,164),(15,318,487),(11,70,363),(3,296,226),(4,483,411),(7,347,281),(8,457,398),(16,537,109),(17,77,233),(9,327,113),(10,111,475),(13,498,149),(18,293,479),(19,346,437),(20,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,85,57),(14,111,127),(6,337,228),(12,431,398),(15,386,562),(11,299,614),(3,83,158),(4,210,284),(7,199,148),(8,468,414),(16,471,50),(17,374,554),(9,419,235),(10,21,444),(13,373,48),(18,153,366),(19,84,176),(20,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,80,33),(14,115,136),(6,48,305),(12,413,375),(15,283,460),(11,24,341),(3,297,372),(4,57,142),(7,309,248),(8,541,489),(16,143,312),(17,450,60),(9,32,462),(10,360,188),(13,26,295),(18,198,411),(19,272,376),(20,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,71,73),(14,122,148),(6,194,98),(12,378,332),(15,87,267),(11,84,411),(3,133,241),(4,371,493),(7,517,468),(8,142,90),(16,100,283),(17,34,208),(9,468,299),(10,413,262),(13,527,204),(18,276,490),(19,37,137),(20,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,64,81),(14,130,161),(6,128,29),(12,341,297),(15,540,123),(11,603,311),(3,157,281),(4,452,579),(7,399,353),(8,520,472),(16,230,408),(17,158,323),(9,185,34),(10,14,455),(13,305,576),(18,335,557),(19,338,431),(20,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,86,41),(14,189,264),(6,286,227),(12,39,17),(15,312,496),(11,1,359),(3,602,298),(4,335,39),(7,19,542),(8,199,169),(16,398,582),(17,121,290),(9,325,223),(10,333,244),(13,337,29),(18,310,565),(19,31,128),(20,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,56,18),(14,217,36),(6,220,180),(12,362,345),(15,272,458),(11,376,117),(3,483,278),(4,233,31),(7,429,412),(8,395,374),(16,123,304),(17,39,222),(9,540,466),(10,393,322),(13,175,468),(18,568,236),(19,47,152),(20,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,19,33),(14,200,97),(6,185,210),(12,13,25),(15,236,440),(11,584,409),(3,34,176),(4,389,528),(7,490,510),(8,61,78),(16,254,476),(17,166,353),(9,541,587),(10,169,213),(13,534,249),(18,468,195),(19,140,238),(20,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,40,65),(14,124,62),(6,61,125),(12,401,424),(15,339,547),(11,521,380),(3,576,275),(4,478,164),(7,492,530),(8,139,168),(16,517,124),(17,389,22),(9,16,126),(10,542,46),(13,518,237),(18,436,189),(19,105,217),(20,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,78,65),(14,171,139),(6,149,235),(12,175,215),(15,449,74),(11,566,453),(3,546,381),(4,607,459),(7,18,67),(8,387,425),(16,2,219),(17,97,291),(9,4,151),(10,595,158),(13,277,1),(18,275,34),(19,364,478),(20,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,45,2),(14,175,54),(6,107,121),(12,280,150),(15,293,29),(11,251,124),(3,72,144),(4,143,209),(7,169,539),(8,55,429),(16,573,303),(17,335,91),(9,504,530),(10,26,54),(13,96,4),(18,292,607),(19,497,46),(20,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,23,41),(14,6,223),(6,66,140),(12,242,132),(15,336,81),(11,433,360),(3,439,220),(4,100,487),(7,515,368),(8,154,546),(16,113,468),(17,455,215),(9,295,422),(10,212,327),(13,122,45),(18,36,413),(19,171,349),(20,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,61,41),(14,51,27),(6,154,249),(12,20,366),(15,445,203),(11,483,443),(3,419,327),(4,222,120),(7,35,450),(8,397,262),(16,200,553),(17,160,493),(9,274,443),(10,269,429),(13,491,415),(18,481,273),(19,438,610),(20,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,24,25),(14,90,91),(6,13,139),(12,302,208),(15,256,18),(11,120,101),(3,349,350),(4,212,213),(7,333,213),(8,420,301),(16,52,402),(17,195,539),(9,206,404),(10,516,131),(13,93,24),(18,214,605),(19,117,295),(20,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,5,49),(14,105,117),(6,163,295),(12,219,121),(15,416,183),(11,435,422),(3,420,484),(4,453,512),(7,541,421),(8,473,358),(16,407,170),(17,544,304),(9,583,198),(10,508,145),(13,18,553),(18,381,197),(19,370,542),(20,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,42,49),(14,151,192),(6,251,50),(12,435,358),(15,536,297),(11,486,503),(3,397,6),(4,575,146),(7,62,504),(8,171,66),(16,507,252),(17,231,11),(9,562,218),(10,563,236),(13,382,330),(18,228,41),(19,5,203),(20,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,82,18),(14,193,271),(6,122,303),(12,227,155),(15,105,464),(11,373,404),(3,594,302),(4,485,179),(7,344,258),(8,108,12),(16,142,520),(17,469,240),(9,432,139),(10,167,459),(13,15,565),(18,23,488),(19,178,375),(20,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,77,81),(14,199,5),(6,192,18),(12,204,134),(15,9,377),(11,81,127),(3,198,533),(4,317,48),(7,453,365),(8,179,93),(16,426,194),(17,548,320),(9,50,360),(10,484,202),(13,268,224),(18,69,533),(19,379,554),(20,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,76,10),(14,229,142),(6,242,164),(12,82,50),(15,89,469),(11,366,501),(3,312,540),(4,591,185),(7,38,547),(8,99,56),(16,57,443),(17,359,162),(9,30,503),(10,308,186),(13,394,367),(18,415,347),(19,113,303),(20,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,54,49),(14,113,40),(6,320,253),(12,214,187),(15,516,307),(11,129,275),(3,290,589),(4,7,270),(7,402,370),(8,304,272),(16,328,125),(17,436,232),(9,457,349),(10,242,143),(13,387,363),(18,604,552),(19,100,288),(20,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,31,18),(14,134,79),(6,327,272),(12,111,89),(15,26,415),(11,605,143),(3,175,514),(4,461,177),(7,382,358),(8,117,92),(16,540,318),(17,244,50),(9,339,255),(10,107,8),(13,448,429),(18,210,158),(19,446,15),(20,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,39,81),(14,209,197),(6,348,340),(12,201,196),(15,108,500),(11,414,611),(3,56,12),(4,506,462),(7,322,318),(8,5,3),(16,346,148),(17,441,245),(9,532,512),(10,217,200),(13,33,31),(18,296,288),(19,106,301),(20,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,17,49),(14,230,234),(6,356,360),(12,101,103),(15,215,14),(11,268,480),(3,535,566),(4,327,352),(7,302,308),(8,373,376),(16,556,348),(17,248,71),(9,405,416),(10,70,79),(13,89,92),(18,496,500),(19,449,29),(20,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,3,81),(14,52,118),(6,19,83),(12,85,112),(15,397,209),(11,553,183),(3,295,613),(4,196,521),(7,223,245),(8,74,109),(16,568,375),(17,253,87),(9,477,576),(10,43,154),(13,335,342),(18,192,242),(19,452,38),(20,0,107),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [381575, 385040, 394490, 396065, 496865, 502220, 503795, 504215, 504845, 506315, 521855, 523325, 523745, 528365, 532775, 540755, 541595, 547265, 549470, 551045, 552935, 553565, 556715, 560495, 572465, 580025, 583490, 589475, 592940, 594095, 695315, 698045, 700670, 702245, 702665, 703295, 710120, 712325, 720305, 721565]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,8,2),(14,128,249),(6,258,5),(12,165,212),(15,424,239),(11,524,207),(3,599,510),(4,488,410),(7,480,536),(8,279,335),(16,224,45),(17,496,316),(9,166,343),(10,23,203),(13,51,81),(18,307,392),(19,214,425),(20,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,58,2),(14,26,170),(6,57,178),(12,224,265),(15,510,337),(11,249,576),(3,401,429),(4,257,290),(7,393,460),(8,461,528),(16,585,412),(17,259,103),(9,158,366),(10,220,426),(13,322,348),(18,19,138),(19,251,469),(20,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,43,33),(14,121,58),(6,84,262),(12,213,274),(15,96,530),(11,534,284),(3,181,479),(4,132,474),(7,315,405),(8,170,263),(16,8,442),(17,265,115),(9,215,528),(10,194,494),(13,564,16),(18,326,474),(19,253,482),(20,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,26,10),(14,3,218),(6,88,277),(12,359,434),(15,24,455),(11,573,348),(3,542,293),(4,331,74),(7,30,129),(8,303,403),(16,12,450),(17,266,119),(9,433,155),(10,390,112),(13,309,358),(18,470,22),(19,48,268),(20,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,72,57),(14,205,11),(6,25,96),(12,390,258),(15,395,347),(11,455,167),(3,195,543),(4,469,193),(7,236,92),(8,89,488),(16,181,120),(17,322,269),(9,157,267),(10,307,423),(13,536,159),(18,404,461),(19,514,183),(20,0,136),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,15,81),(14,120,237),(6,332,73),(12,349,235),(15,39,588),(11,492,236),(3,95,1),(4,482,388),(7,349,226),(8,325,195),(16,295,247),(17,439,392),(9,511,87),(10,495,62),(13,139,365),(18,313,396),(19,192,479),(20,0,137),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,85,57),(14,2,127),(6,337,87),(12,38,398),(15,566,518),(11,541,294),(3,436,396),(4,42,2),(7,68,486),(8,454,332),(16,297,250),(17,440,394),(9,124,307),(10,90,283),(13,490,114),(18,458,555),(19,598,267),(20,0,138),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,80,33),(14,7,136),(6,48,159),(12,22,375),(15,467,425),(11,256,23),(3,71,37),(4,514,479),(7,179,46),(8,530,406),(16,580,541),(17,521,478),(9,337,537),(10,416,6),(13,130,360),(18,502,592),(19,179,465),(20,0,139),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,74,41),(14,12,144),(6,339,95),(12,438,340),(15,329,276),(11,152,547),(3,96,82),(4,578,569),(7,60,479),(8,364,243),(16,99,68),(17,68,18),(9,68,258),(10,17,219),(13,514,141),(18,563,47),(19,471,136),(20,0,140),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,58,2),(14,26,170),(6,57,178),(12,376,265),(15,574,534),(11,108,512),(3,558,595),(4,339,372),(7,156,33),(8,346,225),(16,191,144),(17,328,283),(9,214,431),(10,289,490),(13,186,426),(18,92,213),(19,519,194),(20,0,141),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,64,81),(14,183,161),(6,245,102),(12,62,445),(15,533,508),(11,406,271),(3,149,33),(4,105,4),(7,235,168),(8,273,202),(16,364,343),(17,295,270),(9,428,183),(10,569,338),(13,483,132),(18,367,551),(19,228,521),(20,0,142),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,48,41),(14,198,184),(6,323,186),(12,436,392),(15,192,169),(11,375,235),(3,615,536),(4,499,430),(7,329,263),(8,254,185),(16,464,435),(17,567,547),(9,588,361),(10,241,10),(13,148,419),(18,506,90),(19,278,571),(20,0,143),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,44,18),(14,204,190),(6,34,261),(12,419,367),(15,93,70),(11,87,581),(3,216,166),(4,330,263),(7,436,373),(8,324,260),(16,135,111),(17,78,49),(9,196,585),(10,565,355),(13,406,66),(18,547,139),(19,485,161),(20,0,144),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,82,18),(14,251,271),(6,122,15),(12,195,155),(15,212,191),(11,144,49),(3,197,273),(4,471,554),(7,506,454),(8,18,517),(16,226,205),(17,337,318),(9,173,9),(10,19,447),(13,162,440),(18,382,598),(19,122,428),(20,0,145),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,34,73),(14,21,74),(6,351,270),(12,427,400),(15,381,363),(11,28,570),(3,348,592),(4,365,587),(7,244,211),(8,503,463),(16,478,466),(17,571,560),(9,51,523),(10,216,84),(13,400,76),(18,205,438),(19,284,587),(20,0,146),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,35,57),(14,102,207),(6,299,269),(12,31,23),(15,303,296),(11,345,325),(3,265,124),(4,489,324),(7,72,56),(8,234,219),(16,404,401),(17,305,300),(9,563,510),(10,517,462),(13,362,60),(18,353,18),(19,237,538),(20,0,147),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,26,10),(14,112,218),(6,88,64),(12,441,434),(15,111,106),(11,415,392),(3,102,591),(4,158,41),(7,276,268),(8,380,365),(16,357,352),(17,459,454),(9,392,350),(10,581,540),(13,272,558),(18,437,109),(19,2,318),(20,0,148),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,52,81),(14,169,42),(6,175,184),(12,172,177),(15,572,576),(11,78,90),(3,310,347),(4,205,249),(7,338,341),(8,529,535),(16,248,249),(17,344,346),(9,314,328),(10,567,578),(13,57,355),(18,369,71),(19,134,450),(20,0,149),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,28,65),(14,55,215),(6,113,137),(12,277,290),(15,364,369),(11,25,48),(3,104,211),(4,484,593),(7,485,491),(8,497,507),(16,372,379),(17,465,472),(9,246,283),(10,365,399),(13,173,488),(18,583,295),(19,223,526),(20,0,150),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,12,41),(14,208,107),(6,119,151),(12,433,442),(15,291,294),(11,66,99),(3,442,16),(4,45,194),(7,198,216),(8,84,100),(16,376,386),(17,467,475),(9,459,513),(10,555,9),(13,519,230),(18,125,451),(19,10,330),(20,0,151),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,78,65),(14,226,139),(6,263,308),(12,343,364),(15,442,450),(11,383,418),(3,532,152),(4,254,495),(7,396,422),(8,136,157),(16,145,154),(17,234,241),(9,227,305),(10,548,24),(13,451,155),(18,308,29),(19,255,568),(20,0,152),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,71,73),(14,233,148),(6,194,241),(12,307,332),(15,299,308),(11,269,317),(3,564,194),(4,340,582),(7,284,313),(8,514,539),(16,262,271),(17,349,358),(9,559,38),(10,163,235),(13,226,529),(18,365,100),(19,541,242),(20,0,153),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,37,25),(14,265,202),(6,203,267),(12,158,190),(15,166,179),(11,365,431),(3,76,387),(4,85,440),(7,255,291),(8,239,271),(16,268,278),(17,350,363),(9,383,489),(10,539,49),(13,303,19),(18,54,417),(19,144,457),(20,0,154),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,84,73),(14,29,267),(6,148,229),(12,422,6),(15,474,488),(11,351,440),(3,219,58),(4,541,377),(7,117,164),(8,338,386),(16,399,414),(17,474,491),(9,536,81),(10,528,80),(13,161,495),(18,421,199),(19,12,341),(20,0,155),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,42,49),(14,151,192),(6,251,50),(12,279,358),(15,73,101),(11,205,361),(3,78,269),(4,88,279),(7,125,200),(8,474,4),(16,292,314),(17,360,385),(9,103,358),(10,109,368),(13,117,463),(18,350,186),(19,553,261),(20,0,156),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,47,57),(14,228,49),(6,133,334),(12,374,2),(15,98,131),(11,173,385),(3,356,189),(4,368,166),(7,380,484),(8,133,236),(16,550,584),(17,25,64),(9,388,128),(10,81,412),(13,436,188),(18,467,340),(19,323,24),(20,0,157),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,11,57),(14,126,244),(6,283,152),(12,425,69),(15,187,224),(11,537,123),(3,203,125),(4,147,70),(7,295,410),(8,317,428),(16,306,350),(17,365,408),(9,375,147),(10,276,42),(13,101,470),(18,201,79),(19,362,74),(20,0,158),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,32,2),(14,50,210),(6,158,59),(12,360,12),(15,281,333),(11,461,86),(3,132,223),(4,231,344),(7,297,424),(8,390,515),(16,564,22),(17,29,82),(9,452,288),(10,52,483),(13,79,457),(18,161,70),(19,329,35),(20,0,159),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,83,2),(14,221,132),(6,313,230),(12,415,79),(15,374,420),(11,189,459),(3,571,163),(4,33,227),(7,214,355),(8,16,164),(16,321,377),(17,368,423),(9,440,306),(10,253,122),(13,341,125),(18,486,424),(19,371,88),(20,0,160),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,70,2),(14,98,14),(6,244,169),(12,135,251),(15,399,448),(11,517,165),(3,108,330),(4,383,8),(7,366,513),(8,82,228),(16,58,101),(17,294,343),(9,435,313),(10,118,582),(13,449,223),(18,600,539),(19,579,305),(20,0,161),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,24,25),(14,30,91),(6,254,65),(12,141,56),(15,68,229),(11,110,346),(3,586,214),(4,347,600),(7,137,41),(8,487,393),(16,509,73),(17,429,13),(9,374,52),(10,364,40),(13,323,273),(18,570,412),(19,7,408),(20,0,198),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,83,2),(14,59,132),(6,190,14),(12,447,388),(15,23,197),(11,489,106),(3,459,200),(4,242,592),(7,2,461),(8,138,42),(16,225,393),(17,348,513),(9,578,281),(10,418,141),(13,150,106),(18,233,75),(19,21,427),(20,0,199),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,54,49),(14,220,40),(6,199,40),(12,105,28),(15,311,480),(11,149,412),(3,461,271),(4,362,145),(7,249,180),(8,175,95),(16,34,197),(17,550,141),(9,130,464),(10,545,287),(13,524,486),(18,471,342),(19,300,85),(20,0,200),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,37,25),(14,100,202),(6,203,55),(12,244,190),(15,237,411),(11,195,464),(3,234,85),(4,549,397),(7,514,434),(8,311,232),(16,36,203),(17,551,144),(9,340,97),(10,149,491),(13,264,228),(18,10,498),(19,107,501),(20,0,201),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,32,2),(14,106,210),(6,275,132),(12,231,166),(15,146,320),(11,546,186),(3,434,308),(4,400,232),(7,77,545),(8,385,306),(16,302,495),(17,52,213),(9,557,309),(10,469,233),(13,517,484),(18,53,540),(19,285,71),(20,0,202),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,26,10),(14,112,218),(6,205,64),(12,199,140),(15,590,174),(11,442,83),(3,462,343),(4,473,338),(7,503,425),(8,215,148),(16,436,11),(17,171,330),(9,278,44),(10,73,434),(13,288,256),(18,118,602),(19,570,361),(20,0,203),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,39,81),(14,44,197),(6,225,127),(12,93,42),(15,491,79),(11,436,118),(3,235,311),(4,224,318),(7,178,120),(8,427,378),(16,49,227),(17,553,157),(9,195,22),(10,518,349),(13,169,137),(18,170,78),(19,310,101),(20,0,204),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,16,65),(14,203,99),(6,160,72),(12,207,169),(15,277,454),(11,378,72),(3,23,170),(4,508,28),(7,317,270),(8,400,350),(16,172,347),(17,99,262),(9,132,586),(10,316,173),(13,285,262),(18,373,303),(19,399,177),(20,0,205),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,17,49),(14,10,234),(6,116,71),(12,261,243),(15,208,400),(11,64,445),(3,526,306),(4,3,399),(7,136,115),(8,127,101),(16,95,288),(17,402,14),(9,46,570),(10,25,549),(13,258,246),(18,532,494),(19,347,131),(20,0,206),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,4,65),(14,23,258),(6,335,296),(12,205,192),(15,511,110),(11,482,232),(3,590,380),(4,130,576),(7,451,432),(8,342,321),(16,338,538),(17,65,239),(9,102,31),(10,421,366),(13,411,398),(18,39,2),(19,299,98),(20,0,207),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [722195, 723035, 731225, 731645, 735845, 739205, 740465, 745715, 747920, 749915, 750545, 752015, 758945, 759575, 759995, 761465, 767555, 768395, 770285, 770915, 781940, 787925, 791390, 792545, 792965, 893765, 896495, 899120, 901745, 903215, 908570, 910775, 915395, 918755, 920015, 920645, 928205, 929675, 931565, 934295]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,84,73),(14,29,267),(6,260,229),(12,176,159),(15,368,559),(11,381,133),(3,612,422),(4,208,52),(7,337,323),(8,174,161),(16,472,63),(17,179,355),(9,420,364),(10,20,566),(13,184,176),(18,106,80),(19,585,388),(20,0,208),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,75,25),(14,39,8),(6,51,20),(12,136,125),(15,171,366),(11,444,204),(3,415,288),(4,525,390),(7,0,537),(8,319,305),(16,427,29),(17,326,516),(9,247,202),(10,88,36),(13,90,78),(18,193,168),(19,357,153),(20,0,209),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,74,41),(14,119,144),(6,216,239),(12,186,194),(15,50,246),(11,312,116),(3,147,247),(4,239,361),(7,153,166),(8,357,368),(16,198,403),(17,109,292),(9,265,300),(10,273,303),(13,182,185),(18,361,380),(19,405,205),(20,0,210),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,69,18),(14,125,154),(6,289,316),(12,162,173),(15,548,155),(11,33,467),(3,346,465),(4,90,206),(7,253,265),(8,426,437),(16,489,85),(17,182,369),(9,486,527),(10,591,28),(13,433,444),(18,402,425),(19,591,397),(20,0,211),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,23,41),(14,168,223),(6,302,354),(12,407,426),(15,168,380),(11,367,201),(3,126,352),(4,391,20),(7,221,242),(8,49,77),(16,281,505),(17,366,572),(9,244,329),(10,318,398),(13,538,551),(18,206,243),(19,49,467),(20,0,212),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,75,25),(14,201,8),(6,168,238),(12,239,264),(15,571,190),(11,7,490),(3,48,376),(4,370,96),(7,519,5),(8,85,119),(16,132,339),(17,412,44),(9,174,292),(10,570,91),(13,145,168),(18,520,578),(19,353,158),(20,0,213),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,61,41),(14,213,27),(6,27,106),(12,184,216),(15,279,490),(11,420,279),(3,100,463),(4,517,273),(7,287,326),(8,299,341),(16,365,586),(17,75,271),(9,220,354),(10,374,499),(13,301,324),(18,24,95),(19,316,116),(20,0,214),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,5,49),(14,270,117),(6,47,156),(12,381,420),(15,243,466),(11,372,265),(3,101,31),(4,98,38),(7,241,294),(8,384,432),(16,579,202),(17,449,98),(9,538,116),(10,22,204),(13,446,478),(18,535,9),(19,245,54),(20,0,215),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,68,33),(14,156,17),(6,341,100),(12,34,98),(15,30,250),(11,308,213),(3,468,471),(4,364,367),(7,385,442),(8,349,409),(16,103,317),(17,569,209),(9,470,74),(10,411,15),(13,552,584),(18,143,247),(19,337,138),(20,0,216),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,46,73),(14,38,186),(6,60,188),(12,171,228),(15,461,92),(11,71,615),(3,438,518),(4,401,463),(7,206,271),(8,1,70),(16,390,24),(17,83,285),(9,293,515),(10,345,561),(13,547,580),(18,332,445),(19,324,123),(20,0,217),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,39,81),(14,44,197),(6,348,127),(12,142,196),(15,324,543),(11,585,514),(3,469,572),(4,475,553),(7,93,163),(8,391,453),(16,518,134),(17,192,403),(9,17,241),(10,541,178),(13,329,359),(18,389,505),(19,603,413),(20,0,218),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,23,41),(14,60,223),(6,66,207),(12,67,132),(15,569,200),(11,555,485),(3,329,444),(4,216,356),(7,189,257),(8,367,436),(16,589,223),(17,455,107),(9,172,422),(10,212,445),(13,2,45),(18,530,38),(19,43,473),(20,0,219),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,36,41),(14,129,69),(6,12,197),(12,181,255),(15,152,387),(11,14,600),(3,2,325),(4,438,134),(7,13,110),(8,189,281),(16,126,351),(17,4,225),(9,148,453),(10,585,300),(13,543,592),(18,587,140),(19,130,552),(20,0,220),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,29,49),(14,137,83),(6,301,135),(12,152,230),(15,7,233),(11,528,505),(3,29,361),(4,511,226),(7,443,546),(8,17,118),(16,241,491),(17,124,340),(9,473,180),(10,189,502),(13,321,369),(18,31,211),(19,421,229),(20,0,221),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,24,25),(14,140,91),(6,13,206),(12,131,208),(15,499,138),(11,243,224),(3,242,3),(4,343,92),(7,6,103),(8,96,194),(16,529,164),(17,195,418),(9,93,404),(10,516,246),(13,568,24),(18,81,251),(19,609,430),(20,0,222),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,9,73),(14,157,110),(6,93,291),(12,53,143),(15,160,396),(11,208,193),(3,103,497),(4,101,524),(7,101,207),(8,68,173),(16,15,242),(17,461,122),(9,238,581),(10,185,510),(13,254,306),(18,231,388),(19,51,489),(20,0,223),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,30,33),(14,214,212),(6,252,134),(12,210,301),(15,529,178),(11,222,238),(3,531,515),(4,6,606),(7,267,389),(8,298,415),(16,185,421),(17,428,93),(9,384,171),(10,497,296),(13,286,347),(18,203,397),(19,378,187),(20,0,224),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,21,73),(14,224,227),(6,42,282),(12,168,263),(15,335,573),(11,283,322),(3,353,360),(4,293,308),(7,478,58),(8,438,9),(16,139,382),(17,9,237),(9,209,14),(10,556,369),(13,193,261),(18,281,476),(19,139,563),(20,0,225),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,1,10),(14,243,261),(6,189,85),(12,74,182),(15,486,135),(11,591,11),(3,421,494),(4,530,596),(7,134,261),(8,491,69),(16,513,150),(17,347,17),(9,594,408),(10,552,379),(13,120,192),(18,452,59),(19,390,210),(20,0,226),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,82,18),(14,251,271),(6,122,15),(12,37,155),(15,349,585),(11,493,531),(3,443,551),(4,604,64),(7,22,154),(8,326,451),(16,31,269),(17,469,136),(9,311,139),(10,167,577),(13,506,565),(18,516,127),(19,57,495),(20,0,227),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,50,25),(14,225,45),(6,157,118),(12,183,309),(15,451,118),(11,192,293),(3,597,378),(4,46,477),(7,197,359),(8,166,329),(16,46,296),(17,477,155),(9,597,535),(10,324,272),(13,493,571),(18,359,15),(19,477,293),(20,0,228),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,72,57),(14,149,11),(6,25,21),(12,114,258),(15,553,220),(11,119,261),(3,508,492),(4,119,113),(7,199,378),(8,238,414),(16,287,561),(17,138,380),(9,80,77),(10,119,113),(13,465,556),(18,325,8),(19,442,258),(20,0,229),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,35,57),(14,47,207),(6,179,198),(12,170,321),(15,41,313),(11,476,8),(3,332,418),(4,542,18),(7,116,310),(8,418,58),(16,64,315),(17,484,167),(9,62,96),(10,302,331),(13,128,239),(18,44,368),(19,486,309),(20,0,230),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,22,57),(14,194,93),(6,115,142),(12,338,44),(15,75,350),(11,168,342),(3,475,11),(4,250,402),(7,266,465),(8,480,131),(16,373,56),(17,401,95),(9,53,104),(10,172,208),(13,227,332),(18,163,478),(19,83,528),(20,0,231),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,19,33),(14,200,97),(6,185,210),(12,310,25),(15,568,241),(11,523,60),(3,106,240),(4,104,238),(7,374,27),(8,549,203),(16,69,324),(17,485,172),(9,266,315),(10,496,536),(13,482,577),(18,208,525),(19,269,111),(20,0,232),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,64,81),(14,130,161),(6,128,29),(12,341,297),(15,346,123),(11,400,516),(3,342,473),(4,221,375),(7,37,540),(8,340,293),(16,230,16),(17,537,323),(9,596,434),(10,410,270),(13,102,379),(18,130,352),(19,124,9),(20,0,259),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,35,57),(14,159,207),(6,62,345),(12,211,178),(15,298,85),(11,147,276),(3,254,452),(4,131,366),(7,447,411),(8,534,494),(16,551,331),(17,453,246),(9,192,71),(10,471,347),(13,530,217),(18,387,11),(19,145,27),(20,0,260),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,7,18),(14,46,114),(6,70,7),(12,299,269),(15,579,379),(11,438,578),(3,256,553),(4,237,552),(7,158,128),(8,22,540),(16,349,141),(17,85,446),(9,344,239),(10,3,500),(13,304,582),(18,25,287),(19,416,307),(20,0,261),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,66,65),(14,211,20),(6,78,28),(12,403,389),(15,266,60),(11,95,257),(3,257,28),(4,351,109),(7,404,379),(8,59,39),(16,160,552),(17,263,76),(9,498,427),(10,140,47),(13,70,357),(18,286,548),(19,76,575),(20,0,262),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,50,25),(14,225,45),(6,157,118),(12,327,309),(15,520,321),(11,55,226),(3,120,525),(4,110,540),(7,497,481),(8,40,20),(16,240,41),(17,542,336),(9,61,1),(10,392,329),(13,343,42),(18,427,88),(19,129,19),(20,0,263),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,79,49),(14,143,1),(6,97,91),(12,286,283),(15,173,565),(11,88,288),(3,19,603),(4,116,91),(7,76,70),(8,277,276),(16,363,177),(17,90,460),(9,417,402),(10,571,562),(13,550,252),(18,334,14),(19,424,325),(20,0,264),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,55,33),(14,28,174),(6,30,38),(12,410,414),(15,550,356),(11,35,240),(3,390,425),(4,393,433),(7,219,224),(8,248,252),(16,503,291),(17,197,7),(9,348,365),(10,372,385),(13,67,366),(18,542,253),(19,507,404),(20,0,265),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,6,33),(14,81,254),(6,120,155),(12,189,202),(15,71,470),(11,79,333),(3,366,560),(4,520,71),(7,282,303),(8,493,509),(16,578,389),(17,468,277),(9,332,389),(10,422,479),(13,431,136),(18,374,102),(19,157,53),(20,0,266),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,56,18),(14,109,36),(6,344,37),(12,19,36),(15,478,290),(11,352,609),(3,305,596),(4,513,156),(7,36,66),(8,522,547),(16,431,236),(17,508,324),(9,261,351),(10,86,180),(13,38,345),(18,89,443),(19,456,355),(20,0,267),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,43,33),(14,121,58),(6,201,262),(12,409,432),(15,188,1),(11,140,405),(3,345,66),(4,32,350),(7,351,383),(8,192,223),(16,77,492),(17,169,559),(9,310,414),(10,473,576),(13,189,511),(18,223,567),(19,415,321),(20,0,268),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,36,41),(14,129,69),(6,136,197),(12,386,405),(15,36,444),(11,36,305),(3,367,113),(4,103,455),(7,240,272),(8,21,54),(16,192,7),(17,275,106),(9,37,145),(10,76,190),(13,562,283),(18,277,17),(19,90,602),(20,0,269),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,42,49),(14,206,192),(6,10,124),(12,4,52),(15,64,482),(11,10,330),(3,68,25),(4,387,328),(7,496,8),(8,227,287),(16,454,258),(17,512,338),(9,330,514),(10,55,249),(13,281,12),(18,385,183),(19,460,374),(20,0,270),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,26,10),(14,219,218),(6,88,204),(12,395,434),(15,326,144),(11,587,286),(3,524,522),(4,126,123),(7,50,112),(8,207,269),(16,528,345),(17,206,35),(9,487,90),(10,320,514),(13,559,292),(18,526,328),(19,511,429),(20,0,271),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,6,33),(14,239,254),(6,237,8),(12,287,353),(15,475,300),(11,273,604),(3,611,50),(4,363,425),(7,247,321),(8,259,323),(16,285,114),(17,557,378),(9,259,479),(10,314,525),(13,502,232),(18,103,513),(19,151,58),(20,0,272),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,63,10),(14,269,24),(6,172,321),(12,161,225),(15,435,260),(11,26,379),(3,496,35),(4,258,416),(7,122,196),(8,447,525),(16,23,449),(17,481,312),(9,469,117),(10,375,13),(13,325,63),(18,362,187),(19,164,72),(20,0,273),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [938495, 938915, 939125, 948995, 949835, 953615, 957395, 957815, 959915, 968735, 976925, 980390, 990995, 1091585, 1092215, 1097570, 1099565, 1101665, 1108595, 1109225, 1112690, 1119095, 1119935, 1120565, 1126655, 1128545, 1132745, 1137365, 1144820, 1147025, 1148285, 1148915, 1152065, 1156265, 1157735, 1158365, 1161095, 1167815, 1175375, 1184825]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,19,33),(14,37,97),(6,185,359),(12,406,25),(15,55,481),(11,356,104),(3,261,521),(4,566,197),(7,81,176),(8,75,165),(16,418,246),(17,104,511),(9,221,516),(10,100,383),(13,437,181),(18,162,606),(19,230,150),(20,0,274),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,14,10),(14,41,103),(6,255,74),(12,394,3),(15,551,389),(11,73,451),(3,466,155),(4,409,60),(7,193,275),(8,155,241),(16,97,535),(17,177,15),(9,446,136),(10,427,128),(13,86,435),(18,207,33),(19,432,345),(20,0,275),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,12,41),(14,43,107),(6,119,288),(12,382,442),(15,505,341),(11,246,5),(3,284,575),(4,19,292),(7,515,59),(8,455,546),(16,542,366),(17,211,57),(9,555,242),(10,297,580),(13,211,554),(18,229,57),(19,517,440),(20,0,276),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,79,49),(14,143,1),(6,213,91),(12,344,437),(15,587,433),(11,250,58),(3,263,233),(4,355,321),(7,541,108),(8,240,358),(16,235,83),(17,288,150),(9,230,26),(10,596,391),(13,108,481),(18,558,449),(19,109,13),(20,0,277),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,70,2),(14,152,14),(6,4,243),(12,296,404),(15,394,234),(11,326,130),(3,98,92),(4,43,35),(7,202,324),(8,388,502),(16,199,48),(17,445,293),(9,78,471),(10,63,457),(13,7,372),(18,21,534),(19,490,407),(20,0,278),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,29,49),(14,188,83),(6,301,202),(12,119,230),(15,112,556),(11,307,141),(3,239,335),(4,496,602),(7,62,195),(8,485,66),(16,313,183),(17,563,417),(9,212,54),(10,50,487),(13,474,243),(18,391,311),(19,366,279),(20,0,279),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,76,10),(14,229,142),(6,242,164),(12,391,50),(15,421,274),(11,290,150),(3,371,5),(4,309,544),(7,466,63),(8,34,183),(16,461,298),(17,113,545),(9,367,229),(10,38,511),(13,331,104),(18,148,82),(19,240,169),(20,0,280),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,71,73),(14,233,148),(6,315,241),(12,365,27),(15,328,180),(11,18,504),(3,614,231),(4,148,404),(7,24,171),(8,112,257),(16,133,581),(17,187,46),(9,584,456),(10,377,257),(13,574,350),(18,191,123),(19,443,360),(20,0,281),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,48,41),(14,256,184),(6,323,257),(12,256,392),(15,429,286),(11,497,370),(3,467,178),(4,615,283),(7,3,160),(8,470,72),(16,329,193),(17,567,430),(9,463,361),(10,241,146),(13,35,419),(18,384,339),(19,165,95),(20,0,282),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,40,65),(14,73,62),(6,61,52),(12,268,424),(15,167,25),(11,253,170),(3,217,174),(4,422,373),(7,34,215),(8,344,521),(16,231,92),(17,452,327),(9,205,187),(10,7,592),(13,508,297),(18,3,613),(19,502,435),(20,0,283),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,39,81),(14,155,197),(6,225,264),(12,325,42),(15,43,512),(11,122,94),(3,530,134),(4,128,346),(7,186,384),(8,383,31),(16,9,486),(17,228,116),(9,217,291),(10,193,260),(13,593,410),(18,200,234),(19,536,483),(20,0,284),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,3,81),(14,52,118),(6,19,83),(12,393,112),(15,129,10),(11,479,463),(3,351,64),(4,555,230),(7,97,314),(8,10,230),(16,362,244),(17,6,458),(9,208,308),(10,380,477),(13,267,85),(18,523,575),(19,577,518),(20,0,285),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,62,25),(14,22,164),(6,342,105),(12,95,285),(15,351,231),(11,457,511),(3,266,283),(4,139,160),(7,175,414),(8,333,25),(16,104,1),(17,507,397),(9,268,478),(10,222,420),(13,3,443),(18,327,430),(19,198,141),(20,0,286),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,23,41),(14,222,223),(6,66,67),(12,130,132),(15,163,164),(11,161,162),(3,114,119),(4,50,53),(7,52,53),(8,353,355),(16,437,438),(17,525,526),(9,484,485),(10,282,285),(13,111,112),(18,239,240),(19,559,560),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,17,49),(14,230,234),(6,356,360),(12,101,103),(15,13,14),(11,57,59),(3,142,159),(4,115,133),(7,483,487),(8,190,193),(16,556,557),(17,70,71),(9,207,210),(10,463,474),(13,494,497),(18,291,300),(19,234,235),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,46,73),(14,146,186),(6,297,336),(12,59,75),(15,252,259),(11,92,125),(3,39,218),(4,124,320),(7,55,78),(8,422,439),(16,84,88),(17,184,191),(9,566,25),(10,58,129),(13,88,95),(18,209,237),(19,524,529),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,24,25),(14,30,91),(6,13,65),(12,191,208),(15,90,99),(11,488,532),(3,15,253),(4,157,421),(7,419,440),(8,80,107),(16,358,368),(17,252,260),(9,393,476),(10,579,66),(13,77,94),(18,390,431),(19,512,516),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,3,81),(14,52,118),(6,19,83),(12,85,112),(15,198,209),(11,340,399),(3,490,201),(4,9,306),(7,399,427),(8,440,472),(16,568,577),(17,74,87),(9,273,379),(10,443,543),(13,131,147),(18,590,28),(19,239,249),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,15,81),(14,120,237),(6,332,73),(12,197,235),(15,378,392),(11,426,519),(3,162,69),(4,188,99),(7,230,280),(8,264,316),(16,96,122),(17,190,203),(9,240,415),(10,231,397),(13,71,100),(18,32,126),(19,334,344),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,8,2),(14,128,249),(6,258,5),(12,165,212),(15,223,239),(11,318,417),(3,190,116),(4,260,186),(7,118,177),(8,97,156),(16,224,239),(17,298,316),(9,568,146),(10,425,597),(13,455,487),(18,98,196),(19,613,4),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,58,2),(14,26,170),(6,57,178),(12,224,265),(15,314,337),(11,47,160),(3,17,45),(4,58,87),(7,31,96),(8,283,348),(16,585,20),(17,81,103),(9,556,163),(10,12,230),(13,121,153),(18,432,537),(19,41,56),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,76,10),(14,229,142),(6,2,164),(12,137,203),(15,309,348),(11,323,474),(3,164,368),(4,1,211),(7,143,227),(8,421,505),(16,522,548),(17,377,411),(9,253,533),(10,144,406),(13,339,395),(18,439,577),(19,201,220),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,67,49),(14,236,158),(6,153,318),(12,96,163),(15,115,147),(11,390,552),(3,609,238),(4,288,556),(7,346,433),(8,15,106),(16,490,519),(17,541,566),(9,91,371),(10,199,472),(13,255,294),(18,517,48),(19,572,594),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,60,57),(14,242,167),(6,79,250),(12,61,138),(15,564,2),(11,274,447),(3,18,276),(4,378,25),(7,236,325),(8,404,488),(16,4,37),(17,86,114),(9,410,106),(10,395,85),(13,27,72),(18,580,117),(19,252,266),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,82,18),(14,31,271),(6,240,89),(12,218,292),(15,343,382),(11,287,496),(3,433,292),(4,253,102),(7,398,507),(8,76,187),(16,179,211),(17,45,88),(9,552,294),(10,120,454),(13,65,123),(18,554,121),(19,565,586),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,61,41),(14,51,27),(6,27,249),(12,124,216),(15,489,535),(11,593,178),(3,523,408),(4,501,394),(7,60,172),(8,132,243),(16,536,571),(17,382,427),(9,317,94),(10,114,464),(13,588,56),(18,128,315),(19,211,226),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,16,65),(14,96,99),(6,43,287),(12,370,15),(15,113,158),(11,309,548),(3,280,307),(4,149,174),(7,18,146),(8,302,425),(16,335,385),(17,10,56),(9,89,493),(10,428,240),(13,103,171),(18,527,129),(19,270,291),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,53,65),(14,141,177),(6,131,41),(12,145,253),(15,225,275),(11,362,2),(3,260,405),(4,274,466),(7,90,229),(8,545,145),(16,433,488),(17,274,325),(9,69,519),(10,478,335),(13,471,537),(18,363,591),(19,534,558),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,60,57),(14,85,167),(6,79,35),(12,443,138),(15,575,37),(11,245,558),(3,44,411),(4,125,536),(7,192,343),(8,44,211),(16,162,222),(17,204,256),(9,301,225),(10,523,449),(13,119,209),(18,469,134),(19,547,576),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,36,41),(14,238,69),(6,12,343),(12,120,255),(15,365,422),(11,184,510),(3,412,274),(4,405,229),(7,329,493),(8,11,185),(16,280,340),(17,317,375),(9,231,184),(10,321,277),(13,241,333),(18,72,351),(19,16,55),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,22,57),(14,252,93),(6,231,208),(12,55,200),(15,66,128),(11,598,303),(3,464,354),(4,551,441),(7,98,273),(8,235,405),(16,530,587),(17,555,36),(9,289,249),(10,130,82),(13,391,492),(18,202,475),(19,593,8),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,16,65),(14,260,99),(6,160,147),(12,24,169),(15,515,577),(11,498,198),(3,495,394),(4,10,527),(7,535,165),(8,62,242),(16,53,108),(17,99,159),(9,12,586),(10,316,290),(13,166,262),(18,263,543),(19,264,298),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,69,18),(14,16,154),(6,171,170),(12,316,21),(15,385,441),(11,583,316),(3,24,21),(4,381,379),(7,506,145),(8,337,517),(16,59,121),(17,100,163),(9,437,436),(10,117,115),(13,251,340),(18,559,259),(19,480,509),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,23,41),(14,60,223),(6,182,207),(12,117,267),(15,589,67),(11,296,50),(3,369,499),(4,47,162),(7,472,119),(8,508,158),(16,467,534),(17,284,352),(9,197,232),(10,431,460),(13,353,472),(18,348,64),(19,540,574),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,8,2),(14,78,249),(6,258,293),(12,41,212),(15,245,330),(11,259,16),(3,236,392),(4,436,601),(7,16,220),(8,486,144),(16,543,25),(17,558,59),(9,357,411),(10,96,155),(13,39,144),(18,489,227),(19,597,18),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,1,10),(14,86,261),(6,189,224),(12,9,182),(15,107,182),(11,153,538),(3,262,431),(4,509,67),(7,449,105),(8,320,523),(16,72,136),(17,105,175),(9,86,143),(10,295,356),(13,417,526),(18,553,283),(19,271,315),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,59,73),(14,108,32),(6,129,177),(12,330,51),(15,63,139),(11,527,298),(3,171,417),(4,414,59),(7,319,527),(8,516,178),(16,387,474),(17,24,102),(9,285,378),(10,351,439),(13,248,356),(18,218,556),(19,281,335),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,74,41),(14,176,144),(6,216,312),(12,446,194),(15,288,376),(11,439,241),(3,26,482),(4,382,223),(7,367,51),(8,23,258),(16,82,165),(17,109,186),(9,149,300),(10,273,414),(13,61,185),(18,249,4),(19,275,328),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,79,49),(14,255,1),(6,97,233),(12,83,283),(15,319,405),(11,408,267),(3,309,388),(4,29,114),(7,82,334),(8,231,482),(16,322,423),(17,334,424),(9,442,79),(10,252,466),(13,376,520),(18,358,179),(19,33,89),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,64,81),(14,80,161),(6,128,319),(12,71,297),(15,495,8),(11,63,596),(3,73,427),(4,529,272),(7,548,277),(8,483,218),(16,341,459),(17,339,435),(9,508,226),(10,225,537),(13,23,179),(18,42,511),(19,39,103),(20,0,27),(0,0,0)]
] = true := by decide +kernel

private def list22_4 : List ℕ := [1188290, 1189445, 1290035, 1290665, 1296020, 1297595, 1298645, 1305470, 1307045, 1311140, 1312295, 1315655, 1318385, 1319015, 1322165, 1325105, 1326575, 1326995, 1335395, 1335815, 1336025, 1341065, 1343270, 1344845, 1345265, 1345475, 1347365, 1350095, 1350515, 1354295, 1354715, 1354925, 1356185, 1359545, 1366265, 1373825, 1377290, 1386740, 1387895, 1388315]
private lemma col22_ok_4 : checkRows22 orbitTable list22_4 [
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,27,81),(14,247,87),(6,278,138),(12,133,371),(15,583,95),(11,423,349),(3,501,365),(4,310,173),(7,463,209),(8,122,410),(16,112,221),(17,120,214),(9,494,252),(10,409,175),(13,291,459),(18,378,264),(19,91,146),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,15,81),(14,120,237),(6,209,73),(12,288,91),(15,17,126),(11,113,56),(3,49,568),(4,40,568),(7,71,362),(8,184,476),(16,439,544),(17,37,146),(9,488,257),(10,279,34),(13,388,544),(18,487,372),(19,306,363),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,63,10),(14,48,24),(6,292,31),(12,331,379),(15,431,53),(11,450,339),(3,486,374),(4,561,456),(7,494,1),(8,204,256),(16,161,371),(17,58,255),(9,109,264),(10,328,493),(13,503,222),(18,399,185),(19,60,174),(20,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,56,18),(14,56,36),(6,220,326),(12,293,345),(15,285,502),(11,343,229),(3,516,414),(4,14,543),(7,382,435),(8,35,92),(16,276,510),(17,174,372),(9,429,3),(10,521,106),(13,269,595),(18,455,252),(19,351,463),(20,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,86,41),(14,246,264),(6,166,300),(12,259,313),(15,528,157),(11,384,295),(3,403,487),(4,24,93),(7,499,26),(8,275,345),(16,410,39),(17,280,502),(9,177,406),(10,123,336),(13,477,206),(18,364,181),(19,17,143),(20,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,69,18),(14,125,154),(6,171,316),(12,411,21),(15,452,86),(11,430,354),(3,184,300),(4,199,332),(7,218,288),(8,408,479),(16,413,44),(17,281,504),(9,394,36),(10,306,544),(13,212,549),(18,512,336),(19,444,544),(20,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,58,2),(14,138,170),(6,173,325),(12,363,421),(15,216,437),(11,40,595),(3,404,587),(4,117,266),(7,208,278),(8,315,394),(16,217,452),(17,482,126),(9,336,591),(10,243,485),(13,240,575),(18,614,441),(19,294,417),(20,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,71,73),(14,71,148),(6,194,23),(12,252,332),(15,116,354),(11,37,12),(3,187,534),(4,522,251),(7,418,516),(8,527,73),(16,429,70),(17,286,517),(9,251,567),(10,87,403),(13,116,475),(18,49,519),(19,23,155),(20,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,54,49),(14,220,40),(6,199,40),(12,402,28),(15,47,282),(11,77,62),(3,548,331),(4,77,507),(7,132,232),(8,115,216),(16,432,76),(17,287,519),(9,465,193),(10,288,11),(13,460,214),(18,217,67),(19,448,557),(20,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,11,57),(14,126,244),(6,283,152),(12,425,69),(15,581,224),(11,334,338),(3,385,314),(4,573,498),(7,477,45),(8,134,247),(16,306,560),(17,181,408),(9,167,551),(10,68,440),(13,509,265),(18,594,477),(19,160,274),(20,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,85,57),(14,2,127),(6,212,87),(12,149,237),(15,15,251),(11,31,44),(3,550,491),(4,278,235),(7,84,205),(8,196,313),(16,42,274),(17,108,332),(9,165,554),(10,529,319),(13,586,351),(18,99,597),(19,384,504),(20,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,48,41),(14,35,184),(6,81,333),(12,429,84),(15,426,76),(11,291,336),(3,454,527),(4,264,333),(7,381,511),(8,224,351),(16,493,130),(17,149,373),(9,105,517),(10,197,5),(13,203,567),(18,423,333),(19,62,189),(20,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,20,18),(14,65,231),(6,16,284),(12,289,408),(15,388,33),(11,45,91),(3,364,509),(4,175,323),(7,246,386),(8,417,2),(16,208,465),(17,73,303),(9,302,150),(10,256,103),(13,36,408),(18,76,603),(19,78,213),(20,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,13,25),(14,72,240),(6,307,215),(12,260,387),(15,235,484),(11,559,612),(3,386,561),(4,245,429),(7,137,274),(8,255,393),(16,316,574),(17,185,420),(9,27,481),(10,446,304),(13,412,183),(18,141,56),(19,369,500),(20,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,66,65),(14,101,20),(6,317,247),(12,113,233),(15,102,358),(11,34,102),(3,520,172),(4,16,256),(7,109,254),(8,519,120),(16,327,583),(17,188,426),(9,449,334),(10,247,135),(13,501,274),(18,440,377),(19,566,93),(20,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,34,73),(14,131,74),(6,111,58),(12,417,100),(15,12,264),(11,571,41),(3,232,582),(4,144,510),(7,301,457),(8,475,88),(16,508,157),(17,153,388),(9,164,83),(10,174,77),(13,453,236),(18,111,62),(19,66,204),(20,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,19,33),(14,145,97),(6,185,146),(12,350,25),(15,261,521),(11,540,9),(3,89,450),(4,535,295),(7,394,10),(8,450,63),(16,576,237),(17,414,96),(9,319,245),(10,430,359),(13,124,516),(18,260,226),(19,120,254),(20,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,14,10),(14,150,103),(6,255,214),(12,320,3),(15,170,428),(11,254,357),(3,303,99),(4,384,151),(7,503,121),(8,526,148),(16,255,524),(17,495,173),(9,543,472),(10,168,93),(13,375,165),(18,290,265),(19,320,453),(20,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,11,57),(14,235,244),(6,283,290),(12,368,69),(15,4,262),(11,297,449),(3,409,449),(4,334,385),(7,423,73),(8,327,512),(16,481,140),(17,302,562),(9,70,84),(10,205,223),(13,594,399),(18,485,495),(19,458,589),(20,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,6,33),(14,239,254),(6,358,8),(12,347,47),(15,494,172),(11,22,164),(3,42,97),(4,165,218),(7,538,182),(8,401,38),(16,159,425),(17,376,72),(9,279,297),(10,531,546),(13,250,50),(18,528,538),(19,30,173),(20,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,4,65),(14,241,258),(6,211,222),(12,336,33),(15,446,119),(11,191,344),(3,432,507),(4,415,480),(7,317,502),(8,163,350),(16,590,261),(17,419,111),(9,390,409),(10,402,417),(13,368,177),(18,549,562),(19,126,260),(20,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,36,41),(14,19,69),(6,12,56),(12,92,255),(15,463,145),(11,586,148),(3,43,248),(4,392,605),(7,489,149),(8,478,140),(16,356,43),(17,194,451),(9,590,59),(10,191,263),(13,386,199),(18,426,456),(19,573,115),(20,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,13,25),(14,179,240),(6,307,3),(12,206,387),(15,247,526),(11,536,100),(3,410,105),(4,26,301),(7,89,296),(8,445,111),(16,497,168),(17,308,1),(9,524,13),(10,575,71),(13,507,316),(18,20,74),(19,50,195),(20,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,83,2),(14,59,132),(6,313,14),(12,357,79),(15,185,453),(11,575,155),(3,192,503),(4,201,546),(7,342,12),(8,29,251),(16,501,174),(17,310,5),(9,133,233),(10,184,291),(13,245,62),(18,184,238),(19,464,600),(20,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,78,65),(14,64,139),(6,22,92),(12,334,60),(15,84,367),(11,301,507),(3,389,143),(4,55,406),(7,451,127),(8,105,321),(16,180,460),(17,381,89),(9,347,460),(10,506,18),(13,504,311),(18,230,280),(19,34,181),(20,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,76,10),(14,67,142),(6,242,309),(12,317,50),(15,32,317),(11,473,53),(3,213,559),(4,269,22),(7,231,445),(8,412,86),(16,21,286),(17,425,125),(9,455,571),(10,378,488),(13,17,445),(18,244,298),(19,132,273),(20,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,55,33),(14,89,174),(6,30,112),(12,232,414),(15,195,468),(11,154,377),(3,279,79),(4,516,289),(7,431,111),(8,462,147),(16,367,61),(17,197,464),(9,224,365),(10,372,503),(13,548,366),(18,420,482),(19,387,523),(20,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,26,10),(14,112,218),(6,329,64),(12,102,276),(15,154,434),(11,529,134),(3,193,62),(4,428,276),(7,300,533),(8,114,347),(16,94,381),(17,127,390),(9,438,2),(10,432,587),(13,381,207),(18,73,154),(19,400,537),(20,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,21,73),(14,116,227),(6,42,143),(12,77,263),(15,56,344),(11,244,484),(3,391,287),(4,246,136),(7,407,95),(8,188,416),(16,374,75),(17,198,473),(9,55,211),(10,171,325),(13,32,461),(18,115,204),(19,581,118),(20,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,68,33),(14,156,17),(6,341,100),(12,342,98),(15,371,59),(11,233,494),(3,554,556),(4,80,84),(7,262,508),(8,288,531),(16,515,196),(17,314,20),(9,199,396),(10,160,357),(13,500,326),(18,473,579),(19,472,611),(20,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,63,10),(14,160,24),(6,54,174),(12,314,72),(15,265,557),(11,579,215),(3,167,180),(4,557,571),(7,369,69),(8,361,52),(16,190,483),(17,386,101),(9,421,20),(10,481,89),(13,138,572),(18,515,615),(19,40,193),(20,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,61,41),(14,162,27),(6,268,33),(12,305,64),(15,219,507),(11,128,393),(3,588,606),(4,154,172),(7,153,392),(8,123,368),(16,32,308),(17,431,140),(9,529,131),(10,354,551),(13,266,97),(18,536,27),(19,142,280),(20,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,47,57),(14,173,49),(6,133,259),(12,246,2),(15,519,217),(11,549,176),(3,20,77),(4,305,376),(7,467,174),(8,339,36),(16,265,562),(17,92,361),(9,574,190),(10,153,370),(13,424,259),(18,46,165),(19,104,248),(20,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,12,41),(14,208,107),(6,357,151),(12,88,291),(15,338,28),(11,177,468),(3,555,109),(4,282,465),(7,221,476),(8,369,77),(16,117,409),(17,131,407),(9,505,159),(10,405,56),(13,28,479),(18,371,499),(19,403,546),(20,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,26,10),(14,3,218),(6,88,277),(12,209,434),(15,561,257),(11,93,419),(3,393,165),(4,248,15),(7,269,549),(8,423,160),(16,405,106),(17,206,498),(9,370,90),(10,320,30),(13,450,292),(18,409,569),(19,396,539),(20,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,31,18),(14,84,79),(6,327,200),(12,278,89),(15,584,295),(11,65,441),(3,94,75),(4,538,518),(7,531,285),(8,79,389),(16,65,361),(17,438,168),(9,64,451),(10,301,95),(13,156,25),(18,522,116),(19,154,311),(20,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,82,18),(14,251,271),(6,122,15),(12,346,155),(15,77,391),(11,427,175),(3,528,9),(4,322,420),(7,441,212),(8,266,26),(16,424,138),(17,212,514),(9,49,475),(10,486,317),(13,432,300),(18,256,462),(19,197,354),(20,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,67,49),(14,77,158),(6,153,101),(12,333,163),(15,254,580),(11,74,518),(3,285,53),(4,192,580),(7,361,162),(8,518,314),(16,446,166),(17,219,531),(9,119,35),(10,458,389),(13,75,560),(18,545,215),(19,202,367),(20,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,54,49),(14,220,40),(6,80,40),(12,48,335),(15,289,16),(11,402,225),(3,416,229),(4,547,337),(7,518,316),(8,28,381),(16,163,496),(17,148,448),(9,114,43),(10,326,267),(13,167,55),(18,45,319),(19,420,578),(20,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,50,25),(14,225,45),(6,157,118),(12,26,309),(15,193,513),(11,121,567),(3,46,441),(4,396,182),(7,79,420),(8,104,446),(16,453,173),(17,221,536),(9,322,260),(10,59,590),(13,422,307),(18,86,360),(19,606,163),(20,0,93),(0,0,0)]
] = true := by decide +kernel

private def list22_5 : List ℕ := [1489115, 1491845, 1494470, 1496465, 1498565, 1505495, 1509590, 1510745, 1514105, 1515365, 1515995, 1517465, 1525025, 1529645, 1533005, 1533845, 1534475, 1543925, 1548545, 1548965, 1561355, 1572275, 1585190, 1586765, 1686935, 1687565, 1692920, 1694915, 1695545, 1704575, 1709195, 1713815, 1715285, 1715915, 1719065, 1722005, 1723475, 1723895, 1725365, 1731455]
private lemma col22_ok_5 : checkRows22 orbitTable list22_5 [
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,9,73),(14,157,110),(6,93,291),(12,53,143),(15,558,396),(11,4,401),(3,299,107),(4,519,311),(7,284,387),(8,435,539),(16,15,456),(17,268,122),(9,48,381),(10,574,315),(13,49,107),(18,7,194),(19,462,69),(20,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,67,49),(14,182,158),(6,26,246),(12,377,7),(15,514,361),(11,382,163),(3,205,88),(4,439,300),(7,155,259),(8,87,197),(16,325,182),(17,196,47),(9,248,11),(10,32,401),(13,489,541),(18,282,459),(19,481,92),(20,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,38,10),(14,76,66),(6,36,266),(12,16,116),(15,204,49),(11,38,465),(3,206,168),(4,532,503),(7,401,525),(8,129,245),(16,137,575),(17,383,235),(9,398,186),(10,176,547),(13,253,313),(18,529,119),(19,135,365),(20,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,17,49),(14,230,234),(6,116,360),(12,151,243),(15,31,477),(11,434,242),(3,182,204),(4,565,584),(7,225,340),(8,331,449),(16,419,263),(17,466,315),(9,222,41),(10,99,501),(13,244,310),(18,114,320),(19,121,352),(20,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,82,18),(14,251,271),(6,122,15),(12,37,155),(15,143,585),(11,278,109),(3,60,148),(4,403,490),(7,204,330),(8,150,274),(16,31,479),(17,273,136),(9,118,544),(10,550,386),(13,293,364),(18,317,531),(19,470,80),(20,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,7,18),(14,46,114),(6,70,7),(12,157,269),(15,322,177),(11,368,230),(3,318,13),(4,594,259),(7,32,187),(8,511,116),(16,158,19),(17,391,250),(9,88,579),(10,337,237),(13,242,320),(18,370,1),(19,545,172),(20,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,50,25),(14,225,45),(6,157,118),(12,183,309),(15,253,118),(11,607,508),(3,183,607),(4,464,247),(7,376,544),(8,532,153),(16,46,512),(17,278,155),(9,391,326),(10,136,61),(13,282,370),(18,156,429),(19,263,506),(20,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,37,25),(14,100,202),(6,86,55),(12,352,29),(15,287,149),(11,315,210),(3,321,173),(4,168,23),(7,534,157),(8,41,212),(16,355,228),(17,205,80),(9,387,335),(10,586,533),(13,371,473),(18,270,544),(19,493,114),(20,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,1,10),(14,135,261),(6,310,298),(12,188,326),(15,100,563),(11,572,502),(3,250,202),(4,155,106),(7,283,462),(8,71,253),(16,212,80),(17,242,123),(9,316,296),(10,254,232),(13,578,80),(18,588,279),(19,175,412),(20,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,75,25),(14,147,8),(6,168,165),(12,126,264),(15,404,268),(11,374,289),(3,301,282),(4,307,281),(7,57,237),(8,292,471),(16,462,309),(17,480,342),(9,369,359),(10,37,29),(13,134,238),(18,101,401),(19,133,380),(20,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,68,33),(14,156,17),(6,99,100),(12,97,238),(15,249,124),(11,262,187),(3,322,323),(4,395,398),(7,488,130),(8,128,310),(16,569,445),(17,19,462),(9,98,100),(10,248,250),(13,515,11),(18,166,463),(19,426,44),(20,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,52,81),(14,169,42),(6,175,184),(12,18,177),(15,509,384),(11,217,157),(3,185,224),(4,135,184),(7,37,228),(8,102,293),(16,60,526),(17,282,165),(9,243,262),(10,504,515),(13,190,289),(18,306,612),(19,484,110),(20,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,58,2),(14,245,170),(6,57,110),(12,106,265),(15,539,412),(11,194,169),(3,453,146),(4,431,73),(7,297,509),(8,307,515),(16,300,189),(17,524,398),(9,545,29),(10,480,568),(13,513,20),(18,418,164),(19,231,488),(20,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,8,2),(14,18,249),(6,145,219),(12,319,58),(15,58,538),(11,247,258),(3,430,251),(4,558,354),(7,366,44),(8,548,228),(16,396,273),(17,217,110),(9,522,60),(10,532,69),(13,270,392),(18,261,6),(19,503,127),(20,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,59,73),(14,53,32),(6,6,109),(12,160,355),(15,462,357),(11,515,551),(3,363,277),(4,539,449),(7,123,350),(8,30,270),(16,238,128),(17,249,152),(9,450,18),(10,198,363),(13,485,5),(18,574,356),(19,185,439),(20,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,50,25),(14,63,45),(6,157,256),(12,122,309),(15,271,159),(11,580,613),(3,208,145),(4,214,141),(7,328,20),(8,176,411),(16,201,87),(17,409,297),(9,280,461),(10,264,436),(13,378,512),(18,43,444),(19,562,208),(20,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,43,33),(14,70,58),(6,84,191),(12,94,274),(15,125,11),(11,477,513),(3,230,186),(4,286,234),(7,219,452),(8,6,252),(16,310,214),(17,529,415),(9,10,188),(10,451,31),(13,151,284),(18,107,504),(19,236,494),(20,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,28,65),(14,165,215),(6,113,274),(12,78,290),(15,306,206),(11,132,221),(3,608,222),(4,163,419),(7,133,395),(8,267,533),(16,333,234),(17,535,432),(9,82,352),(10,433,116),(13,403,545),(18,405,250),(19,243,505),(20,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,66,65),(14,211,20),(6,195,28),(12,295,81),(15,423,332),(11,180,306),(3,584,328),(4,297,62),(7,203,482),(8,510,246),(16,430,319),(17,223,139),(9,58,380),(10,482,211),(13,160,314),(18,245,97),(19,508,156),(20,0,130),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,61,41),(14,213,27),(6,268,106),(12,271,64),(15,331,227),(11,535,32),(3,191,578),(4,137,545),(7,312,43),(8,33,318),(16,105,18),(17,299,210),(9,269,5),(10,221,538),(13,416,563),(18,285,144),(19,86,348),(20,0,131),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,15,81),(14,68,237),(6,90,1),(12,129,396),(15,419,342),(11,107,300),(3,259,395),(4,159,315),(7,416,194),(8,249,13),(16,284,204),(17,267,193),(9,56,501),(10,125,559),(13,13,194),(18,258,182),(19,207,468),(20,0,132),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,71,73),(14,178,148),(6,194,167),(12,35,332),(15,255,189),(11,353,601),(3,460,336),(4,434,275),(7,426,238),(8,477,286),(16,383,305),(17,549,479),(9,275,228),(10,358,309),(13,540,133),(18,83,55),(19,256,530),(20,0,133),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,20,18),(14,172,231),(6,16,69),(12,90,408),(15,531,472),(11,364,61),(3,70,320),(4,82,353),(7,260,107),(8,372,213),(16,171,107),(17,319,261),(9,331,418),(10,513,2),(13,462,69),(18,104,149),(19,313,582),(20,0,134),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,3,81),(14,52,118),(6,19,83),(12,234,112),(15,457,406),(11,407,114),(3,413,138),(4,261,588),(7,526,372),(8,501,352),(16,176,116),(17,321,264),(9,547,45),(10,124,218),(13,202,420),(18,262,309),(19,112,393),(20,0,135),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,55,33),(14,248,174),(6,30,328),(12,282,414),(15,383,432),(11,396,51),(3,57,326),(4,329,5),(7,298,446),(8,448,51),(16,218,266),(17,254,313),(9,542,430),(10,437,330),(13,54,442),(18,124,66),(19,277,1),(20,0,162),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,48,41),(14,256,184),(6,323,257),(12,256,392),(15,228,286),(11,280,565),(3,81,362),(4,412,83),(7,189,336),(8,289,436),(16,329,392),(17,371,430),(9,263,162),(10,27,530),(13,434,218),(18,188,136),(19,567,289),(20,0,163),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,78,65),(14,171,139),(6,263,235),(12,226,364),(15,471,537),(11,328,17),(3,600,423),(4,426,255),(7,304,474),(8,524,149),(16,475,527),(17,497,556),(9,19,573),(10,228,179),(13,34,427),(18,87,60),(19,246,580),(20,0,164),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,56,18),(14,56,36),(6,344,326),(12,354,36),(15,305,375),(11,82,421),(3,573,458),(4,457,358),(7,126,293),(8,182,356),(16,147,216),(17,570,62),(9,447,424),(10,156,132),(13,21,423),(18,284,269),(19,232,569),(20,0,165),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,50,25),(14,63,45),(6,271,256),(12,312,8),(15,162,222),(11,602,320),(3,601,517),(4,523,460),(7,6,185),(8,8,194),(16,264,326),(17,118,178),(9,168,152),(10,346,323),(13,402,201),(18,341,330),(19,520,247),(20,0,166),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,39,81),(14,155,197),(6,225,264),(12,325,42),(15,439,512),(11,545,302),(3,136,324),(4,559,127),(7,364,23),(8,198,402),(16,9,81),(17,42,116),(9,23,101),(10,588,53),(13,396,208),(18,593,16),(19,343,65),(20,0,167),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,77,81),(14,199,5),(6,314,18),(12,108,270),(15,560,38),(11,590,389),(3,111,426),(4,63,424),(7,430,102),(8,442,113),(16,90,178),(17,311,379),(9,8,121),(10,39,166),(13,154,573),(18,433,483),(19,596,339),(20,0,168),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,27,81),(14,247,87),(6,39,138),(12,322,66),(15,78,165),(11,29,462),(3,86,567),(4,189,65),(7,500,190),(8,146,375),(16,186,257),(17,8,94),(9,589,141),(10,104,259),(13,521,338),(18,272,343),(19,244,592),(20,0,169),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,12,41),(14,263,107),(6,119,217),(12,254,442),(15,334,414),(11,606,437),(3,545,437),(4,581,505),(7,52,286),(8,121,355),(16,256,344),(17,272,354),(9,140,312),(10,361,527),(13,198,22),(18,410,493),(19,297,32),(20,0,170),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,5,49),(14,270,117),(6,47,156),(12,229,420),(15,186,269),(11,506,337),(3,574,493),(4,34,590),(7,483,181),(8,499,193),(16,378,477),(17,384,476),(9,467,47),(10,553,148),(13,569,405),(18,466,561),(19,584,332),(20,0,171),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,58,2),(14,26,170),(6,57,178),(12,70,265),(15,48,133),(11,594,446),(3,87,118),(4,413,447),(7,456,161),(8,222,466),(16,388,485),(17,387,483),(9,286,496),(10,350,554),(13,53,499),(18,167,274),(19,180,532),(20,0,172),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,26,10),(14,57,218),(6,205,352),(12,385,140),(15,555,52),(11,520,386),(3,383,512),(4,550,49),(7,100,357),(8,177,431),(16,554,51),(17,351,442),(9,7,234),(10,284,509),(13,9,456),(18,447,566),(19,286,28),(20,0,173),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,11,57),(14,75,244),(6,283,77),(12,300,69),(15,214,304),(11,481,350),(3,249,399),(4,299,481),(7,199,459),(8,159,414),(16,40,131),(17,55,147),(9,160,412),(10,534,195),(13,287,129),(18,586,105),(19,350,94),(20,0,174),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,6,33),(14,81,254),(6,358,155),(12,273,47),(15,114,210),(11,199,69),(3,451,41),(4,140,326),(7,309,15),(8,229,489),(16,307,411),(17,132,220),(9,377,33),(10,274,522),(13,535,384),(18,5,150),(19,535,276),(20,0,175),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,77,81),(14,95,5),(6,75,236),(12,217,430),(15,372,459),(11,158,42),(3,319,547),(4,533,122),(7,399,124),(8,208,472),(16,400,504),(17,393,492),(9,539,204),(10,526,207),(13,221,64),(18,159,294),(19,590,342),(20,0,176),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,12,41),(14,153,107),(6,234,76),(12,369,153),(15,140,240),(11,166,89),(3,160,562),(4,435,203),(7,19,305),(8,430,169),(16,566,78),(17,356,456),(9,76,397),(10,255,573),(13,260,115),(18,137,305),(19,290,36),(20,0,177),(0,0,0)]
] = true := by decide +kernel

private def list22_6 : List ℕ := [1732295, 1737965, 1741745, 1742165, 1742795, 1743635, 1744265, 1746995, 1747415, 1751195, 1752245, 1753715, 1756445, 1759805, 1760645, 1762535, 1763165, 1770725, 1774190, 1784795, 1886015, 1888745, 1892945, 1895465, 1902395, 1903025, 1906490, 1907645, 1911005, 1912265, 1912895, 1917515, 1923815, 1929905, 1931375, 1938620, 1940195, 1940615, 1941245, 1950695]
private lemma col22_ok_6 : checkRows22 orbitTable list22_6 [
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,3,81),(14,163,118),(6,19,223),(12,318,112),(15,544,51),(11,237,159),(3,604,398),(4,108,548),(7,230,520),(8,24,316),(16,531,38),(17,515,41),(9,499,237),(10,313,51),(13,158,14),(18,225,383),(19,63,434),(20,0,178),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,28,65),(14,216,215),(6,113,350),(12,45,290),(15,410,522),(11,539,491),(3,207,199),(4,150,138),(7,292,47),(8,181,484),(16,417,532),(17,399,509),(9,426,213),(10,299,98),(13,546,418),(18,151,346),(19,191,550),(20,0,179),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,75,25),(14,259,8),(6,51,311),(12,308,125),(15,127,238),(11,525,499),(3,338,435),(4,610,86),(7,151,464),(8,284,45),(16,545,67),(17,522,61),(9,569,399),(10,292,133),(13,409,279),(18,507,122),(19,70,445),(20,0,180),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,70,2),(14,262,14),(6,126,24),(12,284,107),(15,27,148),(11,239,218),(3,580,84),(4,458,572),(7,251,25),(8,354,126),(16,229,336),(17,23,137),(9,179,24),(10,16,452),(13,58,528),(18,550,171),(19,257,6),(20,0,181),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,63,10),(14,269,24),(6,54,321),(12,257,72),(15,479,3),(11,139,111),(3,605,127),(4,526,44),(7,143,455),(8,191,505),(16,342,470),(17,143,243),(9,509,355),(10,224,60),(13,439,308),(18,610,235),(19,543,296),(20,0,182),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,54,49),(14,4,40),(6,199,114),(12,223,28),(15,284,402),(11,203,182),(3,407,598),(4,200,380),(7,346,131),(8,334,106),(16,301,428),(17,287,400),(9,342,193),(10,288,147),(13,336,214),(18,84,316),(19,322,68),(20,0,183),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,47,57),(14,9,49),(6,133,46),(12,193,2),(15,136,248),(11,97,80),(3,428,27),(4,267,476),(7,236,9),(8,167,488),(16,434,547),(17,405,520),(9,73,534),(10,476,339),(13,113,583),(18,147,375),(19,601,358),(20,0,184),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,19,33),(14,37,97),(6,68,359),(12,54,323),(15,97,218),(11,469,475),(3,339,7),(4,183,468),(7,99,428),(8,363,152),(16,155,272),(17,331,444),(9,272,161),(10,535,424),(13,542,428),(18,407,35),(19,615,383),(20,0,185),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,14,10),(14,41,103),(6,144,74),(12,30,304),(15,5,121),(11,190,197),(3,581,237),(4,36,314),(7,210,543),(8,433,220),(16,441,559),(17,406,527),(9,490,382),(10,278,170),(13,196,74),(18,448,85),(19,199,561),(20,0,186),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,60,57),(14,85,167),(6,79,35),(12,294,138),(15,315,436),(11,172,206),(3,115,489),(4,491,244),(7,68,408),(8,536,332),(16,563,86),(17,528,79),(9,40,564),(10,268,192),(13,52,539),(18,212,465),(19,77,451),(20,0,187),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,48,41),(14,94,184),(6,81,45),(12,247,84),(15,65,196),(11,424,452),(3,340,169),(4,407,198),(7,60,400),(8,441,243),(16,353,498),(17,149,257),(9,580,517),(10,197,142),(13,82,567),(18,304,573),(19,548,314),(20,0,188),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,32,2),(14,106,210),(6,158,132),(12,180,12),(15,327,443),(11,387,428),(3,209,65),(4,152,17),(7,156,501),(8,419,225),(16,455,570),(17,410,538),(9,134,95),(10,448,407),(13,354,257),(18,446,113),(19,608,377),(20,0,189),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,4,65),(14,133,258),(6,94,82),(12,40,339),(15,280,408),(11,126,179),(3,117,51),(4,66,12),(7,18,375),(8,64,425),(16,175,294),(17,333,457),(9,341,318),(10,507,492),(13,191,91),(18,94,386),(19,3,392),(20,0,190),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,54,49),(14,166,40),(6,320,330),(12,329,187),(15,94,226),(11,397,470),(3,40,80),(4,54,89),(7,320,144),(8,98,465),(16,26,149),(17,370,505),(9,270,282),(10,177,187),(13,397,299),(18,416,120),(19,317,73),(20,0,191),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,45,2),(14,175,54),(6,107,121),(12,280,150),(15,492,29),(11,458,550),(3,457,539),(4,360,437),(7,529,352),(8,244,60),(16,573,110),(17,533,91),(9,112,127),(10,239,261),(13,298,205),(18,497,216),(19,82,459),(20,0,192),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,24,25),(14,191,91),(6,254,279),(12,198,56),(15,57,194),(11,142,231),(3,552,63),(4,585,78),(7,188,11),(8,294,125),(16,334,484),(17,296,433),(9,480,520),(10,234,275),(13,233,135),(18,68,395),(19,333,97),(20,0,193),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,19,33),(14,200,97),(6,185,210),(12,167,25),(15,506,46),(11,39,131),(3,583,112),(4,37,169),(7,75,444),(8,130,504),(16,469,3),(17,414,552),(9,201,245),(10,430,467),(13,6,516),(18,135,453),(19,612,385),(20,0,194),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,23,41),(14,6,223),(6,66,140),(12,242,132),(15,532,81),(11,15,151),(3,255,22),(4,303,61),(7,329,191),(8,330,185),(16,113,253),(17,84,215),(9,495,15),(10,408,524),(13,327,247),(18,255,611),(19,381,147),(20,0,195),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,74,41),(14,176,144),(6,216,312),(12,298,194),(15,19,176),(11,369,526),(3,91,565),(4,94,583),(7,243,113),(8,513,382),(16,487,35),(17,421,565),(9,483,39),(10,593,164),(13,587,523),(18,582,354),(19,418,188),(20,0,196),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,46,73),(14,146,186),(6,176,336),(12,5,380),(15,232,398),(11,347,563),(3,610,179),(4,316,515),(7,319,217),(8,282,178),(16,220,370),(17,345,506),(9,549,203),(10,435,101),(13,334,275),(18,379,220),(19,20,419),(20,0,197),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,1,10),(14,86,261),(6,189,224),(12,9,182),(15,501,182),(11,564,112),(3,445,47),(4,277,492),(7,86,289),(8,143,343),(16,72,330),(17,487,175),(9,482,548),(10,92,162),(13,215,328),(18,345,77),(19,67,515),(20,0,233),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,59,73),(14,108,32),(6,129,177),(12,330,51),(15,456,139),(11,324,509),(3,355,32),(4,191,486),(7,495,167),(8,336,543),(16,387,74),(17,404,102),(9,92,170),(10,157,245),(13,47,157),(18,608,349),(19,87,531),(20,0,234),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,14,10),(14,150,103),(6,144,214),(12,128,304),(15,80,362),(11,30,234),(3,130,519),(4,502,262),(7,466,142),(8,506,183),(16,195,482),(17,26,289),(9,448,582),(10,461,1),(13,152,278),(18,406,174),(19,159,604),(20,0,235),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,74,41),(14,176,144),(6,216,312),(12,446,194),(15,88,376),(11,223,454),(3,221,90),(4,161,30),(7,3,233),(8,396,72),(16,82,354),(17,490,186),(9,553,111),(10,65,226),(13,464,581),(18,30,422),(19,75,525),(20,0,236),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,86,41),(14,246,264),(6,166,300),(12,115,313),(15,258,554),(11,310,569),(3,477,570),(4,369,450),(7,377,83),(8,214,460),(16,213,511),(17,30,306),(9,518,142),(10,442,67),(13,404,533),(18,93,509),(19,162,614),(20,0,237),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,79,49),(14,255,1),(6,97,233),(12,83,283),(15,117,405),(11,200,471),(3,511,4),(4,451,537),(7,264,522),(8,43,300),(16,322,30),(17,151,424),(9,236,474),(10,41,281),(13,178,315),(18,155,576),(19,454,283),(20,0,238),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,42,49),(14,151,192),(6,251,50),(12,144,358),(15,205,493),(11,557,219),(3,334,541),(4,217,443),(7,183,439),(8,233,495),(16,93,395),(17,494,202),(9,219,492),(10,238,498),(13,454,585),(18,480,318),(19,498,340),(20,0,239),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,29,49),(14,25,83),(6,181,349),(12,303,76),(15,230,527),(11,252,556),(3,480,122),(4,574,178),(7,332,54),(8,296,7),(16,416,119),(17,413,128),(9,216,497),(10,105,376),(13,532,87),(18,595,435),(19,102,549),(20,0,240),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,80,33),(14,61,136),(6,48,232),(12,148,375),(15,45,352),(11,522,214),(3,400,150),(4,563,265),(7,85,360),(8,322,47),(16,259,565),(17,450,176),(9,156,462),(10,360,64),(13,142,295),(18,314,169),(19,401,241),(20,0,241),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,67,49),(14,77,158),(6,265,101),(12,80,306),(15,353,54),(11,313,13),(3,447,228),(4,79,472),(7,402,138),(8,538,272),(16,516,210),(17,117,396),(9,200,525),(10,159,465),(13,296,458),(18,434,289),(19,359,212),(20,0,242),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,60,57),(14,85,167),(6,196,35),(12,49,272),(15,201,503),(11,202,533),(3,481,270),(4,153,562),(7,290,28),(8,377,110),(16,33,320),(17,224,518),(9,531,254),(10,352,78),(13,73,235),(18,491,355),(19,25,499),(20,0,243),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,11,57),(14,126,244),(6,283,152),(12,266,69),(15,323,22),(11,255,610),(3,448,373),(4,280,202),(7,356,106),(8,67,371),(16,118,422),(17,499,218),(9,506,276),(10,404,183),(13,441,596),(18,329,224),(19,287,149),(20,0,244),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,29,49),(14,188,83),(6,301,202),(12,416,230),(15,40,360),(11,448,209),(3,110,215),(4,427,531),(7,302,74),(8,53,376),(16,127,448),(17,503,226),(9,154,592),(10,583,419),(13,597,172),(18,324,246),(19,96,555),(20,0,245),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,51,10),(14,253,181),(6,104,44),(12,123,399),(15,409,132),(11,456,264),(3,544,225),(4,304,613),(7,470,250),(8,285,65),(16,289,27),(17,463,199),(9,287,176),(10,305,201),(13,40,229),(18,301,254),(19,409,259),(20,0,246),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,35,57),(14,268,207),(6,179,130),(12,46,321),(15,72,393),(11,425,228),(3,382,131),(4,68,423),(7,14,354),(8,261,46),(16,369,98),(17,164,471),(9,444,356),(10,560,470),(13,317,510),(18,442,394),(19,466,327),(20,0,247),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,44,18),(14,204,190),(6,273,261),(12,373,220),(15,465,202),(11,136,608),(3,358,313),(4,298,241),(7,335,152),(8,544,360),(16,267,5),(17,51,362),(9,577,560),(10,151,138),(13,452,46),(18,524,514),(19,394,250),(20,0,248),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,27,81),(14,88,87),(6,278,276),(12,68,371),(15,401,130),(11,174,46),(3,139,128),(4,504,497),(7,48,413),(8,135,498),(16,270,10),(17,53,364),(9,181,178),(10,341,340),(13,187,390),(18,65,63),(19,184,42),(20,0,249),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,22,57),(14,92,93),(6,353,355),(12,43,351),(15,301,34),(11,530,394),(3,337,344),(4,336,342),(7,159,524),(8,205,19),(16,555,282),(17,130,443),(9,400,403),(10,72,75),(13,447,41),(18,108,110),(19,382,233),(20,0,250),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,16,65),(14,96,99),(6,281,287),(12,11,311),(15,156,485),(11,429,281),(3,359,384),(4,417,446),(7,42,406),(8,37,407),(16,79,406),(17,236,561),(9,129,137),(10,280,286),(13,219,421),(18,176,180),(19,45,522),(20,0,251),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,1,10),(14,187,261),(6,310,11),(12,1,326),(15,345,83),(11,75,3),(3,141,424),(4,271,608),(7,503,348),(8,295,148),(16,89,440),(17,242,3),(9,194,296),(10,254,348),(13,467,80),(18,464,518),(19,52,533),(20,0,252),(0,0,0)]
] = true := by decide +kernel

private def list22_7 : List ℕ := [1951535, 1954895, 1958255, 1959095, 1969175, 1972640, 2084465, 2087195, 2089820, 2091395, 2101475, 2104940, 2106095, 2110715, 2115965, 2118905, 2122265, 2124995, 2139065, 2141165, 2143895, 2144315, 2148515, 2150615, 2157545, 2160065, 2167625, 2180540]
private lemma col22_ok_7 : checkRows22 orbitTable list22_7 [
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,79,49),(14,196,1),(6,97,161),(12,412,283),(15,142,483),(11,146,68),(3,577,294),(4,595,312),(7,173,17),(8,434,290),(16,55,397),(17,395,161),(9,28,138),(10,310,415),(13,361,579),(18,546,601),(19,441,302),(20,0,253),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,43,33),(14,232,58),(6,324,49),(12,245,139),(15,552,302),(11,413,358),(3,488,317),(4,577,408),(7,469,327),(8,464,328),(16,506,243),(17,437,201),(9,561,110),(10,564,121),(13,570,200),(18,266,337),(19,119,605),(20,0,254),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,7,18),(14,266,114),(6,187,294),(12,87,428),(15,370,120),(11,54,19),(3,406,341),(4,567,500),(7,222,94),(8,496,370),(16,337,91),(17,486,238),(9,491,72),(10,229,400),(13,180,413),(18,584,61),(19,433,292),(20,0,255),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,85,57),(14,2,127),(6,337,87),(12,38,398),(15,175,518),(11,115,85),(3,252,210),(4,236,190),(7,423,307),(8,94,512),(16,297,62),(17,66,394),(9,320,507),(10,294,468),(13,84,312),(18,51,152),(19,196,64),(20,0,256),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,63,10),(14,104,24),(6,292,103),(12,444,379),(15,207,567),(11,292,329),(3,38,289),(4,187,467),(7,231,139),(8,180,86),(16,447,206),(17,183,532),(9,120,395),(10,456,152),(13,105,346),(18,414,560),(19,491,368),(20,0,257),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,26,10),(14,3,218),(6,88,277),(12,57,434),(15,292,61),(11,27,67),(3,455,227),(4,612,357),(7,150,64),(8,366,278),(16,207,572),(17,530,301),(9,108,423),(10,48,373),(13,374,30),(18,142,302),(19,527,411),(20,0,258),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,40,65),(14,180,62),(6,61,193),(12,221,424),(15,181,69),(11,227,282),(3,244,316),(4,167,243),(7,535,239),(8,537,242),(16,391,277),(17,12,488),(9,107,323),(10,150,371),(13,589,438),(18,510,13),(19,182,125),(20,0,287),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,12,41),(14,208,107),(6,357,151),(12,88,291),(15,134,28),(11,597,52),(3,153,304),(4,81,240),(7,397,114),(8,186,443),(16,117,17),(17,510,407),(9,304,558),(10,206,450),(13,430,271),(18,175,297),(19,200,148),(20,0,288),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,70,2),(14,98,14),(6,4,169),(12,185,404),(15,418,325),(11,266,355),(3,154,370),(4,180,445),(7,104,371),(8,226,492),(16,523,415),(17,133,31),(9,454,135),(10,332,4),(13,197,43),(18,419,564),(19,475,422),(20,0,289),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,53,65),(14,250,177),(6,9,183),(12,328,109),(15,355,244),(11,314,410),(3,505,196),(4,386,51),(7,363,91),(8,359,81),(16,525,420),(17,134,33),(9,75,363),(10,520,227),(13,531,389),(18,571,112),(19,262,221),(20,0,290),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,31,18),(14,84,79),(6,327,200),(12,278,89),(15,390,295),(11,487,20),(3,291,272),(4,325,302),(7,170,471),(8,444,201),(16,65,567),(17,244,168),(9,458,255),(10,107,489),(13,555,429),(18,321,521),(19,556,510),(20,0,291),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,82,18),(14,251,271),(6,122,15),(12,346,155),(15,473,391),(11,212,395),(3,129,212),(4,112,195),(7,80,391),(8,83,399),(16,424,332),(17,21,514),(9,445,271),(10,293,127),(13,234,98),(18,37,267),(19,599,551),(20,0,292),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,69,18),(14,125,154),(6,53,316),(12,63,315),(15,504,417),(11,542,98),(3,268,375),(4,470,586),(7,234,4),(8,151,456),(16,146,71),(17,523,434),(9,441,277),(10,161,589),(13,319,195),(18,157,376),(19,216,166),(20,0,293),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,20,18),(14,172,231),(6,141,69),(12,275,110),(15,20,541),(11,588,171),(3,245,498),(4,597,225),(7,306,87),(8,392,172),(16,233,156),(17,216,145),(9,425,303),(10,209,94),(13,83,557),(18,596,241),(19,474,436),(20,0,294),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,50,25),(14,225,45),(6,157,118),(12,26,309),(15,586,513),(11,544,156),(3,246,59),(4,170,611),(7,255,61),(8,469,271),(16,453,360),(17,28,536),(9,125,65),(10,453,396),(13,220,110),(18,492,160),(19,406,373),(20,0,295),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,19,33),(14,257,97),(6,304,285),(12,337,179),(15,497,430),(11,460,96),(3,569,440),(4,319,207),(7,448,256),(8,424,237),(16,14,539),(17,564,500),(9,439,401),(10,387,353),(13,174,68),(18,173,450),(19,513,487),(20,0,296),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,69,18),(14,16,154),(6,171,170),(12,174,21),(15,316,242),(11,103,388),(3,478,476),(4,296,294),(7,204,21),(8,452,274),(16,463,384),(17,32,546),(9,373,372),(10,35,33),(13,383,280),(18,484,190),(19,209,170),(20,0,297),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,39,81),(14,44,197),(6,108,127),(12,32,348),(15,273,213),(11,478,145),(3,379,456),(4,204,287),(7,71,438),(8,103,476),(16,184,115),(17,534,470),(9,575,6),(10,108,137),(13,216,118),(18,145,454),(19,222,186),(20,0,298),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,62,25),(14,185,164),(6,218,322),(12,250,147),(15,570,524),(11,181,560),(3,135,30),(4,215,111),(7,57,473),(8,50,471),(16,275,232),(17,227,189),(9,21,182),(10,139,298),(13,225,146),(18,278,50),(19,492,461),(20,0,299),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,39,81),(14,209,197),(6,225,340),(12,154,42),(15,82,35),(11,43,432),(3,8,585),(4,56,21),(7,37,458),(8,413,293),(16,494,444),(17,42,568),(9,502,101),(10,588,182),(13,276,208),(18,472,271),(19,219,190),(20,0,300),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,11,57),(14,235,244),(6,162,290),(12,10,372),(15,42,6),(11,416,188),(3,513,563),(4,589,13),(7,447,331),(8,57,494),(16,209,169),(17,543,501),(9,115,321),(10,44,271),(13,109,44),(18,132,541),(19,227,215),(20,0,301),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,6,33),(14,239,254),(6,237,8),(12,439,353),(15,545,498),(11,135,543),(3,137,188),(4,442,494),(7,7,437),(8,141,14),(16,499,457),(17,43,2),(9,324,550),(10,382,594),(13,352,290),(18,178,585),(19,423,402),(20,0,302),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,47,57),(14,9,49),(6,248,46),(12,236,156),(15,161,122),(11,466,272),(3,485,67),(4,95,268),(7,523,415),(8,312,206),(16,290,251),(17,230,200),(9,99,346),(10,110,362),(13,476,414),(18,572,398),(19,496,476),(20,0,303),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,24,25),(14,30,91),(6,254,65),(12,141,56),(15,263,229),(11,331,138),(3,357,10),(4,560,171),(7,497,403),(8,124,20),(16,509,473),(17,48,13),(9,572,250),(10,557,251),(13,525,480),(18,172,609),(19,224,206),(20,0,304),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,37,25),(14,100,202),(6,203,55),(12,244,190),(15,438,411),(11,403,260),(3,36,470),(4,121,598),(7,328,252),(8,490,411),(16,36,6),(17,170,144),(9,546,290),(10,343,97),(13,469,425),(18,232,91),(19,304,282),(20,0,305),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,11,57),(14,126,244),(6,283,152),(12,127,69),(15,447,427),(11,599,472),(3,140,55),(4,444,349),(7,417,345),(8,379,308),(16,521,500),(17,55,27),(9,42,412),(10,534,311),(13,170,129),(18,460,344),(19,225,218),(20,0,306),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,16,65),(14,203,99),(6,160,72),(12,207,169),(15,476,454),(11,574,495),(3,402,579),(4,76,220),(7,133,88),(8,27,533),(16,172,151),(17,279,262),(9,333,175),(10,512,367),(13,496,466),(18,581,503),(19,595,583),(20,0,307),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,51,10),(14,195,181),(6,347,331),(12,249,241),(15,153,150),(11,582,568),(3,14,549),(4,374,285),(7,512,505),(8,467,458),(16,549,546),(17,69,63),(9,386,362),(10,83,57),(13,407,401),(18,599,589),(19,26,22),(20,0,308),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3 ++ (list22_4 ++ (list22_5 ++ (list22_6 ++ (list22_7)))))))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (forall_append (checkRows22_sound orbitTable_ok col22_ok_3) (forall_append (checkRows22_sound orbitTable_ok col22_ok_4) (forall_append (checkRows22_sound orbitTable_ok col22_ok_5) (forall_append (checkRows22_sound orbitTable_ok col22_ok_6) (checkRows22_sound orbitTable_ok col22_ok_7)))))))

set_option maxRecDepth 4096 in
private def list23 : List ℕ := [105320, 109415, 114770, 116975, 126215, 126425, 126845, 131465, 135875, 143855, 150365, 154145, 156035, 159815, 168845, 175565, 183125, 197615, 297785, 301145, 303770, 306395, 307865, 313220, 314795, 318890, 324665, 326765, 336215, 338945, 343565, 343775, 348815, 352595, 353645, 358265, 362675, 363095, 370655, 391025, 496235, 511670, 513245, 513875, 518495, 524585, 525215, 542225, 560915, 561125, 562385, 704765, 715790, 716945, 729755, 733115, 740045, 740675, 749495, 750125, 759365, 893135, 900695, 901115, 910145, 920225, 925265, 930095, 937655, 948365, 948575, 958445, 962645, 966845, 969365, 991415, 1100195, 1113845, 1118465, 1118675, 1136105, 1136945, 1142615, 1146395, 1147445, 1151645, 1156475, 1156895, 1165295, 1167185, 1178840, 1298015, 1300115, 1307675, 1316915, 1331195, 1334555, 1345895, 1356815, 1363745, 1365635, 1497095, 1503920, 1525445, 1526915, 1534265, 1539515, 1541720, 1544345, 1552745, 1553165, 1553795, 1554635, 1564085, 1564715, 1575740, 1581725, 1708040, 1714025, 1728095, 1732715, 1742375, 1751825, 1783640, 1785215, 1891370, 1900820, 1912475, 1914365, 1920455, 1922345, 1926545, 1931165, 1942085, 1942715, 1945445, 1949645, 1961615, 1983665, 2083835, 2091815, 2093915, 2099270, 2100845, 2112815, 2120375, 2134865, 2139695, 2148725, 2149985, 2153345, 2159435, 2171090, 2177075, 2181695]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [99965, 107945, 124955, 134405, 136295, 144695, 145325, 154565, 163595, 164015, 173045, 196040, 298415, 305765, 324875, 326135, 332855, 342305, 343145, 353225, 354485, 357845, 362045, 363935, 367295, 371495, 373385, 395645, 499595, 517340, 523115, 531305, 533195, 534665, 537395, 542015, 551465, 551675, 552095, 556295, 561545, 563015, 565745, 569105, 569945, 571835, 594515, 694685, 711695, 721775, 723665, 726815, 751385, 754745, 755165, 760835, 764195, 778475, 914240, 921485, 922115, 944165, 946370, 947945, 950465, 953195, 958025, 959285, 966005, 986375, 989840, 1094945, 1099145, 1107020, 1117205, 1123715, 1128125, 1130015, 1137575, 1146815, 1155845, 1164455, 1189865, 1293395, 1317125, 1317545, 1328465, 1346735, 1355345, 1362905, 1383275, 1488485, 1496045, 1506125, 1515575, 1516835, 1520615, 1523555, 1543295, 1543715, 1545185, 1545815, 1553375, 1555265, 1557995, 1562195, 1586345, 1690295, 1694495, 1697015, 1702370, 1703945, 1712555, 1714445, 1732925, 1740170, 1751615, 1753085, 1780175, 1885385, 1893365, 1893995, 1913735, 1921925, 1930745, 1936415, 1940825, 1945865, 1950065, 1950275, 1952165, 1960985, 1978625, 1982090, 1983245, 2092445, 2109455, 2110925, 2111345, 2112185, 2120795, 2128355, 2129195, 2129615, 2129825, 2137070, 2138645, 2139275, 2140535, 2148095, 2149145, 2156705, 2182115]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([99335, 99965, 102695, 105320, 106895, 107315, 107945, 109415, 114770, 116345, 116975, 120440, 121595, 124955, 126215, 126425, 126845, 127685, 128315, 131465, 134405, 135875, 136295, 137765, 140495, 143855, 144695, 145115, 145325, 150365, 152570, 154145, 154565, 154775, 155195, 156035, 156665, 159395, 159815, 163595, 164015, 164225, 164645, 165485, 166115, 168845, 172205, 173045, 174935, 175565, 183125, 186590, 192575, 196040, 197195, 197615] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([99335, 99965, 102695, 105320, 106895, 107315, 107945, 109415, 114770, 116345, 116975, 120440, 121595, 124955, 126215, 126425, 126845, 127685, 128315, 131465, 134405, 135875, 136295, 137765, 140495, 143855, 144695, 145115, 145325, 150365, 152570, 154145, 154565, 154775, 155195, 156035, 156665, 159395, 159815, 163595, 164015, 164225, 164645, 165485, 166115, 168845, 172205, 173045, 174935, 175565, 183125, 186590, 192575, 196040, 197195, 197615] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([105320, 109415, 114770, 116975, 126215, 126425, 126845, 131465, 135875, 143855, 150365, 154145, 156035, 159815, 168845, 175565, 183125, 197615, 297785, 301145, 303770, 306395, 307865, 313220, 314795, 318890, 324665, 326765, 336215, 338945, 343565, 343775, 348815, 352595, 353645, 358265, 362675, 363095, 370655, 391025, 496235, 511670, 513245, 513875, 518495, 524585, 525215, 542225, 560915, 561125, 562385, 704765, 715790, 716945, 729755, 733115, 740045, 740675, 749495, 750125, 759365, 893135, 900695, 901115, 910145, 920225, 925265, 930095, 937655, 948365, 948575, 958445, 962645, 966845, 969365, 991415, 1100195, 1113845, 1118465, 1118675, 1136105, 1136945, 1142615, 1146395, 1147445, 1151645, 1156475, 1156895, 1165295, 1167185, 1178840, 1298015, 1300115, 1307675, 1316915, 1331195, 1334555, 1345895, 1356815, 1363745, 1365635, 1497095, 1503920, 1525445, 1526915, 1534265, 1539515, 1541720, 1544345, 1552745, 1553165, 1553795, 1554635, 1564085, 1564715, 1575740, 1581725, 1708040, 1714025, 1728095, 1732715, 1742375, 1751825, 1783640, 1785215, 1891370, 1900820, 1912475, 1914365, 1920455, 1922345, 1926545, 1931165, 1942085, 1942715, 1945445, 1949645, 1961615, 1983665, 2083835, 2091815, 2093915, 2099270, 2100845, 2112815, 2120375, 2134865, 2139695, 2148725, 2149985, 2153345, 2159435, 2171090, 2177075, 2181695] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([99965, 107945, 124955, 134405, 136295, 144695, 145325, 154565, 163595, 164015, 173045, 196040, 298415, 305765, 324875, 326135, 332855, 342305, 343145, 353225, 354485, 357845, 362045, 363935, 367295, 371495, 373385, 395645, 499595, 517340, 523115, 531305, 533195, 534665, 537395, 542015, 551465, 551675, 552095, 556295, 561545, 563015, 565745, 569105, 569945, 571835, 594515, 694685, 711695, 721775, 723665, 726815, 751385, 754745, 755165, 760835, 764195, 778475, 914240, 921485, 922115, 944165, 946370, 947945, 950465, 953195, 958025, 959285, 966005, 986375, 989840, 1094945, 1099145, 1107020, 1117205, 1123715, 1128125, 1130015, 1137575, 1146815, 1155845, 1164455, 1189865, 1293395, 1317125, 1317545, 1328465, 1346735, 1355345, 1362905, 1383275, 1488485, 1496045, 1506125, 1515575, 1516835, 1520615, 1523555, 1543295, 1543715, 1545185, 1545815, 1553375, 1555265, 1557995, 1562195, 1586345, 1690295, 1694495, 1697015, 1702370, 1703945, 1712555, 1714445, 1732925, 1740170, 1751615, 1753085, 1780175, 1885385, 1893365, 1893995, 1913735, 1921925, 1930745, 1936415, 1940825, 1945865, 1950065, 1950275, 1952165, 1960985, 1978625, 1982090, 1983245, 2092445, 2109455, 2110925, 2111345, 2112185, 2120795, 2128355, 2129195, 2129615, 2129825, 2137070, 2138645, 2139275, 2140535, 2148095, 2149145, 2156705, 2182115] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h23 hrem q hq
  have hq' : q % 198450 ∈ ([99335, 99965, 102695, 105320, 106895, 107315, 107945, 109415, 114770, 116345, 116975, 120440, 121595, 124955, 126215, 126425, 126845, 127685, 128315, 131465, 134405, 135875, 136295, 137765, 140495, 143855, 144695, 145115, 145325, 150365, 152570, 154145, 154565, 154775, 155195, 156035, 156665, 159395, 159815, 163595, 164015, 164225, 164645, 165485, 166115, 168845, 172205, 173045, 174935, 175565, 183125, 186590, 192575, 196040, 197195, 197615] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
